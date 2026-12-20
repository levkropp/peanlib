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
  peanis_table% "v n5
z
= 0 1
v n0
v n4
= 3 4
imp 2 5
s 1
+ 7 3
v n6
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n1
s 15
+ 16 3
= 17 9
imp 18 11
all 19
imp 20 11
* 9 3
+ 22 15
= 23 0
imp 24 11
all 25
imp 26 11
imp 27 11
imp 21 28
imp 29 11
imp 14 30
imp 31 11
imp 6 32
imp 33 11
= 3 1
imp 34 35
all 36
v n3
= 3 38
imp 2 39
= 23 4
imp 41 11
all 42
imp 43 11
imp 44 11
imp 21 45
imp 46 11
imp 14 47
imp 48 11
imp 40 49
imp 50 11
imp 51 35
all 52
* 38 15
v n2
* 55 3
+ 56 4
= 54 57
* 15 3
= 59 0
imp 60 11
all 61
imp 62 11
= 59 4
imp 64 11
all 65
imp 66 11
= 59 9
imp 68 11
all 69
imp 70 11
= 59 55
imp 72 11
all 73
imp 74 11
imp 63 75
imp 71 76
all 77
imp 78 11
imp 67 79
imp 80 11
imp 81 11
imp 63 82
imp 83 11
= 3 0
imp 84 85
all 86
imp 58 87
imp 53 88
imp 37 89
all 90
all 91
all 92
all 93
all 94"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 8 6
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
+ 51 1
= 218 5
imp 219 86
all 220
imp 221 86
= 25 66
imp 223 86
all 224
imp 225 86
imp 222 226
all 227
all 228
= 67 5
imp 230 86
all 231
imp 232 86
imp 194 110
imp 233 234
all 235
all 236
= 48 5
imp 238 86
all 239
imp 240 86
imp 241 193
all 242
= 56 17
imp 244 86
all 245
imp 246 86
imp 247 106
imp 233 248
all 249
all 250
= 67 129
imp 252 86
all 253
imp 254 86
= 67 114
imp 256 86
all 257
imp 258 86
v n5
= 56 260
imp 261 86
all 262
imp 263 86
= 56 129
imp 265 86
all 266
imp 267 86
= 56 114
imp 269 86
all 270
imp 271 86
imp 268 272
imp 264 273
all 274
imp 275 86
imp 259 276
imp 277 86
imp 278 86
imp 255 279
imp 280 86
imp 268 247
imp 264 282
all 283
imp 284 86
imp 272 285
imp 286 86
imp 287 86
imp 268 288
imp 289 86
imp 290 106
imp 281 291
all 292
all 293
all 294
all 295
imp 272 247
imp 268 297
all 298
imp 299 86
imp 247 300
imp 301 86
imp 302 86
imp 272 303
imp 304 86
imp 272 282
all 306
imp 307 86
imp 272 308
imp 309 86
imp 310 86
imp 247 311
imp 312 86
imp 305 313
all 314
all 315
all 316
= 8 0
imp 318 86
all 319
imp 320 86
imp 321 193
all 322
* 114 1
= 324 17
imp 325 86
all 326
imp 327 86
= 324 18
imp 329 86
all 330
imp 331 86
= 324 5
imp 333 86
all 334
imp 335 86
imp 332 336
imp 328 337
all 338
all 339
all 340
= 324 66
imp 342 86
all 343
imp 344 86
imp 328 345
all 346
all 347
all 348
* 260 1
= 350 129
imp 351 86
all 352
imp 353 86
= 350 114
imp 355 86
all 356
imp 357 86
+ 150 129
= 67 359
v n6
= 56 361
imp 362 86
all 363
imp 364 86
imp 268 365
imp 264 366
all 367
imp 368 86
imp 358 369
imp 370 86
imp 371 86
imp 354 372
imp 373 86
imp 360 374
imp 358 375
imp 354 376
all 377
all 378
all 379
all 380
all 381
imp 222 199
all 383
= 218 6
imp 385 86
all 386
imp 387 86
all 388
s 114
= 7 390
imp 391 86
all 392
imp 393 86
* 390 1
+ 395 5
= 396 17
imp 397 86
all 398
imp 399 86
imp 400 86
imp 394 401
imp 402 86
imp 403 86
all 404
imp 405 86
all 406
all 407
= 7 114
imp 409 86
all 410
imp 411 86
+ 66 1
= 413 114
imp 414 86
imp 412 415
imp 416 86
imp 417 86
all 418
imp 419 86
imp 420 86
all 421
imp 422 86
imp 222 423
all 424
all 425
= 17 0
= 1 114
imp 427 428
= 218 114
imp 430 86
all 431
imp 432 86
+ 324 5
= 434 129
imp 435 86
all 436
imp 437 86
imp 438 86
imp 412 439
imp 440 86
imp 433 441
imp 442 86
imp 429 443
imp 444 86
imp 417 445
all 446
all 447
all 448
all 449
= 5 0
= 1 17
imp 451 452
= 218 17
imp 454 86
all 455
imp 456 86
= 7 17
imp 458 86
all 459
imp 460 86
+ 67 5
= 462 114
imp 463 86
all 464
imp 465 86
imp 466 86
imp 461 467
imp 468 86
imp 457 469
imp 470 86
imp 453 471
imp 472 86
imp 473 86
all 474
imp 475 86
all 476
all 477
imp 332 328
imp 336 479
all 480
all 481
all 482
+ 17 150
+ 0 324
= 484 485
imp 486 86
all 487
imp 488 86
imp 489 86
all 490
imp 491 86
imp 492 233
all 493
all 494
* 129 5
+ 114 496
* 129 1
+ 17 498
= 497 499
imp 500 86
all 501
imp 502 86
imp 503 86
all 504
imp 505 86
+ 17 496
+ 114 498
= 507 508
imp 509 86
all 510
imp 511 86
imp 512 86
all 513
imp 514 86
imp 506 515
all 516
all 517
all 518
imp 427 451
= 7 129
imp 521 86
all 522
imp 523 86
* 114 17
+ 525 1
= 526 129
imp 527 86
imp 524 528
imp 529 86
imp 530 86
all 531
imp 532 86
imp 433 533
imp 534 86
imp 520 535
imp 536 86
imp 417 537
all 538
all 539
all 540
all 541
imp 451 193
imp 457 420
imp 544 86
imp 543 545
imp 546 86
imp 547 86
all 548
imp 549 86
all 550
all 551
imp 202 461
all 553
all 554
s 129
+ 556 1
s 260
= 557 558
imp 559 86
all 560
imp 561 86
* 556 5
+ 563 114
= 564 260
* 556 1
+ 566 17
= 567 260
imp 568 206
imp 565 569
imp 562 570
all 571
all 572
all 573
all 574
all 575
all 576
+ 390 1
= 578 260
imp 579 86
all 580
imp 581 86
* 129 114
+ 583 17
= 584 260
imp 585 86
imp 582 586
imp 587 86
= 7 260
imp 589 86
all 590
imp 591 86
+ 496 1
= 593 260
imp 594 86
imp 592 595
imp 596 86
= 114 5
= 17 1
imp 599 86
imp 598 600
imp 601 86
imp 597 602
imp 588 603
all 604
all 605
all 606
all 607
all 608
all 609
imp 445 417
imp 537 611
imp 433 612
all 613
all 614
all 615
all 616
imp 445 414
imp 537 618
all 619
all 620
all 621
all 622
+ 129 324
= 484 624
imp 625 86
all 626
imp 627 86
imp 628 86
all 629
imp 630 86
imp 473 631
all 632
all 633
all 634
+ 17 129
* 260 5
+ 636 637
+ 17 114
+ 639 350
= 638 640
imp 641 86
all 642
imp 643 86
imp 644 86
all 645
imp 646 86
+ 129 637
+ 114 350
= 648 649
imp 650 86
all 651
imp 652 86
imp 653 86
all 654
imp 655 86
imp 647 656
all 657
all 658
all 659
all 660
imp 656 647
all 662
all 663
all 664
all 665
imp 233 492
all 667
all 668
+ 114 17
+ 670 498
= 497 671
imp 672 86
all 673
imp 674 86
imp 675 86
all 676
imp 677 86
imp 678 336
imp 336 678
imp 680 86
imp 679 681
imp 682 86
all 683
all 684
all 685
+ 639 1
= 687 5
imp 688 86
all 689
imp 690 86
imp 188 691
imp 506 692
all 693
all 694
all 695
+ 5 114
= 171 697
imp 698 86
all 699
imp 700 86
imp 701 110
imp 506 702
all 703
all 704
all 705
= 171 114
imp 707 86
all 708
imp 709 86
imp 412 106
imp 710 711
imp 506 712
all 713
all 714
all 715
+ 114 637
+ 17 350
= 717 718
imp 719 86
all 720
imp 721 86
imp 722 86
all 723
imp 724 86
= 648 718
imp 726 86
all 727
imp 728 86
imp 729 86
all 730
imp 731 86
imp 725 732
imp 656 733
all 734
all 735
all 736
all 737
+ 17 324
= 484 739
imp 740 86
all 741
imp 742 86
imp 743 86
all 744
imp 745 86
all 746
all 747
* 0 5
+ 114 749
+ 17 48
= 750 751
imp 752 86
all 753
imp 754 86
imp 755 86
all 756
imp 757 86
imp 758 106
imp 106 758
imp 760 86
imp 759 761
imp 762 86
all 763
all 764
= 129 0
= 5 114
imp 766 767
= 218 260
imp 769 86
all 770
imp 771 86
= 171 260
imp 773 86
all 774
imp 775 86
+ 350 17
= 777 129
imp 778 86
all 779
imp 780 86
imp 781 86
imp 776 782
imp 783 86
imp 772 784
imp 785 86
imp 768 786
imp 787 86
imp 766 452
+ 350 5
= 790 114
imp 791 86
all 792
imp 793 86
imp 794 86
imp 592 795
imp 796 86
imp 772 797
imp 798 86
imp 789 799
imp 800 86
* 361 5
+ 260 802
* 361 1
+ 129 804
= 803 805
imp 806 86
all 807
imp 808 86
imp 809 86
all 810
imp 811 86
imp 812 106
imp 106 812
imp 814 86
imp 813 815
imp 816 86
imp 801 817
imp 788 818
all 819
all 820
all 821
all 822
all 823
imp 427 767
+ 324 17
= 826 129
imp 827 86
all 828
imp 829 86
imp 830 86
imp 710 831
imp 832 86
imp 433 833
imp 834 86
imp 825 835
imp 836 86
imp 445 106
imp 837 838
all 839
all 840
all 841
all 842
= 462 0
imp 844 86
all 845
imp 846 86
imp 847 86
imp 461 848
imp 849 86
imp 457 850
imp 851 86
imp 543 852
imp 853 86
imp 854 193
all 855
all 856
imp 193 259
imp 259 193
imp 859 86
imp 858 860
imp 861 86
imp 473 862
all 863
all 864
all 865
= 1 5
imp 427 867
= 434 17
imp 869 86
all 870
imp 871 86
imp 872 86
imp 412 873
imp 874 86
imp 433 875
imp 876 86
imp 868 877
imp 878 86
imp 879 193
all 880
imp 881 233
all 882
all 883
= 804 260
imp 885 86
all 886
imp 887 86
= 804 129
imp 889 86
all 890
imp 891 86
v n7
= 56 893
imp 894 86
all 895
imp 896 86
imp 264 897
imp 365 898
all 899
imp 900 86
imp 892 901
imp 902 86
imp 903 86
imp 888 904
imp 905 86
imp 264 247
imp 365 907
all 908
imp 909 86
imp 268 910
imp 911 86
imp 912 86
imp 264 913
imp 914 86
= 67 361
imp 916 86
all 917
imp 918 86
= 67 260
imp 920 86
all 921
imp 922 86
imp 365 272
imp 897 924
all 925
imp 926 86
imp 923 927
imp 928 86
imp 929 86
imp 919 930
imp 931 86
imp 365 247
imp 897 933
all 934
imp 935 86
imp 264 936
imp 937 86
imp 938 86
imp 365 939
imp 940 86
imp 941 106
imp 932 942
= 67 893
imp 944 86
all 945
imp 946 86
v n8
= 56 948
imp 949 86
all 950
imp 951 86
imp 897 272
imp 952 953
all 954
imp 955 86
imp 919 956
imp 957 86
imp 958 86
imp 947 959
imp 960 86
imp 897 247
imp 952 962
all 963
imp 964 86
imp 365 965
imp 966 86
imp 967 86
imp 897 968
imp 969 86
imp 970 106
imp 961 971
all 972
= 67 948
imp 974 86
all 975
imp 976 86
v n9
= 56 978
imp 979 86
all 980
imp 981 86
imp 982 273
all 983
imp 984 86
imp 259 985
imp 986 86
imp 987 86
imp 977 988
imp 989 86
imp 982 282
all 991
imp 992 86
imp 272 993
imp 994 86
imp 995 86
imp 952 996
imp 997 86
imp 998 106
imp 990 999
all 1000
all 1001
hyp
spec 295 129 1003
spec 1002 114 1004
spec 973 1 1005
spec 943 260 1006
mp 915 1007 1003
imp 365 897
imp 264 1009
all 1010
imp 1011 86
imp 888 1012
imp 1013 86
imp 1014 86
imp 892 1015
imp 1016 86
imp 365 962
all 1018
imp 1019 86
imp 365 1020
imp 1021 86
imp 1022 86
imp 264 1023
imp 1024 86
imp 1025 941
imp 897 297
all 1027
imp 1028 86
imp 247 1029
imp 1030 86
imp 1031 86
imp 365 1032
imp 1033 86
imp 272 962
all 1035
imp 1036 86
imp 365 1037
imp 1038 86
imp 1039 86
imp 247 1040
imp 1041 86
imp 1034 1042
all 1043
spec 316 114 1003
spec 1044 129 1045
spec 1026 260 1046
+ 150 260
= 148 1048
* 893 1
= 1050 260
imp 1051 86
all 1052
imp 1053 86
= 1050 361
imp 1055 86
all 1056
imp 1057 86
+ 148 361
= 350 1059
imp 897 952
imp 365 1061
all 1062
imp 1063 86
imp 1058 1064
imp 1065 86
imp 1066 86
imp 1054 1067
imp 1068 86
imp 1060 1069
imp 1058 1070
imp 1054 1071
* 948 1
= 1073 361
imp 1074 86
all 1075
imp 1076 86
= 1073 893
imp 1078 86
all 1079
imp 1080 86
+ 637 893
= 804 1082
imp 952 982
imp 897 1084
all 1085
imp 1086 86
imp 1081 1087
imp 1088 86
imp 1089 86
imp 1077 1090
imp 1091 86
imp 1083 1092
imp 1081 1093
imp 1077 1094
all 1095
* 978 1
= 1097 893
imp 1098 86
all 1099
imp 1100 86
= 1097 114
imp 1102 86
all 1103
imp 1104 86
+ 802 948
= 67 1106
v n10
= 56 1108
imp 1109 86
all 1110
imp 1111 86
imp 268 1112
imp 952 1113
all 1114
imp 1115 86
imp 1105 1116
imp 1117 86
imp 1118 86
imp 1101 1119
imp 1120 86
imp 1107 1121
imp 1105 1122
imp 1101 1123
all 1124
all 1125
* 1108 1
= 1127 129
imp 1128 86
all 1129
imp 1130 86
= 1127 114
imp 1132 86
all 1133
imp 1134 86
+ 150 978
= 67 1136
v n11
= 56 1138
imp 1139 86
all 1140
imp 1141 86
imp 268 1142
imp 264 1143
all 1144
imp 1145 86
imp 1135 1146
imp 1147 86
imp 1148 86
imp 1131 1149
imp 1150 86
imp 1137 1151
imp 1135 1152
imp 1131 1153
all 1154
all 1155
all 1156
spec 381 260 1003
spec 1157 114 1158
spec 1126 129 1159
spec 1096 5 1160
spec 1072 17 1161
= 361 0
= 1 129
imp 1163 1164
= 218 893
imp 1166 86
all 1167
imp 1168 86
= 7 893
imp 1170 86
all 1171
imp 1172 86
+ 1050 5
= 1174 260
imp 1175 86
all 1176
imp 1177 86
imp 1178 86
imp 1173 1179
imp 1180 86
imp 1169 1181
imp 1182 86
imp 1165 1183
imp 1184 86
imp 1185 193
all 1186
= 893 0
imp 1188 867
= 218 948
imp 1190 86
all 1191
imp 1192 86
= 7 948
imp 1194 86
all 1195
imp 1196 86
+ 1073 5
= 1198 17
imp 1199 86
all 1200
imp 1201 86
imp 1202 86
imp 1197 1203
imp 1204 86
imp 1193 1205
imp 1206 86
imp 1189 1207
imp 1208 86
imp 1209 193
all 1210
= 1050 5
imp 1212 86
all 1213
imp 1214 86
imp 1211 1215
spec 883 260 1003
spec 1216 114 1217
mp 1187 1218 1003
mp 892 1162 1219
= 1 260
imp 1163 1221
= 1174 361
imp 1223 86
all 1224
imp 1225 86
imp 1226 86
imp 1173 1227
imp 1228 86
imp 1169 1229
imp 1230 86
imp 1222 1231
imp 1232 86
imp 1233 193
all 1234
spec 1216 129 1217
mp 1235 1236 1003
mp 888 1220 1237
mp 1049 1238 1003
mp 1017 1047 1239
mp 906 1008 1240
intro 1241
gen 1242
intro 1243
intro 1244
intro 1245
gen 1246
gen 1247
gen 1248
gen 1249
gen 1250
intro 1251
imp 879 86
all 1253
spec 477 1 1003
spec 476 5 1255
imp 193 328
imp 328 193
imp 1258 86
imp 1257 1259
= 114 0
imp 1261 452
= 218 129
imp 1263 86
all 1264
imp 1265 86
+ 498 5
= 1267 114
imp 1268 86
all 1269
imp 1270 86
imp 1271 86
imp 524 1272
imp 1273 86
imp 1266 1274
imp 1275 86
imp 1262 1276
imp 1277 86
= 498 114
imp 1279 86
all 1280
imp 1281 86
imp 193 1282
imp 1282 193
imp 1284 86
imp 1283 1285
imp 1286 86
imp 1278 1287
imp 451 428
= 462 129
imp 1290 86
all 1291
imp 1292 86
imp 1293 86
imp 461 1294
imp 1295 86
imp 457 1296
imp 1297 86
imp 1289 1298
imp 1299 86
imp 193 255
imp 255 193
imp 1302 86
imp 1301 1303
imp 1304 86
imp 1300 1305
all 1306
spec 865 5 1003
spec 1307 17 1308
spec 1288 1 1309
mp 879 1310 1003
mp 1257 1003 1003
intro 1312
intro 1313
mp 1260 1311 1314
intro 1315
dne 1316
imp 1278 193
spec 1318 1 1003
mp 879 1319 1003
mp 193 1317 1320
mp 328 1003 1321
intro 1322
gen 1323
mp 1254 1256 1324
intro 1325
dne 1326
intro 1327
gen 1328
gen 1329
mp 884 1252 1330
intro 1331
+ 129 150
= 1333 485
imp 1334 86
all 1335
imp 1336 86
imp 1337 86
all 1338
imp 1339 86
+ 0 498
= 507 1341
imp 1342 86
all 1343
imp 1344 86
imp 1345 86
all 1346
imp 1347 86
imp 1348 336
spec 494 5 1003
spec 1349 17 1350
+ 260 496
= 1352 499
imp 1353 86
all 1354
imp 1355 86
imp 1356 86
all 1357
imp 1358 86
+ 17 637
= 1360 649
imp 1361 86
all 1362
imp 1363 86
imp 1364 86
all 1365
imp 1366 86
imp 725 1367
all 1368
spec 518 5 1003
spec 1369 1 1370
spec 516 17 1371
+ 260 498
= 507 1373
imp 1374 86
all 1375
imp 1376 86
imp 1377 86
all 1378
imp 1379 86
imp 445 1380
imp 451 1164
= 462 260
imp 1383 86
all 1384
imp 1385 86
imp 1386 86
imp 461 1387
imp 1388 86
imp 457 1389
imp 1390 86
imp 1382 1391
imp 1392 86
+ 361 324
= 484 1394
imp 1395 86
all 1396
imp 1397 86
imp 1398 86
all 1399
imp 1400 86
imp 1393 1401
all 1402
spec 634 17 1003
spec 1403 5 1404
spec 1381 1 1405
mp 473 1406 1003
mp 631 1372 1407
subst 1359 1 0 1003 1408
mp 1340 1351 1409
intro 1410
mp 858 1003 1411
imp 427 193
= 434 0
imp 1414 86
all 1415
imp 1416 86
imp 1417 86
imp 412 1418
imp 1419 86
imp 433 1420
imp 1421 86
imp 1413 1422
imp 1423 86
imp 1424 86
all 1425
imp 854 86
all 1427
imp 1428 86
spec 477 0 1003
spec 1429 5 1430
imp 1261 193
= 1267 0
imp 1433 86
all 1434
imp 1435 86
imp 1436 86
imp 524 1437
imp 1438 86
imp 1266 1439
imp 1440 86
imp 1432 1441
imp 1442 86
imp 1443 193
spec 856 17 1003
spec 1444 1 1445
mp 1424 1446 1003
= 1352 1341
imp 1448 86
all 1449
imp 1450 86
imp 1451 86
all 1452
imp 1453 86
imp 1454 106
imp 106 1454
imp 1456 86
imp 1455 1457
= 17 129
imp 1261 1459
= 578 129
imp 1461 86
all 1462
imp 1463 86
+ 498 114
= 1465 260
imp 1466 86
all 1467
imp 1468 86
imp 1469 86
imp 1464 1470
imp 1471 86
imp 1266 1472
imp 1473 86
imp 1460 1474
imp 1475 86
+ 361 637
+ 0 350
= 1477 1478
imp 1479 86
all 1480
imp 1481 86
imp 1482 86
all 1483
imp 1484 86
imp 1485 599
imp 599 1485
imp 1487 86
imp 1486 1488
imp 1489 86
imp 1443 1490
imp 1476 1491
= 5 260
imp 766 1493
= 777 361
imp 1495 86
all 1496
imp 1497 86
imp 1498 86
imp 776 1499
imp 1500 86
imp 772 1501
imp 1502 86
imp 1494 1503
imp 1504 86
imp 766 193
= 790 0
imp 1507 86
all 1508
imp 1509 86
imp 1510 86
imp 592 1511
imp 1512 86
imp 772 1513
imp 1514 86
imp 1506 1515
imp 1516 86
+ 893 802
+ 0 804
= 1518 1519
imp 1520 86
all 1521
imp 1522 86
imp 1523 86
all 1524
imp 1525 86
imp 1526 106
imp 106 1526
imp 1528 86
imp 1527 1529
imp 1530 86
imp 1517 1531
imp 1505 1532
all 1533
= 260 0
= 5 361
imp 1535 1536
= 218 361
imp 1538 86
all 1539
imp 1540 86
= 171 361
imp 1542 86
all 1543
imp 1544 86
+ 804 17
= 1546 893
imp 1547 86
all 1548
imp 1549 86
imp 1550 86
imp 1545 1551
imp 1552 86
imp 1541 1553
imp 1554 86
imp 1537 1555
imp 1556 86
imp 1535 452
= 7 361
imp 1559 86
all 1560
imp 1561 86
+ 804 5
= 1563 114
imp 1564 86
all 1565
imp 1566 86
imp 1567 86
imp 1562 1568
imp 1569 86
imp 1541 1570
imp 1571 86
imp 1558 1572
imp 1573 86
* 893 5
+ 948 1575
+ 129 1050
= 1576 1577
imp 1578 86
all 1579
imp 1580 86
imp 1581 86
all 1582
imp 1583 86
imp 1584 106
imp 106 1584
imp 1586 86
imp 1585 1587
imp 1588 86
imp 1574 1589
imp 1557 1590
all 1591
all 1592
imp 1163 767
= 171 893
imp 1595 86
all 1596
imp 1597 86
+ 1050 17
= 1599 129
imp 1600 86
all 1601
imp 1602 86
imp 1603 86
imp 1598 1604
imp 1605 86
imp 1169 1606
imp 1607 86
imp 1594 1608
imp 1609 86
imp 1163 452
= 1174 114
imp 1612 86
all 1613
imp 1614 86
imp 1615 86
imp 1173 1616
imp 1617 86
imp 1169 1618
imp 1619 86
imp 1611 1620
imp 1621 86
* 948 5
+ 260 1623
+ 129 1073
= 1624 1625
imp 1626 86
all 1627
imp 1628 86
imp 1629 86
all 1630
imp 1631 86
imp 1632 106
imp 106 1632
imp 1634 86
imp 1633 1635
imp 1636 86
imp 1622 1637
imp 1610 1638
all 1639
all 1640
all 1641
spec 823 17 1003
spec 1642 114 1643
spec 1593 0 1644
spec 1534 5 1645
spec 1492 1 1646
mp 837 1647 1003
mp 1424 1648 1003
mp 1455 1003 1003
intro 1650
intro 1651
mp 1458 1649 1652
intro 1653
dne 1654
= 324 129
imp 1656 86
all 1657
imp 1658 86
= 498 5
imp 1660 86
all 1661
imp 1662 86
= 1360 1478
imp 1664 86
all 1665
imp 1666 86
imp 1667 86
all 1668
imp 1669 86
imp 1663 1670
spec 668 17 1003
spec 1671 114 1672
mp 1659 1673 1003
mp 1454 1655 1674
subst 599 1 0 1447 1675
mp 451 1003 1676
intro 1677
gen 1678
mp 1426 1431 1679
intro 1680
dne 1681
intro 1682
mp 859 1412 1683
intro 1684
intro 1685
gen 1686
gen 1687
gen 1688
mp 866 1332 1689
intro 1690
= 0 0
imp 451 1692
+ 67 0
= 1694 0
imp 1695 86
all 1696
imp 1697 86
imp 1698 86
imp 457 1699
imp 1700 86
imp 457 1701
imp 1702 86
imp 1693 1703
imp 1704 86
= 826 0
imp 1706 86
all 1707
imp 1708 86
imp 1709 86
imp 710 1710
imp 1711 86
imp 433 1712
imp 1713 86
imp 520 1714
imp 1715 86
imp 1424 106
imp 1716 1717
imp 1261 451
= 171 129
imp 1720 86
all 1721
imp 1722 86
+ 498 17
= 1724 0
imp 1725 86
all 1726
imp 1727 86
imp 1728 86
imp 1723 1729
imp 1730 86
imp 1266 1731
imp 1732 86
imp 1719 1733
imp 1734 86
imp 1443 106
imp 1735 1736
all 1737
all 1718
all 1739
spec 842 0 1003
spec 1740 5 1741
spec 1738 1 1742
spec 1718 0 1743
mp 854 1744 1003
refl 0
law 1746
intro 1747
mp 1693 1003 1748
mp 457 1003 1003
* 5 0
+ 1751 0
= 1752 0
spec 1696 0 1003
* 17 0
+ 1755 0
= 1756 1
+ 0 0
add0 0
law 1759
+ 1 0
= 1756 1761
mul0 5
law 1763
refl 1752
law 1765
subst 1762 1751 0 1764 1766
subst 1757 1758 0 1760 1767
mp 1753 1754 1768
intro 1769
mp 1698 1750 1770
intro 1771
intro 1772
mp 1702 1749 1773
intro 1774
mp 1705 1745 1775
intro 1776
gen 1777
gen 1778
mp 857 1691 1779
intro 1780
imp 427 86
imp 1464 828
imp 1783 86
= 1724 260
imp 1785 86
all 1786
imp 1787 86
imp 1788 86
imp 1723 1789
imp 1790 86
= 114 17
imp 582 1786
imp 1793 86
imp 1792 86
imp 106 1795
= 557 260
imp 1797 86
all 1798
imp 1799 86
+ 496 114
= 1801 260
imp 1802 86
imp 1800 1803
imp 1804 86
+ 558 1
= 1806 361
imp 1807 86
all 1808
imp 1809 86
* 260 17
+ 1811 129
= 1812 361
imp 1813 86
imp 1810 1814
imp 1815 86
+ 637 1
= 1817 361
imp 1818 86
imp 1562 1819
imp 1820 86
= 129 1
imp 1822 86
imp 37 1823
imp 1824 86
imp 1821 1825
imp 1816 1826
s 361
+ 1828 1
= 1829 893
imp 1830 86
all 1831
imp 1832 86
* 361 114
+ 1834 260
= 1835 893
imp 1836 86
imp 1833 1837
imp 1838 86
+ 802 1
= 1840 893
imp 1841 86
imp 1173 1842
imp 1843 86
= 260 1
imp 1845 86
imp 598 1846
imp 1847 86
imp 1844 1848
imp 1839 1849
all 1850
= 578 948
imp 1852 86
all 1853
imp 1854 86
* 893 129
+ 1856 17
= 1857 948
imp 1858 86
imp 1855 1859
imp 1860 86
+ 1575 1
= 1862 948
imp 1863 86
imp 1197 1864
imp 1865 86
= 129 5
imp 1867 600
imp 1868 86
imp 1866 1869
imp 1861 1870
all 1871
all 1872
= 578 978
imp 1874 86
all 1875
imp 1876 86
* 948 114
+ 1878 17
= 1879 978
imp 1880 86
imp 1877 1881
imp 1882 86
= 7 978
imp 1884 86
all 1885
imp 1886 86
+ 1623 1
= 1888 978
imp 1889 86
imp 1887 1890
imp 1891 86
imp 1892 602
imp 1883 1893
all 1894
all 1895
all 1896
= 584 1108
imp 1898 86
imp 582 1899
imp 1900 86
= 593 1108
imp 1902 86
imp 592 1903
imp 1904 86
imp 1905 602
imp 1901 1906
all 1907
all 1908
all 1909
all 1910
spec 609 260 1003
spec 1911 129 1912
spec 1897 5 1913
spec 1873 114 1914
spec 1851 1 1915
spec 1827 17 1916
mp 1805 1917 1003
mp 1794 1918 1003
mp 1792 1003 1003
intro 1920
intro 1921
mp 1796 1919 1922
intro 1923
dne 1924
intro 1925
mp 582 1003 1003
mp 1785 1927 1003
intro 1928
mp 1794 1926 1929
mp 1792 1003 1930
intro 1931
gen 1932
mp 1787 1003 1933
intro 1934
dne 1935
intro 1936
mp 1788 1003 1003
intro 1938
intro 1939
mp 1790 1003 1940
intro 1941
dne 1942
mp 1788 1937 1943
intro 1944
mp 1723 1003 1003
intro 1946
intro 1947
mp 1790 1003 1948
intro 1949
dne 1950
mp 1723 1945 1951
intro 1952
= 5 129
imp 1261 1954
imp 1266 1791
imp 1956 86
imp 1955 1957
mp 1956 1003 1003
intro 1959
intro 1960
mp 1958 1003 1961
intro 1962
dne 1963
= 0 114
imp 1965 86
= 2 129
imp 1967 86
all 1968
imp 1969 86
= 0 1
imp 1971 86
imp 1972 222
imp 99 1973
spec 212 0 1003
spec 1974 114 1975
spec 99 114 1003
mp 1970 1976 1977
subst 193 0 114 1003 1747
mp 1261 1003 1979
intro 1980
mp 1966 1978 1981
mp 1266 1964 1982
mp 1791 1953 1983
intro 1984
mp 1464 1003 1003
mp 827 1986 1003
intro 1987
mp 1784 1985 1988
mp 37 1003 1989
intro 1990
gen 1991
mp 829 1003 1992
intro 1993
dne 1994
intro 1995
mp 830 1003 1003
intro 1997
intro 1998
mp 832 1003 1999
intro 2000
dne 2001
mp 830 1996 2002
intro 2003
mp 710 1003 1003
intro 2005
intro 2006
mp 832 1003 2007
intro 2008
dne 2009
mp 710 2004 2010
intro 2011
mp 834 1003 1003
intro 2013
intro 2014
mp 836 1003 2015
intro 2016
dne 2017
= 0 17
imp 2019 86
= 2 114
imp 2021 86
all 2022
imp 2023 86
spec 1974 17 1975
spec 99 17 1003
mp 2024 2025 2026
subst 193 0 17 1003 1747
mp 427 1003 2028
intro 2029
mp 2020 2027 2030
mp 433 2018 2031
mp 833 2012 2032
mp 106 1003 2033
intro 2034
mp 429 1003 1003
intro 2036
intro 2037
mp 444 1003 2038
intro 2039
dne 2040
mp 427 2041 1003
refl 1
law 2043
subst 867 1 114 2042 2044
mp 825 1003 1003
intro 2046
intro 2047
mp 836 1003 2048
intro 2049
dne 2050
mp 427 2051 1003
subst 599 114 1 2045 2052
mp 106 1003 2053
intro 2054
mp 1782 2035 2055
intro 2056
dne 2057
intro 2058
intro 2059
gen 2060
gen 2061
gen 2062
gen 2063
mp 843 1781 2064
intro 2065
imp 766 86
+ 114 802
+ 17 804
= 2068 2069
imp 2070 86
all 2071
imp 2072 86
imp 2073 86
all 2074
imp 2075 86
+ 129 1575
+ 17 1050
= 2077 2078
imp 2079 86
all 2080
imp 2081 86
imp 2082 86
all 2083
imp 2084 86
= 578 361
imp 2086 86
all 2087
imp 2088 86
imp 1562 599
imp 2089 2090
imp 2085 2091
+ 114 1623
+ 17 1073
= 2093 2094
imp 2095 86
all 2096
imp 2097 86
imp 2098 86
all 2099
imp 2100 86
imp 1173 106
imp 1598 2102
imp 2101 2103
all 2104
spec 715 129 1003
spec 2105 5 2106
spec 2092 1 2107
= 803 2069
imp 2109 86
all 2110
imp 2111 86
imp 2112 86
all 2113
imp 2114 86
+ 260 804
= 2068 2116
imp 2117 86
all 2118
imp 2119 86
imp 2120 86
all 2121
imp 2122 86
+ 361 1050
= 2077 2124
imp 2125 86
all 2126
imp 2127 86
imp 2128 86
all 2129
imp 2130 86
+ 361 1575
= 2132 2078
imp 2133 86
all 2134
imp 2135 86
imp 2136 86
all 2137
imp 2138 86
imp 2139 2085
imp 2131 2140
+ 114 1073
= 1624 2142
imp 2143 86
all 2144
imp 2145 86
imp 2146 86
all 2147
imp 2148 86
= 1624 2094
imp 2150 86
all 2151
imp 2152 86
imp 2153 86
all 2154
imp 2155 86
imp 2101 2156
imp 2149 2157
all 2158
* 978 5
+ 129 2160
+ 114 1097
= 2161 2162
imp 2163 86
all 2164
imp 2165 86
imp 2166 86
all 2167
imp 2168 86
+ 114 2160
+ 17 1097
= 2170 2171
imp 2172 86
all 2173
imp 2174 86
imp 2175 86
all 2176
imp 2177 86
= 2161 2171
imp 2179 86
all 2180
imp 2181 86
imp 2182 86
all 2183
imp 2184 86
imp 2178 2185
imp 2169 2186
all 2187
all 2188
spec 737 129 1003
spec 2189 5 2190
spec 2159 114 2191
spec 2141 1 2192
imp 1535 1164
= 1563 260
imp 2195 86
all 2196
imp 2197 86
imp 2198 86
imp 1562 2199
imp 2200 86
imp 1541 2201
imp 2202 86
imp 2194 2203
imp 2204 86
+ 17 1575
= 2206 2124
imp 2207 86
all 2208
imp 2209 86
imp 2210 86
all 2211
imp 2212 86
imp 2205 2213
imp 451 1221
= 462 361
imp 2216 86
all 2217
imp 2218 86
imp 2219 86
imp 461 2220
imp 2221 86
imp 457 2222
imp 2223 86
imp 2215 2224
imp 2225 86
+ 893 324
= 484 2227
imp 2228 86
all 2229
imp 2230 86
imp 2231 86
all 2232
imp 2233 86
imp 2226 2234
all 2235
spec 634 114 1003
spec 2236 129 2237
spec 2214 5 2238
mp 788 2239 1003
mp 2123 2193 2240
+ 129 802
= 2242 2069
imp 2243 86
all 2244
imp 2245 86
imp 2246 86
all 2247
imp 2248 86
+ 260 1050
= 2132 2250
imp 2251 86
all 2252
imp 2253 86
imp 2254 86
all 2255
imp 2256 86
+ 260 1575
= 2258 2078
imp 2259 86
all 2260
imp 2261 86
imp 2262 86
all 2263
imp 2264 86
imp 2265 2139
imp 2257 2266
+ 893 1623
= 2268 2142
imp 2269 86
all 2270
imp 2271 86
imp 2272 86
all 2273
imp 2274 86
= 2268 2094
imp 2276 86
all 2277
imp 2278 86
imp 2279 86
all 2280
imp 2281 86
imp 2101 2282
imp 2275 2283
all 2284
spec 2189 114 2190
spec 2285 17 2286
spec 2267 1 2287
mp 812 2288 1003
+ 17 802
= 2290 805
imp 2291 86
all 2292
imp 2293 86
imp 2294 86
all 2295
imp 2296 86
+ 114 1575
= 2298 2078
imp 2299 86
all 2300
imp 2301 86
imp 2302 86
all 2303
imp 2304 86
+ 114 1050
= 2206 2306
imp 2307 86
all 2308
imp 2309 86
imp 2310 86
all 2311
imp 2312 86
imp 2305 2313
+ 17 1623
= 2315 2142
imp 2316 86
all 2317
imp 2318 86
imp 2319 86
all 2320
imp 2321 86
imp 2101 2322
all 2323
spec 518 129 1003
spec 2324 1 2325
spec 2314 17 2326
imp 1535 428
= 1563 129
imp 2329 86
all 2330
imp 2331 86
imp 2332 86
imp 1562 2333
imp 2334 86
imp 1541 2335
imp 2336 86
imp 2328 2337
imp 2338 86
= 2206 2250
imp 2340 86
all 2341
imp 2342 86
imp 2343 86
all 2344
imp 2345 86
imp 2339 2346
spec 1403 129 1404
spec 2347 1 2348
mp 801 2349 1003
mp 2297 2327 2350
mp 2249 2289 2351
mp 2115 2241 2352
mp 2076 2108 2353
mp 785 1003 1003
intro 2355
intro 2356
mp 787 1003 2357
intro 2358
dne 2359
= 0 129
imp 2361 86
= 2 260
imp 2363 86
all 2364
imp 2365 86
spec 1974 129 1975
spec 99 129 1003
mp 2366 2367 2368
subst 193 0 129 1003 1747
mp 766 1003 2370
intro 2371
mp 2362 2369 2372
mp 772 2360 2373
mp 776 1003 1003
intro 2375
intro 2376
mp 783 2374 2377
intro 2378
dne 2379
mp 776 2354 2380
mp 798 1003 1003
intro 2382
intro 2383
mp 800 1003 2384
intro 2385
dne 2386
mp 772 2387 2373
mp 592 1003 1003
intro 2389
intro 2390
mp 796 2388 2391
intro 2392
dne 2393
mp 592 2381 2394
mp 106 1003 2395
intro 2396
mp 789 1003 1003
intro 2398
intro 2399
mp 800 1003 2400
intro 2401
dne 2402
mp 766 2403 1003
subst 867 1 17 2404 2044
+ 260 749
+ 129 48
= 2406 2407
imp 2408 86
all 2409
imp 2410 86
imp 2411 86
all 2412
imp 2413 86
imp 2414 1792
imp 1792 2414
imp 2416 86
imp 2415 2417
+ 361 749
= 2419 751
imp 2420 86
all 2421
imp 2422 86
imp 2423 86
all 2424
imp 2425 86
imp 2426 1822
imp 1822 2426
imp 2428 86
imp 2427 2429
imp 2430 86
spec 764 114 1003
spec 2431 17 2432
mp 2415 1003 1003
intro 2434
intro 2435
mp 2418 2433 2436
intro 2437
dne 2438
+ 361 66
+ 260 67
= 2440 2441
imp 2442 86
all 2443
imp 2444 86
imp 2445 86
all 2446
imp 2447 86
subst 2448 129 0 1003 1003
mp 2414 2439 2449
subst 1822 17 1 2405 2450
mp 768 1003 1003
intro 2452
intro 2453
mp 787 1003 2454
intro 2455
dne 2456
mp 766 2457 1003
subst 599 114 1 2451 2458
mp 106 1003 2459
intro 2460
mp 2067 2397 2461
intro 2462
dne 2463
intro 2464
mp 813 1003 2465
= 2068 805
imp 2467 86
all 2468
imp 2469 86
imp 2470 86
all 2471
imp 2472 86
+ 114 804
= 803 2474
imp 2475 86
all 2476
imp 2477 86
imp 2478 86
all 2479
imp 2480 86
= 2132 1577
imp 2482 86
all 2483
imp 2484 86
imp 2485 86
all 2486
imp 2487 86
imp 2085 2139
imp 2488 2489
spec 2285 5 2286
spec 2490 17 2491
= 2206 1577
imp 2493 86
all 2494
imp 2495 86
imp 2496 86
all 2497
imp 2498 86
imp 2085 2499
spec 2324 5 2325
spec 2500 114 2501
mp 2123 2502 2240
mp 2481 2492 2503
refl 5
law 2505
subst 452 5 1 1003 2506
subst 2346 1 5 2507 2350
mp 2473 2504 2508
intro 2509
mp 814 2466 2510
intro 2511
intro 2512
intro 2513
gen 2514
gen 2515
gen 2516
gen 2517
gen 2518
mp 824 2066 2519
intro 2520
* 0 17
+ 129 2522
= 2523 1
= 750 1
+ 17 0
add0 17
law 2527
= 750 115
spec 49 1 1003
refl 751
law 2531
subst 2529 48 0 2530 2532
subst 2525 2526 17 2528 2533
subst 2524 751 17 2534 1003
= 1 2523
+ 114 0
add0 114
law 2538
= 2523 130
spec 49 5 1003
refl 750
law 2542
subst 2540 749 0 2541 2543
subst 2524 2537 114 2539 2544
subst 2536 750 114 2545 2543
subst 1822 750 17 2535 2546
mp 1792 1003 2547
intro 2548
gen 2549
mp 754 1003 2550
intro 2551
dne 2552
mp 37 1003 2553
intro 2554
gen 2555
mp 757 1003 2556
intro 2557
dne 2558
intro 2559
mp 759 1003 2560
+ 129 749
= 2562 751
imp 2563 86
all 2564
imp 2565 86
imp 2566 86
all 2567
imp 2568 86
+ 17 749
= 2570 751
imp 2571 86
all 2572
imp 2573 86
imp 2574 86
all 2575
imp 2576 86
spec 747 0 1003
spec 2577 5 2578
subst 2569 5 1 1003 2579
intro 2580
mp 760 2561 2581
intro 2582
gen 2583
gen 2584
mp 765 2521 2585
intro 2586
+ 5 1755
+ 5 67
= 2588 2589
imp 2590 86
all 2591
imp 2592 86
spec 744 0 1003
+ 1 1751
= 2595 2595
spec 2591 0 1003
refl 2595
law 2598
mp 2596 2597 2599
intro 2600
mp 2593 2594 2601
intro 2602
gen 2603
gen 2604
mp 748 2587 2605
intro 2606
= 2258 1577
imp 2608 86
all 2609
imp 2610 86
imp 2611 86
all 2612
+ 260 1073
= 2268 2614
imp 2615 86
all 2616
imp 2617 86
imp 2618 86
all 2619
imp 2620 86
+ 948 2160
+ 361 1097
= 2622 2623
imp 2624 86
all 2625
imp 2626 86
imp 2627 86
all 2628
imp 2629 86
* 948 135
+ 893 2631
= 2632 2614
imp 2633 86
all 2634
imp 2635 86
spec 2628 137 1003
* 893 137
+ 361 2638
* 893 25
+ 129 2640
= 2639 2641
spec 2634 25 1003
= 2632 1
* 893 114
+ 361 2645
+ 2646 1575
* 948 129
+ 893 2648
* 948 17
+ 2649 2650
= 2651 1
* 893 17
+ 260 2653
+ 2654 1575
+ 361 1878
+ 2656 2650
= 2657 1
+ 2258 2653
+ 361 2650
+ 2660 1878
= 2661 1
+ 1577 2653
+ 1624 1878
= 2664 1
* 1 893
* 17 893
+ 2667 129
+ 2666 2668
* 948 137
+ 260 2670
= 1 2671
= 2671 1
+ 2666 2667
+ 129 2674
* 5 948
* 114 948
+ 2676 2677
+ 260 2678
= 2679 1
+ 129 2667
+ 2666 2681
+ 260 2677
+ 2676 2683
+ 2676 1
= 2684 2685
+ 260 1
+ 1 260
= 2687 2688
spec 15 129 1003
spec 2689 2667 2690
refl 2682
law 2692
subst 2686 2681 2668 2691 2693
+ 260 2685
+ 2676 2687
= 2695 2696
+ 361 8
+ 361 1
+ 5 2699
= 2698 2700
all 2701
spec 34 129 1003
spec 2702 2666 2703
spec 2697 2667 2704
subst 2680 2682 2669 2694 2705
= 2671 2687
= 2670 1
* 893 42
* 948 697
= 2710 1
+ 1050 2653
+ 1623 1878
= 2713 1
+ 2666 2653
+ 2676 1878
= 2716 2685
* 1 948
= 1073 2718
spec 63 893 1003
spec 2719 17 2720
refl 2715
law 2722
subst 2717 2653 2667 2721 2723
+ 1 1878
= 2713 2725
spec 2719 1 2720
refl 2712
law 2728
subst 2726 1050 2666 2727 2729
subst 2714 2715 2674 2724 2730
* 948 8
+ 1623 1073
= 2732 2733
* 978 8
+ 2160 1097
= 2735 2736
all 2737
spec 71 893 1003
spec 2738 1 2739
spec 2734 17 2740
subst 2711 2712 2674 2731 2741
= 2670 1073
+ 1 114
= 115 2744
spec 15 17 1003
spec 2745 1 2746
refl 2640
law 2748
subst 2743 25 42 2747 2749
subst 2708 2709 2674 2742 2750
refl 2641
law 2752
subst 2707 2640 2674 2751 2753
subst 2673 2675 2669 2706 2754
subst 2672 2641 2669 2755 2753
+ 2666 129
+ 2757 2667
+ 2676 260
+ 2759 2677
= 2760 1
+ 2759 1
= 2762 2696
* 17 978
+ 2764 5
+ 2765 1
+ 2764 8
= 2766 2767
all 2768
spec 23 2666 1003
spec 2769 129 2770
spec 2763 2667 2771
subst 2761 2682 2669 2694 2772
+ 2757 2653
+ 2759 1878
= 2775 2762
refl 2774
law 2777
subst 2776 2653 2667 2721 2778
= 2664 2725
= 1624 1
+ 129 2666
spec 2689 2666 2690
= 1624 2687
refl 1577
law 2785
subst 2784 1050 2666 2727 2786
subst 2781 2782 2757 2783 2787
refl 2663
law 2789
subst 2780 1577 2757 2788 2790
subst 2665 2774 2758 2779 2791
subst 2665 2758 2669 2773 2792
subst 2665 2669 2641 2756 2793
= 2661 2725
refl 2659
law 2796
subst 2795 2258 1577 1003 2797
subst 2662 2663 2641 2794 2798
* 5 893
+ 2667 260
+ 2800 2801
= 1 2661
+ 2800 260
+ 2804 2667
* 17 948
+ 2806 361
+ 2807 2677
= 2808 1
+ 260 2667
+ 2800 2810
+ 361 2677
+ 2806 2812
+ 2806 1
= 2813 2814
+ 1 361
= 2699 2816
spec 15 260 1003
spec 2817 2667 2818
refl 2811
law 2820
subst 2815 2810 2801 2819 2821
+ 2807 1
+ 2806 2699
= 2823 2824
* 114 978
+ 2826 5
+ 2827 1
+ 2826 8
= 2828 2829
all 2830
spec 23 2800 1003
spec 2831 260 2832
spec 2825 2667 2833
subst 2809 2811 2802 2822 2834
+ 2804 2653
+ 2807 1878
= 2837 2823
refl 2836
law 2839
subst 2838 2653 2667 2721 2840
= 2660 1
+ 260 2800
spec 2817 2800 2818
= 2660 2699
spec 2719 5 2720
refl 2258
law 2847
subst 2845 1575 2800 2846 2848
subst 2842 2843 2804 2844 2849
subst 2795 2258 2804 2850 2797
subst 2662 2836 2805 2841 2851
subst 2662 2805 2802 2835 2852
subst 2803 2659 2802 2853 2797
+ 2801 2800
+ 2677 361
+ 2856 2806
= 2857 1
+ 2667 2804
+ 2677 2814
+ 2677 1
+ 2806 2861
= 2860 2862
* 129 978
+ 2864 8
+ 2864 1
+ 5 2866
= 2865 2867
all 2868
spec 34 2667 1003
spec 2869 2800 2870
spec 2863 260 2871
+ 2667 2843
+ 361 2806
+ 2677 2874
= 2875 2861
refl 2873
law 2877
subst 2876 2843 2804 2844 2878
+ 2856 1
+ 2677 2699
= 2880 2881
+ 2864 5
+ 2883 1
= 2884 2865
all 2885
spec 23 2667 1003
spec 2886 260 2887
spec 2882 2800 2888
subst 2858 2873 2859 2879 2889
subst 2858 2859 2802 2872 2890
+ 2801 1575
+ 2856 2650
= 2893 2880
refl 2892
law 2895
subst 2894 1575 2800 2846 2896
+ 1 2650
= 2657 2898
= 2656 1
= 2656 2699
refl 2654
law 2902
subst 2901 2653 2667 2721 2903
subst 2900 2810 2801 2819 2904
refl 2655
law 2906
subst 2899 2654 2801 2905 2907
subst 2658 2892 2855 2897 2908
subst 2658 2855 2802 2891 2909
subst 2658 2802 2659 2854 2910
subst 2658 2659 2641 2799 2911
= 2651 2898
refl 2647
law 2914
subst 2913 2646 2654 1003 2915
subst 2652 2655 2641 2912 2916
* 114 893
+ 2918 361
+ 2800 2919
= 1 2651
+ 2919 2800
* 129 948
+ 2923 893
+ 2924 2806
= 2925 1
+ 2800 361
+ 2918 2927
+ 2923 2814
+ 2923 1
+ 2806 2930
= 2929 2931
* 260 978
+ 2933 8
+ 2933 1
+ 5 2935
= 2934 2936
all 2937
spec 34 2918 1003
spec 2938 2800 2939
spec 2932 361 2940
+ 361 2800
+ 2918 2942
+ 893 2806
+ 2923 2944
= 2945 2930
+ 893 1
+ 1 893
= 2947 2948
spec 15 361 1003
spec 2949 2800 2950
refl 2943
law 2952
subst 2946 2942 2927 2951 2953
+ 2924 1
+ 2923 2947
= 2955 2956
+ 2933 5
+ 2958 1
= 2959 2934
all 2960
spec 23 2918 1003
spec 2961 361 2962
spec 2957 2800 2963
subst 2926 2943 2928 2954 2964
subst 2926 2928 2920 2941 2965
+ 2919 1575
+ 2924 2650
= 2968 2955
refl 2967
law 2970
subst 2969 1575 2800 2846 2971
= 2649 1
+ 361 2918
spec 2949 2918 2950
= 2649 2947
spec 2719 114 2720
refl 2646
law 2978
subst 2976 2645 2918 2977 2979
subst 2973 2974 2919 2975 2980
subst 2913 2646 2919 2981 2915
subst 2652 2967 2922 2972 2982
subst 2652 2922 2920 2966 2983
subst 2921 2647 2920 2984 2915
+ 2800 2918
+ 361 2986
+ 2806 2923
+ 893 2988
= 2989 1
+ 2800 2974
+ 893 2923
+ 2806 2992
= 2993 2814
refl 2991
law 2995
subst 2994 2974 2919 2975 2996
+ 893 2814
+ 2806 2947
= 2998 2999
+ 948 8
+ 948 1
+ 5 3002
= 3001 3003
all 3004
spec 34 361 1003
spec 3005 2800 3006
spec 3000 2918 3007
subst 2990 2991 2920 2997 3008
= 2632 2947
= 2631 1
* 893 697
* 948 636
= 3013 1
+ 1575 2645
+ 2650 2648
= 3016 1
+ 2800 2645
+ 2806 2648
= 3019 2814
refl 3018
law 3021
subst 3020 2645 2918 2977 3022
+ 1 2648
= 3016 3024
refl 3015
law 3026
subst 3025 1575 2800 2846 3027
subst 3017 3018 2986 3023 3028
* 948 25
+ 2650 1073
= 3030 3031
spec 2738 5 2739
spec 3032 114 3033
subst 3014 3015 2986 3029 3034
= 2631 1073
+ 1 129
= 130 3037
spec 15 114 1003
spec 3038 5 3039
refl 2638
law 3041
subst 3036 137 697 3040 3042
subst 3011 3012 2986 3035 3043
refl 2639
law 3045
subst 3010 2638 2986 3044 3046
subst 2644 2987 2920 3009 3047
subst 2644 2920 2647 2985 3048
subst 2644 2647 2641 2917 3049
mp 2642 2643 3050
intro 3051
mp 2636 2637 3052
intro 3053
mp 2630 1003 3054
intro 3055
gen 3056
mp 2610 1003 3057
intro 3058
dne 3059
mp 2621 1003 3060
intro 3061
gen 3062
mp 2613 1003 3063
intro 3064
dne 3065
mp 2488 1003 3066
intro 3067
gen 3068
mp 652 1003 3069
intro 3070
dne 3071
mp 2481 1003 3072
intro 3073
gen 3074
mp 655 1003 3075
intro 3076
dne 3077
intro 3078
intro 3079
gen 3080
gen 3081
gen 3082
gen 3083
mp 738 2607 3084
intro 3085
= 8 114
imp 3087 86
all 3088
imp 3089 86
imp 3090 599
imp 123 3091
spec 216 5 1003
spec 3092 1 3093
+ 5 129
= 578 3095
imp 3096 86
all 3097
imp 3098 86
imp 3099 123
imp 732 3100
+ 5 260
= 171 3102
imp 3103 86
all 3104
imp 3105 86
imp 3106 110
imp 2076 3107
all 3108
spec 705 17 1003
spec 3109 5 3110
spec 3101 1 3111
mp 506 3112 1003
= 115 697
imp 3114 86
all 3115
imp 3116 86
= 130 5
imp 3118 86
all 3119
imp 3120 86
= 578 5
imp 3122 86
all 3123
imp 3124 86
imp 3121 3125
imp 1464 3126
= 557 17
imp 3128 86
all 3129
imp 3130 86
= 557 5
imp 3132 86
all 3133
imp 3134 86
imp 110 3135
imp 3131 3136
all 3137
spec 127 6 1003
spec 3138 17 3139
spec 3127 42 3140
mp 710 3141 1003
= 25 42
spec 3115 1 1003
mp 3143 3144 2747
intro 3145
mp 3117 3142 3146
mp 701 3113 3147
mp 110 3094 3148
= 7 639
imp 3150 86
all 3151
imp 3152 86
= 171 3095
imp 3154 86
all 3155
imp 3156 86
imp 3157 110
imp 725 3158
spec 3109 1 3110
spec 3159 5 3160
+ 129 350
= 1360 3162
imp 3163 86
all 3164
imp 3165 86
imp 3166 86
all 3167
imp 3168 86
imp 732 3169
= 2290 2474
imp 3171 86
all 3172
imp 3173 86
imp 3174 86
all 3175
imp 3176 86
imp 2076 3177
all 3178
spec 518 17 1003
spec 3179 5 3180
spec 3170 1 3181
mp 506 3182 1003
mp 515 3161 3183
= 115 639
imp 3185 86
all 3186
imp 3187 86
imp 3121 188
imp 1723 3189
+ 5 17
= 578 17
imp 3192 86
all 3193
imp 3194 86
imp 110 3125
imp 3195 3196
all 3197
spec 127 195 1003
spec 3198 17 3199
spec 3190 3191 3200
mp 412 3201 1003
= 18 3191
spec 3186 5 1003
spec 2745 5 2746
mp 3203 3204 3205
intro 3206
mp 3188 3202 3207
mp 3153 3184 3208
mp 206 3149 3209
intro 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
mp 716 3086 3216
intro 3217
= 171 17
imp 3219 86
all 3220
imp 3221 86
spec 183 5 1003
+ 697 1
= 3224 17
imp 3225 86
all 3226
imp 3227 86
= 578 636
imp 3229 86
all 3230
imp 3231 86
+ 636 1
= 3233 5
imp 3234 86
all 3235
imp 3236 86
imp 3237 3125
imp 3232 3238
spec 3138 42 3139
spec 3239 5 3240
mp 701 3241 1003
imp 188 3237
imp 725 3243
+ 17 260
+ 3245 1
= 3246 5
imp 3247 86
all 3248
imp 3249 86
imp 188 3250
imp 2076 3251
all 3252
spec 695 17 1003
spec 3253 1 3254
spec 3244 5 3255
mp 515 3256 3183
imp 123 86
imp 3258 412
spec 554 5 1003
spec 3259 1 3260
mp 202 3261 1003
mp 461 3257 3262
mp 3228 3242 3263
mp 3222 3223 3264
intro 3265
dne 3266
intro 3267
intro 3268
gen 3269
gen 3270
gen 3271
mp 706 3218 3272
intro 3273
= 25 170
imp 3275 86
all 3276
imp 3277 86
= 115 390
imp 3279 86
all 3280
imp 3281 86
imp 3125 123
imp 3282 3283
= 130 17
imp 3285 86
all 3286
imp 3287 86
imp 110 3121
imp 3288 3289
all 3290
spec 127 5 1003
spec 3291 6 3292
spec 3284 1 3293
spec 104 5 1003
mp 3278 3294 3295
mp 188 3296 1003
+ 114 129
+ 3298 1
= 3299 17
imp 3300 86
all 3301
imp 3302 86
= 161 17
imp 3304 86
all 3305
imp 3306 86
= 3299 137
imp 3308 86
all 3309
imp 3310 86
+ 129 260
+ 3312 1
= 3313 135
imp 3314 86
all 3315
imp 3316 86
= 136 5
imp 3318 86
all 3319
imp 3320 86
= 3313 5
imp 3322 86
all 3323
imp 3324 86
imp 3321 3325
imp 3317 3326
+ 260 361
+ 3328 1
= 3329 17
imp 3330 86
all 3331
imp 3332 86
= 3329 5
imp 3334 86
all 3335
imp 3336 86
imp 110 3337
imp 3333 3338
all 3339
spec 127 639 1003
spec 3340 25 3341
spec 3327 5 3342
= 115 114
imp 3344 86
all 3345
imp 3346 86
= 130 129
imp 3348 86
all 3349
imp 3350 86
= 2687 5
imp 3352 86
all 3353
imp 3354 86
+ 129 5
= 3313 3356
imp 3357 86
all 3358
imp 3359 86
imp 3355 3360
imp 3351 3361
= 2687 260
imp 3363 86
all 3364
imp 3365 86
+ 260 17
+ 3367 1
+ 260 5
= 3368 3369
imp 3370 86
all 3371
imp 3372 86
imp 110 3373
imp 3366 3374
all 3375
= 2699 114
imp 3377 86
all 3378
imp 3379 86
+ 361 17
+ 3381 1
= 3382 137
imp 3383 86
all 3384
imp 3385 86
imp 110 3386
imp 3380 3387
all 3388
all 3389
spec 146 17 1003
spec 3390 17 3391
spec 3376 114 3392
spec 3362 1 3393
spec 94 17 1003
mp 3347 3394 3395
= 350 5
imp 3397 86
all 3398
imp 3399 86
imp 194 3355
imp 3400 3401
spec 236 114 1003
spec 3402 1 3403
+ 135 350
= 648 3405
imp 3406 86
all 3407
imp 3408 86
imp 3409 86
all 3410
imp 3411 86
imp 3412 1663
imp 1663 3412
imp 3414 86
imp 3413 3415
+ 3367 804
= 803 3417
imp 3418 86
all 3419
imp 3420 86
imp 3421 86
all 3422
imp 3423 86
imp 3424 3400
imp 3400 3424
imp 3426 86
imp 3425 3427
imp 3428 86
+ 670 1050
= 2298 3430
imp 3431 86
all 3432
imp 3433 86
imp 3434 86
all 3435
imp 3436 86
= 804 5
imp 3438 86
all 3439
imp 3440 86
imp 3437 3441
imp 3441 3437
imp 3443 86
imp 3442 3444
imp 3445 86
all 3446
spec 685 114 1003
spec 3447 17 3448
spec 3429 1 3449
mp 3413 1003 1003
intro 3451
intro 3452
mp 3416 3450 3453
intro 3454
dne 3455
= 1 137
refl 25
law 3458
subst 3457 25 5 1003 3459
subst 2115 5 25 3460 1003
mp 3412 3456 3461
mp 1663 3404 3462
mp 194 3463 1003
mp 3121 3396 3464
mp 3311 3343 3465
= 137 1
imp 3467 3321
spec 112 25 1003
spec 3468 5 3469
mp 107 3470 1003
mp 3307 3466 3471
intro 3472
= 114 1
imp 3474 86
imp 3135 3475
spec 191 17 1003
spec 3476 5 3477
mp 3195 3478 1003
= 2537 1
= 2537 115
subst 867 1 0 1003 2044
refl 2526
law 3483
subst 3481 0 1 3482 3484
subst 3480 25 5 1003 3485
= 1 2537
subst 3487 2526 17 2528 3484
subst 3474 2526 5 3486 3488
mp 37 3479 3489
intro 3490
mp 194 3473 3491
mp 3303 1003 3492
intro 3493
gen 3494
mp 109 3297 3495
intro 3496
dne 3497
intro 3498
intro 3499
gen 3500
gen 3501
gen 3502
mp 696 3274 3503
intro 3504
imp 1670 1663
spec 494 17 1003
spec 3506 1 3507
+ 670 496
+ 2537 498
= 3509 3510
imp 3511 86
all 3512
imp 3513 86
imp 3514 86
all 3515
imp 3516 86
+ 639 637
+ 2526 350
= 3518 3519
imp 3520 86
all 3521
imp 3522 86
imp 3523 86
all 3524
imp 3525 86
= 717 1478
imp 3527 86
all 3528
imp 3529 86
imp 3530 86
all 3531
imp 3532 86
imp 3526 3533
+ 636 802
+ 639 804
= 3535 3536
imp 3537 86
all 3538
imp 3539 86
imp 3540 86
all 3541
imp 3542 86
= 2242 2474
imp 3544 86
all 3545
imp 3546 86
imp 3547 86
all 3548
imp 3549 86
imp 3543 3550
all 3551
+ 636 1575
+ 639 1050
= 3553 3554
imp 3555 86
all 3556
imp 3557 86
imp 3558 86
all 3559
imp 3560 86
= 2077 2306
imp 3562 86
all 3563
imp 3564 86
imp 3565 86
all 3566
imp 3567 86
imp 3561 3568
all 3569
all 3570
spec 660 17 1003
spec 3571 1 3572
spec 3552 0 3573
spec 3534 5 3574
+ 129 114
+ 3576 637
= 3577 718
imp 3578 86
all 3579
imp 3580 86
imp 3581 86
all 3582
imp 3583 86
+ 5 0
= 1 2526
add0 5
law 3587
refl 3585
law 3589
subst 3586 3585 5 3588 3590
refl 8
law 3592
spec 3170 8 3181
mp 678 3594 1003
subst 3169 8 8 3593 3595
subst 3584 5 3585 3591 3596
mp 3517 3575 3597
mp 1348 3508 3598
intro 3599
mp 679 1003 3600
= 3509 508
imp 3602 86
all 3603
imp 3604 86
imp 3605 86
all 3606
imp 3607 86
+ 3576 350
= 1360 3609
imp 3610 86
all 3611
imp 3612 86
imp 3613 86
all 3614
imp 3615 86
imp 3584 3616
spec 3179 8 3180
spec 3617 5 3618
+ 129 0
+ 3620 350
= 1360 3621
imp 3622 86
all 3623
imp 3624 86
imp 3625 86
all 3626
imp 3627 86
imp 3533 3526
imp 3550 3543
all 3630
imp 3568 3561
all 3632
all 3633
spec 665 17 1003
spec 3634 1 3635
spec 3631 0 3636
spec 3629 5 3637
spec 1671 1 1672
mp 336 3639 1003
mp 1348 3638 3640
subst 3628 8 8 3593 3641
subst 3584 3585 5 3588 3642
mp 3608 3619 3643
intro 3644
mp 680 3601 3645
intro 3646
gen 3647
gen 3648
gen 3649
mp 686 3505 3650
intro 3651
= 497 1341
imp 3653 86
all 3654
imp 3655 86
imp 3656 86
all 3657
imp 3658 86
* 114 0
+ 17 3660
= 3661 485
imp 3662 86
all 3663
imp 3664 86
spec 3657 0 1003
+ 0 67
= 2588 3667
spec 3663 1 1003
= 3661 1
= 150 1
* 1 17
+ 0 150
= 1 3673
= 3673 1
+ 0 3672
spec 3 3672 1003
= 3673 2
* 1 114
= 324 3679
spec 63 17 1003
spec 3680 1 3681
refl 3667
law 3683
subst 3678 67 3672 3682 3684
subst 3675 3676 3672 3677 3685
subst 3674 3667 3672 3686 3684
subst 3671 3672 3667 3687 3682
= 1 150
refl 67
law 3690
subst 3689 67 5 1003 3691
subst 599 67 3667 3688 3692
= 3661 25
mul0 17
law 3695
refl 2588
law 3697
subst 3694 1755 0 3696 3698
subst 3670 3585 5 3588 3699
subst 3670 5 3667 3693 3700
mp 3668 3669 3701
intro 3702
mp 3665 3666 3703
intro 3704
mp 3659 1003 3705
intro 3706
gen 3707
mp 232 1003 3708
intro 3709
dne 3710
intro 3711
gen 3712
gen 3713
mp 669 3652 3714
intro 3715
+ 114 260
+ 3717 802
+ 3298 804
= 3718 3719
imp 3720 86
all 3721
imp 3722 86
imp 3723 86
all 3724
imp 3725 86
+ 129 361
+ 3727 1575
+ 3312 1050
= 3728 3729
imp 3730 86
all 3731
imp 3732 86
imp 3733 86
all 3734
imp 3735 86
* 361 17
+ 3717 3737
= 3738 3719
imp 3739 86
all 3740
imp 3741 86
spec 3734 5 1003
spec 3740 1 1003
= 3738 1
+ 17 648
+ 260 3737
+ 114 3747
= 3748 1
+ 17 649
+ 114 2242
= 3751 1
* 1 260
+ 3753 639
+ 3298 802
= 1 3755
= 3755 1
+ 639 3753
* 5 361
+ 3298 3759
= 3760 1
+ 3753 114
+ 17 3762
+ 3759 1
+ 114 3764
+ 3759 115
= 3765 3766
+ 129 8
+ 5 130
= 3768 3769
all 3770
spec 34 17 1003
spec 3771 3753 3772
spec 3767 114 3773
+ 114 3753
+ 17 3775
+ 129 3759
+ 114 3777
= 3778 115
spec 3038 3753 3039
refl 3776
law 3781
subst 3779 3775 3762 3780 3782
+ 114 130
= 3299 3784
+ 3356 1
= 3786 3768
all 3787
spec 23 17 1003
spec 3788 114 3789
spec 3785 3753 3790
subst 3761 3776 3763 3783 3791
subst 3761 3763 3754 3774 3792
= 3755 3299
* 1 361
= 804 3795
spec 63 260 1003
spec 3796 1 3797
refl 640
law 3799
subst 3794 350 3753 3798 3800
subst 3757 3758 3754 3793 3801
subst 3756 640 3754 3802 3800
= 3751 115
= 2242 1
= 2242 130
refl 649
law 3807
subst 3806 350 3753 3798 3808
subst 3805 3775 3762 3780 3809
refl 3750
law 3811
subst 3804 649 3762 3810 3812
subst 3752 3763 3754 3774 3813
subst 3752 3754 640 3803 3814
= 3748 115
refl 3746
law 3817
subst 3816 648 649 1003 3818
subst 3749 3750 640 3815 3819
* 5 260
+ 3821 636
= 1 3748
+ 3821 129
+ 17 3824
* 17 361
+ 3826 1
+ 114 3827
+ 3826 115
= 3828 3829
spec 3771 3821 3772
spec 3830 129 3831
= 3747 1
+ 129 3821
spec 2689 3821 2690
= 3747 2687
spec 3796 5 3797
refl 648
law 3838
subst 3836 637 3821 3837 3839
subst 3833 3834 3824 3835 3840
subst 3816 648 3824 3841 3818
subst 3749 3825 3822 3832 3842
subst 3823 3746 3822 3843 3818
+ 636 3821
+ 3717 3826
= 3846 1
+ 17 3834
+ 260 3826
+ 114 3849
= 3850 115
refl 3848
law 3852
subst 3851 3834 3824 3835 3853
+ 3717 1
+ 114 2687
= 3855 3856
spec 3788 129 3789
spec 3857 3821 3858
subst 3847 3848 3825 3854 3859
subst 3847 3825 3822 3832 3860
= 3738 3855
refl 638
law 3863
subst 3862 637 3821 3837 3864
subst 3745 3845 3822 3861 3865
subst 3745 3822 3746 3844 3866
subst 3745 3746 640 3820 3867
mp 641 3744 3868
intro 3869
mp 3742 3743 3870
intro 3871
mp 3736 1003 3872
intro 3873
gen 3874
mp 652 1003 3875
intro 3876
dne 3877
mp 3726 1003 3878
intro 3879
gen 3880
mp 655 1003 3881
intro 3882
dne 3883
intro 3884
gen 3885
gen 3886
gen 3887
gen 3888
mp 666 3716 3889
intro 3890
= 3747 805
imp 3892 86
all 3893
imp 3894 86
spec 2255 5 1003
spec 3893 1 1003
= 3746 3750
+ 1 3747
+ 1 2242
= 3899 3900
= 3747 2242
imp 3901 3902
+ 1 2646
= 3904 13
= 2646 5
imp 3905 3906
all 3907
spec 46 648 1003
spec 3908 649 3909
spec 3903 17 3910
= 1 3751
subst 3912 3750 3754 3814 3812
subst 3757 3754 3750 3913 3802
subst 3745 640 3750 3914 1003
= 1 3738
subst 3916 638 3822 3866 3864
subst 3749 3822 638 3917 3843
subst 3749 638 3750 3915 3918
mp 3898 3911 3919
mp 650 3897 3920
intro 3921
mp 3895 3896 3922
intro 3923
mp 2257 1003 3924
intro 3925
gen 3926
mp 643 1003 3927
intro 3928
dne 3929
mp 812 1003 3930
intro 3931
gen 3932
mp 646 1003 3933
intro 3934
dne 3935
intro 3936
gen 3937
gen 3938
gen 3939
gen 3940
mp 661 3891 3941
intro 3942
+ 150 1
= 3944 129
imp 3945 86
imp 524 3946
imp 3947 86
imp 3948 86
all 3949
imp 3950 86
imp 433 3951
imp 3952 86
imp 1413 3953
imp 3954 86
imp 3955 86
all 3956
= 413 260
imp 3958 86
imp 412 3959
imp 3960 86
imp 3961 86
all 3962
imp 3963 86
imp 457 3964
imp 3965 86
imp 543 3966
imp 3967 86
imp 3968 86
all 3969
imp 3970 86
spec 551 17 1003
spec 3971 5 3972
= 497 1373
imp 3974 86
all 3975
imp 3976 86
imp 3977 86
all 3978
imp 3979 86
spec 3978 1 1003
+ 114 1755
= 2589 3982
spec 626 0 1003
= 484 1
+ 150 17
= 3986 1
+ 129 3660
= 1 3988
= 3988 1
= 3988 130
refl 3982
law 3992
subst 3991 1755 0 3696 3993
subst 3990 2537 114 2539 3994
subst 3989 3982 114 3995 3993
= 149 260
imp 3997 86
imp 592 3998
imp 3999 86
imp 4000 86
all 4001
imp 4002 86
imp 1266 4003
imp 4004 86
imp 1719 4005
imp 4006 86
imp 1261 1164
= 1267 260
imp 4009 86
all 4010
imp 4011 86
imp 4012 86
imp 524 4013
imp 4014 86
imp 1266 4015
imp 4016 86
imp 4008 4017
imp 4018 86
imp 4019 3945
imp 4007 4020
imp 766 451
+ 1811 1
= 4023 361
imp 4024 86
imp 1562 4025
imp 4026 86
imp 4027 86
all 4028
imp 4029 86
imp 772 4030
imp 4031 86
imp 4022 4032
imp 4033 86
imp 766 1221
= 790 361
imp 4036 86
all 4037
imp 4038 86
imp 4039 86
imp 592 4040
imp 4041 86
imp 772 4042
imp 4043 86
imp 4035 4044
imp 4045 86
imp 4046 594
imp 4034 4047
all 4048
= 526 893
imp 4050 86
imp 524 4051
imp 4052 86
imp 4053 86
all 4054
imp 4055 86
imp 433 4056
imp 4057 86
imp 520 4058
imp 4059 86
= 1 361
imp 427 4061
= 434 893
imp 4063 86
all 4064
imp 4065 86
imp 4066 86
imp 412 4067
imp 4068 86
imp 433 4069
imp 4070 86
imp 4062 4071
imp 4072 86
= 413 361
imp 4073 4074
imp 4060 4075
all 4076
all 4077
spec 622 114 1003
spec 4078 17 4079
spec 4049 1 4080
spec 4021 5 4081
mp 3955 4082 1003
mp 837 4083 1003
subst 3987 114 3982 3996 4084
+ 3672 5
= 1 3986
= 3986 42
refl 462
law 4089
subst 4088 67 3672 3682 4090
subst 4087 462 4086 4091 4090
+ 5 3672
spec 15 5 1003
spec 3143 3672 4094
= 484 25
refl 2589
law 4097
subst 4096 67 3672 3682 4098
subst 3985 4093 4086 4095 4099
subst 3985 4086 462 4092 4100
subst 3985 462 3982 4085 4101
mp 3983 3984 4102
intro 4103
mp 628 3981 4104
intro 4105
mp 3980 1003 4106
intro 4107
gen 4108
mp 3957 3973 4109
intro 4110
dne 4111
intro 4112
gen 4113
gen 4114
gen 4115
mp 635 3943 4116
intro 4117
imp 1261 427
+ 583 1
= 4120 260
imp 4121 86
imp 592 4122
imp 4123 86
imp 4124 86
all 4125
imp 4126 86
imp 1266 4127
imp 4128 86
imp 4119 4129
imp 4130 86
imp 4019 530
imp 4131 4132
imp 1266 4133
imp 4046 597
imp 4034 4135
imp 772 4136
all 4137
imp 4074 86
imp 412 4139
imp 4140 86
imp 4073 4141
imp 4060 4142
imp 433 4143
all 4144
all 4145
spec 616 114 1003
spec 4146 17 4147
spec 4138 5 4148
spec 4134 1 4149
mp 433 4150 2031
mp 537 4151 1003
mp 445 4152 1003
mp 414 1003 1003
intro 4154
intro 4155
mp 416 4153 4156
intro 4157
dne 4158
mp 414 1003 4159
intro 4160
+ 525 5
= 4162 1
spec 3 1 1003
= 4162 13
= 525 1
= 525 3672
refl 66
law 4168
subst 4167 17 0 1003 4169
subst 4166 749 0 2541 4170
refl 413
law 4172
subst 4165 66 0 4171 4173
subst 4163 2 1 4164 4174
subst 4163 1 114 2042 4175
mp 414 1003 4176
intro 4177
mp 1782 4161 4178
intro 4179
dne 4180
intro 4181
intro 4182
gen 4183
gen 4184
gen 4185
gen 4186
mp 623 4118 4187
intro 4188
mp 534 1003 1003
intro 4190
intro 4191
mp 536 1003 4192
intro 4193
dne 4194
mp 433 4195 1003
= 4162 129
imp 4197 86
imp 1723 4198
imp 4199 86
* 260 129
+ 4201 1
= 4202 361
imp 4203 86
imp 1562 4204
imp 4205 86
= 5 17
imp 4207 86
imp 3474 4208
+ 583 5
= 4210 260
imp 4211 86
imp 776 4212
imp 4213 86
+ 4201 17
= 4215 361
imp 4216 86
imp 2089 4217
imp 4218 86
imp 1821 1869
imp 4219 4220
= 557 893
imp 4222 86
all 4223
imp 4224 86
* 361 260
+ 4226 114
= 4227 893
imp 4228 86
imp 4225 4229
imp 4230 86
= 260 5
imp 4232 3475
imp 4233 86
imp 1844 4234
imp 4231 4235
all 4236
* 893 361
+ 4238 17
= 4239 948
imp 4240 86
imp 1855 4241
imp 4242 86
= 361 5
imp 4244 600
imp 4245 86
imp 1866 4246
imp 4243 4247
all 4248
all 4249
spec 1897 114 1913
spec 4250 5 4251
spec 4237 1 4252
spec 4221 17 4253
mp 4214 4254 1003
mp 1794 4255 1003
mp 4207 1003 1003
intro 4257
intro 4258
mp 4209 4256 4259
intro 4260
dne 4261
subst 4206 5 17 4262 1003
intro 4263
mp 1794 4264 1929
mp 588 1003 4265
intro 4266
gen 4267
mp 1787 1003 4268
intro 4269
dne 4270
intro 4271
mp 1788 4272 1943
intro 4273
mp 1723 4274 1951
intro 4275
mp 1266 1964 1003
mp 1791 4276 4277
intro 4278
mp 527 1003 1003
intro 4280
intro 4281
mp 529 1003 4282
intro 4283
dne 4284
mp 527 4279 4285
intro 4286
mp 524 1003 1003
intro 4288
intro 4289
mp 529 1003 4290
intro 4291
dne 4292
mp 524 4287 4293
intro 4294
mp 530 4295 1003
mp 4200 1003 4296
intro 4297
gen 4298
mp 532 4196 4299
intro 4300
dne 4301
intro 4302
intro 4303
intro 4304
gen 4305
gen 4306
gen 4307
gen 4308
mp 617 4189 4309
intro 4310
= 260 195
imp 4312 86
all 4313
spec 383 129 1003
= 218 390
imp 4316 86
all 4317
imp 4318 86
= 218 556
imp 4320 86
all 4321
imp 4322 86
imp 3135 222
imp 4323 4324
imp 110 222
imp 457 4326
all 4327
spec 127 51 1003
spec 4328 170 4329
spec 4325 129 4330
imp 99 388
spec 177 0 1003
spec 4332 17 4333
mp 2024 4334 2026
mp 4319 4331 4335
intro 1927
intro 4337
mp 587 1003 4338
intro 4339
dne 4340
mp 582 4336 4341
mp 772 4315 4342
= 129 17
imp 598 86
imp 4344 4345
imp 4346 86
= 557 6
imp 4348 86
all 4349
imp 4350 86
* 195 129
+ 4352 114
= 4353 361
imp 4354 86
imp 4351 4355
imp 4356 86
* 195 17
+ 4358 5
= 4359 361
imp 4360 86
imp 175 4361
imp 4362 86
= 115 260
imp 4364 86
all 4365
imp 4366 86
= 2687 114
imp 4368 86
all 4369
imp 4370 86
= 2699 5
imp 4372 86
all 4373
imp 4374 86
= 8 361
imp 4376 86
all 4377
imp 4378 86
imp 4379 1845
imp 4375 4380
spec 216 129 1003
spec 4381 17 4382
= 578 170
imp 4384 86
all 4385
imp 4386 86
* 6 114
+ 4388 17
= 4389 893
+ 55 129
= 4391 893
= 8 129
imp 4393 86
all 4394
imp 4395 86
imp 4392 4396
imp 4390 4397
imp 4387 4398
= 557 390
imp 4400 86
all 4401
imp 4402 86
* 170 5
+ 4404 114
= 4405 948
* 170 1
+ 4407 260
= 4408 948
imp 4409 206
imp 4406 4410
imp 4403 4411
all 4412
= 1806 556
imp 4414 86
all 4415
imp 4416 86
* 390 5
+ 4418 129
= 4419 978
+ 395 17
= 4421 978
imp 4422 206
imp 4420 4423
imp 4417 4424
all 4425
all 4426
= 564 1108
= 567 1108
imp 4429 206
imp 4428 4430
imp 562 4431
all 4432
all 4433
all 4434
= 564 1138
= 567 1138
imp 4437 206
imp 4436 4438
imp 562 4439
all 4440
all 4441
all 4442
all 4443
spec 576 361 1003
spec 4444 1 4445
spec 4435 5 4446
spec 4427 114 4447
spec 4413 17 4448
spec 4399 129 4449
mp 175 4450 1003
mp 4360 4451 1003
mp 4354 4452 1003
mp 4371 4383 4453
= 1806 170
imp 4455 86
all 4456
imp 4457 86
* 6 260
+ 4459 129
= 4460 893
+ 55 17
= 4462 893
imp 4463 4379
imp 4461 4464
imp 4458 4465
= 1829 390
imp 4467 86
all 4468
imp 4469 86
+ 4404 260
= 4471 948
+ 4407 114
= 4473 948
imp 4474 206
imp 4472 4475
imp 4470 4476
all 4477
s 893
+ 4479 1
= 4480 556
imp 4481 86
all 4482
imp 4483 86
+ 4418 361
= 4485 978
imp 4486 4423
imp 4484 4487
all 4488
all 4489
spec 4435 114 4446
spec 4490 5 4491
spec 4478 129 4492
spec 4466 17 4493
mp 4351 4494 1003
mp 4354 4495 1003
mp 4360 4496 1003
mp 4367 4454 4497
mp 4344 1003 4498
+ 4352 5
= 4353 4500
= 3037 42
imp 4502 4344
= 2688 13
imp 4504 4232
all 4505
spec 46 114 1003
spec 4506 5 4507
spec 4503 4352 4508
= 4460 1
= 893 1
= 4389 4462
refl 129
law 4513
subst 1221 129 17 4498 4514
refl 4359
law 4516
subst 4512 17 129 4515 4517
= 1 4389
subst 4519 4359 361 1003 4517
subst 4511 4359 4500 4518 4520
subst 4510 361 4500 4521 1003
mp 4501 4509 4522
mp 598 4499 4523
intro 4524
intro 4525
mp 4360 1003 1003
intro 4527
intro 4528
mp 4362 1003 4529
intro 4530
dne 4531
mp 4360 4526 4532
intro 4533
mp 175 1003 1003
intro 4535
intro 4536
mp 4362 1003 4537
intro 4538
dne 4539
mp 175 4534 4540
intro 4541
+ 3679 17
= 4543 893
imp 4544 86
imp 3125 4545
imp 4546 86
subst 4547 260 195 1003 1003
mp 4363 4542 4548
intro 4549
mp 4354 1003 1003
intro 4551
intro 4552
mp 4356 1003 4553
intro 4554
dne 4555
mp 4354 4550 4556
intro 4557
mp 4351 1003 1003
intro 4559
intro 4560
mp 4356 1003 4561
intro 4562
dne 4563
mp 4351 4558 4564
intro 4565
= 1806 5
imp 4567 86
all 4568
imp 4569 86
+ 3753 129
= 4571 893
imp 4572 86
imp 4570 4573
imp 4574 86
subst 4575 260 195 1003 1003
mp 4357 4566 4576
mp 4347 1003 4577
intro 4578
gen 4579
mp 4314 4343 4580
intro 4581
dne 4582
intro 4583
intro 4584
gen 4585
gen 4586
gen 4587
gen 4588
gen 4589
gen 4590
mp 610 4311 4591
intro 4592
* 558 17
+ 4594 129
s 4595
+ 4596 1
= 4597 4595
imp 4598 86
all 4599
imp 4600 86
spec 183 564 1003
* 558 5
+ 4603 114
+ 4604 1
= 4605 4595
imp 4606 86
all 4607
imp 4608 86
= 4597 4604
imp 4610 86
all 4611
imp 4612 86
* 1828 114
+ 4614 260
s 4615
+ 4616 1
* 1828 17
+ 4618 129
= 4617 4619
imp 4620 86
all 4621
imp 4622 86
+ 4619 1
= 4624 5
imp 4625 86
all 4626
imp 4627 86
= 4617 5
imp 4629 86
all 4630
imp 4631 86
imp 4628 4632
imp 4623 4633
* 4479 129
+ 4635 361
s 4636
+ 4637 1
= 4638 17
imp 4639 86
all 4640
imp 4641 86
= 4638 5
imp 4643 86
all 4644
imp 4645 86
imp 110 4646
imp 4642 4647
all 4648
s 564
spec 127 4650 1003
spec 4649 567 4651
spec 4634 564 4652
+ 4594 558
+ 4654 1
= 4655 4604
imp 4656 86
all 4657
imp 4658 86
= 4597 4654
imp 4660 86
all 4661
imp 4662 86
+ 4614 1828
= 4617 4664
imp 4665 86
all 4666
imp 4667 86
+ 4664 1
= 4669 5
imp 4670 86
all 4671
imp 4672 86
imp 4673 4632
imp 4668 4674
+ 563 556
spec 4649 4676 4651
spec 4675 567 4677
+ 4594 556
+ 4679 1
= 4680 4654
imp 4681 86
all 4682
imp 4683 86
= 4597 4679
imp 4685 86
all 4686
imp 4687 86
+ 4614 558
= 4617 4689
imp 4690 86
all 4691
imp 4692 86
+ 4689 1
= 4694 5
imp 4695 86
all 4696
imp 4697 86
imp 4698 4632
imp 4693 4699
+ 563 390
spec 4649 4701 4651
spec 4700 4676 4702
= 4650 4701
= 4596 1
imp 4705 4632
spec 112 4650 1003
spec 4706 4701 4707
= 1 4679
addS 563 114
law 4710
refl 4701
law 4712
subst 4709 4701 4650 4711 4713
mp 4704 4708 4714
mp 4688 4703 4715
+ 4594 1
= 4717 4594
imp 4718 86
all 4719
imp 4720 86
+ 4614 1
= 4722 4614
imp 4723 86
all 4724
imp 4725 86
+ 4614 5
= 4694 4727
imp 4728 86
all 4729
imp 4730 86
imp 4570 4731
imp 4726 4732
+ 4635 1
= 4734 4635
imp 4735 86
all 4736
imp 4737 86
+ 4635 17
+ 4739 1
+ 4635 5
= 4740 4741
imp 4742 86
all 4743
imp 4744 86
imp 110 4745
imp 4738 4746
all 4747
s 948
* 4749 260
+ 4750 1
= 4751 114
imp 4752 86
all 4753
imp 4754 86
+ 4750 17
+ 4756 1
= 4757 137
imp 4758 86
all 4759
imp 4760 86
imp 110 4761
imp 4755 4762
all 4763
all 4764
spec 146 563 1003
spec 4765 563 4766
spec 4748 390 4767
spec 4733 556 4768
spec 94 563 1003
mp 4721 4769 4770
mp 562 4771 1003
mp 4684 4716 4772
mp 4663 4678 4773
+ 4603 1
= 4775 4604
imp 4776 86
all 4777
imp 4778 86
= 4655 4603
imp 4780 86
all 4781
imp 4782 86
= 4669 4618
imp 4784 86
all 4785
imp 4786 86
+ 4618 1
= 4788 5
imp 4789 86
all 4790
imp 4791 86
imp 4792 4673
imp 4787 4793
+ 4635 4479
+ 4795 1
= 4796 17
imp 4797 86
all 4798
imp 4799 86
= 4796 5
imp 4801 86
all 4802
imp 4803 86
imp 110 4804
imp 4800 4805
all 4806
spec 127 4676 1003
spec 4807 566 4808
spec 4794 567 4809
* 558 170
+ 4811 1
= 4812 4603
imp 4813 86
all 4814
imp 4815 86
= 4655 4811
imp 4817 86
all 4818
imp 4819 86
* 1828 390
= 4669 4821
imp 4822 86
all 4823
imp 4824 86
+ 4821 1
= 4826 5
imp 4827 86
all 4828
imp 4829 86
imp 4830 4673
imp 4825 4831
* 556 6
spec 4807 4833 4808
spec 4832 566 4834
= 4676 4833
= 4654 1
imp 4837 4673
spec 112 4676 1003
spec 4838 4833 4839
= 1 4811
mulS 556 5
law 4842
refl 4833
law 4844
subst 4841 4833 4676 4843 4845
mp 4836 4840 4846
mp 4820 4835 4847
= 1806 558
imp 4849 86
all 4850
imp 4851 86
= 1829 1828
imp 4853 86
all 4854
imp 4855 86
* 1828 5
= 4826 4857
imp 4858 86
all 4859
imp 4860 86
imp 3125 4861
imp 4856 4862
= 4480 4479
imp 4864 86
all 4865
imp 4866 86
* 4479 17
+ 4868 1
* 4479 5
= 4869 4870
imp 4871 86
all 4872
imp 4873 86
imp 110 4874
imp 4867 4875
all 4876
+ 4749 1
= 4878 114
imp 4879 86
all 4880
imp 4881 86
* 4749 17
+ 4883 1
= 4884 150
imp 4885 86
all 4886
imp 4887 86
imp 110 4888
imp 4882 4889
all 4890
all 4891
spec 159 556 1003
spec 4892 556 4893
spec 4877 6 4894
spec 4863 1 4895
spec 94 556 1003
mp 4852 4896 4897
mp 188 4898 1003
mp 4816 4848 4899
mp 4783 4810 4900
= 567 567
spec 4777 17 1003
refl 567
law 4904
mp 4902 4903 4905
intro 4906
mp 4779 4901 4907
mp 4659 4774 4908
mp 4613 4653 4909
= 567 564
= 4604 1
imp 4912 4628
spec 112 567 1003
spec 4913 564 4914
= 1 4595
refl 564
law 4917
subst 4916 564 260 1003 4918
subst 4912 260 564 4919 1003
mp 4911 4915 4920
mp 4609 4910 4921
mp 4601 4602 4922
intro 4923
imp 206 86
spec 554 1 1003
spec 553 5 4926
mp 4925 4927 1003
mp 188 4924 4928
intro 4929
dne 4930
intro 4931
intro 4932
intro 4933
gen 4934
gen 4935
gen 4936
gen 4937
gen 4938
gen 4939
mp 577 4593 4940
intro 4941
imp 867 86
spec 212 1 1003
spec 211 5 4944
imp 3258 3090
spec 208 5 1003
spec 4946 1 4947
mp 202 4948 1003
mp 206 4945 4949
imp 599 123
spec 112 5 1003
spec 4951 1 4952
subst 867 1 5 1003 2044
mp 106 4953 4954
mp 110 1003 4955
intro 4956
mp 4943 4950 4957
intro 4958
gen 4959
gen 4960
mp 555 4942 4961
intro 4962
= 413 129
imp 4964 86
imp 412 4965
imp 4966 86
imp 4967 86
all 4968
imp 4969 86
imp 4970 86
all 4971
imp 4972 86
imp 222 4973
spec 425 5 1003
spec 4974 1 4975
spec 1974 1 1975
spec 99 1 1003
mp 99 4977 4978
subst 193 0 1 1003 1747
mp 193 1003 4980
intro 4981
mp 1972 4979 4982
mp 222 4976 4983
imp 3957 86
imp 597 86
all 4986
imp 4987 86
imp 1266 4988
imp 4989 86
imp 1432 4990
imp 4991 86
imp 4992 86
all 4993
imp 4994 86
spec 4993 5 1003
imp 530 4131
imp 597 4034
all 4998
imp 4141 4060
all 5000
all 5001
spec 541 114 1003
spec 5002 17 5003
spec 4999 5 5004
spec 4997 1 5005
mp 417 5006 1003
mp 537 4996 5007
intro 5008
mp 4995 1003 5009
intro 5010
gen 5011
mp 419 1003 5012
intro 5013
dne 5014
mp 4985 1003 5015
intro 5016
gen 5017
mp 422 4984 5018
intro 5019
dne 5020
mp 550 1003 5021
intro 5022
imp 193 1692
+ 1751 1
= 5025 17
imp 5026 86
imp 461 5027
imp 5028 86
imp 5029 86
all 5030
imp 5031 86
imp 222 5032
imp 5033 86
imp 5024 5034
imp 5035 86
spec 548 0 1003
mp 5024 1003 1748
imp 222 1972
spec 191 0 1003
spec 5039 1 5040
mp 222 5041 1003
mp 1971 5042 3482
intro 5043
dne 5044
intro 5045
mp 5033 5038 5046
intro 5047
mp 5036 5037 5048
intro 5049
mp 550 1003 5050
intro 5051
mp 194 5023 5052
intro 5053
dne 5054
gen 5055
gen 5056
mp 552 4963 5057
intro 5058
spec 5039 17 5040
= 218 170
imp 5061 86
all 5062
imp 5063 86
imp 188 222
imp 5064 5065
spec 4328 195 4329
spec 5066 17 5067
spec 4332 1 4333
mp 99 5069 4978
mp 388 5068 5070
mp 412 1003 1003
intro 5072
intro 5073
mp 416 1003 5074
intro 5075
dne 5076
mp 412 5071 5077
mp 433 5060 5078
refl 17
law 5080
subst 428 17 0 1003 5081
mp 2019 5079 5082
intro 5083
dne 5084
intro 5085
mp 520 1003 5086
spec 531 1 1003
mp 417 5088 1003
intro 5089
intro 5090
mp 534 5087 5091
intro 5092
intro 5093
gen 5094
gen 5095
gen 5096
gen 5097
mp 542 5059 5098
intro 5099
= 717 3162
imp 5101 86
all 5102
imp 5103 86
imp 5104 86
all 5105
imp 5106 86
= 2242 2116
imp 5108 86
all 5109
imp 5110 86
imp 5111 86
all 5112
imp 5113 86
spec 5112 1 1003
= 499 497
spec 5102 5 1003
+ 129 1811
= 1 5118
refl 497
law 5120
subst 5119 497 499 1003 5121
mp 5116 5117 5122
intro 5123
mp 5104 5115 5124
intro 5125
mp 5114 1003 5126
intro 5127
gen 5128
mp 502 1003 5129
intro 5130
dne 5131
mp 5107 1003 5132
intro 5133
gen 5134
mp 505 1003 5135
intro 5136
dne 5137
intro 5138
gen 5139
gen 5140
gen 5141
mp 519 5100 5142
intro 5143
+ 114 148
= 498 5145
imp 5146 86
all 5147
imp 5148 86
= 498 148
imp 5150 86
all 5151
imp 5152 86
= 350 3356
imp 5154 86
all 5155
imp 5156 86
imp 5157 354
imp 3400 5158
= 804 18
imp 5160 86
all 5161
imp 5162 86
= 804 17
imp 5164 86
all 5165
imp 5166 86
imp 5163 5167
imp 3441 5168
all 5169
spec 482 114 1003
spec 5170 17 5171
spec 5159 150 5172
= 150 150
spec 5151 5 1003
refl 150
law 5176
mp 5174 5175 5177
intro 5178
mp 5153 5173 5179
= 324 484
spec 5147 1 1003
= 496 1
= 1 5145
refl 484
law 5185
subst 5184 484 485 1003 5186
+ 0 496
= 1 5188
= 5188 1
+ 0 3679
spec 3 3679 1003
= 5188 2
* 1 129
= 498 5194
spec 63 114 1003
spec 5195 1 5196
refl 485
law 5198
subst 5193 324 3679 5197 5199
subst 5190 5191 3679 5192 5200
subst 5189 485 3679 5201 5199
subst 5183 3679 485 5202 5197
subst 5183 485 484 5187 5203
mp 5181 5182 5204
intro 5205
mp 5149 5180 5206
mp 1282 1003 5207
intro 5208
gen 5209
mp 488 1003 5210
intro 5211
dne 5212
mp 328 1003 5213
intro 5214
gen 5215
mp 491 1003 5216
intro 5217
dne 5218
intro 5219
gen 5220
gen 5221
mp 495 5144 5222
intro 5223
= 324 3191
imp 5225 86
all 5226
imp 5227 86
= 498 17
imp 5229 86
all 5230
imp 5231 86
= 498 18
imp 5233 86
all 5234
imp 5235 86
imp 5236 1663
imp 5232 5237
= 350 17
imp 5239 86
all 5240
imp 5241 86
= 350 18
imp 5243 86
all 5244
imp 5245 86
imp 5246 3400
imp 5242 5247
all 5248
spec 340 17 1003
spec 5249 1 5250
spec 5238 5 5251
mp 336 5252 1003
spec 3143 1 4094
subst 1663 8 13 5254 1003
mp 5228 5253 5255
intro 5256
intro 5257
gen 5258
gen 5259
gen 5260
mp 483 5224 5261
intro 5262
imp 445 86
all 5264
imp 5265 86
imp 4019 86
all 5267
imp 5268 86
spec 5267 1 1003
imp 530 4019
imp 597 4046
all 5272
imp 4141 4073
all 5274
all 5275
spec 449 114 1003
spec 5276 17 5277
spec 5273 5 5278
spec 5271 1 5279
mp 417 5280 1003
mp 445 5270 5281
intro 5282
mp 5269 1003 5283
intro 5284
gen 5285
mp 419 1003 5286
intro 5287
dne 5288
mp 5266 1003 5289
intro 5290
gen 5291
mp 422 4984 5292
intro 5293
dne 5294
mp 476 1003 5295
intro 5296
= 5 5
imp 193 5298
+ 56 17
= 5300 17
imp 5301 86
all 5302
imp 5303 86
imp 5304 86
imp 188 5305
imp 5306 86
imp 222 5307
imp 5308 86
imp 5299 5309
imp 5310 86
spec 474 5 1003
intro 2506
mp 5299 1003 5313
mp 5308 5314 5046
intro 5315
mp 5311 5312 5316
intro 5317
mp 476 1003 5318
intro 5319
mp 194 5297 5320
intro 5321
dne 5322
gen 5323
gen 5324
mp 478 5263 5325
intro 5326
mp 429 1003 5086
mp 412 1003 5077
spec 436 5 1003
mp 416 1003 4156
intro 5331
dne 5332
mp 414 5330 5333
intro 5334
mp 438 5329 5335
intro 5336
intro 5337
mp 442 5328 5338
intro 5339
intro 5340
gen 5341
gen 5342
gen 5343
gen 5344
mp 450 5327 5345
intro 5346
spec 383 1 1003
mp 222 5348 1003
imp 3951 86
all 5350
imp 5351 86
imp 3964 86
all 5353
imp 5354 86
subst 452 5 195 1003 2506
= 7 170
imp 5357 86
all 5358
imp 5359 86
+ 4407 5
= 5361 129
imp 5362 86
all 5363
imp 5364 86
imp 5365 86
imp 5360 5366
imp 5367 86
imp 5368 86
all 5369
spec 407 1 1003
spec 406 17 5371
= 7 556
imp 5373 86
all 5374
imp 5375 86
+ 4418 1
= 5377 260
imp 5378 86
imp 5376 5379
imp 5380 86
imp 5381 86
all 5382
imp 5383 86
imp 5384 86
all 5385
imp 5386 86
= 7 558
imp 5388 86
all 5389
imp 5390 86
+ 563 1
= 5392 361
imp 5393 86
imp 5391 5394
imp 5395 86
imp 5396 86
all 5397
imp 5398 86
imp 5399 86
all 5400
imp 5401 86
spec 5400 1 1003
= 171 390
imp 5404 86
all 5405
imp 5406 86
imp 5407 5363
imp 5408 86
spec 5382 5 1003
mp 5407 1003 1003
mp 5362 5411 1003
intro 5412
mp 5409 5410 5413
intro 5414
mp 5384 5403 5415
intro 5416
mp 5402 1003 5417
intro 5418
gen 5419
mp 5364 1003 5420
intro 5421
dne 5422
intro 5423
mp 5365 1003 1003
intro 5425
intro 5426
mp 5367 1003 5427
intro 5428
dne 5429
mp 5365 5424 5430
intro 5431
mp 5360 1003 1003
intro 5433
intro 5434
mp 5367 1003 5435
intro 5436
dne 5437
mp 5360 5432 5438
intro 5439
mp 5368 5440 1003
mp 5387 1003 5441
intro 5442
gen 5443
mp 5370 5372 5444
intro 5445
dne 5446
subst 5355 195 5 5356 5447
mp 5352 1003 5448
intro 5449
gen 5450
mp 198 5349 5451
intro 5452
dne 5453
intro 5454
gen 5455
gen 5456
mp 426 5347 5457
intro 5458
= 396 170
imp 5460 86
all 5461
imp 5462 86
imp 5463 86
imp 394 5464
imp 5465 86
imp 5466 86
all 5467
imp 5468 86
imp 406 5469
all 5470
= 5361 0
imp 5472 86
all 5473
imp 5474 86
imp 5475 86
imp 5360 5476
imp 5477 86
imp 5478 86
all 5479
imp 5480 86
ind 406
+ 55 0
= 5483 0
imp 5484 86
all 5485
imp 5486 86
imp 5487 86
imp 388 5488
imp 5489 86
spec 5479 0 1003
spec 388 1 1003
mp 388 1003 5492
* 195 0
+ 5494 0
= 5495 0
spec 5485 0 1003
* 6 0
+ 5498 0
= 5499 1
mul0 195
law 5501
add0 5494
law 5503
subst 5500 5494 0 5502 5504
mp 5496 5497 5505
intro 5506
mp 5487 5493 5507
intro 5508
mp 5490 5491 5509
intro 5510
mp 5481 5482 5511
+ 566 5
= 5513 390
imp 5514 86
all 5515
imp 5516 86
imp 5517 86
imp 5376 5518
imp 5519 86
imp 5520 86
all 5521
imp 5522 86
mp 400 1003 1003
intro 5524
intro 5525
mp 402 1003 5526
intro 5527
dne 5528
* 558 1
+ 5530 5
= 5531 556
imp 5532 86
all 5533
imp 5534 86
imp 5535 86
imp 5391 5536
imp 5537 86
imp 5538 86
all 5539
imp 5540 86
= 6 390
imp 5542 86
s 170
+ 5544 1
= 5545 556
imp 5546 86
all 5547
imp 5548 86
+ 566 170
= 5550 390
imp 5551 86
all 5552
imp 5553 86
imp 5554 86
imp 5549 5555
imp 5556 86
spec 5539 6 1003
= 171 556
imp 5559 86
all 5560
imp 5561 86
= 170 1
imp 5563 86
s 390
+ 5565 1
= 5566 5
imp 5567 86
all 5568
imp 5569 86
imp 5564 5570
imp 3125 5571
spec 212 6 1003
spec 5572 390 5573
mp 5562 5574 1003
mp 5543 5575 1003
mp 5549 1003 5576
+ 395 6
= 5578 170
spec 5552 1 1003
+ 563 170
= 5581 1
s 396
+ 563 17
s 5584
= 5585 195
refl 5583
law 5587
subst 5586 396 17 1003 5588
addS 395 5
law 5590
subst 5582 5583 170 5589 5591
mp 5579 5580 5592
intro 5593
mp 5554 5577 5594
intro 5595
mp 5557 5558 5596
intro 5597
mp 5541 1003 5598
intro 5599
+ 566 0
= 5601 390
imp 5602 86
all 5603
imp 5604 86
imp 5605 86
imp 4323 5606
imp 5607 86
spec 5539 0 1003
spec 388 114 1003
mp 4323 1003 5610
* 390 195
+ 5612 0
= 5613 170
spec 5603 195 1003
+ 4833 0
= 5616 1
+ 395 390
= 4676 1
+ 61 1
+ 61 170
= 5620 5621
= 1 556
= 1 170
refl 6
law 5625
subst 5624 6 390 1003 5626
refl 390
law 5628
subst 5623 390 6 5627 5629
+ 55 6
refl 5631
law 5632
subst 5622 6 390 5630 5633
subst 5619 5578 170 5592 5634
mulS 390 1
law 5636
add0 5612
law 5638
subst 5617 5612 5618 5637 5639
subst 5617 5618 170 5635 5640
mp 5614 5615 5641
intro 5642
mp 5605 5611 5643
intro 5644
mp 5608 5609 5645
intro 5646
mp 5541 1003 5647
intro 5648
mp 5543 5600 5649
intro 5650
dne 5651
mp 5541 1003 5652
intro 5653
gen 5654
mp 399 5529 5655
intro 5656
dne 5657
intro 5658
mp 394 1003 1003
intro 5660
intro 5661
mp 402 1003 5662
intro 5663
dne 5664
mp 394 5659 5665
mp 5523 1003 5666
intro 5667
gen 5668
mp 405 1003 5669
intro 5670
dne 5671
intro 5672
gen 5673
mp 5471 5512 5674
gen 5675
mp 408 5459 5676
intro 5677
gen 5070
mp 389 5678 5679
intro 5680
spec 200 1 1003
mp 194 5682 5044
intro 5683
gen 5684
mp 384 5681 5685
intro 5686
mp 354 1003 1003
mp 358 1003 1003
* 260 114
+ 5690 361
= 56 5691
imp 5692 86
all 5693
imp 5694 86
= 56 5690
imp 5696 86
all 5697
imp 5698 86
* 361 129
= 67 5700
imp 5701 86
all 5702
imp 5703 86
+ 5700 5
= 67 5705
imp 5706 86
all 5707
imp 5708 86
imp 5709 233
imp 5704 5710
spec 340 1 1003
spec 339 148 5712
spec 5711 260 5713
= 67 802
imp 5715 86
all 5716
imp 5717 86
imp 919 5718
spec 348 1 1003
spec 347 129 5720
spec 5719 17 5721
mp 264 5722 1003
mp 5699 5714 5723
+ 148 260
= 67 637
imp 5726 86
all 5727
imp 5728 86
imp 923 5729
spec 347 114 5720
spec 5730 5 5731
mp 268 5732 1003
subst 233 150 5725 1003 5733
mp 5695 5724 5734
intro 5735
intro 5736
gen 5737
mp 368 5689 5738
intro 5739
mp 371 5688 5740
intro 5741
intro 5742
intro 5743
intro 5744
gen 5745
gen 5746
gen 5747
gen 5748
gen 5749
mp 382 5687 5750
intro 5751
= 498 525
imp 5753 86
all 5754
imp 5755 86
* 114 61
= 5757 66
spec 5754 61 1003
* 5 17
* 129 5760
= 5761 1
* 324 5
* 496 17
= 5764 3672
refl 5763
law 5766
subst 5765 324 17 1003 5767
= 1 5764
* 496 1
* 129 56
= 5770 5771
* 637 1
* 260 56
= 5773 5774
all 5775
spec 83 114 1003
spec 5776 1 5777
spec 5772 5 5778
subst 5769 5763 5757 5779 5767
subst 5762 5763 66 5768 5780
mp 5758 5759 5781
intro 5782
mp 5756 1003 5783
intro 5784
gen 5785
mp 327 1003 5786
intro 5787
dne 5788
intro 5789
gen 5790
gen 5791
gen 5792
mp 349 5752 5793
intro 5794
= 498 670
imp 5796 86
all 5797
+ 3576 1
= 5799 129
imp 5800 86
all 5801
imp 5802 86
spec 89 129 1003
subst 3441 0 17 5082 5804
intro 5805
= 115 0
imp 5807 86
all 5808
imp 5809 86
spec 322 17 1003
+ 0 129
= 3299 5812
imp 5813 86
all 5814
imp 5815 86
+ 0 5
= 3786 5817
imp 5818 86
all 5819
imp 5820 86
= 130 0
imp 5822 86
all 5823
imp 5824 86
imp 5821 5825
+ 3369 1
= 5827 18
imp 5828 86
all 5829
imp 5830 86
= 2687 17
imp 5832 86
all 5833
imp 5834 86
imp 5831 5835
all 5836
spec 168 17 1003
spec 5837 0 5838
spec 5826 114 5839
= 5799 5812
imp 5841 86
all 5842
imp 5843 86
= 3299 3576
imp 5845 86
all 5846
imp 5847 86
+ 260 129
= 3313 5849
imp 5850 86
all 5851
imp 5852 86
+ 5849 1
= 5854 5
imp 5855 86
all 5856
imp 5857 86
imp 5858 3325
imp 5853 5859
+ 0 114
spec 3340 670 3341
spec 5860 5861 5862
= 639 670
= 3298 1
imp 5865 3325
spec 112 639 1003
spec 5866 670 5867
= 1 3576
spec 3038 17 3039
refl 670
law 5871
subst 5869 670 639 5870 5872
mp 5864 5868 5873
mp 5848 5863 5874
= 130 5812
imp 5876 86
all 5877
imp 5878 86
= 5854 260
imp 5880 86
all 5881
imp 5882 86
imp 3355 5858
imp 5883 5884
+ 361 260
+ 5886 1
= 5887 17
imp 5888 86
all 5889
imp 5890 86
= 5887 5
imp 5892 86
all 5893
imp 5894 86
imp 110 5895
imp 5891 5896
all 5897
spec 127 670 1003
spec 5898 114 5899
spec 5885 5861 5900
mp 5803 5901 1003
= 114 5861
imp 1822 3355
spec 112 114 1003
spec 5904 5861 5905
= 1 5812
spec 3 114 1003
refl 5861
law 5909
subst 5907 5861 114 5908 5910
mp 5903 5906 5911
mp 5879 5902 5912
mp 5844 5875 5913
mp 5816 5840 5914
mp 5810 5811 5915
mp 427 5806 5916
intro 5917
= 1817 129
imp 5919 86
all 5920
imp 5921 86
= 5799 637
imp 5923 86
all 5924
imp 5925 86
= 5854 3737
imp 5927 86
all 5928
imp 5929 86
+ 3737 1
= 5931 5
imp 5932 86
all 5933
imp 5934 86
imp 5935 5858
imp 5930 5936
spec 5898 498 5899
spec 5937 114 5938
= 670 498
= 3576 1
imp 5941 5858
spec 112 670 1003
spec 5942 498 5943
= 1 637
refl 498
law 5946
subst 5945 498 670 1003 5947
mp 5940 5944 5948
mp 5926 5939 5949
= 4023 129
imp 5951 86
all 5952
imp 5953 86
= 1817 1811
imp 5955 86
all 5956
imp 5957 86
= 5931 1834
imp 5959 86
all 5960
imp 5961 86
+ 1834 1
= 5963 5
imp 5964 86
all 5965
imp 5966 86
imp 5967 5935
imp 5962 5968
+ 2645 1
= 5970 17
imp 5971 86
all 5972
imp 5973 86
= 5970 5
imp 5975 86
all 5976
imp 5977 86
imp 110 5978
imp 5974 5979
all 5980
spec 127 498 1003
spec 5981 496 5982
spec 5969 114 5983
= 2699 361
imp 5985 86
all 5986
imp 5987 86
= 5931 802
imp 5989 86
all 5990
imp 5991 86
imp 110 5992
imp 5988 5993
= 2947 893
imp 5995 86
all 5996
imp 5997 86
+ 2653 1
= 5999 1575
imp 6000 86
all 6001
imp 6002 86
imp 110 6003
imp 5998 6004
all 6005
= 3002 114
imp 6007 86
all 6008
imp 6009 86
+ 2650 1
= 6011 150
imp 6012 86
all 6013
imp 6014 86
imp 110 6015
imp 6010 6016
all 6017
all 6018
spec 159 129 1003
spec 6019 129 6020
spec 6006 1 6021
spec 5994 5 6022
spec 94 129 1003
mp 3366 6023 6024
mp 206 6025 4949
mp 5958 5984 6026
= 496 114
= 1811 1
imp 6029 5967
spec 112 496 1003
spec 6030 114 6031
mp 6028 6032 1003
mp 5954 6027 6033
mp 5922 5950 6034
mp 5803 5918 6035
mp 358 1003 6036
intro 6037
spec 890 1 1003
= 3162 3576
+ 1 802
= 6041 3037
= 802 129
imp 6042 6043
+ 1 2653
= 6045 13
= 2653 5
imp 6046 6047
all 6048
spec 46 350 1003
spec 6049 114 6050
spec 6044 129 6051
= 803 1
+ 1811 350
+ 1834 802
= 6055 1
* 260 25
* 361 137
= 6058 1
= 6058 804
refl 6057
law 6061
subst 6060 25 5 1003 6062
subst 6059 637 3576 1003 6063
= 1 6058
* 361 115
+ 1834 804
= 6066 6067
* 893 8
+ 1575 1050
= 6069 6070
all 6071
spec 71 260 1003
spec 6072 17 6073
spec 6068 1 6074
subst 6065 6057 6054 6075 6062
subst 6056 6057 3576 6064 6076
= 803 6041
= 1 1834
refl 1811
law 6080
subst 6079 1811 129 1003 6081
refl 3162
law 6083
subst 6078 129 1811 6082 6084
subst 6053 6054 3576 6077 6085
mp 6040 6052 6086
mp 355 6039 6087
intro 6088
mp 892 1003 6089
intro 6090
gen 6091
mp 109 1003 6092
intro 6093
dne 6094
mp 358 1003 6095
intro 6096
mp 202 6038 6097
intro 6098
dne 6099
mp 358 1003 6100
intro 6101
gen 6102
mp 5798 1003 6103
intro 6104
dne 6105
mp 5232 1003 6106
intro 6107
gen 6108
mp 327 1003 6109
intro 6110
dne 6111
intro 6112
intro 6113
gen 6114
gen 6115
gen 6116
mp 341 5795 6117
intro 6118
spec 216 1 1003
spec 215 0 6120
mp 321 6121 1003
mp 99 6122 4978
intro 6123
gen 6124
mp 323 6119 6125
intro 6126
mp 302 1003 1003
intro 6128
intro 6129
mp 304 1003 6130
intro 6131
dne 6132
mp 247 1003 1003
intro 6134
intro 6135
mp 301 6133 6136
intro 6137
dne 6138
mp 247 1003 6139
mp 272 1003 1003
intro 6141
intro 6142
mp 304 1003 6143
intro 6144
dne 6145
mp 272 1003 6146
mp 278 1003 1003
intro 6148
intro 6149
mp 280 1003 6150
intro 6151
dne 6152
mp 275 1003 1003
intro 6154
intro 6155
mp 277 6153 6156
intro 6157
dne 6158
spec 274 1 6159
mp 268 6160 1003
mp 272 6161 1003
intro 6162
intro 6163
gen 6164
mp 307 6147 6165
intro 6166
mp 310 6140 6167
intro 6168
intro 6169
gen 6170
gen 6171
gen 6172
mp 317 6127 6173
intro 6174
imp 272 599
imp 336 6176
spec 250 5 1003
spec 6177 1 6178
mp 287 1003 1003
intro 6180
intro 6181
mp 289 1003 6182
intro 6183
dne 6184
mp 284 1003 1003
intro 6186
intro 6187
mp 286 6185 6188
intro 6189
dne 6190
spec 283 5 6191
mp 255 1003 1003
intro 6193
intro 6194
mp 280 1003 6195
intro 6196
dne 6197
mp 255 6192 6198
mp 259 1003 1003
intro 6200
intro 6201
mp 277 6153 6202
intro 6203
dne 6204
mp 259 6199 6205
mp 233 6179 6206
mp 268 1003 1003
intro 6208
intro 6209
mp 289 1003 6210
intro 6211
dne 6212
mp 268 6160 6213
mp 286 6185 6143
intro 6215
dne 6216
mp 272 6214 6217
mp 247 6207 6218
intro 6219
intro 6220
gen 6221
gen 6222
gen 6223
gen 6224
mp 296 6175 6225
intro 6226
imp 451 86
imp 194 123
imp 336 6229
spec 236 5 1003
spec 6230 1 6231
mp 233 6232 1003
mp 194 6233 1003
mp 110 3094 6234
spec 236 1 1003
spec 235 5 6236
mp 247 6237 1003
mp 6228 6238 1003
mp 206 6235 6239
mp 106 1003 6240
intro 6241
subst 452 5 0 1003 2506
subst 106 0 5 6243 1003
intro 6244
= 48 17
imp 6246 86
all 6247
imp 6248 86
spec 242 5 1003
subst 272 1 0 1003 1003
mp 6249 6250 6251
mp 451 6245 6252
subst 867 1 5 6253 2044
mp 106 1003 6254
intro 6255
mp 194 6242 6256
intro 6257
dne 6258
mp 106 1003 6259
intro 6260
subst 599 0 1 3482 1003
intro 6262
spec 242 1 1003
subst 247 5 0 1003 1003
mp 241 6264 6265
mp 193 6263 6266
mp 106 1003 6267
intro 6268
mp 6228 6261 6269
intro 6270
dne 6271
intro 6272
intro 6273
gen 6274
gen 6275
mp 251 6227 6276
intro 6277
= 1 749
refl 48
law 6280
subst 6279 48 5 1003 6281
subst 599 48 0 2530 6282
mp 451 1003 6283
intro 6284
gen 6285
mp 240 1003 6286
intro 6287
dne 6288
intro 6289
gen 6290
mp 243 6278 6291
intro 6292
= 3944 17
imp 6294 86
all 6295
imp 6296 86
= 115 150
imp 6298 86
all 6299
imp 6300 86
= 130 148
imp 6302 86
all 6303
imp 6304 86
= 149 5
imp 6306 86
all 6307
imp 6308 86
imp 6309 3121
imp 6305 6310
imp 110 3355
imp 5835 6312
all 6313
spec 127 17 1003
spec 6314 67 6315
spec 6311 5 6316
= 130 496
imp 6318 86
all 6319
imp 6320 86
imp 222 6321
spec 228 17 1003
spec 6322 1 6323
mp 222 6324 4983
mp 6301 6317 6325
imp 3671 6309
spec 112 67 1003
spec 6327 5 6328
mp 230 6329 1003
mp 6297 6326 6330
intro 6331
= 150 324
subst 6333 1 0 1003 3691
subst 3671 1755 0 3696 6334
subst 599 67 0 6335 3692
mp 451 1003 6336
intro 6337
mp 194 6332 6338
mp 119 1003 6339
intro 6340
gen 6341
mp 232 1003 6342
intro 6343
dne 6344
intro 6345
intro 6346
gen 6347
gen 6348
mp 237 6293 6349
intro 6350
* 17 51
+ 6352 1
= 6353 66
imp 6354 86
all 6355
imp 6356 86
= 25 6352
imp 6358 86
all 6359
imp 6360 86
* 114 51
= 115 6362
imp 6363 86
all 6364
imp 6365 86
+ 6362 1
= 6367 5
imp 6368 86
all 6369
imp 6370 86
imp 6371 123
imp 6366 6372
* 5 51
spec 3291 6374 3292
spec 6373 56 6375
= 5 6374
spec 4951 6374 4952
= 1 6352
spec 53 5 1003
refl 6374
law 6381
subst 6379 6374 5 6380 6382
mp 6377 6378 6383
mp 6361 6376 6384
= 25 17
imp 6386 86
all 6387
imp 6388 86
= 6367 150
imp 6390 86
all 6391
imp 6392 86
imp 222 6393
imp 3347 6394
= 149 496
imp 6396 86
all 6397
imp 6398 86
imp 110 6399
imp 3351 6400
all 6401
= 4023 150
imp 6403 86
all 6404
imp 6405 86
imp 110 6406
imp 4371 6407
all 6408
all 6409
spec 159 5 1003
spec 6410 5 6411
spec 6402 51 6412
spec 6395 1 6413
spec 94 5 1003
mp 6389 6414 6415
mp 222 6416 1003
mp 6357 6385 6417
intro 6418
gen 6419
gen 6420
mp 229 6351 6421
intro 6422
spec 3138 1 3139
spec 3197 5 6424
imp 600 3125
imp 123 6426
spec 212 5 1003
spec 6427 1 6428
mp 110 6429 1003
mp 189 6430 1003
mp 188 6425 6431
mp 206 6432 1003
mp 3222 3223 6433
intro 6434
dne 6435
intro 6436
intro 6437
gen 6438
gen 6439
mp 217 6423 6440
intro 6441
mp 194 5682 1003
= 557 114
imp 6444 86
all 6445
imp 6446 86
spec 6445 1 1003
+ 556 5
= 6449 1
= 1 135
refl 137
law 6452
subst 6451 137 17 1003 6453
subst 428 17 137 6454 5081
= 6449 130
+ 51 2744
+ 114 195
+ 129 6
= 1 6459
= 6459 1
+ 114 218
+ 51 5
+ 129 6463
= 6464 1
+ 51 115
+ 51 3356
= 6467 218
spec 3038 1 3039
refl 6466
law 6470
subst 6468 115 2744 6469 6471
+ 129 218
+ 51 130
= 6473 6474
+ 260 8
+ 5 2687
= 6476 6477
all 6478
spec 34 114 1003
spec 6479 51 6480
spec 6475 1 6481
subst 6465 6466 6457 6472 6482
= 6459 130
= 6 1
+ 1 51
spec 15 1 1003
spec 14 51 6487
+ 5 51
= 1 6489
= 6489 1
s 1761
s 3585
= 6493 195
add0 1
law 6495
refl 6492
law 6497
subst 6494 1761 1 6496 6498
addS 1 0
law 6500
subst 6491 6492 195 6499 6501
refl 6486
law 6503
subst 6490 6486 195 6502 6504
subst 6485 6486 218 6488 6505
refl 6458
law 6507
subst 6484 195 218 6506 6508
subst 6461 6462 6457 6483 6509
subst 6460 6458 6457 6510 6508
+ 51 114
+ 6512 1
+ 51 129
+ 6514 5
= 6515 1
+ 6514 1
= 6517 6474
+ 6463 1
+ 51 8
= 6519 6520
all 6521
spec 23 51 1003
spec 6522 114 6523
spec 6518 1 6524
subst 6516 6466 6457 6472 6525
= 6449 13
= 556 1
+ 114 51
spec 3038 51 3039
+ 129 51
= 1 6531
= 6531 1
s 2537
s 3620
= 6535 195
refl 6534
law 6537
subst 6536 2537 114 2539 6538
addS 114 0
law 6540
subst 6533 6534 390 6539 6541
refl 6529
law 6543
subst 6532 6529 390 6542 6544
subst 6528 6529 6512 6530 6545
refl 578
law 6547
subst 6527 390 6512 6546 6548
subst 6450 6513 6457 6526 6549
subst 6450 6457 6458 6511 6550
subst 6456 195 5 5356 6551
subst 6450 137 17 6455 6552
mp 3192 6448 6553
intro 6554
mp 6447 1003 6555
intro 6556
gen 6557
mp 198 6443 6558
intro 6559
dne 6560
mp 3195 1003 6561
intro 6562
= 114 115
subst 6564 0 1 3482 3488
subst 3474 25 5 1003 6565
mp 37 1003 6566
intro 6567
dne 6568
mp 3195 1003 6569
intro 6570
mp 194 6563 6571
intro 6572
dne 6573
mp 3195 1003 6574
intro 6575
gen 6576
mp 109 1003 6577
intro 6578
dne 6579
intro 6580
intro 6581
gen 6582
gen 6583
mp 213 6442 6584
intro 6585
imp 188 86
= 8 170
imp 6588 86
all 6589
imp 6590 86
imp 6587 6591
all 6592
imp 208 6593
all 6594
imp 99 86
imp 6596 321
all 6597
ind 208
mp 99 1003 4978
intro 6600
dne 6601
intro 6602
gen 6603
mp 6598 6599 6604
= 25 390
imp 6606 86
all 6607
imp 6608 86
= 8 556
imp 6610 86
all 6611
imp 6612 86
spec 177 1 1003
spec 176 17 6614
imp 3121 86
imp 6616 4396
spec 6617 1 1003
imp 3121 4351
spec 177 17 1003
spec 6619 1 6620
mp 123 6621 1003
subst 3135 195 5 5356 6622
mp 3195 1003 6623
intro 6624
mp 3258 6618 6625
mp 3090 6615 6626
subst 6613 195 5 5356 6627
mp 6609 1003 6628
intro 6629
gen 6630
mp 198 6443 6631
intro 6632
dne 6633
mp 6591 1003 6634
intro 6635
= 8 390
imp 6637 86
all 6638
imp 6639 86
spec 99 6 1003
subst 6640 0 1 3482 6641
mp 6591 1003 6642
intro 6643
mp 194 6636 6644
intro 6645
dne 6646
intro 6647
gen 6648
intro 6649
gen 6650
mp 6595 6605 6651
mp 209 6586 6652
intro 6653
= 195 0
imp 6655 86
= 6 195
imp 6657 86
all 6658
imp 6659 86
imp 6656 6660
imp 200 6661
all 6662
imp 1692 86
= 0 195
imp 6665 86
all 6666
imp 6667 86
imp 6664 6668
ind 200
mp 1692 1003 1747
intro 6671
dne 6672
intro 6673
mp 6669 6670 6674
= 195 195
spec 6658 1 1003
refl 195
law 6678
mp 6676 6677 6679
intro 6680
intro 6681
intro 6682
gen 6683
mp 6663 6675 6684
mp 201 6654 6685
intro 6686
mp 188 6425 1003
spec 112 1 1003
spec 111 5 6689
mp 867 6690 2507
mp 206 6688 6691
mp 3222 3223 6692
intro 6693
intro 6694
gen 6695
gen 6696
mp 192 6687 6697
intro 6698
nz 1
law 6700
+ 5 195
= 6702 3585
+ 1 6
= 6704 1761
= 6 0
imp 6705 6706
+ 1 170
= 6708 13
= 170 5
imp 6709 6710
all 6711
spec 46 195 1003
spec 6712 0 6713
spec 6707 5 6714
+ 17 6
= 6716 1
+ 170 5
= 6718 1
subst 6719 5 3585 3591 1003
+ 51 13
= 1 6718
+ 51 17
+ 6723 5
= 6724 1
+ 51 18
= 6726 218
refl 6520
law 6728
subst 6727 8 13 5254 6729
+ 6723 1
+ 51 25
= 6731 6732
spec 6522 5 6523
spec 6733 1 6734
subst 6725 6520 6721 6730 6735
= 6718 13
spec 3143 51 4094
+ 17 51
= 1 6739
= 6739 1
s 2526
= 6742 195
refl 6493
law 6744
subst 6743 3585 5 3588 6745
addS 5 0
law 6747
subst 6741 6493 6 6746 6748
refl 6489
law 6750
subst 6740 6489 6 6749 6751
subst 5563 6489 6463 6738 6752
refl 7
law 6754
subst 6737 6 6463 6753 6755
subst 6719 6519 6721 6736 6756
subst 6722 7 6721 6757 6755
+ 5 218
+ 17 6463
= 6760 1
+ 17 218
= 6762 6732
+ 114 8
+ 5 115
= 6764 6765
all 6766
spec 34 5 1003
spec 6767 51 6768
spec 6763 1 6769
subst 6761 6520 6721 6730 6770
= 6716 25
refl 6702
law 6773
subst 6772 195 218 6506 6774
subst 6717 6759 6721 6771 6775
subst 6717 6721 7 6758 6776
subst 6717 7 3585 6720 6777
mp 6703 6715 6778
mp 6655 6701 6779
mp 86 1003 6780
intro 6781
gen 6782
mp 181 1003 6783
intro 6784
dne 6785
intro 6786
gen 6787
mp 184 6699 6788
intro 6789
spec 4385 1 1003
+ 390 5
= 6792 195
subst 452 5 25 3460 2506
= 6792 1
+ 51 42
s 25
s 137
= 1 6798
= 6798 1
+ 42 51
+ 697 51
= 6802 1
+ 1 6723
= 6759 6520
spec 34 1 1003
spec 33 51 6806
spec 6805 17 6807
+ 1 6739
+ 5 6529
= 6810 8
spec 2745 51 2746
refl 6809
law 6813
subst 6811 6739 6723 6812 6814
= 3224 6765
spec 23 1 1003
spec 22 17 6817
spec 6816 51 6818
subst 6803 6809 6804 6815 6819
subst 6803 6804 6796 6808 6820
s 42
= 1 6802
+ 42 0
s 6824
+ 697 0
s 6826
= 6827 195
add0 42
law 6829
refl 6825
law 6831
subst 6828 6824 42 6830 6832
addS 42 0
law 6834
subst 6803 6825 6822 6833 6835
refl 6801
law 6837
subst 6823 6801 6822 6836 6838
= 6798 195
refl 6797
law 6841
subst 6840 25 42 2747 6842
subst 6800 6822 6801 6839 6843
subst 6800 6801 6796 6821 6844
subst 6799 6797 6796 6845 6842
+ 6512 5
= 6847 1
+ 51 137
= 6849 218
refl 6732
law 6851
subst 6850 25 42 2747 6852
= 6513 6466
spec 6522 17 6523
spec 6854 1 6855
subst 6848 6732 6796 6853 6856
= 6792 13
= 390 1
= 1 6529
= 6529 1
= 6534 195
refl 6742
law 6863
subst 6862 2526 17 2528 6864
addS 17 0
law 6866
subst 6861 6742 170 6865 6867
refl 6739
law 6869
subst 6860 6739 170 6868 6870
subst 6859 6739 6723 6812 6871
refl 171
law 6873
subst 6858 170 6723 6872 6874
subst 6795 6731 6796 6857 6875
subst 6795 6796 6797 6846 6876
subst 6793 25 5 6794 6877
mp 172 6791 6878
intro 6879
mp 4387 1003 6880
intro 6881
gen 6882
mp 109 1003 6883
intro 6884
dne 6885
intro 6886
gen 6887
gen 6888
mp 178 6790 6889
intro 6890
spec 132 1 1003
+ 115 5
= 6893 18
= 3786 115
= 3356 114
imp 6895 6896
= 3368 8
= 3367 5
imp 6898 6899
all 6900
spec 40 115 1003
spec 6901 17 6902
spec 6897 5 6903
+ 3356 17
= 6905 1
+ 1 697
+ 135 5
= 1 6908
= 6908 1
+ 636 5
= 6911 1
+ 5 2744
spec 6767 1 6768
spec 32 114 6914
+ 17 3356
= 6916 25
refl 6765
law 6918
subst 6917 115 2744 6469 6919
+ 17 130
= 3233 6921
= 161 6764
all 6923
spec 23 5 1003
spec 6924 114 6925
spec 6922 1 6926
subst 6912 6765 6913 6920 6927
subst 6912 6913 6907 6915 6928
= 6908 13
refl 161
law 6931
subst 6930 137 697 3040 6932
subst 6910 3224 6907 6929 6933
subst 6909 161 6907 6934 6932
+ 2744 5
+ 3095 17
= 6937 1
+ 1 137
+ 5 135
= 6940 8
refl 6939
law 6942
subst 6941 137 697 3040 6943
+ 3095 1
= 6945 3769
spec 22 114 6817
spec 6946 5 6947
subst 6938 6939 6907 6944 6948
= 6905 42
refl 6893
law 6951
subst 6950 115 2744 6469 6952
subst 6906 6936 6907 6949 6953
subst 6906 6907 161 6935 6954
subst 6906 161 18 1003 6955
mp 6894 6904 6956
mp 116 6892 6957
intro 6958
mp 134 1003 6959
intro 6960
gen 6961
mp 164 1003 6962
intro 6963
dne 6964
intro 6965
gen 6966
gen 6967
gen 6968
mp 169 6891 6969
intro 6970
+ 5690 1
= 6972 148
imp 6973 86
all 6974
imp 6975 86
+ 5700 1
= 6977 5690
imp 6978 86
all 6979
imp 6980 86
* 5 114
+ 6982 498
+ 5690 6983
= 6984 148
spec 6979 6983 1003
* 17 129
+ 6987 61
+ 5700 6988
= 6989 3679
= 1 3381
refl 3369
law 6992
subst 6991 3369 129 1003 6993
subst 1221 129 3369 6994 4514
* 3381 5
+ 6987 6996
+ 5700 6997
* 3381 1
= 6998 6999
= 1 3356
refl 115
law 7002
subst 7001 115 17 1003 7003
subst 428 17 115 7004 5081
= 6998 1
* 114 260
+ 6982 7007
+ 3753 7008
+ 61 7009
* 3369 115
* 3381 3356
= 1 7012
= 7012 1
* 3102 2744
+ 17 361
* 7016 3095
= 7017 1
+ 61 6982
+ 3753 7007
+ 7019 7020
+ 5760 6987
* 129 361
+ 3759 7023
+ 7022 7024
= 7025 1
+ 6982 7020
+ 61 7027
+ 6987 7024
+ 5760 7029
+ 5760 1
= 7030 7031
+ 6987 3764
+ 6987 1
+ 3759 7034
= 7033 7035
+ 7007 8
+ 7007 1
+ 5 7038
= 7037 7039
all 7040
spec 34 6982 1003
spec 7041 3753 7042
spec 7036 7007 7043
refl 7028
law 7045
subst 7032 7027 7009 7044 7046
+ 7022 1
+ 5760 7034
= 7048 7049
* 17 114
+ 7051 5
+ 7052 1
+ 7051 8
= 7053 7054
all 7055
spec 23 61 1003
spec 7056 6982 7057
spec 7050 7020 7058
subst 7026 7028 7010 7047 7059
* 5 2744
* 260 2744
+ 7061 7062
* 17 3095
* 361 3095
+ 7064 7065
= 7066 1
+ 7019 7062
+ 7022 7065
= 7069 7048
= 7065 1
+ 350 5690
+ 802 5700
= 7073 1
+ 3753 5690
+ 3759 5700
= 7076 3764
spec 3796 114 3797
refl 7075
law 7079
subst 7077 5690 7007 7078 7080
+ 1 5700
= 7073 7082
refl 7072
law 7084
subst 7083 350 3753 3798 7085
subst 7074 7075 7020 7081 7086
* 361 8
+ 802 804
= 7088 7089
spec 6072 1 6073
spec 7090 114 7091
subst 7071 7072 7020 7087 7092
refl 7068
law 7094
subst 7070 7062 7020 7093 7095
+ 1 7065
= 7066 7097
= 7064 1
+ 56 6982
+ 66 6987
+ 1 6987
= 7101 7102
= 67 3672
spec 63 5 1003
spec 7104 1 7105
refl 7100
law 7107
subst 7103 56 61 7106 7108
* 114 8
+ 150 324
= 7110 7111
all 7112
spec 71 5 1003
spec 7113 1 7114
spec 69 114 7115
subst 7099 7100 7019 7109 7116
refl 7063
law 7118
subst 7098 7061 7019 7117 7119
subst 7067 7068 7021 7096 7120
* 7016 1
+ 67 804
= 7122 7123
* 137 1
+ 324 56
= 7125 7126
all 7127
spec 77 5 1003
spec 7128 260 7129
spec 7124 2744 7130
subst 7018 7063 7021 7121 7131
subst 7018 7021 7010 7060 7132
* 3102 115
* 7016 3356
= 7135 7122
refl 7134
law 7137
subst 7136 115 2744 6469 7138
* 1 3356
= 7012 7140
spec 2817 5 2818
refl 7011
law 7143
subst 7141 3369 3102 7142 7144
subst 7014 7134 7015 7139 7145
subst 7014 7015 7010 7133 7146
subst 7013 7011 7010 7147 7144
+ 3753 6982
+ 61 7149
+ 7007 7150
+ 3759 6987
+ 5760 7152
+ 7023 7153
= 7154 1
+ 7007 7149
+ 61 7156
+ 7023 7152
+ 5760 7158
= 7159 7031
= 7158 1
+ 7007 6982
+ 3753 7162
+ 7023 6987
+ 3759 7164
= 7165 3764
+ 7023 1
+ 1 7023
= 7167 7168
spec 15 7007 1003
spec 7169 6982 7170
refl 7163
law 7172
subst 7166 7162 7008 7171 7173
+ 7023 3764
+ 3759 7167
= 7175 7176
* 260 893
+ 7178 8
+ 7178 1
+ 5 7180
= 7179 7181
all 7182
spec 34 7007 1003
spec 7183 3753 7184
spec 7177 6982 7185
subst 7161 7163 7009 7174 7186
refl 7157
law 7188
subst 7160 7156 7009 7187 7189
+ 7023 7031
+ 5760 7167
= 7191 7192
spec 7183 61 7184
spec 7193 7149 7194
subst 7155 7157 7010 7190 7195
* 3369 1
+ 6982 7197
+ 7007 7198
+ 7023 6997
= 7200 7167
= 6997 1
+ 61 3753
+ 6982 7203
+ 5760 3759
+ 6987 7205
= 7206 1
+ 6982 3753
+ 61 7208
+ 6987 3759
+ 5760 7210
= 7211 7031
= 7034 7102
spec 15 6982 1003
spec 7213 3753 7214
refl 7209
law 7216
subst 7212 7208 7149 7215 7217
+ 6987 7031
= 7219 7049
spec 7041 61 7042
spec 7220 3753 7221
subst 7207 7209 7150 7218 7222
= 6997 7034
= 6996 1
* 3102 1
* 7016 5
= 7227 1
+ 56 350
+ 66 802
= 7230 1
+ 61 350
+ 5760 802
= 7233 7031
refl 7232
law 7235
subst 7234 350 3753 3798 7236
= 7230 6041
refl 7229
law 7239
subst 7238 56 61 7106 7240
subst 7231 7232 7203 7237 7241
spec 7124 1 7130
subst 7228 7229 7203 7242 7243
= 6996 61
refl 7197
law 7246
subst 7245 3369 3102 7142 7247
subst 7225 7226 7203 7244 7248
refl 7198
law 7250
subst 7224 7197 7203 7249 7251
subst 7202 7204 7150 7223 7252
refl 7199
law 7254
subst 7201 7198 7150 7253 7255
+ 1 6997
= 6998 7257
+ 5690 7198
refl 7259
law 7260
subst 7258 5690 7007 7078 7261
subst 7006 7199 7151 7256 7262
subst 7006 7151 7010 7196 7263
subst 7006 7010 7011 7148 7264
subst 7000 115 17 7005 7265
subst 6990 3369 129 6995 7266
mp 6985 6986 7267
intro 7268
mp 6981 1003 7269
intro 7270
gen 7271
mp 118 1003 7272
intro 7273
dne 7274
mp 6976 1003 7275
intro 7276
gen 7277
mp 133 1003 7278
intro 7279
dne 7280
intro 7281
intro 7282
gen 7283
gen 7284
gen 7285
gen 7286
mp 160 6971 7287
intro 7288
+ 260 114
+ 7290 1
= 7291 135
imp 7292 86
all 7293
imp 7294 86
+ 361 129
+ 7296 1
= 7297 7290
imp 7298 86
all 7299
imp 7300 86
+ 7290 8
= 7302 135
spec 7299 8 1003
+ 7296 18
= 7305 2744
= 7305 3382
= 7305 1
+ 5 3717
+ 1 7309
+ 3369 115
+ 3381 3356
= 1 7312
= 7312 1
+ 3102 2744
+ 7016 3095
= 7316 1
+ 1 3717
+ 5 7318
spec 32 3717 6914
+ 260 2744
+ 5 7321
+ 361 3095
+ 17 7323
= 7324 25
= 7323 1
+ 1 7290
+ 5 7296
= 7328 8
spec 2817 114 2818
refl 7327
law 7331
subst 7329 7290 3717 7330 7332
+ 893 8
+ 5 2947
= 7334 7335
all 7336
spec 34 260 1003
spec 7337 1 7338
spec 2701 114 7339
subst 7326 7327 7318 7333 7340
refl 7322
law 7342
subst 7325 7321 7318 7341 7343
+ 7016 1
+ 17 2699
= 7345 7346
spec 6924 260 6925
spec 7347 2744 7348
subst 7317 7322 7319 7344 7349
subst 7317 7319 7310 7320 7350
+ 3102 115
+ 7016 3356
= 7353 7345
refl 7352
law 7355
subst 7354 115 2744 6469 7356
+ 1 3356
= 7312 7358
refl 7311
law 7360
subst 7359 3369 3102 7142 7361
subst 7314 7352 7315 7357 7362
subst 7314 7315 7310 7351 7363
subst 7313 7311 7310 7364 7361
+ 3717 13
+ 3727 3191
= 7367 1
+ 1 3102
+ 114 7369
+ 5 7016
+ 129 7371
= 7372 1
+ 114 3102
+ 1 7374
+ 129 7016
+ 5 7376
= 7377 8
+ 129 25
= 7379 6921
spec 6479 5 6480
spec 7380 260 7381
refl 7375
law 7383
subst 7378 7374 7309 7382 7384
spec 6479 1 6480
spec 3770 3102 7386
subst 7373 7375 7310 7385 7387
+ 260 13
+ 114 7389
+ 361 3191
+ 129 7391
= 7392 130
= 7391 1
+ 1 3369
+ 5 3381
= 7396 8
refl 7395
law 7398
subst 7397 3369 3102 7142 7399
spec 2701 5 7339
subst 7394 7395 7369 7400 7401
refl 7390
law 7403
subst 7393 7389 7369 7402 7404
+ 3727 1
+ 129 2699
= 7406 7407
= 5827 6476
all 7409
spec 23 114 1003
spec 7410 260 7411
spec 7408 13 7412
subst 7368 7390 7370 7405 7413
subst 7368 7370 7310 7388 7414
+ 3717 8
+ 3727 18
= 7417 7406
refl 7416
law 7419
subst 7418 8 13 5254 7420
+ 1 18
= 7305 7422
refl 7302
law 7424
subst 7423 7290 3717 7330 7425
subst 7308 7416 7366 7421 7426
subst 7308 7366 7310 7415 7427
subst 7308 7310 7311 7365 7428
subst 7307 115 17 7005 7429
subst 7306 3369 129 6995 7430
mp 7303 7304 7431
intro 7432
mp 7301 1003 7433
intro 7434
gen 7435
mp 118 1003 7436
intro 7437
dne 7438
mp 7295 1003 7439
intro 7440
gen 7441
mp 133 1003 7442
intro 7443
dne 7444
intro 7445
intro 7446
gen 7447
gen 7448
gen 7449
gen 7450
mp 147 7289 7451
intro 7452
= 3768 17
spec 4369 8 1003
+ 260 18
= 7456 1
= 7456 13
= 1 3367
refl 3356
law 7460
subst 7459 3356 114 1003 7461
refl 114
law 7463
subst 1164 114 3356 7462 7464
+ 1 3095
+ 3367 5
= 1 7467
= 7467 1
+ 3245 5
= 7470 1
+ 5 3037
spec 32 129 6914
+ 17 3369
= 7474 25
spec 2689 1 2690
refl 3769
law 7477
subst 7475 130 3037 7476 7478
+ 17 2687
= 3246 7480
spec 6924 129 6925
spec 7481 1 7482
subst 7471 3769 7472 7479 7483
subst 7471 7472 7466 7473 7484
= 7467 13
spec 2689 5 2690
refl 3786
law 7488
subst 7486 3356 3095 7487 7489
subst 7469 6945 7466 7485 7490
subst 7468 3786 7466 7491 7489
+ 129 13
+ 260 3191
= 7494 1
+ 5 3367
= 7496 8
refl 7358
law 7498
subst 7497 3356 3095 7487 7499
spec 2702 1 2703
spec 6478 5 7501
subst 7495 7358 7466 7500 7502
= 7456 2687
refl 3768
law 7505
subst 7504 8 13 5254 7506
subst 7457 7493 7466 7503 7507
subst 7457 7466 3786 7492 7508
subst 7458 3356 114 7465 7509
subst 7457 115 17 7005 7510
mp 7454 7455 7511
intro 7512
mp 4371 1003 7513
intro 7514
gen 7515
mp 118 1003 7516
intro 7517
dne 7518
mp 3288 1003 7519
intro 7520
gen 7521
mp 118 1003 7522
intro 7523
dne 7524
intro 7525
intro 7526
gen 7527
gen 7528
gen 7529
mp 128 7453 7530
intro 7531
= 3585 1
spec 108 0 1003
= 2526 1
subst 7535 5 1 1003 3588
mp 7533 7534 7536
intro 7537
intro 7538
gen 7539
gen 7540
mp 113 7532 7541
intro 7542
= 6486 195
spec 102 51 1003
= 1 6
subst 7546 195 218 6506 6679
subst 6491 218 195 7547 6488
mp 7544 7545 7548
intro 7549
gen 7550
mp 105 7543 7551
intro 7552
spec 97 1 1003
mp 3 7554 4164
intro 7555
gen 7556
mp 100 7553 7557
intro 7558
= 1761 1
spec 92 0 1003
mp 7560 7561 6496
intro 7562
gen 7563
mp 95 7559 7564
intro 7565
* 1 0
= 7567 0
spec 87 0 1003
mul0 1
law 7570
mp 7568 7569 7571
intro 7572
gen 7573
mp 90 7566 7574
intro 7575
* 66 195
* 5 195
* 17 7578
= 7577 7579
imp 81 7580
all 7581
* 56 0
* 5 7567
= 7583 7584
ind 81
* 66 0
= 7587 1
= 1755 67
= 1 1751
refl 7567
law 7591
subst 7590 7567 0 7571 7592
refl 1751
law 7594
subst 7589 0 7567 7593 7595
= 1 1755
subst 7597 1751 0 1764 7595
subst 1971 1751 7584 7596 7598
mul0 56
law 7600
subst 7588 0 7584 7599 7601
mp 7585 7586 7602
* 525 6
= 7604 1
+ 79 66
* 525 5
+ 7607 525
= 7608 1
+ 80 66
* 114 66
+ 7611 525
= 7612 1
+ 56 5
* 17 7614
+ 66 17
* 114 7616
= 7617 324
* 17 6
= 1 7619
mulS 5 1
law 7621
refl 7578
law 7623
subst 7620 7578 7614 7622 7624
refl 7615
law 7626
subst 7618 7614 7578 7625 7627
= 1 7617
* 114 413
+ 7611 324
= 7630 7631
* 129 8
+ 496 498
= 7633 7634
all 7635
spec 71 17 1003
spec 7636 56 7637
spec 7632 5 7638
subst 7629 7615 7610 7639 7627
subst 7613 7615 7579 7628 7640
+ 1 525
= 7608 7642
refl 7606
law 7644
subst 7643 79 80 1003 7645
subst 7609 7610 7579 7641 7646
mulS 66 1
law 7648
subst 7605 7606 7579 7647 7649
intro 7650
gen 7651
mp 7582 7603 7652
gen 7653
gen 7654
mp 84 7576 7655
intro 7656
* 670 5
= 7658 1
* 1 18
* 5 670
= 7661 1
+ 3672 61
+ 6982 5760
= 7664 1
+ 67 61
+ 150 5760
= 7667 3944
spec 63 1 1003
spec 62 5 7669
refl 7666
law 7671
subst 7668 61 56 7670 7672
+ 1 5760
= 7664 7674
spec 62 17 7669
refl 7663
law 7677
subst 7675 3672 67 7676 7678
subst 7665 7666 74 7673 7679
* 5 115
+ 6982 56
= 7681 7682
spec 71 1 1003
spec 70 17 7684
spec 7683 5 7685
subst 7662 7663 74 7680 7686
* 670 1
* 1 670
= 7688 7689
spec 63 18 1003
spec 7690 1 7691
subst 7659 7660 74 7687 7692
gen 7693
gen 7694
gen 7695
mp 78 7657 7696
intro 7697
* 17 6702
* 17 195
+ 66 7700
= 7699 7701
imp 69 7702
all 7703
* 5 1761
+ 56 1751
= 7705 7706
ind 69
* 17 3585
= 7709 1
= 66 1
+ 56 0
+ 66 0
= 7713 413
refl 7712
law 7715
subst 7714 0 1751 7598 7716
= 1 7713
add0 56
law 7719
subst 7718 7712 56 7720 7716
subst 7711 7712 7706 7717 7721
= 7709 67
refl 7705
law 7724
subst 7723 1761 1 6496 7725
subst 7710 56 7706 7722 7726
mp 7707 7708 7727
* 114 6716
= 7729 1
* 17 9
s 18
* 114 7732
= 7733 1
+ 65 17
* 114 18
+ 7736 114
= 7737 1
+ 68 17
+ 525 150
+ 7740 114
= 7741 1
+ 67 17
+ 66 7743
+ 150 114
+ 525 7745
= 7746 526
* 114 6
= 1 7748
mulS 17 1
law 7750
refl 7700
law 7752
subst 7749 7700 7743 7751 7753
refl 7744
law 7755
subst 7747 7743 7700 7754 7756
+ 7740 1
+ 525 3944
= 7758 7759
+ 4210 1
+ 583 8
= 7761 7762
all 7763
spec 23 66 1003
spec 7764 67 7765
spec 7760 17 7766
subst 7742 7744 7701 7757 7767
= 7737 2744
refl 7735
law 7770
subst 7769 65 68 1003 7771
subst 7738 7739 7701 7768 7772
mulS 17 8
law 7774
subst 7734 7735 7701 7773 7775
= 7729 324
addS 5 1
law 7778
refl 7699
law 7780
subst 7777 6702 9 7779 7781
subst 7730 7731 7701 7776 7782
intro 7783
gen 7784
mp 7704 7728 7785
gen 7786
gen 7787
mp 72 7698 7788
intro 7789
* 195 5
= 7578 7791
imp 62 7792
all 7793
= 7567 48
ind 62
= 1751 1
subst 6279 48 0 2530 6281
subst 7797 0 48 7798 7571
mp 7795 7796 7799
= 7619 1
= 7616 1
+ 61 5
* 6 17
= 1 7804
spec 59 1 1003
spec 58 5 7806
refl 7791
law 7808
subst 7805 7791 7803 7807 7809
= 7616 42
refl 7614
law 7812
subst 7811 56 61 1003 7813
subst 7802 7803 7791 7810 7814
subst 7801 7614 7791 7815 7622
intro 7816
gen 7817
mp 7794 7800 7818
gen 7819
mp 64 7790 7820
intro 7821
* 6 195
+ 7578 195
= 7823 7824
imp 58 7825
all 7826
+ 7567 0
= 5494 7828
ind 58
= 5498 1
= 1 1752
add0 7567
law 7833
refl 7828
law 7835
subst 7832 7828 7567 7834 7836
subst 1971 7567 7828 7837 7593
subst 7831 0 7828 7838 5502
mp 7829 7830 7839
* 170 6
= 7841 1
+ 4404 170
= 7843 1
+ 57 6
+ 66 5
+ 7846 170
= 7847 1
+ 57 5
s 7849
+ 7846 17
s 7851
= 7852 1
+ 7614 1
s 7854
+ 7616 5
s 7856
= 7857 1
+ 7614 195
+ 7616 6
= 7860 6704
refl 7859
law 7862
subst 7861 7614 7578 7625 7863
= 1 7860
addS 7614 1
law 7866
subst 7865 7859 7855 7867 7863
subst 7858 7859 7824 7864 7868
= 7852 195
+ 7846 1
+ 413 5
= 7871 7872
+ 4162 1
+ 526 5
= 7874 7875
all 7876
spec 29 56 1003
spec 7877 1 7878
spec 7873 5 7879
refl 7850
law 7881
subst 7870 7849 7854 7880 7882
subst 7853 7855 7824 7869 7883
addS 57 5
law 7885
subst 7848 7850 7824 7884 7886
= 7843 6708
subst 7888 55 57 1003 5633
subst 7844 7845 7824 7887 7889
mulS 6 1
law 7891
subst 7842 5631 7824 7890 7892
intro 7893
gen 7894
mp 7827 7840 7895
gen 7896
mp 60 7822 7897
intro 7898
= 6374 1
+ 7567 1
+ 1751 5
= 7902 1
= 7902 13
refl 7901
law 7905
subst 7904 7567 0 7571 7906
subst 7903 2 1 4164 7907
mulS 1 0
law 7909
subst 7900 7901 1 7908 7910
gen 7911
mp 54 7899 7912
intro 7913
* 0 195
= 7915 0
imp 49 7916
all 7917
* 0 0
= 7919 0
ind 49
mul0 0
law 7922
mp 7920 7921 7923
* 0 6
= 7925 1
+ 48 0
+ 749 0
= 7928 1
add0 48
law 7930
subst 7929 48 0 1003 7931
mulS 0 1
law 7933
subst 7926 7927 0 7932 7934
intro 7935
gen 7936
mp 7918 7924 7937
mp 50 7914 7938
intro 7939
= 115 25
imp 7941 1792
= 130 8
imp 7943 1867
all 7944
spec 40 17 1003
spec 7945 5 7946
spec 7942 1 7947
= 697 1
spec 14 5 6487
subst 7949 13 8 7950 1003
subst 3467 42 8 7951 2747
mp 36 7948 7952
intro 7953
gen 7954
gen 7955
gen 7956
mp 47 7940 7957
intro 7958
+ 17 195
= 7960 6702
imp 7961 37
imp 38 7962
all 7963
= 3585 1761
imp 7965 106
ind 38
subst 7535 1761 1 6496 1003
subst 599 3585 1 7968 3591
intro 7969
mp 7966 7967 7970
= 6797 9
inj 25 8
law 7973
+ 114 6
= 7975 1
subst 7976 6702 9 7779 1003
= 1 7975
addS 17 1
law 7979
refl 7960
law 7981
subst 7978 7960 6797 7980 7982
subst 6800 7960 9 7977 7983
mp 7972 7974 7984
mp 36 1003 7985
intro 7986
intro 7987
gen 7988
mp 7964 7971 7989
gen 7990
gen 7991
mp 41 7959 7992
intro 7993
+ 114 18
= 7995 1
+ 670 5
= 7997 1
+ 3191 1
+ 17 115
= 687 8000
spec 6924 17 6925
spec 8001 1 8002
= 7997 13
refl 19
law 8005
subst 8004 18 3191 3205 8006
subst 7998 7999 31 8003 8007
= 1 7997
+ 670 1
+ 114 25
= 8010 8011
spec 3788 5 3789
spec 8012 1 8013
subst 8009 19 20 8014 8006
subst 7996 19 31 8008 8015
gen 8016
gen 8017
gen 8018
mp 35 7994 8019
intro 8020
+ 17 13
+ 137 17
= 1 8023
spec 3788 1 3789
spec 6923 5 8025
refl 26
law 8027
subst 8024 26 8022 8026 8028
= 7995 115
refl 20
law 8031
subst 8030 8 13 5254 8032
subst 7996 8022 26 8029 8033
subst 7998 20 26 8034 8014
gen 8035
gen 8036
gen 8037
mp 30 8021 8038
intro 8039
+ 18 195
+ 17 6702
= 8041 8042
imp 21 8043
all 8044
+ 8 0
+ 5 1761
= 8046 8047
ind 21
+ 18 0
= 8050 1
= 18 25
= 1 3585
refl 1761
law 8054
subst 8053 1761 1 6496 8055
subst 8052 1 1761 8056 3593
add0 8
law 8058
subst 8051 8 8047 8057 8059
mp 8048 8049 8060
+ 670 6
= 8062 1
s 19
s 7997
= 8065 1
s 20
s 7995
= 8068 1
+ 17 9
+ 114 7732
= 8071 115
= 1 6716
subst 8073 6702 9 7779 6774
refl 8070
law 8075
subst 8072 9 6702 8074 8076
= 1 8071
addS 17 8
law 8079
subst 8078 8070 8067 8080 8076
subst 8069 8070 8042 8077 8081
= 8065 195
refl 8064
law 8084
subst 8083 19 20 1003 8085
subst 8066 8067 8042 8082 8086
addS 18 1
law 8088
subst 8063 8064 8042 8087 8089
intro 8090
gen 8091
mp 8045 8061 8092
gen 8093
gen 8094
mp 24 8040 8095
intro 8096
+ 195 5
= 6702 8098
imp 14 8099
all 8100
= 1761 2
ind 14
= 1 5817
refl 2
law 8105
subst 8104 2 1 4164 8106
subst 7533 1 2 8107 6496
mp 8102 8103 8108
= 7732 1
s 13
+ 6 17
= 1 8112
spec 11 1 1003
spec 10 5 8114
refl 8098
law 8116
subst 8113 8098 8111 8115 8117
= 7732 195
refl 9
law 8120
subst 8119 8 13 1003 8121
subst 8110 8111 8098 8118 8122
subst 6717 9 8098 8123 7779
intro 8124
gen 8125
mp 8101 8109 8126
gen 8127
mp 16 8097 8128
intro 8129
+ 6 195
s 6702
= 8131 8132
imp 10 8133
all 8134
+ 195 0
= 8136 6492
ind 10
+ 6 0
= 8139 1
subst 6657 1 1761 8056 6679
add0 195
law 8142
subst 8140 195 6492 8141 8143
mp 8137 8138 8144
+ 170 6
= 8146 1
s 7
s 6718
= 8149 1
s 9
s 7732
= 8152 195
refl 8151
law 8154
subst 8153 9 6702 8074 8155
= 8149 195
refl 8148
law 8158
subst 8157 7 9 1003 8159
subst 8150 8151 8132 8156 8160
addS 6 1
law 8162
subst 8147 8148 8132 8161 8163
intro 8164
gen 8165
mp 8135 8145 8166
gen 8167
mp 12 8130 8168
intro 8169
+ 0 195
= 8171 195
imp 3 8172
all 8173
= 1758 0
ind 3
mp 8175 8176 1760
+ 0 6
= 8178 1
s 2
s 5817
= 8181 195
refl 8180
law 8183
subst 8182 2 1 1003 8184
addS 0 1
law 8186
subst 8179 8180 195 8185 8187
intro 8188
gen 8189
mp 8174 8177 8190
mp 4 8170 8191"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 5 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((((n0 = 0) → (n5 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n5 = 0))) → ((∀ n5 : Nat, (((((n0 = 0) → (n5 = n2)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n5 = 0))) → (((n1 * n3) = ((n2 * n4) + n0)) → (∀ n5 : Nat, (((((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (n5 = n0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((((n0 = 0) → (n5 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = n1))))) → (n5 = 0))) → ((∀ n5 : Nat, ((((n0 = 0) → (n5 = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = n2))))) → (n5 = 0))) → (((n1 * n3) = ((n2 * n4) + n0)) → (∀ n5 : Nat, (((∃ n6 : Nat, ((n5 * n6) = n1)) ∧ ((∃ n6 : Nat, ((n5 * n6) = n2)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → ((∃ n7 : Nat, ((n6 * n7) = n2)) → (∃ n7 : Nat, ((n6 * n7) = n5))))))) → (n5 = n0))))))))))) :=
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
