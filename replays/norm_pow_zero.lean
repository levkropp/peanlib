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
= 24 0
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n6
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
s 31
+ 72 3
= 73 7
imp 74 9
all 75
imp 76 9
+ 14 31
= 13 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 77 83
imp 84 9
imp 85 9
imp 71 86
imp 87 9
imp 88 9
imp 22 89
imp 90 9
imp 91 9
all 92
imp 93 9
imp 94 9
all 95
imp 96 9
= 3 1
imp 97 98
all 99
all 100"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
s 51
+ 324 1
* 51 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 51
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
= 155 0
imp 341 89
all 342
imp 343 89
v n6
* 5 345
s 346
+ 347 1
s 154
* 349 107
s 350
= 348 351
imp 352 89
all 353
imp 354 89
* 1 351
+ 356 346
= 122 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 355 362
imp 363 89
imp 275 364
imp 344 365
all 366
all 367
+ 229 1
= 369 327
imp 370 89
all 371
imp 372 89
+ 332 107
= 17 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 373 379
imp 380 89
imp 381 89
imp 368 382
imp 383 89
imp 384 89
imp 340 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
= 1 51
imp 393 394
all 395
all 396
v n7
* 5 398
s 399
+ 400 1
= 401 351
imp 402 89
all 403
imp 404 89
+ 356 399
= 122 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 275 413
imp 344 414
all 415
all 416
imp 417 382
imp 418 89
imp 419 89
imp 340 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
imp 428 394
hyp
spec 396 5 430
spec 429 1 431
mp 393 432 430
intro 433
gen 434
gen 435
intro 436
= 5 51
= 17 51
* 51 17
s 440
= 207 441
imp 442 89
all 443
imp 444 89
* 1 441
+ 446 122
= 107 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
= 7 441
imp 455 89
all 456
imp 457 89
+ 446 5
= 107 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 458 464
imp 465 89
= 107 1
imp 466 467
imp 454 468
* 51 107
s 470
= 155 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 17
= 122 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
= 7 471
imp 485 89
all 486
imp 487 89
+ 476 5
= 122 489
imp 490 89
all 491
imp 492 89
imp 493 89
imp 488 494
imp 495 89
imp 496 99
imp 484 497
all 498
= 345 297
imp 500 89
all 501
imp 502 89
imp 503 89
imp 295 504
imp 505 89
= 345 309
imp 507 89
all 508
imp 509 89
imp 510 89
imp 308 511
imp 512 89
imp 513 99
imp 506 514
all 515
all 516
all 517
spec 322 5 430
spec 518 1 519
spec 320 0 520
spec 499 17 521
spec 469 51 522
mp 381 523 430
mp 340 524 430
intro 525
mp 381 430 430
intro 527
intro 528
mp 383 430 529
intro 530
dne 531
mp 381 526 532
intro 533
mp 368 430 430
intro 535
intro 536
mp 383 430 537
intro 538
dne 539
mp 368 534 540
intro 541
mp 384 430 430
intro 543
intro 544
mp 386 430 545
intro 546
dne 547
mp 384 542 548
intro 549
mp 340 430 430
intro 551
intro 552
mp 386 430 553
intro 554
dne 555
mp 340 550 556
intro 557
mp 387 558 430
mp 439 430 559
intro 560
gen 561
mp 389 430 562
intro 563
dne 564
mp 438 430 565
intro 566
gen 567
mp 392 430 568
intro 569
dne 570
intro 571
gen 572
gen 573
mp 397 437 574
intro 575
* 291 1
+ 577 5
= 578 208
imp 579 89
all 580
imp 581 89
imp 582 89
imp 308 583
imp 584 89
+ 577 17
= 586 208
imp 587 89
all 588
imp 589 89
imp 590 89
imp 295 591
imp 592 89
* 206 208
s 594
= 369 595
imp 596 89
all 597
imp 598 89
* 595 1
+ 600 107
= 601 345
imp 602 89
all 603
imp 604 89
imp 605 89
imp 599 606
imp 607 89
= 7 595
imp 609 89
all 610
imp 611 89
+ 600 5
= 613 345
imp 614 89
all 615
imp 616 89
imp 617 89
imp 612 618
imp 619 89
= 17 1
imp 620 621
imp 608 622
* 209 345
s 624
= 155 625
imp 626 89
all 627
imp 628 89
* 625 1
+ 630 17
= 631 398
imp 632 89
all 633
imp 634 89
imp 635 89
imp 629 636
imp 637 89
= 7 625
imp 639 89
all 640
imp 641 89
+ 630 5
= 643 398
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
imp 650 99
imp 638 651
all 652
v n8
= 235 654
imp 655 89
all 656
imp 657 89
imp 658 89
imp 233 659
imp 660 89
= 247 654
imp 662 89
all 663
imp 664 89
imp 665 89
imp 246 666
imp 667 89
imp 668 99
imp 661 669
all 670
all 671
spec 259 122 430
spec 672 261 673
spec 653 5 674
spec 623 1 675
* 1 595
+ 677 5
= 345 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 612 683
imp 684 89
imp 685 620
* 154 345
s 687
= 7 688
imp 689 89
all 690
imp 691 89
* 1 688
+ 693 5
= 398 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 692 699
imp 700 89
* 688 1
+ 702 5
= 703 398
imp 704 89
all 705
imp 706 89
imp 707 89
imp 692 708
imp 709 89
imp 701 710
all 711
= 654 268
imp 713 89
all 714
imp 715 89
imp 716 89
imp 266 717
imp 718 89
= 277 654
imp 720 89
all 721
imp 722 89
imp 723 89
imp 266 724
imp 725 89
imp 719 726
all 727
all 728
spec 288 122 430
spec 729 107 730
spec 712 17 731
spec 686 5 732
mp 304 733 430
mp 593 676 734
spec 686 1 732
mp 316 736 430
mp 585 735 737
intro 738
intro 739
gen 740
gen 741
gen 742
gen 743
gen 744
mp 323 576 745
intro 746
mp 266 430 430
intro 748
intro 749
mp 274 430 750
intro 751
dne 752
mp 266 430 753
mp 272 430 430
intro 755
intro 756
mp 274 430 757
intro 758
dne 759
spec 588 1 430
* 291 5
+ 762 17
= 763 1
= 1 208
refl 122
law 766
subst 765 122 268 430 767
= 763 42
= 577 296
spec 66 262 430
spec 770 1 771
refl 277
law 773
subst 769 276 267 772 774
subst 764 268 122 768 775
mp 278 761 776
intro 777
mp 590 430 778
intro 779
gen 780
mp 271 760 781
intro 782
dne 783
mp 281 754 784
intro 785
intro 786
gen 787
gen 788
gen 789
gen 790
mp 289 747 791
intro 792
imp 219 89
all 794
= 107 17
+ 214 17
= 215 797
+ 1 122
+ 1 107
= 799 800
= 122 107
imp 801 802
+ 1 208
= 804 13
= 208 5
imp 805 806
all 807
spec 46 107 430
spec 808 17 809
spec 803 214 810
* 209 17
+ 812 122
= 813 1
= 345 1
* 209 1
+ 816 107
+ 812 107
= 817 818
= 1 5
= 1 17
= 8 107
imp 822 89
all 823
imp 824 89
imp 825 621
imp 116 826
spec 197 5 430
spec 827 1 828
= 369 209
imp 830 89
all 831
imp 832 89
s 345
= 207 834
imp 835 89
all 836
imp 837 89
* 209 5
+ 839 107
= 840 345
+ 816 122
= 842 345
imp 843 182
imp 841 844
imp 838 845
+ 209 1
s 398
= 847 848
imp 849 89
all 850
imp 851 89
* 834 5
+ 853 122
= 854 398
* 834 1
+ 856 208
= 857 398
imp 858 182
imp 855 859
imp 852 860
all 861
+ 834 1
s 654
= 863 864
imp 865 89
all 866
imp 867 89
* 848 5
+ 869 208
= 870 654
* 848 1
+ 872 17
= 873 654
imp 874 182
imp 871 875
imp 868 876
all 877
all 878
v n9
s 880
= 207 881
imp 882 89
all 883
imp 884 89
* 864 5
+ 886 107
= 887 880
* 864 1
+ 889 17
= 890 880
imp 891 182
imp 888 892
imp 885 893
all 894
all 895
all 896
v n10
= 215 898
= 218 898
imp 900 182
imp 899 901
imp 213 902
all 903
all 904
all 905
all 906
spec 227 208 430
spec 907 122 908
spec 897 17 909
spec 879 107 910
spec 862 1 911
spec 846 5 912
mp 833 913 430
mp 219 914 430
mp 216 915 430
mp 103 829 916
= 847 834
imp 918 89
all 919
imp 920 89
= 813 345
= 817 345
imp 923 825
imp 922 924
imp 921 925
= 863 848
imp 927 89
all 928
imp 929 89
+ 853 208
= 931 398
+ 856 122
= 933 398
imp 934 182
imp 932 935
imp 930 936
all 937
+ 848 1
= 939 864
imp 940 89
all 941
imp 942 89
+ 869 345
= 944 654
imp 945 875
imp 943 946
all 947
all 948
spec 897 107 909
spec 949 17 950
spec 938 5 951
spec 926 1 952
mp 213 953 430
mp 216 954 430
mp 219 955 430
mp 182 917 956
refl 5
law 958
subst 821 5 1 957 959
refl 1
law 961
subst 820 1 5 960 962
refl 797
law 964
subst 819 5 1 963 965
= 1 840
refl 218
law 968
subst 967 218 208 430 969
subst 815 218 797 966 970
subst 814 208 797 971 430
mp 798 811 972
mp 796 430 973
intro 974
gen 975
mp 795 430 976
intro 977
dne 978
mp 37 430 979
intro 980
gen 981
mp 238 430 982
intro 983
dne 984
intro 985
mp 251 430 430
intro 987
intro 988
mp 253 430 989
intro 990
dne 991
mp 251 986 992
intro 993
mp 246 430 430
intro 995
intro 996
mp 253 430 997
intro 998
dne 999
mp 246 994 1000
intro 1001
mp 254 1002 430
intro 1003
mp 239 430 430
intro 1005
intro 1006
mp 241 430 1007
intro 1008
dne 1009
mp 239 1004 1010
intro 1011
mp 233 430 430
intro 1013
intro 1014
mp 241 430 1015
intro 1016
dne 1017
mp 233 1012 1018
intro 1019
mp 242 1020 430
intro 1021
intro 1022
gen 1023
gen 1024
gen 1025
gen 1026
mp 260 793 1027
intro 1028
s 813
+ 1030 1
= 1031 813
imp 1032 89
all 1033
imp 1034 89
spec 167 215 430
+ 840 1
= 1037 813
imp 1038 89
all 1039
imp 1040 89
= 1031 840
imp 1042 89
all 1043
imp 1044 89
* 834 107
+ 1046 208
s 1047
+ 1048 1
* 834 17
+ 1050 122
= 1049 1051
imp 1052 89
all 1053
imp 1054 89
+ 1051 1
= 1056 5
imp 1057 89
all 1058
imp 1059 89
= 1049 5
imp 1061 89
all 1062
imp 1063 89
imp 1060 1064
imp 1055 1065
* 848 122
+ 1067 345
s 1068
+ 1069 1
= 1070 17
imp 1071 89
all 1072
imp 1073 89
= 1070 5
imp 1075 89
all 1076
imp 1077 89
imp 103 1078
imp 1074 1079
all 1080
s 215
spec 120 1082 430
spec 1081 218 1083
spec 1066 215 1084
+ 812 209
+ 1086 1
= 1087 840
imp 1088 89
all 1089
imp 1090 89
= 1031 1086
imp 1092 89
all 1093
imp 1094 89
+ 1046 834
= 1049 1096
imp 1097 89
all 1098
imp 1099 89
+ 1096 1
= 1101 5
imp 1102 89
all 1103
imp 1104 89
imp 1105 1064
imp 1100 1106
+ 214 206
spec 1081 1108 1083
spec 1107 218 1109
+ 812 206
+ 1111 1
= 1112 1086
imp 1113 89
all 1114
imp 1115 89
= 1031 1111
imp 1117 89
all 1118
imp 1119 89
+ 1046 209
= 1049 1121
imp 1122 89
all 1123
imp 1124 89
+ 1121 1
= 1126 5
imp 1127 89
all 1128
imp 1129 89
imp 1130 1064
imp 1125 1131
+ 214 229
spec 1081 1133 1083
spec 1132 1108 1134
= 1082 1133
= 1030 1
imp 1137 1064
spec 105 1082 430
spec 1138 1133 1139
= 1 1111
addS 214 107
law 1142
refl 1133
law 1144
subst 1141 1133 1082 1143 1145
mp 1136 1140 1146
mp 1120 1135 1147
+ 812 1
= 1149 812
imp 1150 89
all 1151
imp 1152 89
+ 1046 1
= 1154 1046
imp 1155 89
all 1156
imp 1157 89
= 847 5
imp 1159 89
all 1160
imp 1161 89
+ 1046 5
= 1126 1163
imp 1164 89
all 1165
imp 1166 89
imp 1162 1167
imp 1158 1168
+ 1067 1
= 1170 1067
imp 1171 89
all 1172
imp 1173 89
+ 1067 17
+ 1175 1
+ 1067 5
= 1176 1177
imp 1178 89
all 1179
imp 1180 89
imp 103 1181
imp 1174 1182
all 1183
* 864 208
+ 1185 1
= 1186 107
imp 1187 89
all 1188
imp 1189 89
+ 1185 17
+ 1191 1
= 1192 130
imp 1193 89
all 1194
imp 1195 89
imp 103 1196
imp 1190 1197
all 1198
all 1199
spec 139 214 430
spec 1200 214 1201
spec 1184 229 1202
spec 1169 206 1203
spec 92 214 430
mp 1153 1204 1205
mp 213 1206 430
mp 1116 1148 1207
mp 1095 1110 1208
+ 839 1
= 1210 840
imp 1211 89
all 1212
imp 1213 89
= 1087 839
imp 1215 89
all 1216
imp 1217 89
= 1101 1050
imp 1219 89
all 1220
imp 1221 89
+ 1050 1
= 1223 5
imp 1224 89
all 1225
imp 1226 89
imp 1227 1105
imp 1222 1228
+ 1067 848
+ 1230 1
= 1231 17
imp 1232 89
all 1233
imp 1234 89
= 1231 5
imp 1236 89
all 1237
imp 1238 89
imp 103 1239
imp 1235 1240
all 1241
spec 120 1108 430
spec 1242 217 1243
spec 1229 218 1244
* 209 154
+ 1246 1
= 1247 839
imp 1248 89
all 1249
imp 1250 89
= 1087 1246
imp 1252 89
all 1253
imp 1254 89
* 834 229
= 1101 1256
imp 1257 89
all 1258
imp 1259 89
+ 1256 1
= 1261 5
imp 1262 89
all 1263
imp 1264 89
imp 1265 1105
imp 1260 1266
* 206 6
spec 1242 1268 1243
spec 1267 217 1269
= 1108 1268
= 1086 1
imp 1272 1105
spec 105 1108 430
spec 1273 1268 1274
= 1 1246
mulS 206 5
law 1277
refl 1268
law 1279
subst 1276 1268 1108 1278 1280
mp 1271 1275 1281
mp 1255 1270 1282
= 847 209
imp 1284 89
all 1285
imp 1286 89
= 863 834
imp 1288 89
all 1289
imp 1290 89
= 369 5
imp 1292 89
all 1293
imp 1294 89
= 1261 853
imp 1296 89
all 1297
imp 1298 89
imp 1295 1299
imp 1291 1300
= 939 848
imp 1302 89
all 1303
imp 1304 89
* 848 17
+ 1306 1
= 1307 869
imp 1308 89
all 1309
imp 1310 89
imp 103 1311
imp 1305 1312
all 1313
+ 864 1
= 1315 107
imp 1316 89
all 1317
imp 1318 89
* 864 17
+ 1320 1
= 1321 143
imp 1322 89
all 1323
imp 1324 89
imp 103 1325
imp 1319 1326
all 1327
all 1328
spec 152 206 430
spec 1329 206 1330
spec 1314 6 1331
spec 1301 1 1332
spec 92 206 430
mp 1287 1333 1334
mp 190 1335 430
mp 1251 1283 1336
mp 1218 1245 1337
= 218 218
spec 1212 17 430
mp 1339 1340 969
intro 1341
mp 1214 1338 1342
mp 1091 1209 1343
mp 1045 1085 1344
= 218 215
= 840 1
imp 1347 1060
spec 105 218 430
spec 1348 215 1349
= 1 813
refl 215
law 1352
subst 1351 215 208 430 1353
subst 1347 208 215 1354 430
mp 1346 1350 1355
mp 1041 1345 1356
mp 1035 1036 1357
intro 1358
imp 182 89
spec 204 1 430
spec 203 5 1361
mp 1360 1362 430
mp 190 1359 1363
intro 1364
dne 1365
intro 1366
intro 1367
intro 1368
gen 1369
gen 1370
gen 1371
gen 1372
gen 1373
gen 1374
mp 228 1029 1375
intro 1376
imp 820 89
spec 193 1 430
spec 192 5 1379
imp 116 89
imp 1381 825
spec 184 5 430
spec 1382 1 1383
mp 178 1384 430
mp 182 1380 1385
imp 621 116
spec 105 5 430
spec 1387 1 1388
subst 820 1 5 430 962
mp 99 1389 1390
mp 103 430 1391
intro 1392
mp 1378 1386 1393
intro 1394
gen 1395
gen 1396
mp 205 1377 1397
intro 1398
= 155 17
imp 1400 89
all 1401
imp 1402 89
spec 167 5 430
= 369 17
imp 1405 89
all 1406
imp 1407 89
imp 103 1295
imp 1408 1409
= 207 17
imp 1411 89
all 1412
imp 1413 89
= 207 5
imp 1415 89
all 1416
imp 1417 89
imp 103 1418
imp 1414 1419
all 1420
spec 120 6 430
spec 1421 1 1422
spec 1410 5 1423
imp 621 89
imp 1425 1295
imp 116 1426
spec 193 5 430
spec 1427 1 1428
mp 103 1429 430
mp 186 1430 430
mp 190 1424 1431
mp 182 1432 430
mp 1403 1404 1433
intro 1434
dne 1435
intro 1436
intro 1437
gen 1438
gen 1439
mp 198 1399 1440
intro 1441
spec 176 1 430
mp 170 1443 430
= 207 107
imp 1445 89
all 1446
imp 1447 89
spec 1446 1 430
+ 206 5
= 1450 1
= 1 107
= 1 128
refl 130
law 1454
subst 1453 130 17 430 1455
refl 17
law 1457
subst 1452 17 130 1456 1458
= 1450 123
subst 821 5 171 430 959
+ 51 800
+ 107 171
+ 122 6
= 1 1464
= 1464 1
+ 51 1
+ 107 1467
+ 51 5
+ 122 1469
= 1470 1
+ 51 108
+ 122 5
+ 51 1473
= 1474 1467
= 123 799
spec 15 107 430
spec 1476 1 1477
refl 1472
law 1479
subst 1475 108 800 1478 1480
+ 122 1467
+ 51 123
= 1482 1483
+ 208 8
+ 208 1
+ 5 1486
= 1485 1487
all 1488
spec 34 107 430
spec 1489 51 1490
spec 1484 1 1491
subst 1471 1472 1462 1481 1492
= 1464 123
= 6 1
+ 1 51
spec 15 1 430
spec 14 51 1497
+ 5 51
= 1 1499
= 1499 1
+ 1 0
s 1502
+ 5 0
s 1504
= 1505 171
add0 1
law 1507
refl 1503
law 1509
subst 1506 1502 1 1508 1510
addS 1 0
law 1512
subst 1501 1503 171 1511 1513
refl 1496
law 1515
subst 1500 1496 171 1514 1516
subst 1495 1496 1467 1498 1517
refl 1463
law 1519
subst 1494 171 1467 1518 1520
subst 1466 1468 1462 1493 1521
subst 1465 1463 1462 1522 1520
+ 51 107
+ 1524 1
+ 51 122
+ 1526 5
= 1527 1
+ 1526 1
= 1529 1483
+ 1469 1
+ 51 8
= 1531 1532
all 1533
spec 23 51 430
spec 1534 107 1535
spec 1530 1 1536
subst 1528 1472 1462 1481 1537
= 1450 13
= 206 1
+ 107 51
spec 1476 51 1477
+ 122 51
= 1 1543
= 1543 1
+ 107 0
s 1546
+ 122 0
s 1548
= 1549 171
add0 107
law 1551
refl 1547
law 1553
subst 1550 1546 107 1552 1554
addS 107 0
law 1556
subst 1545 1547 229 1555 1557
refl 1541
law 1559
subst 1544 1541 229 1558 1560
subst 1540 1541 1524 1542 1561
refl 369
law 1563
subst 1539 229 1524 1562 1564
subst 1451 1525 1462 1538 1565
subst 1451 1462 1463 1523 1566
subst 1460 171 5 1461 1567
subst 1451 130 17 1459 1568
mp 1405 1449 1569
intro 1570
mp 1448 430 1571
intro 1572
gen 1573
mp 174 1444 1574
intro 1575
dne 1576
mp 1408 430 1577
intro 1578
= 107 108
subst 820 1 0 430 962
= 1 1546
+ 17 0
add0 17
law 1584
refl 1583
law 1586
subst 1582 1583 17 1585 1587
subst 1580 0 1 1581 1588
subst 467 25 5 430 1589
mp 37 430 1590
intro 1591
dne 1592
mp 1408 430 1593
intro 1594
mp 170 1579 1595
intro 1596
dne 1597
mp 1408 430 1598
intro 1599
gen 1600
mp 102 430 1601
intro 1602
dne 1603
intro 1604
intro 1605
gen 1606
gen 1607
mp 194 1442 1608
intro 1609
imp 190 89
= 8 154
imp 1612 89
all 1613
imp 1614 89
imp 1611 1615
all 1616
imp 184 1617
all 1618
imp 97 89
= 8 0
imp 1621 89
all 1622
imp 1623 89
imp 1620 1624
all 1625
ind 184
spec 97 1 430
mp 97 430 1628
intro 1629
dne 1630
intro 1631
gen 1632
mp 1626 1627 1633
= 25 229
imp 1635 89
all 1636
imp 1637 89
= 8 206
imp 1639 89
all 1640
imp 1641 89
spec 161 1 430
spec 160 17 1643
= 123 5
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
= 8 122
imp 1650 89
all 1651
imp 1652 89
imp 1649 1653
spec 1654 1 430
= 207 6
imp 1656 89
all 1657
imp 1658 89
imp 1648 1659
spec 161 17 430
spec 1660 1 1661
mp 116 1662 430
subst 1418 171 5 1461 1663
mp 1408 430 1664
intro 1665
mp 1381 1655 1666
mp 825 1644 1667
subst 1642 171 5 1461 1668
mp 1638 430 1669
intro 1670
gen 1671
mp 174 1444 1672
intro 1673
dne 1674
mp 1615 430 1675
intro 1676
= 8 229
imp 1678 89
all 1679
imp 1680 89
spec 97 6 430
subst 1681 0 1 1581 1682
mp 1615 430 1683
intro 1684
mp 170 1677 1685
intro 1686
dne 1687
intro 1688
gen 1689
intro 1690
gen 1691
mp 1619 1634 1692
mp 185 1610 1693
intro 1694
= 171 0
imp 1696 89
= 6 171
imp 1698 89
all 1699
imp 1700 89
imp 1697 1701
imp 176 1702
all 1703
= 0 0
imp 1705 89
= 0 171
imp 1707 89
all 1708
imp 1709 89
imp 1706 1710
ind 176
refl 0
law 1713
mp 1705 430 1714
intro 1715
dne 1716
intro 1717
mp 1711 1712 1718
= 171 171
spec 1699 1 430
refl 171
law 1722
mp 1720 1721 1723
intro 1724
intro 1725
intro 1726
gen 1727
mp 1704 1719 1728
mp 177 1695 1729
intro 1730
nz 1
law 1732
+ 5 171
= 1734 1504
+ 1 6
= 1736 1502
= 6 0
imp 1737 1738
+ 1 154
= 1740 13
= 154 5
imp 1741 1742
all 1743
spec 46 171 430
spec 1744 0 1745
spec 1739 5 1746
+ 17 6
= 1748 1
+ 154 5
= 1750 1
= 1 1583
add0 5
law 1753
refl 1504
law 1755
subst 1752 1504 5 1754 1756
subst 1751 5 1504 1757 430
+ 51 13
= 1 1750
+ 51 17
+ 1761 5
= 1762 1
+ 51 18
= 1764 1467
= 25 42
spec 15 5 430
spec 1766 1 1767
refl 1532
law 1769
subst 1765 8 13 1768 1770
+ 1761 1
+ 51 25
= 1772 1773
spec 1534 5 1535
spec 1774 1 1775
subst 1763 1532 1759 1771 1776
= 1750 13
= 154 1
spec 1766 51 1767
+ 17 51
= 1 1781
= 1781 1
s 1583
= 1784 171
refl 1505
law 1786
subst 1785 1504 5 1754 1787
addS 5 0
law 1789
subst 1783 1505 6 1788 1790
refl 1499
law 1792
subst 1782 1499 6 1791 1793
subst 1779 1499 1469 1780 1794
refl 7
law 1796
subst 1778 6 1469 1795 1797
subst 1751 1531 1759 1777 1798
subst 1760 7 1759 1799 1797
+ 5 1467
+ 17 1469
= 1802 1
+ 17 1467
= 1804 1773
+ 107 8
+ 5 108
= 1806 1807
all 1808
spec 34 5 430
spec 1809 51 1810
spec 1805 1 1811
subst 1803 1532 1759 1771 1812
= 1748 25
refl 1734
law 1815
subst 1814 171 1467 1518 1816
subst 1749 1801 1759 1813 1817
subst 1749 1759 7 1800 1818
subst 1749 7 1504 1758 1819
mp 1735 1747 1820
mp 1696 1733 1821
mp 89 430 1822
intro 1823
gen 1824
mp 165 430 1825
intro 1826
dne 1827
intro 1828
gen 1829
mp 168 1731 1830
intro 1831
= 369 154
imp 1833 89
all 1834
imp 1835 89
spec 1834 1 430
+ 229 5
= 1838 171
= 1 130
refl 25
law 1841
subst 1840 25 5 430 1842
subst 821 5 25 1843 959
= 1838 1
+ 51 42
s 25
s 130
= 1 1848
= 1848 1
+ 42 51
+ 5 107
+ 1852 51
= 1853 1
+ 1 1761
= 1801 1532
spec 34 1 430
spec 33 51 1857
spec 1856 17 1858
+ 1 1781
+ 5 1541
= 1861 8
= 108 800
spec 15 17 430
spec 1863 51 1864
refl 1860
law 1866
subst 1862 1781 1761 1865 1867
+ 1852 1
= 1869 1807
spec 23 1 430
spec 22 17 1871
spec 1870 51 1872
subst 1854 1860 1855 1868 1873
subst 1854 1855 1846 1859 1874
s 42
= 1 1853
+ 42 0
s 1878
+ 1852 0
s 1880
= 1881 171
add0 42
law 1883
refl 1879
law 1885
subst 1882 1878 42 1884 1886
addS 42 0
law 1888
subst 1854 1879 1876 1887 1889
refl 1851
law 1891
subst 1877 1851 1876 1890 1892
= 1848 171
spec 1863 1 1864
refl 1847
law 1896
subst 1894 25 42 1895 1897
subst 1850 1876 1851 1893 1898
subst 1850 1851 1846 1875 1899
subst 1849 1847 1846 1900 1897
+ 1524 5
= 1902 1
+ 51 130
= 1904 1467
refl 1773
law 1906
subst 1905 25 42 1895 1907
= 1525 1472
spec 1534 17 1535
spec 1909 1 1910
subst 1903 1773 1846 1908 1911
= 1838 13
= 229 1
= 1 1541
= 1541 1
= 1547 171
refl 1784
law 1918
subst 1917 1583 17 1585 1919
addS 17 0
law 1921
subst 1916 1784 154 1920 1922
refl 1781
law 1924
subst 1915 1781 154 1923 1925
subst 1914 1781 1761 1865 1926
refl 155
law 1928
subst 1913 154 1761 1927 1929
subst 1845 1772 1846 1912 1930
subst 1845 1846 1847 1901 1931
subst 1839 25 5 1844 1932
mp 156 1837 1933
intro 1934
mp 1836 430 1935
intro 1936
gen 1937
mp 102 430 1938
intro 1939
dne 1940
intro 1941
gen 1942
gen 1943
mp 162 1832 1944
intro 1945
* 208 107
+ 1947 1
= 1948 141
imp 1949 89
all 1950
imp 1951 89
* 345 122
+ 1953 1
= 1954 1947
imp 1955 89
all 1956
imp 1957 89
* 5 107
* 122 1
+ 1959 1960
+ 1947 1961
= 1962 141
spec 1956 1961 430
* 17 122
+ 1965 64
+ 1953 1966
* 1 107
= 1967 1968
+ 208 5
+ 345 17
= 1 1971
refl 1970
law 1973
subst 1972 1970 122 430 1974
subst 765 122 1970 1975 767
* 1971 5
+ 1965 1977
+ 1953 1978
* 1971 1
= 1979 1980
= 1 1473
refl 108
law 1983
subst 1982 108 17 430 1984
subst 1452 17 108 1985 1458
= 1979 1
* 1 208
* 107 208
+ 1959 1989
+ 1988 1990
+ 64 1991
* 1970 108
* 1971 1473
= 1 1994
= 1994 1
+ 5 208
* 1997 800
+ 17 345
+ 5 122
* 1999 2000
= 2001 1
+ 64 1959
+ 1988 1989
+ 2003 2004
* 5 17
+ 2006 1965
* 122 345
+ 346 2008
+ 2007 2009
= 2010 1
+ 1959 2004
+ 64 2012
+ 1965 2009
+ 2006 2014
+ 2006 1
= 2015 2016
+ 346 1
+ 1965 2018
+ 1965 1
+ 346 2020
= 2019 2021
+ 1989 8
+ 1989 1
+ 5 2024
= 2023 2025
all 2026
spec 34 1959 430
spec 2027 1988 2028
spec 2022 1989 2029
refl 2013
law 2031
subst 2017 2012 1991 2030 2032
+ 2007 1
+ 2006 2020
= 2034 2035
* 17 107
+ 2037 5
+ 2038 1
+ 2037 8
= 2039 2040
all 2041
spec 23 64 430
spec 2042 1959 2043
spec 2036 2004 2044
subst 2011 2013 1992 2033 2045
* 5 800
* 208 800
+ 2047 2048
* 17 2000
* 345 2000
+ 2050 2051
= 2052 1
+ 2003 2048
+ 2007 2051
= 2055 2034
= 2051 1
* 208 1
+ 2058 1947
* 345 5
+ 2060 1953
= 2061 1
+ 1988 1947
+ 346 1953
= 2064 2018
* 345 1
* 1 345
= 2066 2067
spec 66 208 430
spec 2068 107 2069
refl 2063
law 2071
subst 2065 1947 1989 2070 2072
+ 1 1953
= 2061 2074
spec 2068 1 2069
refl 2059
law 2077
subst 2075 2058 1988 2076 2078
subst 2062 2063 2004 2073 2079
* 345 8
+ 2060 2066
= 2081 2082
* 398 8
* 398 5
* 398 1
+ 2085 2086
= 2084 2087
all 2088
spec 74 208 430
spec 2089 1 2090
spec 2083 107 2091
subst 2057 2059 2004 2080 2092
refl 2054
law 2094
subst 2056 2048 2004 2093 2095
+ 1 2051
= 2052 2097
= 2050 1
+ 59 1959
+ 69 1965
+ 1 1965
= 2101 2102
* 1 17
= 70 2104
spec 66 5 430
spec 2105 1 2106
refl 2100
law 2108
subst 2103 59 64 2107 2109
* 107 8
* 107 1
+ 143 2112
= 2111 2113
all 2114
spec 74 5 430
spec 2115 1 2116
spec 72 107 2117
subst 2099 2100 2003 2110 2118
refl 2049
law 2120
subst 2098 2047 2003 2119 2121
subst 2053 2054 2005 2096 2122
* 1999 1
+ 70 2066
= 2124 2125
* 130 1
+ 2112 59
= 2127 2128
all 2129
spec 80 5 430
spec 2130 208 2131
spec 2126 800 2132
subst 2002 2049 2005 2123 2133
subst 2002 2005 1992 2046 2134
* 1997 108
* 1999 1473
= 2137 2124
refl 2136
law 2139
subst 2138 108 800 1478 2140
* 1 1473
= 1994 2142
+ 345 1
+ 1 345
= 2144 2145
spec 15 208 430
spec 2146 5 2147
refl 1993
law 2149
subst 2143 1970 1997 2148 2150
subst 1996 2136 1998 2141 2151
subst 1996 1998 1992 2135 2152
subst 1995 1993 1992 2153 2150
+ 1988 1959
+ 64 2155
+ 1989 2156
+ 346 1965
+ 2006 2158
+ 2008 2159
= 2160 1
+ 1989 2155
+ 64 2162
+ 2008 2158
+ 2006 2164
= 2165 2016
= 2164 1
+ 1989 1959
+ 1988 2168
+ 2008 1965
+ 346 2170
= 2171 2018
+ 2008 1
+ 1 2008
= 2173 2174
spec 15 1989 430
spec 2175 1959 2176
refl 2169
law 2178
subst 2172 2168 1990 2177 2179
+ 2008 2018
+ 346 2173
= 2181 2182
* 208 398
+ 2184 8
+ 2184 1
+ 5 2186
= 2185 2187
all 2188
spec 34 1989 430
spec 2189 1988 2190
spec 2183 1959 2191
subst 2167 2169 1991 2180 2192
refl 2163
law 2194
subst 2166 2162 1991 2193 2195
+ 2008 2016
+ 2006 2173
= 2197 2198
spec 2189 64 2190
spec 2199 2155 2200
subst 2161 2163 1992 2196 2201
* 1970 1
+ 1959 2203
+ 1989 2204
+ 2008 1978
= 2206 2173
= 1978 1
+ 64 1988
+ 1959 2209
+ 2006 346
+ 1965 2211
= 2212 1
+ 1959 1988
+ 64 2214
+ 1965 346
+ 2006 2216
= 2217 2016
= 2020 2102
spec 15 1959 430
spec 2219 1988 2220
refl 2215
law 2222
subst 2218 2214 2155 2221 2223
+ 1965 2016
= 2225 2035
spec 2027 64 2028
spec 2226 1988 2227
subst 2213 2215 2156 2224 2228
= 1978 2020
= 1977 1
* 1997 1
* 1999 5
= 2233 1
+ 59 2058
+ 69 2060
= 2236 1
+ 64 2058
+ 2006 2060
= 2239 2016
refl 2238
law 2241
subst 2240 2058 1988 2076 2242
+ 1 2060
= 2236 2244
refl 2235
law 2246
subst 2245 59 64 2107 2247
subst 2237 2238 2209 2243 2248
spec 2126 1 2132
subst 2234 2235 2209 2249 2250
= 1977 64
refl 2203
law 2253
subst 2252 1970 1997 2148 2254
subst 2231 2232 2209 2251 2255
refl 2204
law 2257
subst 2230 2203 2209 2256 2258
subst 2208 2210 2156 2229 2259
refl 2205
law 2261
subst 2207 2204 2156 2260 2262
+ 1 1978
= 1979 2264
+ 1947 2204
refl 2266
law 2267
subst 2265 1947 1989 2070 2268
subst 1987 2205 2157 2263 2269
subst 1987 2157 1992 2202 2270
subst 1987 1992 1993 2154 2271
subst 1981 108 17 1986 2272
subst 1969 1970 122 1976 2273
mp 1963 1964 2274
intro 2275
mp 1958 430 2276
intro 2277
gen 2278
mp 111 430 2279
intro 2280
dne 2281
mp 1952 430 2282
intro 2283
gen 2284
mp 126 430 2285
intro 2286
dne 2287
intro 2288
intro 2289
gen 2290
gen 2291
gen 2292
gen 2293
mp 153 1946 2294
intro 2295
+ 208 107
+ 2297 1
= 2298 128
imp 2299 89
all 2300
imp 2301 89
+ 345 122
+ 2303 1
= 2304 2297
imp 2305 89
all 2306
imp 2307 89
+ 2297 8
= 2309 128
spec 2306 8 430
+ 2303 18
= 2312 800
+ 1971 1
= 2312 2314
= 2312 1
+ 107 208
+ 5 2317
+ 1 2318
+ 1970 108
+ 1971 1473
= 1 2321
= 2321 1
+ 1997 800
+ 1999 2000
= 2325 1
+ 1 2317
+ 5 2327
spec 1809 1 1810
spec 32 2317 2329
+ 208 800
+ 5 2331
+ 345 2000
+ 17 2333
= 2334 25
= 2333 1
+ 1 2297
+ 5 2303
= 2338 8
spec 2146 107 2147
refl 2337
law 2341
subst 2339 2297 2317 2340 2342
+ 345 8
+ 5 2144
= 2344 2345
+ 398 8
+ 398 1
+ 5 2348
= 2347 2349
all 2350
spec 34 208 430
spec 2351 1 2352
spec 2346 107 2353
subst 2336 2337 2327 2343 2354
refl 2332
law 2356
subst 2335 2331 2327 2355 2357
+ 1999 1
+ 17 2144
= 2359 2360
+ 130 1
= 2362 1806
all 2363
spec 23 5 430
spec 2364 208 2365
spec 2361 800 2366
subst 2326 2332 2328 2358 2367
subst 2326 2328 2319 2330 2368
+ 1997 108
+ 1999 1473
= 2371 2359
refl 2370
law 2373
subst 2372 108 800 1478 2374
+ 1 1473
= 2321 2376
refl 2320
law 2378
subst 2377 1970 1997 2148 2379
subst 2323 2370 2324 2375 2380
subst 2323 2324 2319 2369 2381
subst 2322 2320 2319 2382 2379
+ 2317 13
+ 122 345
+ 5 17
+ 2385 2386
= 2387 1
+ 1 1997
+ 107 2389
+ 5 1999
+ 122 2391
= 2392 1
+ 107 1997
+ 1 2394
+ 122 1999
+ 5 2396
= 2397 8
+ 122 25
+ 17 123
= 2399 2400
spec 1489 5 1490
spec 2401 208 2402
refl 2395
law 2404
subst 2398 2394 2318 2403 2405
+ 122 8
+ 5 123
= 2407 2408
spec 1489 1 1490
spec 2409 1997 2410
subst 2393 2395 2319 2406 2411
+ 208 13
+ 107 2413
+ 345 2386
+ 122 2415
= 2416 123
= 2415 1
+ 1 1970
+ 5 1971
= 2420 8
refl 2419
law 2422
subst 2421 1970 1997 2148 2423
spec 2346 5 2353
subst 2418 2419 2389 2424 2425
refl 2414
law 2427
subst 2417 2413 2389 2426 2428
+ 2385 1
+ 122 2144
= 2430 2431
+ 1970 1
= 2433 1485
all 2434
spec 23 107 430
spec 2435 208 2436
spec 2432 13 2437
subst 2388 2414 2390 2429 2438
subst 2388 2390 2319 2412 2439
+ 2317 8
+ 2385 18
= 2442 2430
refl 2441
law 2444
subst 2443 8 13 1768 2445
+ 1 18
= 2312 2447
refl 2309
law 2449
subst 2448 2297 2317 2340 2450
subst 2316 2441 2384 2446 2451
subst 2316 2384 2319 2440 2452
subst 2316 2319 2320 2383 2453
subst 2315 108 17 1986 2454
subst 2313 1970 122 1976 2455
mp 2310 2311 2456
intro 2457
mp 2308 430 2458
intro 2459
gen 2460
mp 111 430 2461
intro 2462
dne 2463
mp 2302 430 2464
intro 2465
gen 2466
mp 126 430 2467
intro 2468
dne 2469
intro 2470
intro 2471
gen 2472
gen 2473
gen 2474
gen 2475
mp 140 2296 2476
intro 2477
= 123 17
imp 2479 89
all 2480
imp 2481 89
= 1486 107
imp 2483 89
all 2484
imp 2485 89
= 2407 17
spec 2484 8 430
+ 208 18
= 2489 1
= 2489 13
= 1 122
+ 208 17
= 1 2493
refl 1473
law 2495
subst 2494 1473 107 430 2496
refl 107
law 2498
subst 2492 107 1473 2497 2499
+ 1 2000
+ 1473 1
+ 2493 5
= 1 2503
= 2503 1
+ 2000 1
+ 17 208
+ 2507 5
= 2508 1
+ 5 799
spec 32 122 2329
+ 17 1970
= 2512 25
= 1486 804
spec 15 122 430
spec 2514 1 2515
refl 2408
law 2517
subst 2513 123 799 2516 2518
+ 2507 1
+ 17 1486
= 2520 2521
spec 2364 122 2365
spec 2522 1 2523
subst 2509 2408 2510 2519 2524
subst 2509 2510 2501 2511 2525
= 2503 13
spec 2514 5 2515
refl 2502
law 2529
subst 2527 1473 2000 2528 2530
subst 2505 2506 2501 2526 2531
subst 2504 2502 2501 2532 2530
+ 122 13
+ 208 2386
= 2535 1
+ 5 2493
= 2537 8
refl 2376
law 2539
subst 2538 1473 2000 2528 2540
all 2346
spec 34 122 430
spec 2542 1 2543
spec 1488 5 2544
subst 2536 2376 2501 2541 2545
= 2489 1486
refl 2407
law 2548
subst 2547 8 13 1768 2549
subst 2490 2534 2501 2546 2550
subst 2490 2501 2502 2533 2551
subst 2491 1473 107 2500 2552
subst 2490 108 17 1986 2553
mp 2487 2488 2554
intro 2555
mp 2486 430 2556
intro 2557
gen 2558
mp 111 430 2559
intro 2560
dne 2561
mp 2482 430 2562
intro 2563
gen 2564
mp 111 430 2565
intro 2566
dne 2567
intro 2568
intro 2569
gen 2570
gen 2571
gen 2572
mp 121 2478 2573
intro 2574
= 1504 1
spec 101 0 430
= 1583 1
subst 2578 5 1 430 1754
mp 2576 2577 2579
intro 2580
intro 2581
gen 2582
gen 2583
mp 106 2575 2584
intro 2585
spec 95 1 430
spec 3 1 430
mp 3 2587 2588
intro 2589
gen 2590
mp 98 2586 2591
intro 2592
= 1502 1
spec 90 0 430
mp 2594 2595 1508
intro 2596
gen 2597
mp 93 2593 2598
intro 2599
* 69 171
* 5 171
* 17 2602
= 2601 2603
imp 84 2604
all 2605
* 59 0
* 1 0
* 5 2608
= 2607 2609
ind 84
* 69 0
= 2612 1
= 0 1
* 5 0
* 17 0
= 2616 70
= 1 2615
mul0 1
law 2619
refl 2608
law 2621
subst 2618 2608 0 2620 2622
refl 2615
law 2624
subst 2617 0 2608 2623 2625
= 1 2616
mul0 5
law 2628
subst 2627 2615 0 2629 2625
subst 2614 2615 2609 2626 2630
mul0 59
law 2632
subst 2613 0 2609 2631 2633
mp 2610 2611 2634
* 107 17
* 2636 6
= 2637 1
+ 82 69
* 2636 5
+ 2640 2636
= 2641 1
+ 83 69
* 107 69
+ 2644 2636
= 2645 1
+ 59 5
* 17 2647
+ 69 17
* 107 2649
= 2650 2112
* 17 6
= 1 2652
mulS 5 1
law 2654
refl 2602
law 2656
subst 2653 2602 2647 2655 2657
refl 2648
law 2659
subst 2651 2647 2602 2658 2660
= 1 2650
+ 69 1
* 107 2663
+ 2644 2112
= 2664 2665
* 122 8
* 122 5
+ 2668 1960
= 2667 2669
all 2670
spec 74 17 430
spec 2671 59 2672
spec 2666 5 2673
subst 2662 2648 2643 2674 2660
subst 2646 2648 2603 2661 2675
+ 1 2636
= 2641 2677
refl 2639
law 2679
subst 2678 82 83 430 2680
subst 2642 2643 2603 2676 2681
mulS 69 1
law 2683
subst 2638 2639 2603 2682 2684
intro 2685
gen 2686
mp 2606 2635 2687
gen 2688
gen 2689
mp 87 2600 2690
intro 2691
+ 107 17
* 2693 5
= 2694 1
* 1 18
* 5 2693
= 2697 1
+ 2104 64
+ 1959 2006
= 2700 1
+ 70 64
+ 143 2006
+ 143 1
= 2703 2704
spec 66 1 430
spec 65 5 2706
refl 2702
law 2708
subst 2705 64 59 2707 2709
+ 1 2006
= 2700 2711
spec 65 17 2706
refl 2699
law 2714
subst 2712 2104 70 2713 2715
subst 2701 2702 77 2710 2716
* 5 108
+ 1959 59
= 2718 2719
spec 74 1 430
spec 73 17 2721
spec 2720 5 2722
subst 2698 2699 77 2717 2723
* 2693 1
* 1 2693
= 2725 2726
spec 66 18 430
spec 2727 1 2728
subst 2695 2696 77 2724 2729
gen 2730
gen 2731
gen 2732
mp 81 2692 2733
intro 2734
* 17 1734
* 17 171
+ 69 2737
= 2736 2738
imp 72 2739
all 2740
* 5 1502
+ 59 2615
= 2742 2743
ind 72
* 17 1504
= 2746 1
= 69 1
+ 59 0
+ 69 0
= 2750 2663
refl 2749
law 2752
subst 2751 0 2615 2630 2753
= 1 2750
add0 59
law 2756
subst 2755 2749 59 2757 2753
subst 2748 2749 2743 2754 2758
= 2746 70
refl 2742
law 2761
subst 2760 1502 1 1508 2762
subst 2747 59 2743 2759 2763
mp 2744 2745 2764
* 107 1748
= 2766 1
* 17 9
s 18
* 107 2769
= 2770 1
+ 68 17
* 107 18
+ 2773 107
= 2774 1
+ 71 17
+ 2636 143
+ 2777 107
= 2778 1
+ 70 17
+ 69 2780
+ 143 107
+ 2636 2782
+ 2636 1
= 2783 2784
* 107 6
= 1 2786
mulS 17 1
law 2788
refl 2737
law 2790
subst 2787 2737 2780 2789 2791
refl 2781
law 2793
subst 2785 2780 2737 2792 2794
+ 2777 1
+ 2636 2704
= 2796 2797
* 122 107
+ 2799 5
+ 2800 1
+ 2799 8
= 2801 2802
all 2803
spec 23 69 430
spec 2804 70 2805
spec 2798 17 2806
subst 2779 2781 2738 2795 2807
= 2774 800
refl 2772
law 2810
subst 2809 68 71 430 2811
subst 2775 2776 2738 2808 2812
mulS 17 8
law 2814
subst 2771 2772 2738 2813 2815
= 2766 2112
addS 5 1
law 2818
refl 2736
law 2820
subst 2817 1734 9 2819 2821
subst 2767 2768 2738 2816 2822
intro 2823
gen 2824
mp 2741 2765 2825
gen 2826
gen 2827
mp 75 2735 2828
intro 2829
* 171 5
= 2602 2831
imp 65 2832
all 2833
= 2608 48
ind 65
= 2615 1
* 0 5
= 1 2838
spec 49 1 430
refl 48
law 2841
subst 2839 48 0 2840 2842
subst 2837 0 48 2843 2620
mp 2835 2836 2844
= 2652 1
= 2649 1
+ 64 5
* 6 17
= 1 2849
spec 62 1 430
spec 61 5 2851
refl 2831
law 2853
subst 2850 2831 2848 2852 2854
= 2649 42
refl 2647
law 2857
subst 2856 59 64 430 2858
subst 2847 2848 2831 2855 2859
subst 2846 2647 2831 2860 2655
intro 2861
gen 2862
mp 2834 2845 2863
gen 2864
mp 67 2830 2865
intro 2866
* 6 171
+ 2602 171
= 2868 2869
imp 61 2870
all 2871
* 171 0
+ 2608 0
= 2873 2874
ind 61
* 6 0
= 2877 1
+ 2615 0
= 1 2879
add0 2608
law 2881
refl 2874
law 2883
subst 2880 2874 2608 2882 2884
subst 2614 2608 2874 2885 2623
mul0 171
law 2887
subst 2878 0 2874 2886 2888
mp 2875 2876 2889
* 154 6
= 2891 1
+ 58 6
* 154 5
+ 2894 154
= 2895 1
+ 60 6
+ 69 5
+ 2898 154
= 2899 1
+ 60 5
s 2901
+ 2898 17
s 2903
= 2904 1
+ 2647 1
s 2906
+ 2649 5
s 2908
= 2909 1
+ 2647 171
+ 2649 6
= 2912 1736
refl 2911
law 2914
subst 2913 2647 2602 2658 2915
= 1 2912
addS 2647 1
law 2918
subst 2917 2911 2907 2919 2915
subst 2910 2911 2869 2916 2920
= 2904 171
+ 2898 1
+ 2663 5
= 2923 2924
+ 2636 5
+ 2926 1
+ 2784 5
= 2927 2928
all 2929
spec 29 59 430
spec 2930 1 2931
spec 2925 5 2932
refl 2902
law 2934
subst 2922 2901 2906 2933 2935
subst 2905 2907 2869 2921 2936
addS 60 5
law 2938
subst 2900 2902 2869 2937 2939
= 2895 1740
refl 2893
law 2942
subst 2941 58 60 430 2943
subst 2896 2897 2869 2940 2944
mulS 6 1
law 2946
subst 2892 2893 2869 2945 2947
intro 2948
gen 2949
mp 2872 2890 2950
gen 2951
mp 63 2867 2952
intro 2953
* 51 171
= 2955 171
imp 56 2956
all 2957
* 51 0
= 2959 0
ind 56
mul0 51
law 2962
mp 2960 2961 2963
* 51 6
= 2965 1
+ 55 51
+ 326 51
= 2968 1
+ 55 0
s 2970
+ 326 0
s 2972
= 2973 1
s 55
= 327 171
refl 2975
law 2977
subst 2976 55 1 430 2978
= 2973 171
add0 55
law 2981
refl 2971
law 2983
subst 2980 2970 55 2982 2984
subst 2974 2975 171 2979 2985
addS 55 0
law 2987
subst 2969 2971 171 2986 2988
mulS 51 1
law 2990
subst 2966 2967 171 2989 2991
intro 2992
gen 2993
mp 2958 2964 2994
mp 57 2954 2995
intro 2996
* 5 51
= 2998 1
+ 2608 1
+ 2615 5
= 3001 1
= 3001 13
refl 3000
law 3004
subst 3003 2608 0 2620 3005
subst 3002 2 1 2588 3006
mulS 1 0
law 3008
subst 2999 3000 1 3007 3009
gen 3010
mp 54 2997 3011
intro 3012
* 0 171
= 3014 0
imp 49 3015
all 3016
* 0 0
= 3018 0
ind 49
mul0 0
law 3021
mp 3019 3020 3022
* 0 6
= 3024 1
+ 48 0
+ 2838 0
= 3027 1
add0 48
law 3029
subst 3028 48 0 430 3030
mulS 0 1
law 3032
subst 3025 3026 0 3031 3033
intro 3034
gen 3035
mp 3017 3023 3036
mp 50 3013 3037
intro 3038
= 108 25
imp 3040 796
= 123 8
= 122 5
imp 3042 3043
all 3044
spec 40 17 430
spec 3045 5 3046
spec 3041 1 3047
= 130 1
= 1852 1
spec 14 5 1497
subst 3050 13 8 3051 430
subst 3049 42 8 3052 1895
mp 36 3048 3053
intro 3054
gen 3055
gen 3056
gen 3057
mp 47 3039 3058
intro 3059
+ 17 171
= 3061 1734
imp 3062 37
imp 38 3063
all 3064
= 1504 1502
imp 3066 99
ind 38
subst 2578 1502 1 1508 430
subst 621 1504 1 3069 1757
intro 3070
mp 3067 3068 3071
= 1847 9
inj 25 8
law 3074
+ 107 6
= 3076 1
subst 3077 1734 9 2819 430
= 1 3076
addS 17 1
law 3080
refl 3061
law 3082
subst 3079 3061 1847 3081 3083
subst 1850 3061 9 3078 3084
mp 3073 3075 3085
mp 36 430 3086
intro 3087
intro 3088
gen 3089
mp 3065 3072 3090
gen 3091
gen 3092
mp 41 3060 3093
intro 3094
+ 107 18
= 3096 1
+ 2693 5
= 3098 1
+ 2386 1
+ 17 107
+ 3101 1
+ 17 108
= 3102 3103
spec 2364 17 2365
spec 3104 1 3105
= 3098 13
spec 1863 5 1864
refl 19
law 3109
subst 3107 18 2386 3108 3110
subst 3099 3100 31 3106 3111
= 1 3098
+ 2693 1
+ 107 25
= 3114 3115
= 2502 2407
all 3117
spec 23 17 430
spec 3118 5 3119
spec 3116 1 3120
subst 3113 19 20 3121 3110
subst 3097 19 31 3112 3122
gen 3123
gen 3124
gen 3125
mp 35 3095 3126
intro 3127
+ 17 13
+ 130 17
= 1 3130
spec 3118 1 3119
spec 2363 5 3132
refl 26
law 3134
subst 3131 26 3129 3133 3135
= 3096 108
refl 20
law 3138
subst 3137 8 13 1768 3139
subst 3097 3129 26 3136 3140
subst 3099 20 26 3141 3121
gen 3142
gen 3143
gen 3144
mp 30 3128 3145
intro 3146
+ 18 171
+ 17 1734
= 3148 3149
imp 21 3150
all 3151
+ 8 0
+ 5 1502
= 3153 3154
ind 21
+ 18 0
= 3157 1
= 18 25
= 1 1504
refl 1502
law 3161
subst 3160 1502 1 1508 3162
refl 8
law 3164
subst 3159 1 1502 3163 3165
add0 8
law 3167
subst 3158 8 3154 3166 3168
mp 3155 3156 3169
+ 2693 6
= 3171 1
s 19
s 3098
= 3174 1
s 20
s 3096
= 3177 1
+ 17 9
+ 107 2769
= 3180 108
= 1 1748
subst 3182 1734 9 2819 1816
refl 3179
law 3184
subst 3181 9 1734 3183 3185
= 1 3180
addS 17 8
law 3188
subst 3187 3179 3176 3189 3185
subst 3178 3179 3149 3186 3190
= 3174 171
refl 3173
law 3193
subst 3192 19 20 430 3194
subst 3175 3176 3149 3191 3195
addS 18 1
law 3197
subst 3172 3173 3149 3196 3198
intro 3199
gen 3200
mp 3152 3170 3201
gen 3202
gen 3203
mp 24 3147 3204
intro 3205
+ 171 5
= 1734 3207
imp 14 3208
all 3209
= 1502 2
ind 14
+ 0 5
= 1 3213
refl 2
law 3215
subst 3214 2 1 2588 3216
subst 2576 1 2 3217 1508
mp 3211 3212 3218
= 2769 1
s 13
+ 6 17
= 1 3222
spec 11 1 430
spec 10 5 3224
refl 3207
law 3226
subst 3223 3207 3221 3225 3227
= 2769 171
refl 9
law 3230
subst 3229 8 13 430 3231
subst 3220 3221 3207 3228 3232
subst 1749 9 3207 3233 2819
intro 3234
gen 3235
mp 3210 3219 3236
gen 3237
mp 16 3206 3238
intro 3239
+ 6 171
s 1734
= 3241 3242
imp 10 3243
all 3244
+ 171 0
= 3246 1503
ind 10
+ 6 0
= 3249 1
subst 1698 1 1502 3163 1723
add0 171
law 3252
subst 3250 171 1503 3251 3253
mp 3247 3248 3254
+ 154 6
= 3256 1
s 7
s 1750
= 3259 1
s 9
s 2769
= 3262 171
refl 3261
law 3264
subst 3263 9 1734 3183 3265
= 3259 171
refl 3258
law 3268
subst 3267 7 9 430 3269
subst 3260 3261 3242 3266 3270
addS 6 1
law 3272
subst 3257 3258 3242 3271 3273
intro 3274
gen 3275
mp 3245 3255 3276
gen 3277
mp 12 3240 3278
intro 3279
+ 0 171
= 3281 171
imp 3 3282
all 3283
+ 0 0
= 3285 0
ind 3
add0 0
law 3288
mp 3286 3287 3289
+ 0 6
= 3291 1
s 2
s 3213
= 3294 171
refl 3293
law 3296
subst 3295 2 1 430 3297
addS 0 1
law 3299
subst 3292 3293 171 3298 3300
intro 3301
gen 3302
mp 3284 3290 3303
mp 4 3280 3304"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) :=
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
