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
= 0 8
v n2
= 1 10
imp 9 11
s 8
+ 13 1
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
* 10 1
+ 25 0
v n3
= 26 27
imp 28 4
all 29
imp 30 4
imp 31 4
imp 24 32
imp 33 4
imp 18 34
imp 35 4
imp 12 36
imp 37 4
s 13
* 39 1
+ 40 13
= 0 41
imp 42 4
all 43
imp 44 4
imp 38 45
all 46
= 10 41
imp 48 4
all 49
imp 50 4
imp 47 51
imp 51 47
imp 53 4
imp 52 54
imp 55 4
imp 7 56
all 57
all 58"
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
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
= 17 0
= 1 117
imp 270 271
= 221 117
imp 273 89
all 274
imp 275 89
* 117 1
+ 277 5
= 278 132
imp 279 89
all 280
imp 281 89
imp 282 89
imp 255 283
imp 284 89
imp 276 285
imp 286 89
imp 272 287
imp 288 89
imp 260 289
all 290
all 291
all 292
all 293
= 5 0
= 1 17
imp 295 296
= 221 17
imp 298 89
all 299
imp 300 89
= 7 17
imp 302 89
all 303
imp 304 89
+ 70 5
= 306 117
imp 307 89
all 308
imp 309 89
imp 310 89
imp 305 311
imp 312 89
imp 301 313
imp 314 89
imp 297 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
all 321
imp 270 295
= 7 132
imp 324 89
all 325
imp 326 89
* 117 17
+ 328 1
= 329 132
imp 330 89
imp 327 331
imp 332 89
imp 333 89
all 334
imp 335 89
imp 276 336
imp 337 89
imp 323 338
imp 339 89
imp 260 340
all 341
all 342
all 343
all 344
imp 295 196
imp 301 263
imp 347 89
imp 346 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
imp 178 113
all 356
all 357
s 51
= 359 0
= 1 5
imp 360 361
= 221 359
imp 363 89
all 364
imp 365 89
= 7 359
imp 367 89
all 368
imp 369 89
* 359 1
+ 371 5
= 372 17
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 366 379
imp 380 89
imp 362 381
imp 382 89
= 1 51
imp 197 384
imp 383 385
all 386
all 387
+ 1 1
= 5 389
imp 390 89
all 391
imp 392 89
= 371 5
imp 394 89
all 395
imp 396 89
imp 393 397
imp 397 393
imp 399 89
imp 398 400
imp 401 89
all 402
= 8 0
imp 404 89
all 405
imp 406 89
imp 407 196
all 408
= 277 17
imp 410 89
all 411
imp 412 89
= 277 18
imp 414 89
all 415
imp 416 89
= 277 5
imp 418 89
all 419
imp 420 89
imp 417 421
imp 413 422
all 423
all 424
all 425
imp 417 413
imp 421 427
all 428
all 429
all 430
+ 17 153
+ 0 277
= 432 433
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 70 5
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
* 132 5
+ 117 448
* 132 1
+ 17 450
= 449 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
+ 17 448
+ 117 450
= 459 460
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 458 467
all 468
all 469
all 470
imp 205 305
all 472
all 473
s 132
+ 475 1
v n5
s 477
= 476 478
imp 479 89
all 480
imp 481 89
* 475 5
+ 483 117
= 484 477
* 475 1
+ 486 17
= 487 477
imp 488 209
imp 485 489
imp 482 490
all 491
all 492
all 493
all 494
all 495
all 496
+ 233 1
= 498 477
imp 499 89
all 500
imp 501 89
* 132 117
+ 503 17
= 504 477
imp 505 89
imp 502 506
imp 507 89
= 7 477
imp 509 89
all 510
imp 511 89
+ 448 1
= 513 477
imp 514 89
imp 512 515
imp 516 89
= 117 5
= 17 1
imp 519 89
imp 518 520
imp 521 89
imp 517 522
imp 508 523
all 524
all 525
all 526
all 527
all 528
all 529
imp 289 260
imp 340 531
imp 276 532
all 533
all 534
all 535
all 536
imp 289 257
imp 340 538
all 539
all 540
all 541
all 542
+ 132 277
= 432 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 317 551
all 552
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 225 559
all 560
all 561
imp 197 113
imp 444 563
all 564
all 565
+ 17 132
* 477 5
+ 567 568
+ 17 117
* 477 1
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
imp 444 440
all 599
all 600
+ 117 17
+ 602 450
= 449 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 421
imp 421 610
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
imp 458 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 458 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 255 109
imp 642 643
imp 458 644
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
+ 17 277
= 432 671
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
= 221 477
imp 701 89
all 702
imp 703 89
= 174 477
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
imp 698 296
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 512 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 477 735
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
imp 270 699
+ 277 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 276 766
imp 767 89
imp 758 768
imp 769 89
imp 289 109
imp 770 771
all 772
all 773
all 774
all 775
= 306 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 305 781
imp 782 89
imp 301 783
imp 784 89
imp 346 785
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
imp 317 799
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
imp 295 271
= 306 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 305 818
imp 819 89
imp 301 820
imp 821 89
imp 813 822
imp 823 89
imp 824 296
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 383 196
all 832
imp 393 833
imp 833 393
imp 835 89
imp 834 836
imp 837 89
all 838
imp 393 89
imp 383 384
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
* 359 5
+ 849 51
= 371 850
imp 851 89
all 852
all 853
imp 853 89
imp 855 89
all 856
= 850 389
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
+ 371 51
= 5 864
imp 865 89
all 866
imp 867 89
imp 840 868
imp 868 840
imp 870 89
imp 869 871
imp 872 89
all 873
+ 117 849
+ 17 371
= 875 876
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
= 17 389
imp 884 89
all 885
imp 886 89
imp 887 393
imp 393 887
imp 889 89
imp 888 890
imp 891 89
imp 883 892
imp 892 883
imp 894 89
imp 893 895
imp 896 89
all 897
all 898
= 450 117
imp 900 89
all 901
imp 902 89
imp 458 657
imp 903 904
all 905
all 906
all 907
all 908
= 17 864
imp 910 89
all 911
imp 912 89
imp 317 868
all 914
imp 393 915
imp 913 916
all 917
all 918
imp 913 915
imp 915 913
hyp
imp 824 89
all 923
imp 924 89
spec 321 5 922
spec 925 1 926
= 117 864
imp 928 89
all 929
imp 930 89
imp 868 931
imp 931 868
imp 933 89
imp 932 934
= 117 389
imp 936 89
all 937
imp 938 89
imp 939 89
imp 940 931
imp 931 940
imp 942 89
imp 941 943
spec 873 17 922
mp 941 922 922
intro 946
intro 947
mp 944 945 948
intro 949
dne 950
spec 873 1 922
mp 870 922 922
intro 953
intro 954
mp 872 952 955
intro 956
dne 957
mp 868 958 922
imp 393 939
imp 939 393
imp 961 89
imp 960 962
+ 17 849
+ 132 371
= 964 965
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 963 89
imp 972 973
imp 973 972
imp 975 89
imp 974 976
spec 898 1 922
spec 897 17 978
mp 974 922 922
intro 980
intro 981
mp 977 979 982
intro 983
dne 984
= 371 17
imp 986 89
all 987
imp 988 89
= 371 117
imp 990 89
all 991
imp 992 89
imp 458 883
imp 993 994
= 371 132
imp 996 89
all 997
imp 998 89
imp 657 883
imp 999 1000
all 1001
all 995
all 1003
spec 908 359 922
spec 1004 5 1005
spec 1002 1 1006
spec 995 17 1007
imp 887 989
imp 989 887
imp 1010 89
imp 1009 1011
spec 402 5 922
mp 1009 922 922
intro 1014
intro 1015
mp 1012 1013 1016
intro 1017
dne 1018
mp 887 1019 922
mp 989 1008 1020
+ 477 450
= 459 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 289 1029
= 1 132
imp 295 1031
= 306 477
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 305 1037
imp 1038 89
imp 301 1039
imp 1040 89
imp 1032 1041
imp 1042 89
+ 734 277
= 432 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1043 1051
all 1052
spec 554 17 922
spec 1053 5 1054
spec 1030 1 1055
mp 317 1056 922
mp 551 1021 1057
mp 972 985 1058
mp 961 922 922
intro 1060
intro 1061
mp 963 1059 1062
intro 1063
dne 1064
mp 939 1065 922
mp 393 959 1066
intro 1067
mp 940 951 1068
intro 1069
mp 932 922 1070
mp 869 922 922
intro 1072
intro 1073
mp 872 952 1074
intro 1075
dne 1076
mp 942 922 922
intro 1078
intro 1079
mp 944 945 1080
intro 1081
dne 1082
mp 931 1083 922
mp 960 922 922
intro 1085
intro 1086
mp 963 1059 1087
intro 1088
dne 1089
mp 393 1090 922
mp 939 1084 1091
intro 1092
mp 840 1077 1093
intro 1094
mp 933 1071 1095
intro 1096
mp 932 922 922
intro 1098
intro 1099
mp 935 1097 1100
intro 1101
dne 1102
imp 289 868
spec 1104 1 922
mp 317 1105 922
mp 868 1103 1106
mp 931 922 1107
intro 1108
gen 1109
mp 319 927 1110
intro 1111
dne 1112
intro 1113
mp 921 922 1114
imp 824 868
all 1116
imp 393 1117
imp 931 1118
spec 918 5 922
spec 1119 1 1120
mp 913 1121 922
mp 393 1122 922
intro 1123
mp 920 1115 1124
intro 1125
intro 1126
gen 1127
gen 1128
intro 1129
mp 933 922 922
intro 1131
intro 1132
mp 935 1097 1133
intro 1134
dne 1135
mp 931 1136 922
intro 1137
gen 1138
intro 1139
intro 1140
gen 1141
gen 1142
mp 919 1130 1143
intro 1144
+ 132 735
+ 117 737
= 1146 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
v n7
* 1155 5
+ 477 1156
* 1155 1
+ 132 1158
= 1157 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
v n8
* 1167 5
+ 734 1168
* 1167 1
+ 477 1170
= 1169 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
* 1155 328
+ 477 1179
= 1180 1159
imp 1181 89
all 1182
imp 1183 89
spec 1176 69 922
* 734 69
+ 132 1186
* 734 70
+ 117 1188
= 1187 1189
spec 1182 70 922
= 1180 1
* 734 17
* 1193 5
+ 132 1194
* 1155 117
* 1196 17
+ 477 1197
= 1198 1
+ 477 1193
= 1200 1
= 1146 1
* 1193 1
+ 117 1203
* 1196 5
+ 132 1205
= 1206 1
* 17 734
* 1 1208
+ 1209 117
* 1155 153
+ 132 1211
= 1 1212
= 1212 1
+ 117 1209
+ 1 132
= 133 1216
spec 15 117 922
spec 1217 1209 1218
= 1212 133
= 1211 1
* 1 17
* 734 1222
* 5 117
* 1155 1224
= 1225 1
* 1 1193
* 5 1196
= 1228 59
* 1 1155
= 1158 1230
spec 66 734 922
spec 1231 17 1232
refl 1227
law 1234
subst 1229 1193 1208 1233 1235
* 1 734
* 1237 17
* 5 1155
* 1239 1
* 5 1158
= 1240 1241
spec 86 1 922
spec 85 734 1243
spec 1242 17 1244
* 737 17
* 1156 117
* 1 117
= 1247 1248
spec 1231 1 1232
refl 1246
law 1251
subst 1249 737 1237 1250 1252
= 1 1247
* 1156 1
* 1155 59
= 1255 1256
* 1168 1
* 1167 59
= 1258 1259
all 1260
spec 86 734 922
spec 1261 1 1262
spec 1257 17 1263
subst 1254 1246 1223 1264 1252
subst 1226 1246 1238 1253 1265
subst 1226 1238 1227 1245 1266
subst 1226 1227 1209 1236 1267
= 1211 1158
= 277 1248
spec 66 17 922
spec 1270 1 1271
refl 1188
law 1273
subst 1269 70 1222 1272 1274
subst 1221 1223 1209 1268 1275
refl 1189
law 1277
subst 1220 1188 1209 1276 1278
subst 1214 1215 1210 1219 1279
subst 1213 1189 1210 1280 1278
= 1206 133
= 1205 1
* 1208 1
* 117 1155
* 1285 5
= 1286 1
* 17 1237
* 117 1239
= 1289 1
* 1222 734
* 1224 1
* 5 277
= 1292 1293
spec 85 17 1243
spec 1294 734 1295
* 70 734
* 153 1155
= 1298 1230
refl 1297
law 1300
subst 1299 70 1222 1272 1301
= 1 1298
* 153 1
* 117 59
= 1304 1305
* 448 1
* 132 59
= 1307 1308
all 1309
spec 86 17 922
spec 1310 1 1311
spec 1306 734 1312
subst 1303 1297 1288 1313 1301
subst 1290 1297 1291 1302 1314
subst 1290 1291 1209 1296 1315
* 17 737
* 117 1156
= 1318 277
refl 1317
law 1320
subst 1319 737 1237 1250 1321
* 1285 1
* 117 1158
= 1323 1324
spec 1310 734 1311
spec 1325 1 1326
subst 1287 1317 1288 1322 1327
subst 1287 1288 1209 1316 1328
= 1205 64
refl 1203
law 1331
subst 1330 1193 1208 1233 1332
subst 1283 1284 1209 1329 1333
refl 1204
law 1335
subst 1282 1203 1209 1334 1336
subst 1207 1215 1210 1219 1337
subst 1207 1210 1189 1281 1338
+ 132 64
= 1146 1340
= 1 1196
refl 1193
law 1343
subst 1342 1193 477 922 1344
refl 581
law 1346
subst 1341 477 1193 1345 1347
subst 1202 1204 1189 1339 1348
subst 1201 581 1189 1349 922
+ 477 1222
= 1198 1351
refl 1195
law 1353
subst 1352 1193 477 922 1354
subst 1199 580 1189 1350 1355
* 5 1208
+ 1357 132
= 1 1198
+ 132 1357
+ 477 1
+ 1 477
= 1361 1362
spec 15 132 922
spec 1363 1357 1364
= 1198 1361
= 1197 1
* 1208 5
* 1285 17
= 1369 1
* 5 734
* 17 1371
* 17 1155
* 117 1373
= 1374 1
* 5 17
* 1376 734
* 17 117
* 1378 1
* 17 277
= 1379 1380
all 1306
spec 86 5 922
spec 1382 17 1383
spec 1381 734 1384
* 69 734
* 328 1155
= 1387 1230
spec 1270 5 1271
refl 1386
law 1390
subst 1388 69 1376 1389 1391
= 1 1387
* 328 1
* 117 70
= 1394 1395
spec 1310 5 1311
spec 1396 734 1397
subst 1393 1386 1372 1398 1391
subst 1375 1386 1377 1392 1399
subst 1375 1377 1357 1385 1400
* 17 735
* 1155 17
* 117 1403
= 1404 277
spec 1231 5 1232
refl 1402
law 1407
subst 1405 735 1371 1406 1408
spec 1325 5 1326
subst 1370 1402 1372 1409 1410
subst 1370 1372 1357 1401 1411
= 1197 1222
refl 1194
law 1414
subst 1413 1193 1208 1233 1415
subst 1367 1368 1357 1412 1416
subst 1366 1194 1357 1417 1354
subst 1199 1360 1358 1365 1418
subst 1359 1195 1358 1419 1354
= 1180 1361
= 1179 1
* 734 1376
* 1155 1378
= 1424 1
* 5 1193
* 17 1196
= 1427 70
refl 1426
law 1429
subst 1428 1193 1208 1233 1430
* 1371 17
* 1373 1
* 17 1158
= 1433 1434
spec 1382 734 1383
spec 1435 17 1436
* 735 17
* 1403 117
= 1439 1248
refl 1438
law 1441
subst 1440 735 1371 1406 1442
= 1 1439
* 1403 1
* 1155 70
= 1445 1446
spec 1261 5 1262
spec 1447 17 1448
subst 1444 1438 1423 1449 1442
subst 1425 1438 1432 1443 1450
subst 1425 1432 1426 1437 1451
subst 1425 1426 1357 1431 1452
= 1179 1158
refl 1186
law 1455
subst 1454 69 1376 1389 1456
subst 1422 1423 1357 1453 1457
refl 1187
law 1459
subst 1421 1186 1357 1458 1460
subst 1192 1360 1358 1365 1461
subst 1192 1358 1195 1420 1462
subst 1192 1195 1189 1356 1463
mp 1190 1191 1464
intro 1465
mp 1184 1185 1466
intro 1467
mp 1178 922 1468
intro 1469
gen 1470
mp 584 922 1471
intro 1472
dne 1473
mp 1166 922 1474
intro 1475
gen 1476
mp 587 922 1477
intro 1478
dne 1479
mp 1154 922 1480
intro 1481
gen 1482
mp 902 922 1483
intro 1484
dne 1485
intro 1486
intro 1487
gen 1488
gen 1489
gen 1490
gen 1491
mp 909 1145 1492
intro 1493
spec 402 1 922
mp 399 922 922
intro 1496
intro 1497
mp 401 1495 1498
intro 1499
dne 1500
+ 0 371
= 964 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 397
spec 446 359 922
spec 1510 1 1511
= 875 1502
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
+ 117 371
= 964 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
= 875 965
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
+ 132 849
= 1535 876
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 883
imp 1534 1543
= 1535 1520
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 883 1542
imp 1551 1552
all 1553
all 1554
spec 669 359 922
spec 1555 1 1556
spec 1554 5 1557
spec 1544 0 1558
imp 1542 972
imp 883 1527
all 1561
spec 470 359 922
spec 1562 5 1563
spec 1560 1 1564
mp 883 1565 922
mp 1527 1559 1566
imp 397 1509
spec 600 359 922
spec 1568 5 1569
mp 989 1570 1020
mp 1519 1567 1571
mp 1509 1512 1572
mp 397 1501 1573
intro 1574
mp 888 922 1575
mp 1010 922 922
intro 1577
intro 1578
mp 1012 1013 1579
intro 1580
dne 1581
spec 1510 5 1511
+ 477 849
= 1584 1520
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
= 1584 876
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 883 1598
imp 1591 1599
all 1600
spec 1555 5 1556
spec 1601 1 1602
spec 1553 0 1603
spec 1562 1 1563
spec 1561 5 1605
mp 1527 1606 1566
mp 883 1604 1607
spec 1568 1 1569
mp 398 922 922
intro 1610
intro 1611
mp 401 1495 1612
intro 1613
dne 1614
mp 393 1615 922
mp 397 1609 1616
mp 1509 1608 1617
mp 1519 1583 1618
mp 989 1582 1619
intro 1620
mp 889 1576 1621
intro 1622
intro 1623
mp 893 922 1624
imp 887 89
+ 51 849
= 1627 876
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
+ 51 371
= 875 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
= 1535 1635
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1634 1542
imp 1649 1650
spec 1601 51 1602
spec 1651 1 1652
imp 360 296
= 372 117
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 370 1659
imp 1660 89
imp 366 1661
imp 1662 89
imp 1654 1663
imp 1664 89
imp 1665 89
all 1666
spec 925 359 926
imp 360 271
= 372 132
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 370 1674
imp 1675 89
imp 366 1676
imp 1677 89
imp 1669 1678
imp 1679 89
imp 1680 384
all 1681
imp 940 1682
imp 1682 940
imp 1684 89
imp 1683 1685
spec 847 17 922
mp 1683 922 922
intro 1688
intro 1689
mp 1686 1687 1690
intro 1691
dne 1692
mp 940 1693 922
spec 1681 1 1694
mp 1665 1695 922
spec 1561 17 1605
+ 477 371
= 964 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1680 1705
spec 1053 359 1054
spec 1706 1 1707
mp 1665 1708 922
mp 972 1697 1709
subst 1598 1 51 1696 1710
mp 1649 922 1711
intro 1712
gen 1713
mp 1667 1668 1714
intro 1715
dne 1716
mp 1642 1653 1717
= 964 1635
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
spec 1561 51 1605
imp 383 89
all 1727
spec 321 1 922
spec 320 359 1729
imp 1665 384
all 1731
imp 1626 1732
imp 1732 1626
imp 1734 89
imp 1733 1735
spec 847 5 922
mp 1733 922 922
intro 1738
intro 1739
mp 1736 1737 1740
intro 1741
dne 1742
imp 939 887
imp 887 939
imp 1745 89
imp 1744 1746
mp 1745 922 922
intro 1748
intro 1749
mp 1747 922 1750
intro 1751
dne 1752
mp 887 1753 922
mp 939 922 1754
intro 1755
mp 1626 1743 1756
spec 1731 1 1757
mp 383 1758 922
imp 1665 972
+ 477 277
= 432 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 824 1768
all 1769
spec 554 5 922
spec 1770 359 1771
spec 1760 1 1772
mp 383 1773 922
mp 1527 1606 1774
subst 1542 1 51 1759 1775
mp 1642 922 1776
intro 1777
gen 1778
mp 1728 1730 1779
intro 1780
dne 1781
mp 1725 1726 1782
mp 1634 1718 1783
mp 883 922 1784
intro 1785
+ 0 849
= 1787 876
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
= 1535 1502
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1794 1542
imp 1801 1802
spec 1601 0 1602
spec 1803 1 1804
mp 1519 1805 1571
spec 1561 0 1605
mp 888 922 922
intro 1808
intro 1809
mp 891 922 1810
intro 1811
dne 1812
mp 887 1813 922
mp 393 1615 1814
mp 397 1609 1815
mp 1509 1807 1816
mp 1794 1806 1817
mp 883 922 1818
intro 1819
mp 1626 1786 1820
intro 1821
dne 1822
intro 1823
mp 894 1625 1824
intro 1825
gen 1826
gen 1827
mp 899 1494 1828
intro 1829
imp 360 196
+ 849 1
= 1832 17
imp 1833 89
imp 370 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 366 1839
imp 1840 89
imp 1831 1841
imp 1842 89
imp 1843 89
all 1844
spec 354 1 922
spec 353 359 1846
= 17 850
spec 929 5 922
* 359 17
+ 1850 51
= 1 1851
= 1851 1
imp 360 295
+ 1850 1
= 1855 117
imp 1856 89
imp 370 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 366 1862
imp 1863 89
imp 1854 1864
imp 1865 89
imp 360 270
* 359 117
+ 1868 1
= 1869 132
imp 1870 89
imp 370 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 366 1876
imp 1877 89
imp 1867 1878
imp 1879 89
imp 1680 1856
imp 1880 1881
= 1855 477
imp 1883 89
imp 370 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 366 1889
imp 1890 89
imp 1854 1891
imp 1892 89
imp 360 1031
= 372 477
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 370 1899
imp 1900 89
imp 366 1901
imp 1902 89
imp 1894 1903
imp 1904 89
= 1832 132
imp 1905 1906
imp 1893 1907
all 1908
= 329 734
imp 1910 89
imp 327 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 276 1916
imp 1917 89
imp 323 1918
imp 1919 89
= 1 477
imp 270 1921
= 278 734
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 255 1927
imp 1928 89
imp 276 1929
imp 1930 89
imp 1922 1931
imp 1932 89
= 256 477
imp 1933 1934
imp 1920 1935
all 1936
all 1937
spec 542 17 922
spec 1938 359 1939
spec 1909 5 1940
spec 1882 1 1941
mp 1866 1942 922
mp 1665 1943 922
= 1851 1855
refl 1
law 1946
subst 361 1 51 1696 1947
refl 850
law 1949
subst 1945 51 1 1948 1950
subst 1853 1832 17 1944 1951
subst 1852 850 17 1952 1950
mp 1848 1849 1953
intro 1954
mp 931 922 1955
intro 1956
gen 1957
mp 1667 1668 1958
intro 1959
dne 1960
mp 913 922 1961
intro 1962
gen 1963
mp 1845 1847 1964
intro 1965
dne 1966
intro 1967
mp 869 922 1968
refl 5
law 1970
subst 296 5 864 922 1971
spec 862 1 922
subst 840 864 5 1972 1973
mp 1626 922 1974
intro 1975
gen 1976
mp 867 922 1977
intro 1978
dne 1979
intro 1980
mp 870 1969 1981
intro 1982
gen 1983
mp 874 1830 1984
intro 1985
spec 856 1 922
imp 861 855
imp 855 861
imp 1989 89
imp 1988 1990
spec 402 864 922
mp 1988 922 922
intro 1993
intro 1994
mp 1991 1992 1995
intro 1996
dne 1997
mp 861 1998 922
mp 855 1987 1999
intro 2000
gen 2001
mp 863 1986 2002
intro 2003
= 371 1851
imp 2005 89
spec 853 5 922
spec 2006 1 2007
mp 851 2008 922
mp 89 922 2009
intro 2010
gen 2011
mp 853 922 2012
intro 2013
dne 2014
intro 2015
gen 2016
mp 857 2004 2017
intro 2018
imp 209 89
s 1851
+ 2021 1
= 2022 1851
imp 2023 89
all 2024
imp 2025 89
spec 186 850 922
+ 1851 1
= 2028 1851
imp 2029 89
all 2030
imp 2031 89
+ 1868 51
s 2033
+ 2034 1
= 2035 2033
imp 2036 89
all 2037
imp 2038 89
+ 2033 1
= 2040 5
imp 2041 89
all 2042
imp 2043 89
= 2035 5
imp 2045 89
all 2046
imp 2047 89
imp 2044 2048
imp 2039 2049
* 359 132
+ 2051 51
s 2052
+ 2053 1
= 2054 17
imp 2055 89
all 2056
imp 2057 89
= 2054 5
imp 2059 89
all 2060
imp 2061 89
imp 113 2062
imp 2058 2063
all 2064
s 850
spec 130 2066 922
spec 2065 850 2067
spec 2050 850 2068
* 359 173
+ 2070 1
= 2071 1851
imp 2072 89
all 2073
imp 2074 89
= 2022 2070
imp 2076 89
all 2077
imp 2078 89
* 359 233
= 2035 2080
imp 2081 89
all 2082
imp 2083 89
+ 2080 1
= 2085 5
imp 2086 89
all 2087
imp 2088 89
imp 2089 2048
imp 2084 2090
* 359 6
spec 2065 2092 2067
spec 2091 850 2093
= 2066 2092
= 2021 1
imp 2096 2048
spec 115 2066 922
spec 2097 2092 2098
+ 5 5
+ 51 2100
+ 51 2101
= 1 2070
= 2070 1
+ 51 51
+ 51 5
* 2105 2106
+ 51 17
* 2105 2108
= 2109 1
+ 2106 2106
+ 2108 2108
= 2112 1
+ 5 2106
+ 51 2114
+ 17 2108
+ 51 2116
= 2117 221
+ 17 221
+ 51 25
= 2119 2120
+ 117 8
+ 5 118
= 2122 2123
all 2124
spec 34 5 922
spec 2125 51 2126
spec 2121 5 2127
refl 2115
law 2129
subst 2118 2114 2101 2128 2130
+ 2108 1
= 2132 2120
+ 2106 1
+ 51 8
= 2134 2135
all 2136
spec 23 51 922
spec 2137 5 2138
spec 2133 2106 2139
subst 2113 2115 2102 2131 2140
* 51 2106
+ 2142 2142
* 51 2108
+ 2144 2144
= 2145 1
+ 2106 2142
+ 2108 2144
= 2148 2132
= 2144 1
* 51 51
* 51 5
+ 2151 2152
* 51 17
+ 2151 2154
= 2155 1
+ 51 2152
+ 51 2154
= 2158 221
spec 56 5 922
refl 2157
law 2161
subst 2159 2152 5 2160 2162
+ 1 2154
= 2155 2164
spec 56 51 922
refl 2153
law 2167
subst 2165 2151 51 2166 2168
subst 2156 2157 2106 2163 2169
* 51 221
+ 2151 55
= 2171 2172
* 51 8
+ 2152 55
= 2174 2175
all 2176
spec 74 51 922
spec 2177 51 2178
spec 2173 5 2179
subst 2150 2153 2106 2170 2180
refl 2147
law 2182
subst 2149 2142 2106 2181 2183
+ 1 2144
= 2145 2185
refl 2143
law 2187
subst 2186 2142 2106 2181 2188
subst 2146 2147 2111 2184 2189
* 2105 1
+ 55 55
= 2191 2192
* 2106 1
+ 55 59
= 2194 2195
all 2196
spec 80 51 922
spec 2197 51 2198
spec 2193 2106 2199
subst 2110 2143 2111 2190 2200
subst 2110 2111 2102 2141 2201
* 2105 6
* 2105 173
= 2204 2191
= 173 1
+ 5 51
= 25 42
spec 15 5 922
spec 2208 51 2209
+ 17 51
= 1 2211
= 2211 1
+ 5 0
s 2214
+ 17 0
s 2216
= 2217 198
add0 5
law 2219
refl 2215
law 2221
subst 2218 2214 5 2220 2222
addS 5 0
law 2224
subst 2213 2215 6 2223 2225
refl 2207
law 2227
subst 2212 2207 6 2226 2228
subst 2206 2207 2106 2210 2229
refl 2203
law 2231
subst 2205 6 2106 2230 2232
* 1 173
= 2070 2234
= 1 2105
= 2105 1
+ 51 0
s 2238
= 2239 198
add0 51
law 2241
refl 2239
law 2243
subst 2240 2238 51 2242 2244
addS 51 0
law 2246
subst 2237 2239 359 2245 2247
refl 2105
law 2249
subst 2236 2105 359 2248 2250
refl 2092
law 2252
subst 2235 359 2105 2251 2253
subst 2104 2203 2107 2233 2254
subst 2104 2107 2102 2202 2255
subst 2103 2092 2102 2256 2253
+ 2101 51
+ 17 17
+ 51 2259
+ 2260 51
= 2261 1
+ 2100 51
+ 51 2263
+ 2259 51
+ 51 2265
= 2266 221
= 2265 1
+ 5 2207
+ 17 2211
= 2270 25
refl 2269
law 2272
subst 2271 2207 2106 2210 2273
+ 2259 1
+ 17 25
= 2275 2276
= 164 2122
all 2278
spec 23 5 922
spec 2279 5 2280
spec 2277 51 2281
subst 2268 2269 2114 2274 2282
subst 2268 2114 2101 2128 2283
refl 2264
law 2285
subst 2267 2263 2101 2284 2286
+ 2260 1
+ 51 2275
= 2288 2289
spec 2137 2100 2138
spec 2290 51 2291
subst 2262 2264 2102 2287 2292
s 2101
= 1 2261
+ 2101 0
s 2296
+ 2260 0
s 2298
= 2299 198
add0 2101
law 2301
refl 2297
law 2303
subst 2300 2296 2101 2302 2304
addS 2101 0
law 2306
subst 2262 2297 2294 2305 2307
refl 2258
law 2309
subst 2295 2258 2294 2308 2310
= 2021 198
+ 1 51
= 1851 2313
= 1850 1
* 2105 5
* 2105 17
= 2317 1
+ 2152 2152
+ 2154 2154
= 2320 1
+ 5 2152
+ 17 2154
= 2323 25
refl 2322
law 2325
subst 2324 2152 5 2160 2326
= 2320 2164
refl 2319
law 2329
subst 2328 2152 5 2160 2330
subst 2321 2322 2100 2327 2331
spec 2193 5 2199
subst 2318 2319 2100 2332 2333
= 1850 1222
refl 849
law 2336
subst 2335 359 2105 2251 2337
subst 2315 2316 2100 2334 2338
subst 2314 849 2100 2339 1950
subst 1853 2263 2101 2284 2340
refl 2066
law 2342
subst 2312 850 2101 2341 2343
subst 2096 2294 2258 2311 2344
subst 2096 2258 2102 2293 2345
subst 2096 2102 2092 2257 2346
mp 2095 2099 2347
mp 2079 2094 2348
= 1832 1851
imp 2350 89
all 2351
imp 2352 89
= 2071 849
imp 2354 89
all 2355
imp 2356 89
= 2085 1850
imp 2358 89
all 2359
imp 2360 89
= 1855 5
imp 2362 89
all 2363
imp 2364 89
imp 2365 2089
imp 2361 2366
* 359 475
+ 2368 1
= 2369 17
imp 2370 89
all 2371
imp 2372 89
= 2369 5
imp 2374 89
all 2375
imp 2376 89
imp 113 2377
imp 2373 2378
all 2379
spec 130 2092 922
spec 2380 371 2381
spec 2367 850 2382
+ 359 1
= 2384 359
imp 2385 89
all 2386
imp 2387 89
= 498 5
imp 2389 89
all 2390
imp 2391 89
= 2085 849
imp 2393 89
all 2394
imp 2395 89
imp 2392 2396
imp 2388 2397
= 1855 849
imp 2399 89
all 2400
imp 2401 89
imp 113 2402
imp 2388 2403
all 2404
= 2384 117
imp 2406 89
all 2407
imp 2408 89
= 1855 153
imp 2410 89
all 2411
imp 2412 89
imp 113 2413
imp 2409 2414
all 2415
all 2416
spec 162 359 922
spec 2417 359 2418
spec 2405 6 2419
spec 2398 1 2420
spec 97 359 922
mp 2388 2421 2422
spec 473 1 922
spec 472 5 2424
mp 2020 2425 922
mp 191 2423 2426
mp 2357 2383 2427
= 849 1
imp 2429 2365
spec 115 371 922
spec 2430 850 2431
mp 851 2432 922
mp 2353 2428 2433
mp 2075 2349 2434
mp 2026 2069 2435
spec 97 850 922
mp 2032 2436 2437
mp 2026 2027 2438
mp 89 922 2439
intro 2440
s 1850
+ 2442 1
= 2443 1850
imp 2444 89
all 2445
imp 2446 89
spec 186 849 922
= 1855 1850
imp 2449 89
all 2450
imp 2451 89
s 1868
+ 2453 1
= 2454 1868
imp 2455 89
all 2456
imp 2457 89
= 1869 5
imp 2459 89
all 2460
imp 2461 89
= 2454 5
imp 2463 89
all 2464
imp 2465 89
imp 2462 2466
imp 2458 2467
s 2051
+ 2469 1
= 2470 17
imp 2471 89
all 2472
imp 2473 89
= 2470 5
imp 2475 89
all 2476
imp 2477 89
imp 113 2478
imp 2474 2479
all 2480
s 849
spec 130 2482 922
spec 2481 849 2483
spec 2468 849 2484
= 1832 1850
imp 2486 89
all 2487
imp 2488 89
= 2443 849
imp 2490 89
all 2491
imp 2492 89
= 2454 1850
imp 2494 89
all 2495
imp 2496 89
imp 2365 2466
imp 2497 2498
spec 2481 371 2483
spec 2499 849 2500
= 2482 371
= 2442 1
imp 2503 2466
spec 115 2482 922
spec 2504 371 2505
= 1 849
refl 371
law 2508
subst 2507 371 850 922 2509
subst 1852 850 2101 2341 1950
s 2100
= 1 2265
+ 2100 0
s 2514
+ 2259 0
s 2516
= 2517 198
add0 2100
law 2519
refl 2515
law 2521
subst 2518 2514 2100 2520 2522
addS 2100 0
law 2524
subst 2268 2515 2512 2523 2525
refl 2263
law 2527
subst 2513 2263 2512 2526 2528
= 2442 198
refl 2482
law 2531
subst 2530 849 2100 2339 2532
subst 2503 2512 2263 2529 2533
subst 2503 2263 2101 2284 2534
subst 2503 2101 850 2511 2535
subst 2503 850 371 2510 2536
mp 2502 2506 2537
mp 2493 2501 2538
spec 2405 1 2419
spec 2404 5 2540
mp 2388 2541 2422
mp 209 2542 922
mp 2489 2539 2543
mp 2447 2485 2544
spec 97 849 922
mp 2452 2545 2546
mp 2447 2448 2547
mp 89 922 2548
intro 2549
mp 2020 2441 2550
intro 2551
dne 2552
intro 2553
gen 2554
gen 2555
mp 854 2019 2556
intro 2557
imp 1665 385
spec 387 5 922
spec 2559 1 2560
mp 383 2561 922
imp 196 989
imp 989 196
imp 2564 89
imp 2563 2565
imp 196 993
imp 993 196
imp 2568 89
imp 2567 2569
imp 2570 89
imp 1665 2571
= 70 132
imp 2573 89
all 2574
imp 2575 89
imp 196 2576
imp 2576 196
imp 2578 89
imp 2577 2579
imp 2580 89
imp 824 2581
all 2582
spec 802 5 922
spec 2583 359 2584
spec 2572 1 2585
mp 383 2586 922
mp 2563 922 922
intro 2588
intro 2589
mp 2566 2587 2590
intro 2591
dne 2592
mp 196 2593 922
mp 989 1582 2594
mp 887 922 2595
intro 2596
mp 197 2562 2597
intro 2598
gen 2599
intro 2600
mp 843 922 2601
= 0 51
= 221 51
imp 2604 89
all 2605
imp 2606 89
= 0 1
imp 2608 89
imp 225 2609
spec 194 0 922
spec 2610 51 2611
spec 231 0 922
mp 2607 2612 2613
spec 1731 1 922
mp 383 2615 922
imp 1665 196
all 2617
imp 887 2618
imp 2618 887
imp 2620 89
imp 2619 2621
spec 838 5 922
mp 2619 922 922
intro 2624
intro 2625
mp 2622 2623 2626
intro 2627
dne 2628
mp 887 2629 922
spec 2617 1 2630
mp 383 2631 922
subst 361 1 0 2632 1947
subst 2608 1 51 2616 2633
mp 2603 2614 2634
mp 89 922 2635
intro 2636
gen 2637
mp 1728 1730 2638
intro 2639
dne 2640
intro 2641
intro 2642
mp 844 2602 2643
intro 2644
gen 2645
mp 848 2558 2646
intro 2647
+ 117 69
+ 0 70
= 2649 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 317 196
all 2658
imp 225 2659
imp 2657 2660
spec 830 1 922
spec 829 0 2662
spec 2661 359 2663
mp 1509 2664 1617
= 2105 359
spec 364 51 922
= 1 359
refl 359
law 2669
subst 2668 359 2105 2251 2670
mp 2666 2667 2671
intro 2672
mp 366 2665 2673
intro 2674
mp 834 922 2675
spec 2617 1 922
mp 383 2677 922
subst 1542 1 0 2678 1775
mp 1519 922 2679
intro 2680
gen 2681
mp 1728 1730 2682
intro 2683
dne 2684
mp 1509 1512 2685
mp 397 1501 2686
intro 2687
mp 835 2676 2688
intro 2689
gen 2690
mp 839 2648 2691
intro 2692
= 498 17
imp 2694 89
all 2695
imp 2696 89
= 174 132
imp 2698 89
all 2699
imp 2700 89
imp 327 109
imp 2701 2702
imp 657 2703
all 2704
spec 647 5 922
spec 2705 1 2706
spec 645 17 2707
+ 477 153
= 2709 544
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
+ 734 450
= 449 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
+ 734 448
= 2725 451
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 458
imp 2724 2733
+ 117 735
+ 17 737
= 2735 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
= 1146 2736
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2743 2750
imp 1154 2751
all 2752
all 2753
spec 669 5 922
spec 2754 1 2755
spec 667 117 2756
spec 2734 17 2757
imp 270 1031
= 278 477
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 255 2764
imp 2765 89
imp 276 2766
imp 2767 89
imp 2759 2768
imp 2769 89
= 459 2717
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2770 2777
imp 295 1921
= 306 734
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 305 2784
imp 2785 89
imp 301 2786
imp 2787 89
imp 2779 2788
imp 2789 89
+ 1155 277
= 432 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2790 2798
all 2799
spec 554 117 922
spec 2800 5 2801
spec 2778 1 2802
mp 824 2803 922
mp 1768 2758 2804
mp 2716 2805 922
mp 551 2708 2806
mp 821 922 922
intro 2808
intro 2809
mp 823 922 2810
intro 2811
dne 2812
= 221 233
imp 2814 89
all 2815
imp 2816 89
= 221 475
imp 2818 89
all 2819
imp 2820 89
= 476 5
imp 2822 89
all 2823
imp 2824 89
imp 2825 225
imp 2821 2826
imp 113 225
imp 301 2828
all 2829
spec 130 51 922
spec 2830 173 2831
spec 2827 5 2832
= 2 117
imp 2834 89
all 2835
imp 2836 89
imp 102 231
spec 180 0 922
spec 2838 17 2839
spec 102 17 922
mp 2837 2840 2841
mp 2817 2833 2842
mp 2697 2843 922
mp 301 2813 2844
mp 305 922 922
intro 2846
intro 2847
mp 819 2845 2848
intro 2849
dne 2850
mp 305 2807 2851
mp 2697 2852 922
intro 2853
gen 2854
intro 2855
intro 2856
gen 2857
gen 2858
gen 2859
mp 831 2693 2860
intro 2861
+ 132 153
= 2863 433
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
+ 0 450
= 459 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 421
spec 446 5 922
spec 2879 17 2880
+ 477 448
= 2882 451
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
+ 17 568
= 2890 581
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 657 2897
all 2898
spec 470 5 922
spec 2899 1 2900
spec 468 17 2901
mp 551 2902 1057
subst 2889 1 0 922 2903
mp 2870 2881 2904
intro 2905
mp 795 922 2906
imp 270 196
= 278 0
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 255 2913
imp 2914 89
imp 276 2915
imp 2916 89
imp 2908 2917
imp 2918 89
imp 2919 89
all 2920
imp 787 89
all 2922
imp 2923 89
spec 321 0 922
spec 2924 5 2925
= 117 0
imp 2927 196
= 221 132
imp 2929 89
all 2930
imp 2931 89
+ 450 5
= 2933 0
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 327 2938
imp 2939 89
imp 2932 2940
imp 2941 89
imp 2928 2942
imp 2943 89
imp 2944 196
spec 789 17 922
spec 2945 1 2946
mp 2919 2947 922
= 2882 2871
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 109
imp 109 2955
imp 2957 89
imp 2956 2958
= 17 132
imp 2927 2960
= 498 132
imp 2962 89
all 2963
imp 2964 89
+ 450 117
= 2966 477
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2965 2971
imp 2972 89
imp 2932 2973
imp 2974 89
imp 2961 2975
imp 2976 89
+ 734 568
+ 0 571
= 2978 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 519
imp 519 2986
imp 2988 89
imp 2987 2989
imp 2990 89
imp 2944 2991
imp 2977 2992
= 5 477
imp 698 2994
= 709 734
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 708 3000
imp 3001 89
imp 704 3002
imp 3003 89
imp 2995 3004
imp 3005 89
imp 698 196
= 722 0
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 512 3012
imp 3013 89
imp 704 3014
imp 3015 89
imp 3007 3016
imp 3017 89
+ 1155 735
+ 0 737
= 3019 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 109
imp 109 3027
imp 3029 89
imp 3028 3030
imp 3031 89
imp 3018 3032
imp 3006 3033
all 3034
= 477 0
= 5 734
imp 3036 3037
= 221 734
imp 3039 89
all 3040
imp 3041 89
= 174 734
imp 3043 89
all 3044
imp 3045 89
+ 737 17
= 3047 1155
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3046 3052
imp 3053 89
imp 3042 3054
imp 3055 89
imp 3038 3056
imp 3057 89
imp 3036 296
= 7 734
imp 3060 89
all 3061
imp 3062 89
+ 737 5
= 3064 117
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3063 3069
imp 3070 89
imp 3042 3071
imp 3072 89
imp 3059 3073
imp 3074 89
+ 1167 1156
= 3076 1159
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 109
imp 109 3083
imp 3085 89
imp 3084 3086
imp 3087 89
imp 3075 3088
imp 3058 3089
all 3090
all 3091
= 734 0
imp 3093 699
= 221 1155
imp 3095 89
all 3096
imp 3097 89
= 174 1155
imp 3099 89
all 3100
imp 3101 89
+ 1158 17
= 3103 132
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3098 3110
imp 3111 89
imp 3094 3112
imp 3113 89
imp 3093 296
= 7 1155
imp 3116 89
all 3117
imp 3118 89
+ 1158 5
= 3120 117
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
imp 3098 3127
imp 3128 89
imp 3115 3129
imp 3130 89
+ 477 1168
+ 132 1170
= 3132 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 109
imp 109 3140
imp 3142 89
imp 3141 3143
imp 3144 89
imp 3131 3145
imp 3114 3146
all 3147
all 3148
all 3149
spec 756 17 922
spec 3150 117 3151
spec 3092 0 3152
spec 3035 5 3153
spec 2993 1 3154
mp 770 3155 922
mp 2919 3156 922
mp 2956 922 922
intro 3158
intro 3159
mp 2959 3157 3160
intro 3161
dne 3162
= 277 132
imp 3164 89
all 3165
imp 3166 89
= 450 5
imp 3168 89
all 3169
imp 3170 89
= 2890 2979
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3171 3178
spec 600 17 922
spec 3179 117 3180
mp 3167 3181 922
mp 2955 3163 3182
subst 519 1 0 2948 3183
mp 295 922 3184
intro 3185
gen 3186
mp 2921 2926 3187
intro 3188
dne 3189
intro 3190
mp 796 2907 3191
intro 3192
intro 3193
gen 3194
gen 3195
gen 3196
mp 803 2862 3197
intro 3198
= 0 0
imp 295 3200
+ 70 0
= 3202 0
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 301 3207
imp 3208 89
imp 301 3209
imp 3210 89
imp 3201 3211
imp 3212 89
= 759 0
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 642 3218
imp 3219 89
imp 276 3220
imp 3221 89
imp 323 3222
imp 3223 89
imp 2919 109
imp 3224 3225
imp 2927 295
+ 450 17
= 3228 0
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 2701 3233
imp 3234 89
imp 2932 3235
imp 3236 89
imp 3227 3237
imp 3238 89
imp 2944 109
imp 3239 3240
all 3241
all 3226
all 3243
spec 775 0 922
spec 3244 5 3245
spec 3242 1 3246
spec 3226 0 3247
mp 787 3248 922
refl 0
law 3250
intro 3251
mp 3201 922 3252
mp 301 922 922
* 5 0
+ 3255 0
= 3256 0
spec 3204 0 922
* 17 0
+ 3259 0
= 3260 1
+ 0 0
add0 0
law 3263
+ 1 0
= 3260 3265
mul0 5
law 3267
refl 3256
law 3269
subst 3266 3255 0 3268 3270
subst 3261 3262 0 3264 3271
mp 3257 3258 3272
intro 3273
mp 3206 3254 3274
intro 3275
intro 3276
mp 3210 3253 3277
intro 3278
mp 3213 3249 3279
intro 3280
gen 3281
gen 3282
mp 790 3199 3283
intro 3284
imp 270 89
imp 2965 761
imp 3287 89
= 3228 477
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 2701 3293
imp 3294 89
= 117 17
imp 502 3290
imp 3297 89
imp 3296 89
imp 109 3299
= 476 477
imp 3301 89
all 3302
imp 3303 89
+ 448 117
= 3305 477
imp 3306 89
imp 3304 3307
imp 3308 89
+ 478 1
= 3310 734
imp 3311 89
all 3312
imp 3313 89
* 477 17
+ 3315 132
= 3316 734
imp 3317 89
imp 3314 3318
imp 3319 89
+ 568 1
= 3321 734
imp 3322 89
imp 3063 3323
imp 3324 89
= 132 1
imp 3326 89
imp 37 3327
imp 3328 89
imp 3325 3329
imp 3320 3330
s 734
+ 3332 1
= 3333 1155
imp 3334 89
all 3335
imp 3336 89
* 734 117
+ 3338 477
= 3339 1155
imp 3340 89
imp 3337 3341
imp 3342 89
+ 735 1
= 3344 1155
imp 3345 89
imp 3119 3346
imp 3347 89
= 477 1
imp 3349 89
imp 518 3350
imp 3351 89
imp 3348 3352
imp 3343 3353
all 3354
= 498 1167
imp 3356 89
all 3357
imp 3358 89
* 1155 132
+ 3360 17
= 3361 1167
imp 3362 89
imp 3359 3363
imp 3364 89
= 7 1167
imp 3366 89
all 3367
imp 3368 89
+ 1156 1
= 3370 1167
imp 3371 89
imp 3369 3372
imp 3373 89
= 132 5
imp 3375 520
imp 3376 89
imp 3374 3377
imp 3365 3378
all 3379
all 3380
v n9
= 498 3382
imp 3383 89
all 3384
imp 3385 89
* 1167 117
+ 3387 17
= 3388 3382
imp 3389 89
imp 3386 3390
imp 3391 89
= 7 3382
imp 3393 89
all 3394
imp 3395 89
+ 1168 1
= 3397 3382
imp 3398 89
imp 3396 3399
imp 3400 89
imp 3401 522
imp 3392 3402
all 3403
all 3404
all 3405
v n10
= 504 3407
imp 3408 89
imp 502 3409
imp 3410 89
= 513 3407
imp 3412 89
imp 512 3413
imp 3414 89
imp 3415 522
imp 3411 3416
all 3417
all 3418
all 3419
all 3420
spec 529 477 922
spec 3421 132 3422
spec 3406 5 3423
spec 3381 117 3424
spec 3355 1 3425
spec 3331 17 3426
mp 3309 3427 922
mp 3298 3428 922
mp 3296 922 922
intro 3430
intro 3431
mp 3300 3429 3432
intro 3433
dne 3434
intro 3435
mp 502 922 922
mp 3289 3437 922
intro 3438
mp 3298 3436 3439
mp 3296 922 3440
intro 3441
gen 3442
mp 3291 922 3443
intro 3444
dne 3445
intro 3446
mp 3292 922 922
intro 3448
intro 3449
mp 3294 922 3450
intro 3451
dne 3452
mp 3292 3447 3453
intro 3454
mp 2701 922 922
intro 3456
intro 3457
mp 3294 922 3458
intro 3459
dne 3460
mp 2701 3455 3461
intro 3462
= 5 132
imp 2927 3464
imp 2932 3295
imp 3466 89
imp 3465 3467
mp 3466 922 922
intro 3469
intro 3470
mp 3468 922 3471
intro 3472
dne 3473
= 0 117
imp 3475 89
= 2 132
imp 3477 89
all 3478
imp 3479 89
imp 2609 225
imp 102 3481
spec 215 0 922
spec 3482 117 3483
spec 102 117 922
mp 3480 3484 3485
subst 196 0 117 922 3251
mp 2927 922 3487
intro 3488
mp 3476 3486 3489
mp 2932 3474 3490
mp 3295 3463 3491
intro 3492
mp 2965 922 922
mp 760 3494 922
intro 3495
mp 3288 3493 3496
mp 37 922 3497
intro 3498
gen 3499
mp 762 922 3500
intro 3501
dne 3502
intro 3503
mp 763 922 922
intro 3505
intro 3506
mp 765 922 3507
intro 3508
dne 3509
mp 763 3504 3510
intro 3511
mp 642 922 922
intro 3513
intro 3514
mp 765 922 3515
intro 3516
dne 3517
mp 642 3512 3518
intro 3519
mp 767 922 922
intro 3521
intro 3522
mp 769 922 3523
intro 3524
dne 3525
= 0 17
imp 3527 89
spec 3482 17 3483
mp 2837 3529 2841
subst 196 0 17 922 3251
mp 270 922 3531
intro 3532
mp 3528 3530 3533
mp 276 3526 3534
mp 766 3520 3535
mp 109 922 3536
intro 3537
mp 272 922 922
intro 3539
intro 3540
mp 288 922 3541
intro 3542
dne 3543
mp 270 3544 922
subst 361 1 117 3545 1947
mp 758 922 922
intro 3547
intro 3548
mp 769 922 3549
intro 3550
dne 3551
mp 270 3552 922
subst 519 117 1 3546 3553
mp 109 922 3554
intro 3555
mp 3286 3538 3556
intro 3557
dne 3558
intro 3559
intro 3560
gen 3561
gen 3562
gen 3563
gen 3564
mp 776 3285 3565
intro 3566
imp 698 89
+ 132 1156
+ 17 1158
= 3569 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
= 498 734
imp 3578 89
all 3579
imp 3580 89
imp 3063 519
imp 3581 3582
imp 3577 3583
+ 117 1168
+ 17 1170
= 3585 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3119 109
imp 3102 3594
imp 3593 3595
all 3596
spec 647 132 922
spec 3597 5 3598
spec 3584 1 3599
= 736 2736
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
+ 477 737
= 2735 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
+ 734 1158
= 3569 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
+ 734 1156
= 3624 3570
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 3577
imp 3623 3632
+ 117 1170
= 3132 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
= 3132 3586
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3593 3648
imp 3641 3649
all 3650
* 3382 5
+ 132 3652
* 3382 1
+ 117 3654
= 3653 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
+ 117 3652
+ 17 3654
= 3663 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
= 3653 3664
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3671 3678
imp 3662 3679
all 3680
all 3681
spec 669 132 922
spec 3682 5 3683
spec 3651 117 3684
spec 3633 1 3685
imp 3036 1031
= 3064 477
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3063 3692
imp 3693 89
imp 3042 3694
imp 3695 89
imp 3687 3696
imp 3697 89
+ 17 1156
= 3699 3616
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3698 3706
spec 2800 132 2801
spec 3707 5 3708
mp 720 3709 922
mp 3615 3686 3710
+ 477 1158
= 3624 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
= 1157 3570
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 3631
imp 3719 3727
+ 1155 1168
= 3729 3634
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
= 3729 3586
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3593 3743
imp 3736 3744
all 3745
spec 3682 117 3683
spec 3746 17 3747
spec 3728 1 3748
mp 745 3749 922
+ 17 735
= 3751 738
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
+ 117 1156
= 3759 3570
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
+ 117 1158
= 3699 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3766 3774
+ 17 1168
= 3776 3634
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3593 3783
all 3784
spec 470 132 922
spec 3785 1 3786
spec 3775 17 3787
imp 3036 271
= 3064 132
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3063 3794
imp 3795 89
imp 3042 3796
imp 3797 89
imp 3789 3798
imp 3799 89
= 3699 3712
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3800 3807
spec 1053 132 1054
spec 3808 1 3809
mp 733 3810 922
mp 3758 3788 3811
mp 2750 3750 3812
mp 3607 3711 3813
mp 2743 3600 3814
mp 717 922 922
intro 3816
intro 3817
mp 719 922 3818
intro 3819
dne 3820
= 0 132
imp 3822 89
= 2 477
imp 3824 89
all 3825
imp 3826 89
spec 3482 132 3483
spec 102 132 922
mp 3827 3828 3829
subst 196 0 132 922 3251
mp 698 922 3831
intro 3832
mp 3823 3830 3833
mp 704 3821 3834
mp 708 922 922
intro 3836
intro 3837
mp 715 3835 3838
intro 3839
dne 3840
mp 708 3815 3841
mp 730 922 922
intro 3843
intro 3844
mp 732 922 3845
intro 3846
dne 3847
mp 704 3848 3834
mp 512 922 922
intro 3850
intro 3851
mp 728 3849 3852
intro 3853
dne 3854
mp 512 3842 3855
mp 109 922 3856
intro 3857
mp 721 922 922
intro 3859
intro 3860
mp 732 922 3861
intro 3862
dne 3863
mp 698 3864 922
subst 361 1 17 3865 1947
+ 477 681
+ 132 48
= 3867 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 3296
imp 3296 3875
imp 3877 89
imp 3876 3878
+ 734 681
= 3880 683
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 3326
imp 3326 3887
imp 3889 89
imp 3888 3890
imp 3891 89
spec 696 117 922
spec 3892 17 3893
mp 3876 922 922
intro 3895
intro 3896
mp 3879 3894 3897
intro 3898
dne 3899
+ 734 69
+ 477 70
= 3901 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
subst 3909 132 0 922 922
mp 3875 3900 3910
subst 3326 17 1 3866 3911
mp 700 922 922
intro 3913
intro 3914
mp 719 922 3915
intro 3916
dne 3917
mp 698 3918 922
subst 519 117 1 3912 3919
mp 109 922 3920
intro 3921
mp 3568 3858 3922
intro 3923
dne 3924
intro 3925
mp 746 922 3926
= 2735 738
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
= 736 1147
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
= 3624 1159
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3577 3631
imp 3948 3949
spec 3746 5 3747
spec 3950 17 3951
= 3699 1159
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3577 3959
spec 3785 5 3786
spec 3960 117 3961
mp 3615 3962 3710
mp 3941 3952 3963
subst 296 5 1 922 1971
subst 3807 1 5 3965 3811
mp 3934 3964 3966
intro 3967
mp 747 3927 3968
intro 3969
intro 3970
intro 3971
gen 3972
gen 3973
gen 3974
gen 3975
gen 3976
mp 757 3567 3977
intro 3978
* 0 17
+ 132 3980
= 3981 1
= 682 1
add0 17
law 3984
= 682 118
spec 49 1 922
refl 683
law 3988
subst 3986 48 0 3987 3989
subst 3983 2216 17 3985 3990
subst 3982 683 17 3991 922
= 1 3981
+ 117 0
add0 117
law 3995
= 3981 133
spec 49 5 922
refl 682
law 3999
subst 3997 681 0 3998 4000
subst 3982 3994 117 3996 4001
subst 3993 682 117 4002 4000
subst 3326 682 17 3992 4003
mp 3296 922 4004
intro 4005
gen 4006
mp 686 922 4007
intro 4008
dne 4009
mp 37 922 4010
intro 4011
gen 4012
mp 689 922 4013
intro 4014
dne 4015
intro 4016
mp 691 922 4017
+ 132 681
= 4019 683
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
+ 17 681
= 4027 683
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
spec 679 0 922
spec 4034 5 4035
subst 4026 5 1 922 4036
intro 4037
mp 692 4018 4038
intro 4039
gen 4040
gen 4041
mp 697 3979 4042
intro 4043
+ 5 3259
+ 5 70
= 4045 4046
imp 4047 89
all 4048
imp 4049 89
spec 676 0 922
+ 1 3255
= 4052 4052
spec 4048 0 922
refl 4052
law 4055
mp 4053 4054 4056
intro 4057
mp 4050 4051 4058
intro 4059
gen 4060
gen 4061
mp 680 4044 4062
intro 4063
= 3729 1171
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
+ 1167 3652
+ 734 3654
= 4072 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
* 1167 138
+ 1155 4081
= 4082 1171
imp 4083 89
all 4084
imp 4085 89
spec 4078 140 922
* 1155 140
+ 734 4088
* 1155 25
+ 132 4090
= 4089 4091
spec 4084 25 922
= 4082 1
+ 734 1196
+ 4095 1156
* 1167 132
+ 1155 4097
* 1167 17
+ 4098 4099
= 4100 1
+ 477 1403
+ 4102 1156
+ 734 3387
+ 4104 4099
= 4105 1
+ 1157 1403
+ 734 4099
+ 4108 3387
= 4109 1
+ 1159 1403
+ 3132 3387
= 4112 1
+ 1373 132
+ 1230 4114
* 1167 140
+ 477 4116
= 1 4117
= 4117 1
+ 1230 1373
+ 132 4120
* 5 1167
* 117 1167
+ 4122 4123
+ 477 4124
= 4125 1
+ 132 1373
+ 1230 4127
+ 477 4123
+ 4122 4129
+ 4122 1
= 4130 4131
spec 1363 1373 1364
refl 4128
law 4134
subst 4132 4127 4114 4133 4135
+ 477 4131
+ 4122 1361
= 4137 4138
+ 734 8
+ 734 1
+ 5 4141
= 4140 4142
all 4143
spec 34 132 922
spec 4144 1230 4145
spec 4139 1373 4146
subst 4126 4128 4115 4136 4147
= 4117 1361
= 4116 1
* 1155 42
* 1167 629
= 4152 1
+ 1158 1403
+ 1168 3387
= 4155 1
+ 1230 1403
+ 4122 3387
= 4158 4131
* 1 1167
= 1170 4160
spec 66 1155 922
spec 4161 17 4162
refl 4157
law 4164
subst 4159 1403 1373 4163 4165
+ 1 3387
= 4155 4167
spec 4161 1 4162
refl 4154
law 4170
subst 4168 1158 1230 4169 4171
subst 4156 4157 4120 4166 4172
* 1167 8
+ 1168 1170
= 4174 4175
* 3382 8
+ 3652 3654
= 4177 4178
all 4179
spec 74 1155 922
spec 4180 1 4181
spec 4176 17 4182
subst 4153 4154 4120 4173 4183
= 4116 1170
+ 1 117
= 118 4186
spec 15 17 922
spec 4187 1 4188
refl 4090
law 4190
subst 4185 25 42 4189 4191
subst 4150 4151 4120 4184 4192
refl 4091
law 4194
subst 4149 4090 4120 4193 4195
subst 4119 4121 4115 4148 4196
subst 4118 4091 4115 4197 4195
+ 1230 132
+ 4199 1373
+ 4122 477
+ 4201 4123
= 4202 1
+ 4201 1
= 4204 4138
* 17 3382
+ 4206 5
+ 4207 1
+ 4206 8
= 4208 4209
all 4210
spec 23 1230 922
spec 4211 132 4212
spec 4205 1373 4213
subst 4203 4128 4115 4136 4214
+ 4199 1403
+ 4201 3387
= 4217 4204
refl 4216
law 4219
subst 4218 1403 1373 4163 4220
= 4112 4167
= 3132 1
+ 132 1230
spec 1363 1230 1364
= 3132 1361
refl 1159
law 4227
subst 4226 1158 1230 4169 4228
subst 4223 4224 4199 4225 4229
refl 4111
law 4231
subst 4222 1159 4199 4230 4232
subst 4113 4216 4200 4221 4233
subst 4113 4200 4115 4215 4234
subst 4113 4115 4091 4198 4235
= 4109 4167
refl 4107
law 4238
subst 4237 1157 1159 922 4239
subst 4110 4111 4091 4236 4240
+ 1373 477
+ 1239 4242
= 1 4109
+ 1239 477
+ 4245 1373
* 17 1167
+ 4247 734
+ 4248 4123
= 4249 1
+ 477 1373
+ 1239 4251
+ 734 4123
+ 4247 4253
+ 4247 1
= 4254 4255
+ 1 734
= 4141 4257
spec 15 477 922
spec 4258 1373 4259
refl 4252
law 4261
subst 4256 4251 4242 4260 4262
+ 4248 1
+ 4247 4141
= 4264 4265
* 117 3382
+ 4267 5
+ 4268 1
+ 4267 8
= 4269 4270
all 4271
spec 23 1239 922
spec 4272 477 4273
spec 4266 1373 4274
subst 4250 4252 4243 4263 4275
+ 4245 1403
+ 4248 3387
= 4278 4264
refl 4277
law 4280
subst 4279 1403 1373 4163 4281
= 4108 1
+ 477 1239
spec 4258 1239 4259
= 4108 4141
spec 4161 5 4162
refl 1157
law 4288
subst 4286 1156 1239 4287 4289
subst 4283 4284 4245 4285 4290
subst 4237 1157 4245 4291 4239
subst 4110 4277 4246 4282 4292
subst 4110 4246 4243 4276 4293
subst 4244 4107 4243 4294 4239
+ 4242 1239
+ 4123 734
+ 4297 4247
= 4298 1
+ 1373 4245
+ 4123 4255
+ 4123 1
+ 4247 4302
= 4301 4303
* 132 3382
+ 4305 8
+ 4305 1
+ 5 4307
= 4306 4308
all 4309
spec 34 1373 922
spec 4310 1239 4311
spec 4304 477 4312
+ 1373 4284
+ 734 4247
+ 4123 4315
= 4316 4302
refl 4314
law 4318
subst 4317 4284 4245 4285 4319
+ 4297 1
+ 4123 4141
= 4321 4322
+ 4305 5
+ 4324 1
= 4325 4306
all 4326
spec 23 1373 922
spec 4327 477 4328
spec 4323 1239 4329
subst 4299 4314 4300 4320 4330
subst 4299 4300 4243 4313 4331
+ 4242 1156
+ 4297 4099
= 4334 4321
refl 4333
law 4336
subst 4335 1156 1239 4287 4337
+ 1 4099
= 4105 4339
= 4104 1
= 4104 4141
refl 4102
law 4343
subst 4342 1403 1373 4163 4344
subst 4341 4251 4242 4260 4345
refl 4103
law 4347
subst 4340 4102 4242 4346 4348
subst 4106 4333 4296 4338 4349
subst 4106 4296 4243 4332 4350
subst 4106 4243 4107 4295 4351
subst 4106 4107 4091 4241 4352
= 4100 4339
refl 4096
law 4355
subst 4354 4095 4102 922 4356
subst 4101 4103 4091 4353 4357
+ 1285 734
+ 1239 4359
= 1 4100
+ 4359 1239
* 132 1167
+ 4363 1155
+ 4364 4247
= 4365 1
+ 1239 734
+ 1285 4367
+ 4363 4255
+ 4363 1
+ 4247 4370
= 4369 4371
* 477 3382
+ 4373 8
+ 4373 1
+ 5 4375
= 4374 4376
all 4377
spec 34 1285 922
spec 4378 1239 4379
spec 4372 734 4380
+ 734 1239
+ 1285 4382
+ 1155 4247
+ 4363 4384
= 4385 4370
+ 1155 1
+ 1 1155
= 4387 4388
spec 15 734 922
spec 4389 1239 4390
refl 4383
law 4392
subst 4386 4382 4367 4391 4393
+ 4364 1
+ 4363 4387
= 4395 4396
+ 4373 5
+ 4398 1
= 4399 4374
all 4400
spec 23 1285 922
spec 4401 734 4402
spec 4397 1239 4403
subst 4366 4383 4368 4394 4404
subst 4366 4368 4360 4381 4405
+ 4359 1156
+ 4364 4099
= 4408 4395
refl 4407
law 4410
subst 4409 1156 1239 4287 4411
= 4098 1
+ 734 1285
spec 4389 1285 4390
= 4098 4387
spec 4161 117 4162
refl 4095
law 4418
subst 4416 1196 1285 4417 4419
subst 4413 4414 4359 4415 4420
subst 4354 4095 4359 4421 4356
subst 4101 4407 4362 4412 4422
subst 4101 4362 4360 4406 4423
subst 4361 4096 4360 4424 4356
+ 1239 1285
+ 734 4426
+ 4247 4363
+ 1155 4428
= 4429 1
+ 1239 4414
+ 1155 4363
+ 4247 4432
= 4433 4255
refl 4431
law 4435
subst 4434 4414 4359 4415 4436
+ 1155 4255
+ 4247 4387
= 4438 4439
+ 1167 8
+ 1167 1
+ 5 4442
= 4441 4443
all 4444
spec 34 734 922
spec 4445 1239 4446
spec 4440 1285 4447
subst 4430 4431 4360 4437 4448
= 4082 4387
= 4081 1
* 1155 629
* 1167 567
= 4453 1
+ 1156 1196
+ 4099 4097
= 4456 1
+ 1239 1196
+ 4247 4097
= 4459 4255
refl 4458
law 4461
subst 4460 1196 1285 4417 4462
+ 1 4097
= 4456 4464
refl 4455
law 4466
subst 4465 1156 1239 4287 4467
subst 4457 4458 4426 4463 4468
* 1167 25
+ 4099 1170
= 4470 4471
spec 4180 5 4181
spec 4472 117 4473
subst 4454 4455 4426 4469 4474
= 4081 1170
spec 1217 5 1218
refl 4088
law 4478
subst 4476 140 629 4477 4479
subst 4451 4452 4426 4475 4480
refl 4089
law 4482
subst 4450 4088 4426 4481 4483
subst 4094 4427 4360 4449 4484
subst 4094 4360 4096 4425 4485
subst 4094 4096 4091 4358 4486
mp 4092 4093 4487
intro 4488
mp 4086 4087 4489
intro 4490
mp 4080 922 4491
intro 4492
gen 4493
mp 1162 922 4494
intro 4495
dne 4496
mp 4071 922 4497
intro 4498
gen 4499
mp 1165 922 4500
intro 4501
dne 4502
mp 3948 922 4503
intro 4504
gen 4505
mp 584 922 4506
intro 4507
dne 4508
mp 3941 922 4509
intro 4510
gen 4511
mp 587 922 4512
intro 4513
dne 4514
intro 4515
intro 4516
gen 4517
gen 4518
gen 4519
gen 4520
mp 670 4064 4521
intro 4522
= 8 117
imp 4524 89
all 4525
imp 4526 89
imp 4527 519
imp 126 4528
spec 219 5 922
spec 4529 1 4530
+ 5 132
= 498 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 126
imp 664 4537
+ 5 477
= 174 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 113
imp 2743 4544
all 4545
spec 637 17 922
spec 4546 5 4547
spec 4538 1 4548
mp 458 4549 922
= 118 629
imp 4551 89
all 4552
imp 4553 89
= 133 5
imp 4555 89
all 4556
imp 4557 89
imp 4558 2392
imp 2965 4559
= 476 17
imp 4561 89
all 4562
imp 4563 89
imp 113 2825
imp 4564 4565
all 4566
spec 130 6 922
spec 4567 17 4568
spec 4560 42 4569
mp 642 4570 922
spec 4552 1 922
mp 2208 4572 4189
intro 4573
mp 4554 4571 4574
mp 633 4550 4575
mp 113 4531 4576
= 7 570
imp 4578 89
all 4579
imp 4580 89
= 174 4532
imp 4582 89
all 4583
imp 4584 89
imp 4585 113
imp 657 4586
spec 4546 1 4547
spec 4587 5 4588
+ 132 571
= 2890 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 664 4597
= 3751 1147
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 2743 4605
all 4606
spec 470 17 922
spec 4607 5 4608
spec 4598 1 4609
mp 458 4610 922
mp 467 4589 4611
= 118 570
imp 4613 89
all 4614
imp 4615 89
imp 4558 191
imp 2701 4617
+ 5 17
imp 113 2392
imp 2697 4620
all 4621
spec 130 198 922
spec 4622 17 4623
spec 4618 4619 4624
mp 255 4625 922
= 18 4619
spec 4614 5 922
spec 4187 5 4188
mp 4627 4628 4629
intro 4630
mp 4616 4626 4631
mp 4581 4612 4632
mp 209 4577 4633
intro 4634
intro 4635
intro 4636
gen 4637
gen 4638
gen 4639
mp 648 4523 4640
intro 4641
= 174 17
imp 4643 89
all 4644
imp 4645 89
spec 186 5 922
+ 629 1
= 4648 17
imp 4649 89
all 4650
imp 4651 89
= 498 567
imp 4653 89
all 4654
imp 4655 89
+ 567 1
= 4657 5
imp 4658 89
all 4659
imp 4660 89
imp 4661 2392
imp 4656 4662
spec 4567 42 4568
spec 4663 5 4664
mp 633 4665 922
imp 191 4661
imp 657 4667
+ 17 477
+ 4669 1
= 4670 5
imp 4671 89
all 4672
imp 4673 89
imp 191 4674
imp 2743 4675
all 4676
spec 627 17 922
spec 4677 1 4678
spec 4668 5 4679
mp 467 4680 4611
imp 126 89
imp 4682 255
spec 473 5 922
spec 4683 1 4684
mp 205 4685 922
mp 305 4681 4686
mp 4652 4666 4687
mp 4646 4647 4688
intro 4689
dne 4690
intro 4691
intro 4692
gen 4693
gen 4694
gen 4695
mp 638 4642 4696
intro 4697
= 25 173
imp 4699 89
all 4700
imp 4701 89
= 118 233
imp 4703 89
all 4704
imp 4705 89
imp 2392 126
imp 4706 4707
= 133 17
imp 4709 89
all 4710
imp 4711 89
imp 113 4558
imp 4712 4713
all 4714
spec 130 5 922
spec 4715 6 4716
spec 4708 1 4717
spec 107 5 922
mp 4702 4718 4719
mp 191 4720 922
+ 117 132
+ 4722 1
= 4723 17
imp 4724 89
all 4725
imp 4726 89
= 164 17
imp 4728 89
all 4729
imp 4730 89
= 4723 140
imp 4732 89
all 4733
imp 4734 89
+ 132 477
+ 4736 1
= 4737 138
imp 4738 89
all 4739
imp 4740 89
= 139 5
imp 4742 89
all 4743
imp 4744 89
= 4737 5
imp 4746 89
all 4747
imp 4748 89
imp 4745 4749
imp 4741 4750
+ 477 734
+ 4752 1
= 4753 17
imp 4754 89
all 4755
imp 4756 89
= 4753 5
imp 4758 89
all 4759
imp 4760 89
imp 113 4761
imp 4757 4762
all 4763
spec 130 570 922
spec 4764 25 4765
spec 4751 5 4766
= 118 117
imp 4768 89
all 4769
imp 4770 89
= 133 132
imp 4772 89
all 4773
imp 4774 89
= 1361 5
imp 4776 89
all 4777
imp 4778 89
+ 132 5
= 4737 4780
imp 4781 89
all 4782
imp 4783 89
imp 4779 4784
imp 4775 4785
= 1361 477
imp 4787 89
all 4788
imp 4789 89
+ 477 17
+ 4791 1
+ 477 5
= 4792 4793
imp 4794 89
all 4795
imp 4796 89
imp 113 4797
imp 4790 4798
all 4799
= 4141 117
imp 4801 89
all 4802
imp 4803 89
+ 734 17
+ 4805 1
= 4806 140
imp 4807 89
all 4808
imp 4809 89
imp 113 4810
imp 4804 4811
all 4812
all 4813
spec 149 17 922
spec 4814 17 4815
spec 4800 117 4816
spec 4786 1 4817
spec 97 17 922
mp 4771 4818 4819
= 571 5
imp 4821 89
all 4822
imp 4823 89
imp 197 4779
imp 4824 4825
spec 565 117 922
spec 4826 1 4827
+ 138 571
= 580 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 3171
imp 3171 4836
imp 4838 89
imp 4837 4839
+ 4791 737
= 736 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 4824
imp 4824 4848
imp 4850 89
imp 4849 4851
imp 4852 89
+ 602 1158
= 3759 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
= 737 5
imp 4862 89
all 4863
imp 4864 89
imp 4861 4865
imp 4865 4861
imp 4867 89
imp 4866 4868
imp 4869 89
all 4870
spec 617 117 922
spec 4871 17 4872
spec 4853 1 4873
mp 4837 922 922
intro 4875
intro 4876
mp 4840 4874 4877
intro 4878
dne 4879
= 1 140
refl 25
law 4882
subst 4881 25 5 922 4883
subst 3607 5 25 4884 922
mp 4836 4880 4885
mp 3171 4828 4886
mp 197 4887 922
mp 4558 4820 4888
mp 4735 4767 4889
= 140 1
imp 4891 4745
spec 115 25 922
spec 4892 5 4893
mp 110 4894 922
mp 4731 4890 4895
intro 4896
= 117 1
imp 4898 89
imp 2825 4899
spec 194 17 922
spec 4900 5 4901
mp 2697 4902 922
= 3994 1
= 3994 118
subst 361 1 0 922 1947
refl 2216
law 4907
subst 4905 0 1 4906 4908
subst 4904 25 5 922 4909
= 1 3994
subst 4911 2216 17 3985 4908
subst 4898 2216 5 4910 4912
mp 37 4903 4913
intro 4914
mp 197 4897 4915
mp 4727 922 4916
intro 4917
gen 4918
mp 112 4721 4919
intro 4920
dne 4921
intro 4922
intro 4923
gen 4924
gen 4925
gen 4926
mp 628 4698 4927
intro 4928
imp 3178 3171
spec 446 17 922
spec 4930 1 4931
+ 602 448
+ 3994 450
= 4933 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
+ 570 568
+ 2216 571
= 4942 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
= 649 2979
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4950 4957
+ 567 735
+ 570 737
= 4959 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 1154
all 4968
+ 567 1156
+ 570 1158
= 4970 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
= 3569 3767
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4978 4985
all 4986
all 4987
spec 592 17 922
spec 4988 1 4989
spec 4969 0 4990
spec 4958 5 4991
+ 132 117
+ 4993 568
= 4994 650
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
= 1 2216
refl 2214
law 5003
subst 5002 2214 5 2220 5004
refl 8
law 5006
spec 4598 8 4609
mp 610 5008 922
subst 4597 8 8 5007 5009
subst 5001 5 2214 5005 5010
mp 4941 4992 5011
mp 2878 4932 5012
intro 5013
mp 611 922 5014
= 4933 460
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
+ 4993 571
= 2890 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5001 5030
spec 4607 8 4608
spec 5031 5 5032
+ 132 0
+ 5034 571
= 2890 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 4957 4950
imp 1154 4967
all 5044
imp 4985 4978
all 5046
all 5047
spec 597 17 922
spec 5048 1 5049
spec 5045 0 5050
spec 5043 5 5051
spec 3179 1 3180
mp 421 5053 922
mp 2878 5052 5054
subst 5042 8 8 5007 5055
subst 5001 2214 5 2220 5056
mp 5022 5033 5057
intro 5058
mp 612 5015 5059
intro 5060
gen 5061
gen 5062
gen 5063
mp 618 4929 5064
intro 5065
= 449 2871
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
* 117 0
+ 17 5074
= 5075 433
imp 5076 89
all 5077
imp 5078 89
spec 5071 0 922
= 4045 2650
spec 5077 1 922
= 5075 1
= 153 1
+ 0 153
= 1 5085
= 5085 1
+ 0 1222
spec 3 1222 922
= 5085 2
refl 2650
law 5091
subst 5090 70 1222 1272 5092
subst 5087 5088 1222 5089 5093
subst 5086 2650 1222 5094 5092
subst 5084 1222 2650 5095 1272
= 1 153
refl 70
law 5098
subst 5097 70 5 922 5099
subst 519 70 2650 5096 5100
= 5075 25
mul0 17
law 5103
refl 4045
law 5105
subst 5102 3259 0 5104 5106
subst 5083 2214 5 2220 5107
subst 5083 5 2650 5101 5108
mp 5081 5082 5109
intro 5110
mp 5079 5080 5111
intro 5112
mp 5073 922 5113
intro 5114
gen 5115
mp 443 922 5116
intro 5117
dne 5118
intro 5119
gen 5120
gen 5121
mp 601 5066 5122
intro 5123
+ 117 477
+ 5125 735
+ 4722 737
= 5126 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
+ 132 734
+ 5135 1156
+ 4736 1158
= 5136 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
+ 5125 1193
= 5145 5127
imp 5146 89
all 5147
imp 5148 89
spec 5142 5 922
spec 5147 1 922
= 5145 1
+ 17 580
+ 117 1200
= 5154 1
+ 17 581
+ 117 1146
= 5157 1
* 1 477
+ 5159 570
+ 4722 735
= 1 5161
= 5161 1
+ 570 5159
+ 4722 1371
= 5165 1
+ 5159 117
+ 17 5167
+ 1371 1
+ 117 5169
+ 1371 118
= 5170 5171
+ 132 8
+ 5 133
= 5173 5174
all 5175
spec 34 17 922
spec 5176 5159 5177
spec 5172 117 5178
+ 117 5159
+ 17 5180
+ 132 1371
+ 117 5182
= 5183 118
spec 1217 5159 1218
refl 5181
law 5186
subst 5184 5180 5167 5185 5187
+ 117 133
= 4723 5189
+ 4780 1
= 5191 5173
all 5192
spec 23 17 922
spec 5193 117 5194
spec 5190 5159 5195
subst 5166 5181 5168 5188 5196
subst 5166 5168 5160 5179 5197
= 5161 4723
= 737 1237
spec 66 477 922
spec 5200 1 5201
refl 572
law 5203
subst 5199 571 5159 5202 5204
subst 5163 5164 5160 5198 5205
subst 5162 572 5160 5206 5204
= 5157 118
= 1146 133
subst 5209 571 5159 5202 1347
subst 1202 5180 5167 5185 5210
refl 5156
law 5212
subst 5208 581 5167 5211 5213
subst 5158 5168 5160 5179 5214
subst 5158 5160 572 5207 5215
= 5154 118
refl 5153
law 5218
subst 5217 580 581 922 5219
subst 5155 5156 572 5216 5220
* 5 477
+ 5222 567
= 1 5154
+ 5222 132
+ 17 5225
+ 1208 1
+ 117 5227
+ 1208 118
= 5228 5229
spec 5176 5222 5177
spec 5230 132 5231
+ 132 5222
spec 1363 5222 1364
= 1200 1361
spec 5200 5 5201
refl 580
law 5237
subst 5235 568 5222 5236 5238
subst 1201 5233 5225 5234 5239
subst 5217 580 5225 5240 5219
subst 5155 5226 5223 5232 5241
subst 5224 5153 5223 5242 5219
+ 567 5222
+ 5125 1208
= 5245 1
+ 17 5233
+ 477 1208
+ 117 5248
= 5249 118
refl 5247
law 5251
subst 5250 5233 5225 5234 5252
+ 5125 1
+ 117 1361
= 5254 5255
spec 5193 132 5194
spec 5256 5222 5257
subst 5246 5247 5226 5253 5258
subst 5246 5226 5223 5232 5259
= 5145 5254
refl 569
law 5262
subst 5261 568 5222 5236 5263
subst 5152 5244 5223 5260 5264
subst 5152 5223 5153 5243 5265
subst 5152 5153 572 5221 5266
mp 573 5151 5267
intro 5268
mp 5149 5150 5269
intro 5270
mp 5144 922 5271
intro 5272
gen 5273
mp 584 922 5274
intro 5275
dne 5276
mp 5134 922 5277
intro 5278
gen 5279
mp 587 922 5280
intro 5281
dne 5282
intro 5283
gen 5284
gen 5285
gen 5286
gen 5287
mp 598 5124 5288
intro 5289
= 1200 738
imp 5291 89
all 5292
imp 5293 89
spec 3717 5 922
spec 5292 1 922
= 5153 5156
+ 1 1200
+ 1 1146
= 5298 5299
= 1200 1146
imp 5300 5301
+ 1 4095
= 5303 13
= 4095 5
imp 5304 5305
all 5306
spec 46 580 922
spec 5307 581 5308
spec 5302 17 5309
= 1 5157
subst 5311 5156 5160 5215 5213
subst 5163 5160 5156 5312 5206
subst 5152 572 5156 5313 922
= 1 5145
subst 5315 569 5223 5265 5263
subst 5155 5223 569 5316 5242
subst 5155 569 5156 5314 5317
mp 5297 5310 5318
mp 582 5296 5319
intro 5320
mp 5294 5295 5321
intro 5322
mp 3719 922 5323
intro 5324
gen 5325
mp 575 922 5326
intro 5327
dne 5328
mp 745 922 5329
intro 5330
gen 5331
mp 578 922 5332
intro 5333
dne 5334
intro 5335
gen 5336
gen 5337
gen 5338
gen 5339
mp 593 5290 5340
intro 5341
+ 153 1
= 5343 17
imp 5344 89
all 5345
imp 5346 89
= 118 153
imp 5348 89
all 5349
imp 5350 89
= 133 151
imp 5352 89
all 5353
imp 5354 89
= 152 5
imp 5356 89
all 5357
imp 5358 89
imp 5359 4558
imp 5355 5360
= 1361 17
imp 5362 89
all 5363
imp 5364 89
imp 113 4779
imp 5365 5366
all 5367
spec 130 17 922
spec 5368 70 5369
spec 5361 5 5370
= 133 448
imp 5372 89
all 5373
imp 5374 89
imp 225 5375
spec 561 17 922
spec 5376 1 5377
spec 3482 1 3483
spec 102 1 922
mp 102 5379 5380
subst 196 0 1 922 3251
mp 196 922 5382
intro 5383
mp 2609 5381 5384
mp 225 5378 5385
mp 5351 5371 5386
imp 5084 5359
spec 115 70 922
spec 5388 5 5389
mp 441 5390 922
mp 5347 5387 5391
intro 5392
= 153 277
subst 5394 1 0 922 5099
subst 5084 3259 0 5104 5395
subst 519 70 0 5396 5100
mp 295 922 5397
intro 5398
mp 197 5393 5399
mp 122 922 5400
intro 5401
gen 5402
mp 443 922 5403
intro 5404
dne 5405
intro 5406
intro 5407
gen 5408
gen 5409
mp 566 5342 5410
intro 5411
* 17 51
+ 5413 1
= 5414 69
imp 5415 89
all 5416
imp 5417 89
= 25 5413
imp 5419 89
all 5420
imp 5421 89
* 117 51
= 118 5423
imp 5424 89
all 5425
imp 5426 89
+ 5423 1
= 5428 5
imp 5429 89
all 5430
imp 5431 89
imp 5432 126
imp 5427 5433
* 5 51
spec 4715 5435 4716
spec 5434 59 5436
= 5 5435
imp 519 126
spec 115 5 922
spec 5439 5435 5440
= 1 5413
spec 53 5 922
refl 5435
law 5444
subst 5442 5435 5 5443 5445
mp 5438 5441 5446
mp 5422 5437 5447
= 25 17
imp 5449 89
all 5450
imp 5451 89
= 5428 153
imp 5453 89
all 5454
imp 5455 89
imp 225 5456
imp 4771 5457
= 152 448
imp 5459 89
all 5460
imp 5461 89
imp 113 5462
imp 4775 5463
all 5464
= 1361 117
imp 5466 89
all 5467
imp 5468 89
+ 3315 1
= 5470 153
imp 5471 89
all 5472
imp 5473 89
imp 113 5474
imp 5469 5475
all 5476
all 5477
spec 162 5 922
spec 5478 5 5479
spec 5465 51 5480
spec 5458 1 5481
spec 97 5 922
mp 5452 5482 5483
mp 225 5484 922
mp 5418 5448 5485
intro 5486
gen 5487
gen 5488
mp 562 5412 5489
intro 5490
= 5343 132
imp 5492 89
imp 327 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 276 5498
imp 5499 89
imp 2908 5500
imp 5501 89
imp 5502 89
all 5503
imp 1934 89
imp 255 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 301 5510
imp 5511 89
imp 346 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
spec 354 17 922
spec 5517 5 5518
= 449 1022
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
spec 5524 1 922
+ 117 3259
= 4046 5528
spec 546 0 922
= 432 1
+ 153 17
= 5532 1
+ 132 5074
= 1 5534
= 5534 1
= 5534 133
refl 5528
law 5538
subst 5537 3259 0 5104 5539
subst 5536 3994 117 3996 5540
subst 5535 5528 117 5541 5539
= 152 477
imp 5543 89
imp 512 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 2932 5549
imp 5550 89
imp 3227 5551
imp 5552 89
imp 2927 1031
= 2933 477
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 327 5559
imp 5560 89
imp 2932 5561
imp 5562 89
imp 5554 5563
imp 5564 89
imp 5565 5492
imp 5553 5566
imp 698 295
= 5470 734
imp 5569 89
imp 3063 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 704 5575
imp 5576 89
imp 5568 5577
imp 5578 89
imp 698 1921
= 722 734
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 512 5585
imp 5586 89
imp 704 5587
imp 5588 89
imp 5580 5589
imp 5590 89
imp 5591 514
imp 5579 5592
all 5593
= 329 1155
imp 5595 89
imp 327 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 276 5601
imp 5602 89
imp 323 5603
imp 5604 89
= 1 734
imp 270 5606
= 278 1155
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 255 5612
imp 5613 89
imp 276 5614
imp 5615 89
imp 5607 5616
imp 5617 89
= 256 734
imp 5618 5619
imp 5605 5620
all 5621
all 5622
spec 542 117 922
spec 5623 17 5624
spec 5594 1 5625
spec 5567 5 5626
mp 5502 5627 922
mp 770 5628 922
subst 5533 117 5528 5542 5629
+ 1222 5
= 1 5532
= 5532 42
refl 306
law 5634
subst 5633 70 1222 1272 5635
subst 5632 306 5631 5636 5635
+ 5 1222
spec 2208 1222 2209
= 432 25
refl 4046
law 5641
subst 5640 70 1222 1272 5642
subst 5531 5638 5631 5639 5643
subst 5531 5631 306 5637 5644
subst 5531 306 5528 5630 5645
mp 5529 5530 5646
intro 5647
mp 548 5527 5648
intro 5649
mp 5526 922 5650
intro 5651
gen 5652
mp 5504 5519 5653
intro 5654
dne 5655
intro 5656
gen 5657
gen 5658
gen 5659
mp 555 5491 5660
intro 5661
imp 2927 270
+ 503 1
= 5664 477
imp 5665 89
imp 512 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 2932 5671
imp 5672 89
imp 5663 5673
imp 5674 89
imp 5565 333
imp 5675 5676
imp 2932 5677
imp 5591 517
imp 5579 5679
imp 704 5680
all 5681
imp 5619 89
imp 255 5683
imp 5684 89
imp 5618 5685
imp 5605 5686
imp 276 5687
all 5688
all 5689
spec 536 117 922
spec 5690 17 5691
spec 5682 5 5692
spec 5678 1 5693
mp 276 5694 3534
mp 340 5695 922
mp 289 5696 922
mp 257 922 922
intro 5698
intro 5699
mp 259 5697 5700
intro 5701
dne 5702
mp 257 922 5703
intro 5704
+ 328 5
= 5706 1
spec 3 1 922
= 5706 13
= 328 1
= 328 1222
refl 69
law 5712
subst 5711 17 0 922 5713
subst 5710 681 0 3998 5714
refl 256
law 5716
subst 5709 69 0 5715 5717
subst 5707 2 1 5708 5718
subst 5707 1 117 3545 5719
mp 257 922 5720
intro 5721
mp 3286 5705 5722
intro 5723
dne 5724
intro 5725
intro 5726
gen 5727
gen 5728
gen 5729
gen 5730
mp 543 5662 5731
intro 5732
mp 337 922 922
intro 5734
intro 5735
mp 339 922 5736
intro 5737
dne 5738
mp 276 5739 922
= 5706 132
imp 5741 89
imp 2701 5742
imp 5743 89
* 477 132
+ 5745 1
= 5746 734
imp 5747 89
imp 3063 5748
imp 5749 89
= 5 17
imp 5751 89
imp 4898 5752
+ 503 5
= 5754 477
imp 5755 89
imp 708 5756
imp 5757 89
+ 5745 17
= 5759 734
imp 5760 89
imp 3581 5761
imp 5762 89
imp 3325 3377
imp 5763 5764
= 476 1155
imp 5766 89
all 5767
imp 5768 89
* 734 477
+ 5770 117
= 5771 1155
imp 5772 89
imp 5769 5773
imp 5774 89
= 477 5
imp 5776 4899
imp 5777 89
imp 3348 5778
imp 5775 5779
all 5780
* 1155 734
+ 5782 17
= 5783 1167
imp 5784 89
imp 3359 5785
imp 5786 89
= 734 5
imp 5788 520
imp 5789 89
imp 3374 5790
imp 5787 5791
all 5792
all 5793
spec 3406 117 3423
spec 5794 5 5795
spec 5781 1 5796
spec 5765 17 5797
mp 5758 5798 922
mp 3298 5799 922
mp 5751 922 922
intro 5801
intro 5802
mp 5753 5800 5803
intro 5804
dne 5805
subst 5750 5 17 5806 922
intro 5807
mp 3298 5808 3439
mp 508 922 5809
intro 5810
gen 5811
mp 3291 922 5812
intro 5813
dne 5814
intro 5815
mp 3292 5816 3453
intro 5817
mp 2701 5818 3461
intro 5819
mp 2932 3474 922
mp 3295 5820 5821
intro 5822
mp 330 922 922
intro 5824
intro 5825
mp 332 922 5826
intro 5827
dne 5828
mp 330 5823 5829
intro 5830
mp 327 922 922
intro 5832
intro 5833
mp 332 922 5834
intro 5835
dne 5836
mp 327 5831 5837
intro 5838
mp 333 5839 922
mp 5744 922 5840
intro 5841
gen 5842
mp 335 5740 5843
intro 5844
dne 5845
intro 5846
intro 5847
intro 5848
gen 5849
gen 5850
gen 5851
gen 5852
mp 537 5733 5853
intro 5854
= 477 198
imp 5856 89
all 5857
spec 226 132 922
spec 2827 132 2832
mp 2817 5860 2842
intro 3437
intro 5862
mp 507 922 5863
intro 5864
dne 5865
mp 502 5861 5866
mp 704 5859 5867
= 132 17
imp 518 89
imp 5869 5870
imp 5871 89
= 476 6
imp 5873 89
all 5874
imp 5875 89
* 198 132
+ 5877 117
= 5878 734
imp 5879 89
imp 5876 5880
imp 5881 89
* 198 17
+ 5883 5
= 5884 734
imp 5885 89
imp 178 5886
imp 5887 89
= 118 477
imp 5889 89
all 5890
imp 5891 89
= 4141 5
imp 5893 89
all 5894
imp 5895 89
= 8 734
imp 5897 89
all 5898
imp 5899 89
imp 5900 3349
imp 5896 5901
spec 219 132 922
spec 5902 17 5903
= 498 173
imp 5905 89
all 5906
imp 5907 89
* 6 117
+ 5909 17
= 5910 1155
+ 58 132
= 5912 1155
= 8 132
imp 5914 89
all 5915
imp 5916 89
imp 5913 5917
imp 5911 5918
imp 5908 5919
= 476 233
imp 5921 89
all 5922
imp 5923 89
* 173 5
+ 5925 117
= 5926 1167
* 173 1
+ 5928 477
= 5929 1167
imp 5930 209
imp 5927 5931
imp 5924 5932
all 5933
= 3310 475
imp 5935 89
all 5936
imp 5937 89
* 233 5
+ 5939 132
= 5940 3382
+ 238 17
= 5942 3382
imp 5943 209
imp 5941 5944
imp 5938 5945
all 5946
all 5947
= 484 3407
= 487 3407
imp 5950 209
imp 5949 5951
imp 482 5952
all 5953
all 5954
all 5955
v n11
= 484 5957
= 487 5957
imp 5959 209
imp 5958 5960
imp 482 5961
all 5962
all 5963
all 5964
all 5965
spec 496 734 922
spec 5966 1 5967
spec 5956 5 5968
spec 5948 117 5969
spec 5934 17 5970
spec 5920 132 5971
mp 178 5972 922
mp 5885 5973 922
mp 5879 5974 922
mp 5469 5904 5975
= 3310 173
imp 5977 89
all 5978
imp 5979 89
* 6 477
+ 5981 132
= 5982 1155
+ 58 17
= 5984 1155
imp 5985 5900
imp 5983 5986
imp 5980 5987
= 3333 233
imp 5989 89
all 5990
imp 5991 89
+ 5925 477
= 5993 1167
+ 5928 117
= 5995 1167
imp 5996 209
imp 5994 5997
imp 5992 5998
all 5999
s 1155
+ 6001 1
= 6002 475
imp 6003 89
all 6004
imp 6005 89
+ 5939 734
= 6007 3382
imp 6008 5944
imp 6006 6009
all 6010
all 6011
spec 5956 117 5968
spec 6012 5 6013
spec 6000 132 6014
spec 5988 17 6015
mp 5876 6016 922
mp 5879 6017 922
mp 5885 6018 922
mp 5892 5976 6019
mp 5869 922 6020
+ 5877 5
= 5878 6022
= 1216 42
imp 6024 5869
= 1362 13
imp 6026 5776
all 6027
spec 46 117 922
spec 6028 5 6029
spec 6025 5877 6030
= 5982 1
= 1155 1
= 5910 5984
refl 132
law 6035
subst 1921 132 17 6020 6036
refl 5884
law 6038
subst 6034 17 132 6037 6039
= 1 5910
subst 6041 5884 734 922 6039
subst 6033 5884 6022 6040 6042
subst 6032 734 6022 6043 922
mp 6023 6031 6044
mp 518 6021 6045
intro 6046
intro 6047
mp 5885 922 922
intro 6049
intro 6050
mp 5887 922 6051
intro 6052
dne 6053
mp 5885 6048 6054
intro 6055
mp 178 922 922
intro 6057
intro 6058
mp 5887 922 6059
intro 6060
dne 6061
mp 178 6056 6062
intro 6063
+ 1248 17
= 6065 1155
imp 6066 89
imp 2392 6067
imp 6068 89
subst 6069 477 198 922 922
mp 5888 6064 6070
intro 6071
mp 5879 922 922
intro 6073
intro 6074
mp 5881 922 6075
intro 6076
dne 6077
mp 5879 6072 6078
intro 6079
mp 5876 922 922
intro 6081
intro 6082
mp 5881 922 6083
intro 6084
dne 6085
mp 5876 6080 6086
intro 6087
= 3310 5
imp 6089 89
all 6090
imp 6091 89
+ 5159 132
= 6093 1155
imp 6094 89
imp 6092 6095
imp 6096 89
subst 6097 477 198 922 922
mp 5882 6088 6098
mp 5872 922 6099
intro 6100
gen 6101
mp 5858 5868 6102
intro 6103
dne 6104
intro 6105
intro 6106
gen 6107
gen 6108
gen 6109
gen 6110
gen 6111
gen 6112
mp 530 5855 6113
intro 6114
* 478 17
+ 6116 132
s 6117
+ 6118 1
= 6119 6117
imp 6120 89
all 6121
imp 6122 89
spec 186 484 922
* 478 5
+ 6125 117
+ 6126 1
= 6127 6117
imp 6128 89
all 6129
imp 6130 89
= 6119 6126
imp 6132 89
all 6133
imp 6134 89
* 3332 117
+ 6136 477
s 6137
+ 6138 1
* 3332 17
+ 6140 132
= 6139 6141
imp 6142 89
all 6143
imp 6144 89
+ 6141 1
= 6146 5
imp 6147 89
all 6148
imp 6149 89
= 6139 5
imp 6151 89
all 6152
imp 6153 89
imp 6150 6154
imp 6145 6155
* 6001 132
+ 6157 734
s 6158
+ 6159 1
= 6160 17
imp 6161 89
all 6162
imp 6163 89
= 6160 5
imp 6165 89
all 6166
imp 6167 89
imp 113 6168
imp 6164 6169
all 6170
s 484
spec 130 6172 922
spec 6171 487 6173
spec 6156 484 6174
+ 6116 478
+ 6176 1
= 6177 6126
imp 6178 89
all 6179
imp 6180 89
= 6119 6176
imp 6182 89
all 6183
imp 6184 89
+ 6136 3332
= 6139 6186
imp 6187 89
all 6188
imp 6189 89
+ 6186 1
= 6191 5
imp 6192 89
all 6193
imp 6194 89
imp 6195 6154
imp 6190 6196
+ 483 475
spec 6171 6198 6173
spec 6197 487 6199
+ 6116 475
+ 6201 1
= 6202 6176
imp 6203 89
all 6204
imp 6205 89
= 6119 6201
imp 6207 89
all 6208
imp 6209 89
+ 6136 478
= 6139 6211
imp 6212 89
all 6213
imp 6214 89
+ 6211 1
= 6216 5
imp 6217 89
all 6218
imp 6219 89
imp 6220 6154
imp 6215 6221
+ 483 233
spec 6171 6223 6173
spec 6222 6198 6224
= 6172 6223
= 6118 1
imp 6227 6154
spec 115 6172 922
spec 6228 6223 6229
= 1 6201
addS 483 117
law 6232
refl 6223
law 6234
subst 6231 6223 6172 6233 6235
mp 6226 6230 6236
mp 6210 6225 6237
+ 6116 1
= 6239 6116
imp 6240 89
all 6241
imp 6242 89
+ 6136 1
= 6244 6136
imp 6245 89
all 6246
imp 6247 89
+ 6136 5
= 6216 6249
imp 6250 89
all 6251
imp 6252 89
imp 6092 6253
imp 6248 6254
+ 6157 1
= 6256 6157
imp 6257 89
all 6258
imp 6259 89
+ 6157 17
+ 6261 1
+ 6157 5
= 6262 6263
imp 6264 89
all 6265
imp 6266 89
imp 113 6267
imp 6260 6268
all 6269
s 1167
* 6271 477
+ 6272 1
= 6273 117
imp 6274 89
all 6275
imp 6276 89
+ 6272 17
+ 6278 1
= 6279 140
imp 6280 89
all 6281
imp 6282 89
imp 113 6283
imp 6277 6284
all 6285
all 6286
spec 149 483 922
spec 6287 483 6288
spec 6270 233 6289
spec 6255 475 6290
spec 97 483 922
mp 6243 6291 6292
mp 482 6293 922
mp 6206 6238 6294
mp 6185 6200 6295
+ 6125 1
= 6297 6126
imp 6298 89
all 6299
imp 6300 89
= 6177 6125
imp 6302 89
all 6303
imp 6304 89
= 6191 6140
imp 6306 89
all 6307
imp 6308 89
+ 6140 1
= 6310 5
imp 6311 89
all 6312
imp 6313 89
imp 6314 6195
imp 6309 6315
+ 6157 6001
+ 6317 1
= 6318 17
imp 6319 89
all 6320
imp 6321 89
= 6318 5
imp 6323 89
all 6324
imp 6325 89
imp 113 6326
imp 6322 6327
all 6328
spec 130 6198 922
spec 6329 486 6330
spec 6316 487 6331
* 478 173
+ 6333 1
= 6334 6125
imp 6335 89
all 6336
imp 6337 89
= 6177 6333
imp 6339 89
all 6340
imp 6341 89
* 3332 233
= 6191 6343
imp 6344 89
all 6345
imp 6346 89
+ 6343 1
= 6348 5
imp 6349 89
all 6350
imp 6351 89
imp 6352 6195
imp 6347 6353
* 475 6
spec 6329 6355 6330
spec 6354 486 6356
= 6198 6355
= 6176 1
imp 6359 6195
spec 115 6198 922
spec 6360 6355 6361
= 1 6333
mulS 475 5
law 6364
refl 6355
law 6366
subst 6363 6355 6198 6365 6367
mp 6358 6362 6368
mp 6342 6357 6369
= 3310 478
imp 6371 89
all 6372
imp 6373 89
= 3333 3332
imp 6375 89
all 6376
imp 6377 89
* 3332 5
= 6348 6379
imp 6380 89
all 6381
imp 6382 89
imp 2392 6383
imp 6378 6384
= 6002 6001
imp 6386 89
all 6387
imp 6388 89
* 6001 17
+ 6390 1
* 6001 5
= 6391 6392
imp 6393 89
all 6394
imp 6395 89
imp 113 6396
imp 6389 6397
all 6398
+ 6271 1
= 6400 117
imp 6401 89
all 6402
imp 6403 89
* 6271 17
+ 6405 1
= 6406 153
imp 6407 89
all 6408
imp 6409 89
imp 113 6410
imp 6404 6411
all 6412
all 6413
spec 162 475 922
spec 6414 475 6415
spec 6399 6 6416
spec 6385 1 6417
spec 97 475 922
mp 6374 6418 6419
mp 191 6420 922
mp 6338 6370 6421
mp 6305 6332 6422
= 487 487
spec 6299 17 922
refl 487
law 6426
mp 6424 6425 6427
intro 6428
mp 6301 6423 6429
mp 6181 6296 6430
mp 6135 6175 6431
= 487 484
= 6126 1
imp 6434 6150
spec 115 487 922
spec 6435 484 6436
= 1 6117
refl 484
law 6439
subst 6438 484 477 922 6440
subst 6434 477 484 6441 922
mp 6433 6437 6442
mp 6131 6432 6443
mp 6123 6124 6444
intro 6445
mp 191 6446 2426
intro 6447
dne 6448
intro 6449
intro 6450
intro 6451
gen 6452
gen 6453
gen 6454
gen 6455
gen 6456
gen 6457
mp 497 6115 6458
intro 6459
imp 361 89
spec 215 1 922
spec 214 5 6462
imp 4682 4527
spec 211 5 922
spec 6464 1 6465
mp 205 6466 922
mp 209 6463 6467
spec 5439 1 5440
subst 361 1 5 922 1947
mp 109 6469 6470
mp 113 922 6471
intro 6472
mp 6461 6468 6473
intro 6474
gen 6475
gen 6476
mp 474 6460 6477
intro 6478
= 649 4590
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
= 1146 3608
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
spec 6491 1 922
= 451 449
spec 6481 5 922
+ 132 3315
= 1 6497
refl 449
law 6499
subst 6498 449 451 922 6500
mp 6495 6496 6501
intro 6502
mp 6483 6494 6503
intro 6504
mp 6493 922 6505
intro 6506
gen 6507
mp 454 922 6508
intro 6509
dne 6510
mp 6486 922 6511
intro 6512
gen 6513
mp 457 922 6514
intro 6515
dne 6516
intro 6517
gen 6518
gen 6519
gen 6520
mp 471 6479 6521
intro 6522
+ 117 151
= 450 6524
imp 6525 89
all 6526
imp 6527 89
= 450 151
imp 6529 89
all 6530
imp 6531 89
= 571 4780
imp 6533 89
all 6534
imp 6535 89
= 571 132
imp 6537 89
all 6538
imp 6539 89
imp 6536 6540
imp 4824 6541
= 737 18
imp 6543 89
all 6544
imp 6545 89
= 737 17
imp 6547 89
all 6548
imp 6549 89
imp 6546 6550
imp 4865 6551
all 6552
spec 430 117 922
spec 6553 17 6554
spec 6542 153 6555
= 153 153
spec 6530 5 922
refl 153
law 6559
mp 6557 6558 6560
intro 6561
mp 6532 6556 6562
= 277 432
spec 6526 1 922
= 448 1
= 1 6524
refl 432
law 6568
subst 6567 432 433 922 6569
+ 0 448
= 1 6571
= 6571 1
+ 0 1248
spec 3 1248 922
= 6571 2
* 1 132
= 450 6577
spec 66 117 922
spec 6578 1 6579
refl 433
law 6581
subst 6576 277 1248 6580 6582
subst 6573 6574 1248 6575 6583
subst 6572 433 1248 6584 6582
subst 6566 1248 433 6585 6580
subst 6566 433 432 6570 6586
mp 6564 6565 6587
intro 6588
mp 6528 6563 6589
mp 903 922 6590
intro 6591
gen 6592
mp 436 922 6593
intro 6594
dne 6595
mp 413 922 6596
intro 6597
gen 6598
mp 439 922 6599
intro 6600
dne 6601
intro 6602
gen 6603
gen 6604
mp 447 6523 6605
intro 6606
= 277 4619
imp 6608 89
all 6609
imp 6610 89
= 450 17
imp 6612 89
all 6613
imp 6614 89
= 450 18
imp 6616 89
all 6617
imp 6618 89
imp 6619 3171
imp 6615 6620
= 571 17
imp 6622 89
all 6623
imp 6624 89
= 571 18
imp 6626 89
all 6627
imp 6628 89
imp 6629 4824
imp 6625 6630
all 6631
spec 425 17 922
spec 6632 1 6633
spec 6621 5 6634
mp 421 6635 922
spec 2208 1 2209
subst 3171 8 13 6637 922
mp 6611 6636 6638
intro 6639
intro 6640
gen 6641
gen 6642
gen 6643
mp 431 6607 6644
intro 6645
= 450 602
imp 6647 89
all 6648
= 571 117
imp 6650 89
all 6651
imp 6652 89
+ 4993 1
= 6654 132
imp 6655 89
all 6656
imp 6657 89
refl 17
law 6659
subst 271 17 0 922 6660
spec 92 132 922
subst 4865 0 17 6661 6662
intro 6663
= 118 0
imp 6665 89
all 6666
imp 6667 89
spec 408 17 922
+ 0 132
= 4723 6670
imp 6671 89
all 6672
imp 6673 89
+ 0 5
= 5191 6675
imp 6676 89
all 6677
imp 6678 89
= 133 0
imp 6680 89
all 6681
imp 6682 89
imp 6679 6683
+ 4793 1
= 6685 18
imp 6686 89
all 6687
imp 6688 89
imp 6689 5365
all 6690
spec 171 17 922
spec 6691 0 6692
spec 6684 117 6693
= 6654 6670
imp 6695 89
all 6696
imp 6697 89
= 4723 4993
imp 6699 89
all 6700
imp 6701 89
+ 477 132
= 4737 6703
imp 6704 89
all 6705
imp 6706 89
+ 6703 1
= 6708 5
imp 6709 89
all 6710
imp 6711 89
imp 6712 4749
imp 6707 6713
+ 0 117
spec 4764 602 4765
spec 6714 6715 6716
= 570 602
= 4722 1
imp 6719 4749
spec 115 570 922
spec 6720 602 6721
= 1 4993
spec 1217 17 1218
refl 602
law 6725
subst 6723 602 570 6724 6726
mp 6718 6722 6727
mp 6702 6717 6728
= 133 6670
imp 6730 89
all 6731
imp 6732 89
= 6708 477
imp 6734 89
all 6735
imp 6736 89
imp 4779 6712
imp 6737 6738
+ 734 477
+ 6740 1
= 6741 17
imp 6742 89
all 6743
imp 6744 89
= 6741 5
imp 6746 89
all 6747
imp 6748 89
imp 113 6749
imp 6745 6750
all 6751
spec 130 602 922
spec 6752 117 6753
spec 6739 6715 6754
mp 6658 6755 922
= 117 6715
imp 3326 4779
spec 115 117 922
spec 6758 6715 6759
= 1 6670
spec 3 117 922
refl 6715
law 6763
subst 6761 6715 117 6762 6764
mp 6757 6760 6765
mp 6733 6756 6766
mp 6698 6729 6767
mp 6674 6694 6768
mp 6668 6669 6769
mp 270 6664 6770
intro 6771
= 3321 132
imp 6773 89
all 6774
imp 6775 89
= 6654 568
imp 6777 89
all 6778
imp 6779 89
= 6708 1193
imp 6781 89
all 6782
imp 6783 89
+ 1193 1
= 6785 5
imp 6786 89
all 6787
imp 6788 89
imp 6789 6712
imp 6784 6790
spec 6752 450 6753
spec 6791 117 6792
= 602 450
= 4993 1
imp 6795 6712
spec 115 602 922
spec 6796 450 6797
= 1 568
refl 450
law 6800
subst 6799 450 602 922 6801
mp 6794 6798 6802
mp 6780 6793 6803
= 5470 132
imp 6805 89
all 6806
imp 6807 89
= 3321 3315
imp 6809 89
all 6810
imp 6811 89
= 6785 3338
imp 6813 89
all 6814
imp 6815 89
+ 3338 1
= 6817 5
imp 6818 89
all 6819
imp 6820 89
imp 6821 6789
imp 6816 6822
+ 1196 1
= 6824 17
imp 6825 89
all 6826
imp 6827 89
= 6824 5
imp 6829 89
all 6830
imp 6831 89
imp 113 6832
imp 6828 6833
all 6834
spec 130 450 922
spec 6835 448 6836
spec 6823 117 6837
= 4141 734
imp 6839 89
all 6840
imp 6841 89
= 6785 735
imp 6843 89
all 6844
imp 6845 89
imp 113 6846
imp 6842 6847
= 4387 1155
imp 6849 89
all 6850
imp 6851 89
+ 1403 1
= 6853 1156
imp 6854 89
all 6855
imp 6856 89
imp 113 6857
imp 6852 6858
all 6859
= 4442 117
imp 6861 89
all 6862
imp 6863 89
+ 4099 1
= 6865 153
imp 6866 89
all 6867
imp 6868 89
imp 113 6869
imp 6864 6870
all 6871
all 6872
spec 162 132 922
spec 6873 132 6874
spec 6860 1 6875
spec 6848 5 6876
spec 97 132 922
mp 4790 6877 6878
mp 209 6879 6467
mp 6812 6838 6880
= 448 117
= 3315 1
imp 6883 6821
spec 115 448 922
spec 6884 117 6885
mp 6882 6886 922
mp 6808 6881 6887
mp 6776 6804 6888
mp 6658 6772 6889
mp 6653 922 6890
intro 6891
= 737 132
imp 6893 89
all 6894
imp 6895 89
spec 6894 1 922
= 4590 4993
+ 1 735
= 6899 1216
= 735 132
imp 6900 6901
+ 1 1403
= 6903 13
= 1403 5
imp 6904 6905
all 6906
spec 46 571 922
spec 6907 117 6908
spec 6902 132 6909
= 736 1
+ 3315 571
+ 3338 735
= 6913 1
* 477 25
* 734 140
= 6916 1
= 6916 737
refl 6915
law 6919
subst 6918 25 5 922 6920
subst 6917 568 4993 922 6921
= 1 6916
* 734 118
+ 3338 737
= 6924 6925
* 1155 8
+ 1156 1158
= 6927 6928
all 6929
spec 74 477 922
spec 6930 17 6931
spec 6926 1 6932
subst 6923 6915 6912 6933 6920
subst 6914 6915 4993 6922 6934
= 736 6899
= 1 3338
refl 3315
law 6938
subst 6937 3315 132 922 6939
refl 4590
law 6941
subst 6936 132 3315 6940 6942
subst 6911 6912 4993 6935 6943
mp 6898 6910 6944
mp 6650 6897 6945
intro 6946
mp 6896 922 6947
intro 6948
gen 6949
mp 112 922 6950
intro 6951
dne 6952
mp 6653 922 6953
intro 6954
mp 205 6892 6955
intro 6956
dne 6957
mp 6653 922 6958
intro 6959
gen 6960
mp 6649 922 6961
intro 6962
dne 6963
mp 6615 922 6964
intro 6965
gen 6966
mp 412 922 6967
intro 6968
dne 6969
intro 6970
intro 6971
gen 6972
gen 6973
gen 6974
mp 426 6646 6975
intro 6976
spec 219 1 922
spec 218 0 6978
mp 407 6979 922
mp 102 6980 5380
intro 6981
gen 6982
mp 409 6977 6983
intro 6984
spec 987 1 922
subst 296 5 389 922 1971
= 2316 1
= 2319 1
+ 1 55
= 2322 8
spec 56 1 922
refl 6990
law 6993
subst 6991 55 1 6992 6994
+ 1 2152
= 2319 6996
refl 2192
law 6998
subst 6997 55 1 6992 6999
subst 6989 6990 389 6995 7000
spec 2193 1 2199
subst 6988 2192 389 7001 7002
= 849 64
subst 7004 359 2105 2251 2509
subst 2429 2191 389 7003 7005
subst 2429 389 5 6987 7006
mp 394 6986 7007
intro 7008
mp 989 922 7009
intro 7010
gen 7011
mp 392 922 7012
intro 7013
dne 7014
intro 7015
mp 398 922 7016
spec 885 1 922
subst 2507 371 5 922 2509
subst 519 371 389 7006 7019
mp 390 7018 7020
intro 7021
mp 887 922 7022
intro 7023
gen 7024
mp 396 922 7025
intro 7026
dne 7027
intro 7028
mp 399 7017 7029
intro 7030
gen 7031
mp 403 6985 7032
intro 7033
= 8 51
imp 7035 89
all 7036
imp 7037 89
spec 218 51 6978
spec 357 1 922
spec 356 51 7040
mp 380 922 922
intro 7042
intro 7043
mp 382 922 7044
intro 7045
dne 7046
spec 231 51 922
mp 366 7047 7048
mp 370 922 922
intro 7050
intro 7051
mp 378 7049 7052
intro 7053
dne 7054
mp 370 7041 7055
mp 7038 7039 7056
mp 225 7057 5385
intro 7058
intro 7059
gen 7060
gen 7061
mp 388 7034 7062
intro 7063
+ 2211 1
= 7065 2207
imp 7066 89
all 7067
imp 7068 89
= 5191 18
imp 7070 89
all 7071
imp 7072 89
imp 7073 4712
all 7074
spec 171 5 922
spec 7075 1 7076
spec 169 51 7077
= 174 2207
imp 7079 89
all 7080
imp 7081 89
= 7065 173
imp 7083 89
all 7084
imp 7085 89
+ 117 51
+ 7087 1
= 7088 233
imp 7089 89
all 7090
imp 7091 89
= 7088 5
imp 7093 89
all 7094
imp 7095 89
imp 2392 7096
imp 7092 7097
+ 132 51
+ 7099 1
= 7100 17
imp 7101 89
all 7102
imp 7103 89
= 7100 5
imp 7105 89
all 7106
imp 7107 89
imp 113 7108
imp 7104 7109
all 7110
spec 130 2207 922
spec 7111 6 7112
spec 7098 2313 7113
= 2207 6
imp 2213 7096
spec 115 2207 922
spec 7116 6 7117
= 1 173
refl 6
law 7120
subst 7119 6 2106 2230 7121
subst 2213 2106 6 7122 2210
mp 7115 7118 7123
mp 7086 7114 7124
= 7 2207
imp 7126 89
all 7127
imp 7128 89
imp 191 2392
imp 5908 7130
spec 4567 198 4568
spec 7131 2313 7132
mp 178 7133 922
= 198 2313
= 6 1
imp 7136 191
spec 115 198 922
spec 7137 2313 7138
= 1 2207
spec 15 1 922
spec 14 51 7141
refl 2313
law 7143
subst 7140 2313 221 7142 7144
= 2207 1
s 3265
= 2215 198
add0 1
law 7149
refl 7147
law 7151
subst 7148 3265 1 7150 7152
addS 1 0
law 7154
subst 7146 7147 198 7153 7155
subst 7140 2313 198 7156 7144
subst 7136 2313 221 7142 7157
subst 7136 221 2313 7145 7158
mp 7135 7139 7159
mp 7129 7134 7160
mp 7082 7125 7161
mp 7069 7078 7162
intro 7163
gen 7164
gen 7165
mp 358 7064 7166
intro 7167
= 256 132
imp 7169 89
imp 255 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 225 7178
spec 268 5 922
spec 7179 1 7180
mp 225 7181 5385
imp 5504 89
imp 517 89
all 7184
imp 7185 89
imp 2932 7186
imp 7187 89
imp 2928 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
spec 7191 5 922
imp 333 5675
imp 517 5579
all 7196
imp 5685 5605
all 7198
all 7199
spec 344 117 922
spec 7200 17 7201
spec 7197 5 7202
spec 7195 1 7203
mp 260 7204 922
mp 340 7194 7205
intro 7206
mp 7193 922 7207
intro 7208
gen 7209
mp 262 922 7210
intro 7211
dne 7212
mp 7183 922 7213
intro 7214
gen 7215
mp 265 7182 7216
intro 7217
dne 7218
mp 353 922 7219
intro 7220
imp 196 3200
+ 3255 1
= 7223 17
imp 7224 89
imp 305 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 225 7230
imp 7231 89
imp 7222 7232
imp 7233 89
spec 351 0 922
mp 7222 922 3252
spec 2610 1 2611
mp 225 7237 922
mp 2608 7238 4906
intro 7239
dne 7240
intro 7241
mp 7231 7236 7242
intro 7243
mp 7234 7235 7244
intro 7245
mp 353 922 7246
intro 7247
mp 197 7221 7248
intro 7249
dne 7250
gen 7251
gen 7252
mp 355 7168 7253
intro 7254
spec 2610 17 2611
= 221 173
imp 7257 89
all 7258
imp 7259 89
imp 191 225
imp 7260 7261
spec 2830 198 2831
spec 7262 17 7263
spec 2838 1 2839
mp 102 7265 5380
mp 231 7264 7266
mp 255 922 922
intro 7268
intro 7269
mp 259 922 7270
intro 7271
dne 7272
mp 255 7267 7273
mp 276 7256 7274
mp 3527 7275 6661
intro 7276
dne 7277
intro 7278
mp 323 922 7279
spec 334 1 922
mp 260 7281 922
intro 7282
intro 7283
mp 337 7280 7284
intro 7285
intro 7286
gen 7287
gen 7288
gen 7289
gen 7290
mp 345 7255 7291
intro 7292
imp 289 89
all 7294
imp 7295 89
imp 5565 89
all 7297
imp 7298 89
spec 7297 1 922
imp 333 5565
imp 517 5591
all 7302
imp 5685 5618
all 7304
all 7305
spec 293 117 922
spec 7306 17 7307
spec 7303 5 7308
spec 7301 1 7309
mp 260 7310 922
mp 289 7300 7311
intro 7312
mp 7299 922 7313
intro 7314
gen 7315
mp 262 922 7316
intro 7317
dne 7318
mp 7296 922 7319
intro 7320
gen 7321
mp 265 7182 7322
intro 7323
dne 7324
mp 320 922 7325
intro 7326
= 5 5
imp 196 7328
+ 59 17
= 7330 17
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 191 7335
imp 7336 89
imp 225 7337
imp 7338 89
imp 7329 7339
imp 7340 89
spec 318 5 922
intro 1971
mp 7329 922 7343
mp 7338 7344 7242
intro 7345
mp 7341 7342 7346
intro 7347
mp 320 922 7348
intro 7349
mp 197 7327 7350
intro 7351
dne 7352
gen 7353
gen 7354
mp 322 7293 7355
intro 7356
mp 272 922 7279
mp 255 922 7273
spec 280 5 922
mp 259 922 5700
intro 7361
dne 7362
mp 257 7360 7363
intro 7364
mp 282 7359 7365
intro 7366
intro 7367
mp 286 7358 7368
intro 7369
intro 7370
gen 7371
gen 7372
gen 7373
gen 7374
mp 294 7357 7375
intro 7376
spec 226 1 922
mp 225 7378 922
imp 5498 89
all 7380
imp 7381 89
imp 5510 89
all 7383
imp 7384 89
subst 296 5 198 922 1971
= 7 173
imp 7387 89
all 7388
imp 7389 89
+ 5928 5
= 7391 132
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7390 7396
imp 7397 89
imp 7398 89
all 7399
spec 250 1 922
spec 249 17 7401
= 7 475
imp 7403 89
all 7404
imp 7405 89
+ 5939 1
= 7407 477
imp 7408 89
imp 7406 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
= 7 478
imp 7418 89
all 7419
imp 7420 89
+ 483 1
= 7422 734
imp 7423 89
imp 7421 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
spec 7430 1 922
= 174 233
imp 7434 89
all 7435
imp 7436 89
imp 7437 7393
imp 7438 89
spec 7412 5 922
mp 7437 922 922
mp 7392 7441 922
intro 7442
mp 7439 7440 7443
intro 7444
mp 7414 7433 7445
intro 7446
mp 7432 922 7447
intro 7448
gen 7449
mp 7394 922 7450
intro 7451
dne 7452
intro 7453
mp 7395 922 922
intro 7455
intro 7456
mp 7397 922 7457
intro 7458
dne 7459
mp 7395 7454 7460
intro 7461
mp 7390 922 922
intro 7463
intro 7464
mp 7397 922 7465
intro 7466
dne 7467
mp 7390 7462 7468
intro 7469
mp 7398 7470 922
mp 7417 922 7471
intro 7472
gen 7473
mp 7400 7402 7474
intro 7475
dne 7476
subst 7385 198 5 7386 7477
mp 7382 922 7478
intro 7479
gen 7480
mp 201 7379 7481
intro 7482
dne 7483
intro 7484
gen 7485
gen 7486
mp 269 7377 7487
intro 7488
= 239 173
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 237 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 249 7499
all 7500
= 7391 0
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7390 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
ind 249
+ 58 0
= 7513 0
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 231 7518
imp 7519 89
spec 7509 0 922
spec 231 1 922
mp 231 922 7522
* 198 0
+ 7524 0
= 7525 0
spec 7515 0 922
* 6 0
+ 7528 0
= 7529 1
mul0 198
law 7531
add0 7524
law 7533
subst 7530 7524 0 7532 7534
mp 7526 7527 7535
intro 7536
mp 7517 7523 7537
intro 7538
mp 7520 7521 7539
intro 7540
mp 7511 7512 7541
+ 486 5
= 7543 233
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7406 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
mp 243 922 922
intro 7554
intro 7555
mp 245 922 7556
intro 7557
dne 7558
* 478 1
+ 7560 5
= 7561 475
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7421 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
= 6 233
imp 7572 89
s 173
+ 7574 1
= 7575 475
imp 7576 89
all 7577
imp 7578 89
+ 486 173
= 7580 233
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7579 7585
imp 7586 89
spec 7569 6 922
= 174 475
imp 7589 89
all 7590
imp 7591 89
imp 2206 89
s 233
+ 7594 1
= 7595 5
imp 7596 89
all 7597
imp 7598 89
imp 7593 7599
imp 2392 7600
spec 215 6 922
spec 7601 233 7602
mp 7592 7603 922
mp 7573 7604 922
mp 7579 922 7605
+ 238 6
= 7607 173
spec 7582 1 922
+ 483 173
= 7610 1
s 239
+ 483 17
s 7613
= 7614 198
refl 7612
law 7616
subst 7615 239 17 922 7617
addS 238 5
law 7619
subst 7611 7612 173 7618 7620
mp 7608 7609 7621
intro 7622
mp 7584 7606 7623
intro 7624
mp 7587 7588 7625
intro 7626
mp 7571 922 7627
intro 7628
+ 486 0
= 7630 233
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 2821 7635
imp 7636 89
spec 7569 0 922
spec 231 117 922
mp 2821 922 7639
* 233 198
+ 7641 0
= 7642 173
spec 7632 198 922
+ 6355 0
= 7645 1
+ 238 233
= 6198 1
+ 64 1
+ 64 173
= 7649 7650
= 1 475
subst 7119 6 233 922 7121
refl 233
law 7654
subst 7652 233 6 7653 7655
+ 58 6
refl 7657
law 7658
subst 7651 6 233 7656 7659
subst 7648 7607 173 7621 7660
mulS 233 1
law 7662
add0 7641
law 7664
subst 7646 7641 7647 7663 7665
subst 7646 7647 173 7661 7666
mp 7643 7644 7667
intro 7668
mp 7634 7640 7669
intro 7670
mp 7637 7638 7671
intro 7672
mp 7571 922 7673
intro 7674
mp 7573 7629 7675
intro 7676
dne 7677
mp 7571 922 7678
intro 7679
gen 7680
mp 242 7559 7681
intro 7682
dne 7683
intro 7684
mp 237 922 922
intro 7686
intro 7687
mp 245 922 7688
intro 7689
dne 7690
mp 237 7685 7691
mp 7553 922 7692
intro 7693
gen 7694
mp 248 922 7695
intro 7696
dne 7697
intro 7698
gen 7699
mp 7501 7542 7700
gen 7701
mp 251 7489 7702
intro 7703
gen 7266
mp 232 7704 7705
intro 7706
spec 203 1 922
mp 197 7708 7240
intro 7709
gen 7710
mp 227 7707 7711
intro 7712
spec 4567 1 4568
spec 4621 5 7714
imp 520 2392
imp 126 7716
spec 215 5 922
spec 7717 1 7718
mp 113 7719 922
mp 192 7720 922
mp 191 7715 7721
mp 209 7722 922
mp 4646 4647 7723
intro 7724
dne 7725
intro 7726
intro 7727
gen 7728
gen 7729
mp 220 7713 7730
intro 7731
mp 197 7708 922
= 476 117
imp 7734 89
all 7735
imp 7736 89
spec 7735 1 922
+ 475 5
= 7739 1
= 1 138
refl 140
law 7742
subst 7741 140 17 922 7743
subst 271 17 140 7744 6660
= 7739 133
+ 51 4186
+ 117 198
+ 132 6
= 1 7749
= 7749 1
+ 117 221
+ 132 2106
= 7753 1
+ 51 118
+ 51 4780
= 7756 221
spec 1217 1 1218
refl 7755
law 7759
subst 7757 118 4186 7758 7760
+ 132 221
+ 51 133
= 7762 7763
+ 477 8
+ 5 1361
= 7765 7766
all 7767
spec 34 117 922
spec 7768 51 7769
spec 7764 1 7770
subst 7754 7755 7747 7761 7771
= 7749 133
refl 7748
law 7774
subst 7773 198 221 7158 7775
subst 7751 7752 7747 7772 7776
subst 7750 7748 7747 7777 7775
+ 51 117
+ 7779 1
+ 51 132
+ 7781 5
= 7782 1
+ 7781 1
= 7784 7763
spec 2137 117 2138
spec 7785 1 7786
subst 7783 7755 7747 7761 7787
= 7739 13
= 475 1
spec 1217 51 1218
= 1 7099
= 7099 1
s 3994
s 5034
= 7795 198
refl 7794
law 7797
subst 7796 3994 117 3996 7798
addS 117 0
law 7800
subst 7793 7794 233 7799 7801
refl 7087
law 7803
subst 7792 7087 233 7802 7804
subst 7790 7087 7779 7791 7805
refl 498
law 7807
subst 7789 233 7779 7806 7808
subst 7740 7780 7747 7788 7809
subst 7740 7747 7748 7778 7810
subst 7746 198 5 7386 7811
subst 7740 140 17 7745 7812
mp 2694 7738 7813
intro 7814
mp 7737 922 7815
intro 7816
gen 7817
mp 201 7733 7818
intro 7819
dne 7820
mp 2697 922 7821
intro 7822
= 117 118
subst 7824 0 1 4906 4912
subst 4898 25 5 922 7825
mp 37 922 7826
intro 7827
dne 7828
mp 2697 922 7829
intro 7830
mp 197 7823 7831
intro 7832
dne 7833
mp 2697 922 7834
intro 7835
gen 7836
mp 112 922 7837
intro 7838
dne 7839
intro 7840
intro 7841
gen 7842
gen 7843
mp 216 7732 7844
intro 7845
imp 191 89
= 8 173
imp 7848 89
all 7849
imp 7850 89
imp 7847 7851
all 7852
imp 211 7853
all 7854
imp 102 89
imp 7856 407
all 7857
ind 211
mp 102 922 5380
intro 7860
dne 7861
intro 7862
gen 7863
mp 7858 7859 7864
= 25 233
imp 7866 89
all 7867
imp 7868 89
= 8 475
imp 7870 89
all 7871
imp 7872 89
spec 180 1 922
spec 179 17 7874
imp 4558 89
imp 7876 5917
spec 7877 1 922
imp 4558 5876
spec 180 17 922
spec 7879 1 7880
mp 126 7881 922
subst 2825 198 5 7386 7882
mp 2697 922 7883
intro 7884
mp 4682 7878 7885
mp 4527 7875 7886
subst 7873 198 5 7386 7887
mp 7869 922 7888
intro 7889
gen 7890
mp 201 7733 7891
intro 7892
dne 7893
mp 7851 922 7894
intro 7895
= 8 233
imp 7897 89
all 7898
imp 7899 89
spec 102 6 922
subst 7900 0 1 4906 7901
mp 7851 922 7902
intro 7903
mp 197 7896 7904
intro 7905
dne 7906
intro 7907
gen 7908
intro 7909
gen 7910
mp 7855 7865 7911
mp 212 7846 7912
intro 7913
= 198 0
imp 7915 89
= 6 198
imp 7917 89
all 7918
imp 7919 89
imp 7916 7920
imp 203 7921
all 7922
imp 3200 89
= 0 198
imp 7925 89
all 7926
imp 7927 89
imp 7924 7928
ind 203
mp 3200 922 3251
intro 7931
dne 7932
intro 7933
mp 7929 7930 7934
= 198 198
spec 7918 1 922
refl 198
law 7938
mp 7936 7937 7939
intro 7940
intro 7941
intro 7942
gen 7943
mp 7923 7935 7944
mp 204 7914 7945
intro 7946
mp 191 7715 922
spec 115 1 922
spec 114 5 7949
mp 361 7950 3965
mp 209 7948 7951
mp 4646 4647 7952
intro 7953
intro 7954
gen 7955
gen 7956
mp 195 7947 7957
intro 7958
nz 1
law 7960
+ 5 198
= 7962 2214
+ 1 6
= 7964 3265
= 6 0
imp 7965 7966
+ 1 173
= 7968 13
= 173 5
imp 7969 7970
all 7971
spec 46 198 922
spec 7972 0 7973
spec 7967 5 7974
+ 17 6
= 7976 1
+ 173 5
= 7978 1
subst 7979 5 2214 5005 922
+ 51 13
= 1 7978
+ 2108 5
= 7983 1
+ 51 18
= 7985 221
refl 2135
law 7987
subst 7986 8 13 6637 7988
spec 2133 1 2139
subst 7984 2135 7981 7989 7990
= 7978 13
refl 7
law 7993
subst 7992 6 2106 2230 7994
subst 7979 2134 7981 7991 7995
subst 7982 7 7981 7996 7994
+ 5 221
+ 17 2106
= 7999 1
spec 2121 1 2127
subst 8000 2135 7981 7989 8001
= 7976 25
refl 7962
law 8004
subst 8003 198 221 7158 8005
subst 7977 7998 7981 8002 8006
subst 7977 7981 7 7997 8007
subst 7977 7 2214 7980 8008
mp 7963 7975 8009
mp 7915 7961 8010
mp 89 922 8011
intro 8012
gen 8013
mp 184 922 8014
intro 8015
dne 8016
intro 8017
gen 8018
mp 187 7959 8019
intro 8020
spec 5906 1 922
+ 233 5
= 8023 198
subst 296 5 25 4884 1971
= 8023 1
+ 51 42
s 25
s 140
= 1 8029
= 8029 1
+ 42 51
+ 629 51
= 8033 1
+ 1 2108
= 7998 2135
spec 34 1 922
spec 33 51 8037
spec 8036 17 8038
+ 1 2211
+ 5 7087
= 8041 8
spec 4187 51 4188
refl 8040
law 8044
subst 8042 2211 2108 8043 8045
= 4648 2123
spec 23 1 922
spec 22 17 8048
spec 8047 51 8049
subst 8034 8040 8035 8046 8050
subst 8034 8035 8027 8039 8051
s 42
= 1 8033
+ 42 0
s 8055
+ 629 0
s 8057
= 8058 198
add0 42
law 8060
refl 8056
law 8062
subst 8059 8055 42 8061 8063
addS 42 0
law 8065
subst 8034 8056 8053 8064 8066
refl 8032
law 8068
subst 8054 8032 8053 8067 8069
= 8029 198
refl 8028
law 8072
subst 8071 25 42 4189 8073
subst 8031 8053 8032 8070 8074
subst 8031 8032 8027 8052 8075
subst 8030 8028 8027 8076 8073
+ 7779 5
= 8078 1
+ 51 140
= 8080 221
refl 2120
law 8082
subst 8081 25 42 4189 8083
= 7780 7755
spec 2137 17 2138
spec 8085 1 8086
subst 8079 2120 8027 8084 8087
= 8023 13
= 233 1
= 1 7087
= 7087 1
= 7794 198
refl 2217
law 8094
subst 8093 2216 17 3985 8095
addS 17 0
law 8097
subst 8092 2217 173 8096 8098
refl 2211
law 8100
subst 8091 2211 173 8099 8101
subst 8090 2211 2108 8043 8102
refl 174
law 8104
subst 8089 173 2108 8103 8105
subst 8026 2132 8027 8088 8106
subst 8026 8027 8028 8077 8107
subst 8024 25 5 8025 8108
mp 175 8022 8109
intro 8110
mp 5908 922 8111
intro 8112
gen 8113
mp 112 922 8114
intro 8115
dne 8116
intro 8117
gen 8118
gen 8119
mp 181 8021 8120
intro 8121
spec 135 1 922
+ 118 5
= 8124 18
= 5191 118
= 4780 117
imp 8126 8127
= 4792 8
= 4791 5
imp 8129 8130
all 8131
spec 40 118 922
spec 8132 17 8133
spec 8128 5 8134
+ 4780 17
= 8136 1
+ 1 629
+ 138 5
= 1 8139
= 8139 1
+ 567 5
= 8142 1
+ 5 4186
spec 2125 1 2126
spec 32 117 8145
+ 17 4780
= 8147 25
refl 2123
law 8149
subst 8148 118 4186 7758 8150
+ 17 133
= 4657 8152
spec 2279 117 2280
spec 8153 1 8154
subst 8143 2123 8144 8151 8155
subst 8143 8144 8138 8146 8156
= 8139 13
refl 164
law 8159
subst 8158 140 629 4477 8160
subst 8141 4648 8138 8157 8161
subst 8140 164 8138 8162 8160
+ 4186 5
+ 4532 17
= 8165 1
+ 1 140
+ 5 138
= 8168 8
refl 8167
law 8170
subst 8169 140 629 4477 8171
+ 4532 1
= 8173 5174
spec 22 117 8048
spec 8174 5 8175
subst 8166 8167 8138 8172 8176
= 8136 42
refl 8124
law 8179
subst 8178 118 4186 7758 8180
subst 8137 8164 8138 8177 8181
subst 8137 8138 164 8163 8182
subst 8137 164 18 922 8183
mp 8125 8135 8184
mp 119 8123 8185
intro 8186
mp 137 922 8187
intro 8188
gen 8189
mp 167 922 8190
intro 8191
dne 8192
intro 8193
gen 8194
gen 8195
gen 8196
mp 172 8122 8197
intro 8198
* 477 117
+ 8200 1
= 8201 151
imp 8202 89
all 8203
imp 8204 89
* 734 132
+ 8206 1
= 8207 8200
imp 8208 89
all 8209
imp 8210 89
+ 1224 450
+ 8200 8212
= 8213 151
spec 8209 8212 922
* 17 132
+ 8216 64
+ 8206 8217
= 8218 1248
= 1 4805
refl 4793
law 8221
subst 8220 4793 132 922 8222
subst 1921 132 4793 8223 6036
* 4805 5
+ 8216 8225
+ 8206 8226
* 4805 1
= 8227 8228
= 1 4780
refl 118
law 8231
subst 8230 118 17 922 8232
subst 271 17 118 8233 6660
= 8227 1
* 117 477
+ 1224 8236
+ 5159 8237
+ 64 8238
* 4793 118
* 4805 4780
= 1 8241
= 8241 1
* 4539 4186
+ 17 734
* 8245 4532
= 8246 1
+ 64 1224
+ 5159 8236
+ 8248 8249
+ 1376 8216
* 132 734
+ 1371 8252
+ 8251 8253
= 8254 1
+ 1224 8249
+ 64 8256
+ 8216 8253
+ 1376 8258
+ 1376 1
= 8259 8260
+ 8216 5169
+ 8216 1
+ 1371 8263
= 8262 8264
+ 8236 8
+ 8236 1
+ 5 8267
= 8266 8268
all 8269
spec 34 1224 922
spec 8270 5159 8271
spec 8265 8236 8272
refl 8257
law 8274
subst 8261 8256 8238 8273 8275
+ 8251 1
+ 1376 8263
= 8277 8278
+ 1378 5
+ 8280 1
+ 1378 8
= 8281 8282
all 8283
spec 23 64 922
spec 8284 1224 8285
spec 8279 8249 8286
subst 8255 8257 8239 8276 8287
* 5 4186
* 477 4186
+ 8289 8290
* 17 4532
* 734 4532
+ 8292 8293
= 8294 1
+ 8248 8290
+ 8251 8293
= 8297 8277
= 8293 1
+ 571 8200
+ 735 8206
= 8301 1
+ 5159 8200
+ 1371 8206
= 8304 5169
spec 5200 117 5201
refl 8303
law 8307
subst 8305 8200 8236 8306 8308
+ 1 8206
= 8301 8310
refl 8300
law 8312
subst 8311 571 5159 5202 8313
subst 8302 8303 8249 8309 8314
* 734 8
+ 735 737
= 8316 8317
spec 6930 1 6931
spec 8318 117 8319
subst 8299 8300 8249 8315 8320
refl 8296
law 8322
subst 8298 8290 8249 8321 8323
+ 1 8293
= 8294 8325
= 8292 1
+ 59 1224
+ 69 8216
+ 1 8216
= 8329 8330
= 70 1222
spec 66 5 922
spec 8332 1 8333
refl 8328
law 8335
subst 8331 59 64 8334 8336
* 117 8
+ 153 277
= 8338 8339
all 8340
spec 74 5 922
spec 8341 1 8342
spec 72 117 8343
subst 8327 8328 8248 8337 8344
refl 8291
law 8346
subst 8326 8289 8248 8345 8347
subst 8295 8296 8250 8324 8348
* 8245 1
+ 70 737
= 8350 8351
* 140 1
+ 277 59
= 8353 8354
all 8355
spec 80 5 922
spec 8356 477 8357
spec 8352 4186 8358
subst 8247 8291 8250 8349 8359
subst 8247 8250 8239 8288 8360
* 4539 118
* 8245 4780
= 8363 8350
refl 8362
law 8365
subst 8364 118 4186 7758 8366
* 1 4780
= 8241 8368
spec 4258 5 4259
refl 8240
law 8371
subst 8369 4793 4539 8370 8372
subst 8243 8362 8244 8367 8373
subst 8243 8244 8239 8361 8374
subst 8242 8240 8239 8375 8372
+ 5159 1224
+ 64 8377
+ 8236 8378
+ 1371 8216
+ 1376 8380
+ 8252 8381
= 8382 1
+ 8236 8377
+ 64 8384
+ 8252 8380
+ 1376 8386
= 8387 8260
= 8386 1
+ 8236 1224
+ 5159 8390
+ 8252 8216
+ 1371 8392
= 8393 5169
+ 8252 1
+ 1 8252
= 8395 8396
spec 15 8236 922
spec 8397 1224 8398
refl 8391
law 8400
subst 8394 8390 8237 8399 8401
+ 8252 5169
+ 1371 8395
= 8403 8404
* 477 1155
+ 8406 8
+ 8406 1
+ 5 8408
= 8407 8409
all 8410
spec 34 8236 922
spec 8411 5159 8412
spec 8405 1224 8413
subst 8389 8391 8238 8402 8414
refl 8385
law 8416
subst 8388 8384 8238 8415 8417
+ 8252 8260
+ 1376 8395
= 8419 8420
spec 8411 64 8412
spec 8421 8377 8422
subst 8383 8385 8239 8418 8423
* 4793 1
+ 1224 8425
+ 8236 8426
+ 8252 8226
= 8428 8395
= 8226 1
+ 64 5159
+ 1224 8431
+ 1376 1371
+ 8216 8433
= 8434 1
+ 1224 5159
+ 64 8436
+ 8216 1371
+ 1376 8438
= 8439 8260
= 8263 8330
spec 15 1224 922
spec 8441 5159 8442
refl 8437
law 8444
subst 8440 8436 8377 8443 8445
+ 8216 8260
= 8447 8278
spec 8270 64 8271
spec 8448 5159 8449
subst 8435 8437 8378 8446 8450
= 8226 8263
= 8225 1
* 4539 1
* 8245 5
= 8455 1
+ 59 571
+ 69 735
= 8458 1
+ 64 571
+ 1376 735
= 8461 8260
refl 8460
law 8463
subst 8462 571 5159 5202 8464
= 8458 6899
refl 8457
law 8467
subst 8466 59 64 8334 8468
subst 8459 8460 8431 8465 8469
spec 8352 1 8358
subst 8456 8457 8431 8470 8471
= 8225 64
refl 8425
law 8474
subst 8473 4793 4539 8370 8475
subst 8453 8454 8431 8472 8476
refl 8426
law 8478
subst 8452 8425 8431 8477 8479
subst 8430 8432 8378 8451 8480
refl 8427
law 8482
subst 8429 8426 8378 8481 8483
+ 1 8226
= 8227 8485
+ 8200 8426
refl 8487
law 8488
subst 8486 8200 8236 8306 8489
subst 8235 8427 8379 8484 8490
subst 8235 8379 8239 8424 8491
subst 8235 8239 8240 8376 8492
subst 8229 118 17 8234 8493
subst 8219 4793 132 8224 8494
mp 8214 8215 8495
intro 8496
mp 8211 922 8497
intro 8498
gen 8499
mp 121 922 8500
intro 8501
dne 8502
mp 8205 922 8503
intro 8504
gen 8505
mp 136 922 8506
intro 8507
dne 8508
intro 8509
intro 8510
gen 8511
gen 8512
gen 8513
gen 8514
mp 163 8199 8515
intro 8516
+ 477 117
+ 8518 1
= 8519 138
imp 8520 89
all 8521
imp 8522 89
+ 734 132
+ 8524 1
= 8525 8518
imp 8526 89
all 8527
imp 8528 89
+ 8518 8
= 8530 138
spec 8527 8 922
+ 8524 18
= 8533 4186
= 8533 4806
= 8533 1
+ 5 5125
+ 1 8537
+ 4793 118
+ 4805 4780
= 1 8540
= 8540 1
+ 4539 4186
+ 8245 4532
= 8544 1
+ 1 5125
+ 5 8546
spec 32 5125 8145
+ 477 4186
+ 5 8549
+ 734 4532
+ 17 8551
= 8552 25
= 8551 1
+ 1 8518
+ 5 8524
= 8556 8
spec 4258 117 4259
refl 8555
law 8559
subst 8557 8518 5125 8558 8560
+ 1155 8
+ 5 4387
= 8562 8563
all 8564
spec 34 477 922
spec 8565 1 8566
spec 4143 117 8567
subst 8554 8555 8546 8561 8568
refl 8550
law 8570
subst 8553 8549 8546 8569 8571
+ 8245 1
+ 17 4141
= 8573 8574
spec 2279 477 2280
spec 8575 4186 8576
subst 8545 8550 8547 8572 8577
subst 8545 8547 8538 8548 8578
+ 4539 118
+ 8245 4780
= 8581 8573
refl 8580
law 8583
subst 8582 118 4186 7758 8584
+ 1 4780
= 8540 8586
refl 8539
law 8588
subst 8587 4793 4539 8370 8589
subst 8542 8580 8543 8585 8590
subst 8542 8543 8538 8579 8591
subst 8541 8539 8538 8592 8589
+ 5125 13
+ 5135 4619
= 8595 1
+ 1 4539
+ 117 8597
+ 5 8245
+ 132 8599
= 8600 1
+ 117 4539
+ 1 8602
+ 132 8245
+ 5 8604
= 8605 8
+ 132 25
= 8607 8152
spec 7768 5 7769
spec 8608 477 8609
refl 8603
law 8611
subst 8606 8602 8537 8610 8612
spec 7768 1 7769
spec 5175 4539 8614
subst 8601 8603 8538 8613 8615
+ 477 13
+ 117 8617
+ 734 4619
+ 132 8619
= 8620 133
= 8619 1
+ 1 4793
+ 5 4805
= 8624 8
refl 8623
law 8626
subst 8625 4793 4539 8370 8627
spec 4143 5 8567
subst 8622 8623 8597 8628 8629
refl 8618
law 8631
subst 8621 8617 8597 8630 8632
+ 5135 1
+ 132 4141
= 8634 8635
= 6685 7765
all 8637
spec 23 117 922
spec 8638 477 8639
spec 8636 13 8640
subst 8596 8618 8598 8633 8641
subst 8596 8598 8538 8616 8642
+ 5125 8
+ 5135 18
= 8645 8634
refl 8644
law 8647
subst 8646 8 13 6637 8648
+ 1 18
= 8533 8650
refl 8530
law 8652
subst 8651 8518 5125 8558 8653
subst 8536 8644 8594 8649 8654
subst 8536 8594 8538 8643 8655
subst 8536 8538 8539 8593 8656
subst 8535 118 17 8234 8657
subst 8534 4793 132 8224 8658
mp 8531 8532 8659
intro 8660
mp 8529 922 8661
intro 8662
gen 8663
mp 121 922 8664
intro 8665
dne 8666
mp 8523 922 8667
intro 8668
gen 8669
mp 136 922 8670
intro 8671
dne 8672
intro 8673
intro 8674
gen 8675
gen 8676
gen 8677
gen 8678
mp 150 8517 8679
intro 8680
= 5173 17
spec 5467 8 922
+ 477 18
= 8684 1
= 8684 13
= 1 4791
refl 4780
law 8688
subst 8687 4780 117 922 8689
refl 117
law 8691
subst 1031 117 4780 8690 8692
+ 1 4532
+ 4791 5
= 1 8695
= 8695 1
+ 4669 5
= 8698 1
+ 5 1216
spec 32 132 8145
+ 17 4793
= 8702 25
spec 1363 1 1364
refl 5174
law 8705
subst 8703 133 1216 8704 8706
+ 17 1361
= 4670 8708
spec 2279 132 2280
spec 8709 1 8710
subst 8699 5174 8700 8707 8711
subst 8699 8700 8694 8701 8712
= 8695 13
spec 1363 5 1364
refl 5191
law 8716
subst 8714 4780 4532 8715 8717
subst 8697 8173 8694 8713 8718
subst 8696 5191 8694 8719 8717
+ 132 13
+ 477 4619
= 8722 1
+ 5 4791
= 8724 8
refl 8586
law 8726
subst 8725 4780 4532 8715 8727
spec 4144 1 4145
spec 7767 5 8729
subst 8723 8586 8694 8728 8730
= 8684 1361
refl 5173
law 8733
subst 8732 8 13 6637 8734
subst 8685 8721 8694 8731 8735
subst 8685 8694 5191 8720 8736
subst 8686 4780 117 8693 8737
subst 8685 118 17 8234 8738
mp 8682 8683 8739
intro 8740
mp 5469 922 8741
intro 8742
gen 8743
mp 121 922 8744
intro 8745
dne 8746
mp 4712 922 8747
intro 8748
gen 8749
mp 121 922 8750
intro 8751
dne 8752
intro 8753
intro 8754
gen 8755
gen 8756
gen 8757
mp 131 8681 8758
intro 8759
= 2214 1
spec 111 0 922
= 2216 1
subst 8763 5 1 922 2220
mp 8761 8762 8764
intro 8765
intro 8766
gen 8767
gen 8768
mp 116 8760 8769
intro 8770
= 2313 198
spec 105 51 922
= 1 6
subst 8774 198 221 7158 7939
subst 7146 221 198 8775 7142
mp 8772 8773 8776
intro 8777
gen 8778
mp 108 8771 8779
intro 8780
spec 100 1 922
mp 3 8782 5708
intro 8783
gen 8784
mp 103 8781 8785
intro 8786
= 3265 1
spec 95 0 922
mp 8788 8789 7150
intro 8790
gen 8791
mp 98 8787 8792
intro 8793
* 1 0
= 8795 0
spec 90 0 922
mul0 1
law 8798
mp 8796 8797 8799
intro 8800
gen 8801
mp 93 8794 8802
intro 8803
* 69 198
* 5 198
* 17 8806
= 8805 8807
imp 84 8808
all 8809
* 59 0
* 5 8795
= 8811 8812
ind 84
* 69 0
= 8815 1
= 3259 70
= 1 3255
refl 8795
law 8819
subst 8818 8795 0 8799 8820
refl 3255
law 8822
subst 8817 0 8795 8821 8823
= 1 3259
subst 8825 3255 0 3268 8823
subst 2608 3255 8812 8824 8826
mul0 59
law 8828
subst 8816 0 8812 8827 8829
mp 8813 8814 8830
* 328 6
= 8832 1
+ 82 69
* 328 5
+ 8835 328
= 8836 1
+ 83 69
* 117 69
+ 8839 328
= 8840 1
+ 59 5
* 17 8842
+ 69 17
* 117 8844
= 8845 277
* 17 6
= 1 8847
mulS 5 1
law 8849
refl 8806
law 8851
subst 8848 8806 8842 8850 8852
refl 8843
law 8854
subst 8846 8842 8806 8853 8855
= 1 8845
* 117 256
+ 8839 277
= 8858 8859
* 132 8
+ 448 450
= 8861 8862
all 8863
spec 74 17 922
spec 8864 59 8865
spec 8860 5 8866
subst 8857 8843 8838 8867 8855
subst 8841 8843 8807 8856 8868
+ 1 328
= 8836 8870
refl 8834
law 8872
subst 8871 82 83 922 8873
subst 8837 8838 8807 8869 8874
mulS 69 1
law 8876
subst 8833 8834 8807 8875 8877
intro 8878
gen 8879
mp 8810 8831 8880
gen 8881
gen 8882
mp 87 8804 8883
intro 8884
* 602 5
= 8886 1
* 1 18
* 5 602
= 8889 1
+ 1222 64
+ 1224 1376
= 8892 1
+ 70 64
+ 153 1376
= 8895 5343
spec 66 1 922
spec 65 5 8897
refl 8894
law 8899
subst 8896 64 59 8898 8900
+ 1 1376
= 8892 8902
spec 65 17 8897
refl 8891
law 8905
subst 8903 1222 70 8904 8906
subst 8893 8894 77 8901 8907
* 5 118
+ 1224 59
= 8909 8910
spec 74 1 922
spec 73 17 8912
spec 8911 5 8913
subst 8890 8891 77 8908 8914
* 602 1
* 1 602
= 8916 8917
spec 66 18 922
spec 8918 1 8919
subst 8887 8888 77 8915 8920
gen 8921
gen 8922
gen 8923
mp 81 8885 8924
intro 8925
* 17 7962
* 17 198
+ 69 8928
= 8927 8929
imp 72 8930
all 8931
* 5 3265
+ 59 3255
= 8933 8934
ind 72
* 17 2214
= 8937 1
= 69 1
+ 59 0
+ 69 0
= 8941 256
refl 8940
law 8943
subst 8942 0 3255 8826 8944
= 1 8941
add0 59
law 8947
subst 8946 8940 59 8948 8944
subst 8939 8940 8934 8945 8949
= 8937 70
refl 8933
law 8952
subst 8951 3265 1 7150 8953
subst 8938 59 8934 8950 8954
mp 8935 8936 8955
* 117 7976
= 8957 1
* 17 9
s 18
* 117 8960
= 8961 1
+ 68 17
* 117 18
+ 8964 117
= 8965 1
+ 71 17
+ 328 153
+ 8968 117
= 8969 1
+ 70 17
+ 69 8971
+ 153 117
+ 328 8973
= 8974 329
* 117 6
= 1 8976
mulS 17 1
law 8978
refl 8928
law 8980
subst 8977 8928 8971 8979 8981
refl 8972
law 8983
subst 8975 8971 8928 8982 8984
+ 8968 1
+ 328 5343
= 8986 8987
+ 5754 1
+ 503 8
= 8989 8990
all 8991
spec 23 69 922
spec 8992 70 8993
spec 8988 17 8994
subst 8970 8972 8929 8985 8995
= 8965 4186
refl 8963
law 8998
subst 8997 68 71 922 8999
subst 8966 8967 8929 8996 9000
mulS 17 8
law 9002
subst 8962 8963 8929 9001 9003
= 8957 277
addS 5 1
law 9006
refl 8927
law 9008
subst 9005 7962 9 9007 9009
subst 8958 8959 8929 9004 9010
intro 9011
gen 9012
mp 8932 8956 9013
gen 9014
gen 9015
mp 75 8926 9016
intro 9017
* 198 5
= 8806 9019
imp 65 9020
all 9021
= 8795 48
ind 65
= 3255 1
= 1 681
refl 48
law 9027
subst 9026 48 0 3987 9028
subst 9025 0 48 9029 8799
mp 9023 9024 9030
= 8847 1
= 8844 1
+ 64 5
* 6 17
= 1 9035
spec 62 1 922
spec 61 5 9037
refl 9019
law 9039
subst 9036 9019 9034 9038 9040
= 8844 42
refl 8842
law 9043
subst 9042 59 64 922 9044
subst 9033 9034 9019 9041 9045
subst 9032 8842 9019 9046 8850
intro 9047
gen 9048
mp 9022 9031 9049
gen 9050
mp 67 9018 9051
intro 9052
* 6 198
+ 8806 198
= 9054 9055
imp 61 9056
all 9057
+ 8795 0
= 7524 9059
ind 61
= 7528 1
= 1 3256
add0 8795
law 9064
refl 9059
law 9066
subst 9063 9059 8795 9065 9067
subst 2608 8795 9059 9068 8821
subst 9062 0 9059 9069 7532
mp 9060 9061 9070
* 173 6
= 9072 1
+ 5925 173
= 9074 1
+ 60 6
+ 69 5
+ 9077 173
= 9078 1
+ 60 5
s 9080
+ 9077 17
s 9082
= 9083 1
+ 8842 1
s 9085
+ 8844 5
s 9087
= 9088 1
+ 8842 198
+ 8844 6
= 9091 7964
refl 9090
law 9093
subst 9092 8842 8806 8853 9094
= 1 9091
addS 8842 1
law 9097
subst 9096 9090 9086 9098 9094
subst 9089 9090 9055 9095 9099
= 9083 198
+ 9077 1
+ 256 5
= 9102 9103
+ 5706 1
+ 329 5
= 9105 9106
all 9107
spec 29 59 922
spec 9108 1 9109
spec 9104 5 9110
refl 9081
law 9112
subst 9101 9080 9085 9111 9113
subst 9084 9086 9055 9100 9114
addS 60 5
law 9116
subst 9079 9081 9055 9115 9117
= 9074 7968
subst 9119 58 60 922 7659
subst 9075 9076 9055 9118 9120
mulS 6 1
law 9122
subst 9073 7657 9055 9121 9123
intro 9124
gen 9125
mp 9058 9071 9126
gen 9127
mp 63 9053 9128
intro 9129
* 51 198
= 9131 198
imp 56 9132
all 9133
* 51 0
= 9135 0
ind 56
mul0 51
law 9138
mp 9136 9137 9139
* 51 6
= 9141 1
+ 55 51
+ 2152 51
= 9144 1
+ 55 0
s 9146
+ 2152 0
s 9148
= 9149 1
s 55
s 2152
= 9152 198
refl 9151
law 9154
subst 9153 55 1 922 9155
= 9149 198
add0 55
law 9158
refl 9147
law 9160
subst 9157 9146 55 9159 9161
subst 9150 9151 198 9156 9162
addS 55 0
law 9164
subst 9145 9147 198 9163 9165
mulS 51 1
law 9167
subst 9142 9143 198 9166 9168
intro 9169
gen 9170
mp 9134 9140 9171
mp 57 9130 9172
intro 9173
= 5435 1
+ 8795 1
+ 3255 5
= 9177 1
= 9177 13
refl 9176
law 9180
subst 9179 8795 0 8799 9181
subst 9178 2 1 5708 9182
mulS 1 0
law 9184
subst 9175 9176 1 9183 9185
gen 9186
mp 54 9174 9187
intro 9188
* 0 198
= 9190 0
imp 49 9191
all 9192
* 0 0
= 9194 0
ind 49
mul0 0
law 9197
mp 9195 9196 9198
* 0 6
= 9200 1
+ 48 0
+ 681 0
= 9203 1
add0 48
law 9205
subst 9204 48 0 922 9206
mulS 0 1
law 9208
subst 9201 9202 0 9207 9209
intro 9210
gen 9211
mp 9193 9199 9212
mp 50 9189 9213
intro 9214
= 118 25
imp 9216 3296
= 133 8
imp 9218 3375
all 9219
spec 40 17 922
spec 9220 5 9221
spec 9217 1 9222
= 629 1
spec 14 5 7141
subst 9224 13 8 9225 922
subst 4891 42 8 9226 4189
mp 36 9223 9227
intro 9228
gen 9229
gen 9230
gen 9231
mp 47 9215 9232
intro 9233
+ 17 198
= 9235 7962
imp 9236 37
imp 38 9237
all 9238
= 2214 3265
imp 9240 109
ind 38
subst 8763 3265 1 7150 922
subst 519 2214 1 9243 5005
intro 9244
mp 9241 9242 9245
= 8028 9
inj 25 8
law 9248
+ 117 6
= 9250 1
subst 9251 7962 9 9007 922
= 1 9250
addS 17 1
law 9254
refl 9235
law 9256
subst 9253 9235 8028 9255 9257
subst 8031 9235 9 9252 9258
mp 9247 9249 9259
mp 36 922 9260
intro 9261
intro 9262
gen 9263
mp 9239 9246 9264
gen 9265
gen 9266
mp 41 9234 9267
intro 9268
+ 117 18
= 9270 1
+ 602 5
= 9272 1
+ 4619 1
+ 17 118
= 619 9275
spec 2279 17 2280
spec 9276 1 9277
= 9272 13
refl 19
law 9280
subst 9279 18 4619 4629 9281
subst 9273 9274 31 9278 9282
= 1 9272
+ 602 1
+ 117 25
= 9285 9286
spec 5193 5 5194
spec 9287 1 9288
subst 9284 19 20 9289 9281
subst 9271 19 31 9283 9290
gen 9291
gen 9292
gen 9293
mp 35 9269 9294
intro 9295
+ 17 13
+ 140 17
= 1 9298
spec 5193 1 5194
spec 2278 5 9300
refl 26
law 9302
subst 9299 26 9297 9301 9303
= 9270 118
refl 20
law 9306
subst 9305 8 13 6637 9307
subst 9271 9297 26 9304 9308
subst 9273 20 26 9309 9289
gen 9310
gen 9311
gen 9312
mp 30 9296 9313
intro 9314
+ 18 198
+ 17 7962
= 9316 9317
imp 21 9318
all 9319
+ 8 0
+ 5 3265
= 9321 9322
ind 21
+ 18 0
= 9325 1
= 18 25
= 1 2214
refl 3265
law 9329
subst 9328 3265 1 7150 9330
subst 9327 1 3265 9331 5007
add0 8
law 9333
subst 9326 8 9322 9332 9334
mp 9323 9324 9335
+ 602 6
= 9337 1
s 19
s 9272
= 9340 1
s 20
s 9270
= 9343 1
+ 17 9
+ 117 8960
= 9346 118
= 1 7976
subst 9348 7962 9 9007 8005
refl 9345
law 9350
subst 9347 9 7962 9349 9351
= 1 9346
addS 17 8
law 9354
subst 9353 9345 9342 9355 9351
subst 9344 9345 9317 9352 9356
= 9340 198
refl 9339
law 9359
subst 9358 19 20 922 9360
subst 9341 9342 9317 9357 9361
addS 18 1
law 9363
subst 9338 9339 9317 9362 9364
intro 9365
gen 9366
mp 9320 9336 9367
gen 9368
gen 9369
mp 24 9315 9370
intro 9371
+ 198 5
= 7962 9373
imp 14 9374
all 9375
= 3265 2
ind 14
= 1 6675
refl 2
law 9380
subst 9379 2 1 5708 9381
subst 8761 1 2 9382 7150
mp 9377 9378 9383
= 8960 1
s 13
+ 6 17
= 1 9387
spec 11 1 922
spec 10 5 9389
refl 9373
law 9391
subst 9388 9373 9386 9390 9392
= 8960 198
refl 9
law 9395
subst 9394 8 13 922 9396
subst 9385 9386 9373 9393 9397
subst 7977 9 9373 9398 9007
intro 9399
gen 9400
mp 9376 9384 9401
gen 9402
mp 16 9372 9403
intro 9404
+ 6 198
s 7962
= 9406 9407
imp 10 9408
all 9409
+ 198 0
= 9411 7147
ind 10
+ 6 0
= 9414 1
subst 7917 1 3265 9331 7939
add0 198
law 9417
subst 9415 198 7147 9416 9418
mp 9412 9413 9419
+ 173 6
= 9421 1
s 7
s 7978
= 9424 1
s 9
s 8960
= 9427 198
refl 9426
law 9429
subst 9428 9 7962 9349 9430
= 9424 198
refl 9423
law 9433
subst 9432 7 9 922 9434
subst 9425 9426 9407 9431 9435
addS 6 1
law 9437
subst 9422 9423 9407 9436 9438
intro 9439
gen 9440
mp 9410 9420 9441
gen 9442
mp 12 9405 9443
intro 9444
+ 0 198
= 9446 198
imp 3 9447
all 9448
= 3262 0
ind 3
mp 9450 9451 3264
+ 0 6
= 9453 1
s 2
s 6675
= 9456 198
refl 9455
law 9458
subst 9457 2 1 922 9459
addS 0 1
law 9461
subst 9454 9455 198 9460 9462
intro 9463
gen 9464
mp 9449 9452 9465
mp 4 9445 9466"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 2 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((((∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False))) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → ((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n1 = (n2 + n2))) → (((∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))) ∧ ((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))))))))) :=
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
