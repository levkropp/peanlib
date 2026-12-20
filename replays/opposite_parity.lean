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
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
v n1
= 8 2
imp 9 4
all 10
imp 11 4
imp 7 12
imp 12 7
imp 14 4
imp 13 15
imp 16 4
imp 17 4
z
s 19
s 20
* 21 1
+ 22 20
= 0 23
imp 24 4
all 25
imp 26 4
imp 27 12
imp 12 27
imp 29 4
imp 28 30
imp 31 4
imp 18 32
imp 32 18
imp 34 4
imp 33 35
imp 36 4
all 37
all 38"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 5 0
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
= 7 126
imp 271 83
all 272
imp 273 83
* 111 17
+ 275 1
= 276 126
imp 277 83
imp 274 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 270 283
imp 284 83
imp 266 285
imp 286 83
imp 254 287
all 288
all 289
all 290
all 291
imp 265 190
= 215 17
imp 294 83
all 295
imp 296 83
imp 297 257
imp 298 83
imp 293 299
imp 300 83
imp 301 83
all 302
imp 303 83
all 304
all 305
= 1 111
imp 264 307
* 111 1
+ 309 5
= 310 126
imp 311 83
all 312
imp 313 83
imp 314 83
imp 249 315
imp 316 83
imp 270 317
imp 318 83
imp 308 319
imp 320 83
imp 254 321
all 322
all 323
all 324
all 325
= 1 17
imp 265 327
= 7 17
imp 329 83
all 330
imp 331 83
+ 70 5
= 333 111
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 339 83
imp 297 340
imp 341 83
imp 328 342
imp 343 83
imp 344 83
all 345
imp 346 83
all 347
all 348
imp 172 107
all 350
all 351
s 51
= 353 0
= 1 5
imp 354 355
= 215 353
imp 357 83
all 358
imp 359 83
= 7 353
imp 361 83
all 362
imp 363 83
* 353 1
+ 365 5
= 366 17
imp 367 83
all 368
imp 369 83
imp 370 83
imp 364 371
imp 372 83
imp 360 373
imp 374 83
imp 356 375
imp 376 83
= 1 51
imp 191 378
imp 377 379
all 380
all 381
+ 1 1
= 5 383
imp 384 83
all 385
imp 386 83
= 365 5
imp 388 83
all 389
imp 390 83
imp 387 391
imp 391 387
imp 393 83
imp 392 394
imp 395 83
all 396
= 8 0
imp 398 83
all 399
imp 400 83
imp 401 190
all 402
= 309 17
imp 404 83
all 405
imp 406 83
= 309 18
imp 408 83
all 409
imp 410 83
= 309 5
imp 412 83
all 413
imp 414 83
imp 411 415
imp 407 416
all 417
all 418
all 419
imp 411 407
imp 415 421
all 422
all 423
all 424
+ 17 147
+ 0 309
= 426 427
imp 428 83
all 429
imp 430 83
imp 431 83
all 432
imp 433 83
= 70 5
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
* 126 5
+ 111 442
* 126 1
+ 17 444
= 443 445
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
+ 17 442
+ 111 444
= 453 454
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 452 461
all 462
all 463
all 464
imp 199 332
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 442 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 321 254
imp 287 525
imp 270 526
all 527
all 528
all 529
all 530
imp 321 251
imp 287 532
all 533
all 534
all 535
all 536
+ 126 309
= 426 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 344 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 438 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 438 434
all 593
all 594
+ 111 17
+ 596 444
= 443 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 415
imp 415 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 452 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 452 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 452 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 309
= 426 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 327
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 264 693
+ 309 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 321 103
imp 764 765
all 766
all 767
all 768
all 769
= 333 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 332 775
imp 776 83
imp 297 777
imp 778 83
imp 293 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 344 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 265 307
= 333 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 332 812
imp 813 83
imp 297 814
imp 815 83
imp 807 816
imp 817 83
imp 818 327
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 377 190
all 826
imp 387 827
imp 827 387
imp 829 83
imp 828 830
imp 831 83
all 832
imp 387 83
imp 377 378
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 353 5
+ 843 51
= 365 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 383
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 365 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
= 17 858
imp 869 83
all 870
imp 871 83
imp 872 387
imp 387 872
imp 874 83
imp 873 875
imp 876 83
= 17 383
imp 878 83
all 879
imp 880 83
imp 881 387
imp 387 881
imp 883 83
imp 882 884
imp 885 83
imp 886 83
imp 877 887
imp 887 877
hyp
imp 881 83
imp 891 872
imp 872 891
imp 893 83
imp 892 894
spec 867 5 890
mp 893 890 890
intro 897
intro 898
mp 895 896 899
intro 900
dne 901
mp 872 902 890
mp 881 903 890
intro 904
dne 905
intro 906
mp 882 890 907
mp 387 890 890
intro 909
dne 910
intro 911
mp 883 908 912
intro 913
mp 886 890 914
intro 915
dne 916
intro 917
mp 873 890 918
mp 892 890 890
intro 920
intro 921
mp 895 896 922
intro 923
dne 924
intro 890
mp 882 890 926
mp 883 927 926
intro 928
mp 886 890 929
intro 930
mp 891 925 931
intro 932
mp 874 919 933
intro 934
intro 935
mp 889 890 936
mp 883 890 890
intro 938
intro 939
mp 885 890 940
intro 941
dne 942
mp 873 890 890
intro 944
intro 945
mp 876 890 946
intro 947
dne 948
mp 891 925 890
mp 872 949 950
mp 387 943 951
mp 881 890 952
mp 83 890 953
intro 954
mp 874 890 890
intro 956
intro 957
mp 876 890 958
intro 959
dne 960
mp 882 890 890
intro 962
intro 963
mp 885 890 964
intro 965
dne 966
mp 881 967 890
mp 387 961 968
mp 872 902 969
mp 881 970 890
mp 83 890 971
intro 972
mp 891 955 973
intro 974
dne 975
intro 976
intro 977
mp 888 937 978
intro 979
gen 980
gen 981
intro 982
imp 354 190
+ 843 1
= 985 17
imp 986 83
imp 364 987
imp 988 83
imp 989 83
all 990
imp 991 83
imp 360 992
imp 993 83
imp 984 994
imp 995 83
imp 996 83
all 997
spec 305 1 890
spec 304 353 999
imp 354 327
= 366 111
imp 1002 83
all 1003
imp 1004 83
imp 1005 83
imp 364 1006
imp 1007 83
imp 360 1008
imp 1009 83
imp 1001 1010
imp 1011 83
imp 1012 83
all 1013
imp 818 83
all 1015
imp 1016 83
spec 348 5 890
spec 1017 353 1018
= 111 858
imp 1020 83
all 1021
imp 1022 83
= 17 844
spec 1021 5 890
* 353 17
+ 1026 51
= 1 1027
= 1027 1
imp 354 265
+ 1026 1
= 1031 111
imp 1032 83
imp 364 1033
imp 1034 83
imp 1035 83
all 1036
imp 1037 83
imp 360 1038
imp 1039 83
imp 1030 1040
imp 1041 83
imp 354 264
* 353 111
+ 1044 1
= 1045 126
imp 1046 83
imp 364 1047
imp 1048 83
imp 1049 83
all 1050
imp 1051 83
imp 360 1052
imp 1053 83
imp 1043 1054
imp 1055 83
imp 354 307
= 366 126
imp 1058 83
all 1059
imp 1060 83
imp 1061 83
imp 364 1062
imp 1063 83
imp 360 1064
imp 1065 83
imp 1057 1066
imp 1067 83
imp 1068 1032
imp 1056 1069
= 1031 471
imp 1071 83
imp 364 1072
imp 1073 83
imp 1074 83
all 1075
imp 1076 83
imp 360 1077
imp 1078 83
imp 1030 1079
imp 1080 83
= 1 126
imp 354 1082
= 366 471
imp 1084 83
all 1085
imp 1086 83
imp 1087 83
imp 364 1088
imp 1089 83
imp 360 1090
imp 1091 83
imp 1083 1092
imp 1093 83
= 985 126
imp 1094 1095
imp 1081 1096
all 1097
= 276 728
imp 1099 83
imp 274 1100
imp 1101 83
imp 1102 83
all 1103
imp 1104 83
imp 270 1105
imp 1106 83
imp 266 1107
imp 1108 83
= 1 471
imp 264 1110
= 310 728
imp 1112 83
all 1113
imp 1114 83
imp 1115 83
imp 249 1116
imp 1117 83
imp 270 1118
imp 1119 83
imp 1111 1120
imp 1121 83
= 250 471
imp 1122 1123
imp 1109 1124
all 1125
all 1126
spec 536 17 890
spec 1127 353 1128
spec 1098 5 1129
spec 1070 1 1130
mp 1042 1131 890
mp 1012 1132 890
= 1027 1031
imp 1068 378
= 111 383
imp 1136 83
all 1137
imp 1138 83
imp 1139 83
all 1135
imp 1140 1141
imp 1141 1140
imp 1143 83
imp 1142 1144
spec 841 17 890
mp 1142 890 890
intro 1147
intro 1148
mp 1145 1146 1149
intro 1150
dne 1151
mp 1140 1152 890
spec 1135 1 1153
mp 1012 1154 890
refl 1
law 1156
subst 355 1 51 1155 1157
refl 844
law 1159
subst 1134 51 1 1158 1160
subst 1029 985 17 1133 1161
subst 1028 844 17 1162 1160
mp 1024 1025 1163
intro 1164
mp 1023 890 1165
intro 1166
gen 1167
mp 1014 1019 1168
intro 1169
dne 1170
mp 872 890 1171
intro 1172
gen 1173
mp 998 1000 1174
intro 1175
dne 1176
intro 1177
mp 863 890 1178
refl 5
law 1180
subst 327 5 858 890 1181
spec 856 1 890
subst 834 858 5 1182 1183
mp 891 890 1184
intro 1185
gen 1186
mp 861 890 1187
intro 1188
dne 1189
intro 1190
mp 864 1179 1191
intro 1192
gen 1193
mp 868 983 1194
intro 1195
spec 850 1 890
imp 855 849
imp 849 855
imp 1199 83
imp 1198 1200
spec 396 858 890
mp 1198 890 890
intro 1203
intro 1204
mp 1201 1202 1205
intro 1206
dne 1207
mp 855 1208 890
mp 849 1197 1209
intro 1210
gen 1211
mp 857 1196 1212
intro 1213
= 365 1027
imp 1215 83
spec 847 5 890
spec 1216 1 1217
mp 845 1218 890
mp 83 890 1219
intro 1220
gen 1221
mp 847 890 1222
intro 1223
dne 1224
intro 1225
gen 1226
mp 851 1214 1227
intro 1228
imp 203 83
s 1027
+ 1231 1
= 1232 1027
imp 1233 83
all 1234
imp 1235 83
spec 180 844 890
+ 1027 1
= 1238 1027
imp 1239 83
all 1240
imp 1241 83
+ 1044 51
s 1243
+ 1244 1
= 1245 1243
imp 1246 83
all 1247
imp 1248 83
+ 1243 1
= 1250 5
imp 1251 83
all 1252
imp 1253 83
= 1245 5
imp 1255 83
all 1256
imp 1257 83
imp 1254 1258
imp 1249 1259
* 353 126
+ 1261 51
s 1262
+ 1263 1
= 1264 17
imp 1265 83
all 1266
imp 1267 83
= 1264 5
imp 1269 83
all 1270
imp 1271 83
imp 107 1272
imp 1268 1273
all 1274
s 844
spec 124 1276 890
spec 1275 844 1277
spec 1260 844 1278
* 353 167
+ 1280 1
= 1281 1027
imp 1282 83
all 1283
imp 1284 83
= 1232 1280
imp 1286 83
all 1287
imp 1288 83
* 353 227
= 1245 1290
imp 1291 83
all 1292
imp 1293 83
+ 1290 1
= 1295 5
imp 1296 83
all 1297
imp 1298 83
imp 1299 1258
imp 1294 1300
* 353 6
spec 1275 1302 1277
spec 1301 844 1303
= 1276 1302
= 1231 1
imp 1306 1258
spec 109 1276 890
spec 1307 1302 1308
+ 5 5
+ 51 1310
+ 51 1311
= 1 1280
= 1280 1
+ 51 51
+ 51 5
* 1315 1316
+ 51 17
* 1315 1318
= 1319 1
+ 1316 1316
+ 1318 1318
= 1322 1
+ 5 1316
+ 51 1324
+ 17 1318
+ 51 1326
= 1327 215
+ 17 215
+ 51 25
= 1329 1330
+ 111 8
+ 5 112
= 1332 1333
all 1334
spec 34 5 890
spec 1335 51 1336
spec 1331 5 1337
refl 1325
law 1339
subst 1328 1324 1311 1338 1340
+ 1318 1
= 1342 1330
+ 1316 1
+ 51 8
= 1344 1345
all 1346
spec 23 51 890
spec 1347 5 1348
spec 1343 1316 1349
subst 1323 1325 1312 1341 1350
* 51 1316
+ 1352 1352
* 51 1318
+ 1354 1354
= 1355 1
+ 1316 1352
+ 1318 1354
= 1358 1342
= 1354 1
* 51 51
* 51 5
+ 1361 1362
* 51 17
+ 1361 1364
= 1365 1
+ 51 1362
+ 51 1364
= 1368 215
spec 56 5 890
refl 1367
law 1371
subst 1369 1362 5 1370 1372
+ 1 1364
= 1365 1374
spec 56 51 890
refl 1363
law 1377
subst 1375 1361 51 1376 1378
subst 1366 1367 1316 1373 1379
* 51 215
+ 1361 55
= 1381 1382
* 51 8
+ 1362 55
= 1384 1385
all 1386
spec 74 51 890
spec 1387 51 1388
spec 1383 5 1389
subst 1360 1363 1316 1380 1390
refl 1357
law 1392
subst 1359 1352 1316 1391 1393
+ 1 1354
= 1355 1395
refl 1353
law 1397
subst 1396 1352 1316 1391 1398
subst 1356 1357 1321 1394 1399
* 1315 1
+ 55 55
= 1401 1402
* 1316 1
+ 55 59
= 1404 1405
all 1406
spec 80 51 890
spec 1407 51 1408
spec 1403 1316 1409
subst 1320 1353 1321 1400 1410
subst 1320 1321 1312 1351 1411
* 1315 6
* 1315 167
= 1414 1401
= 167 1
+ 5 51
= 25 42
spec 15 5 890
spec 1418 51 1419
+ 17 51
= 1 1421
= 1421 1
+ 5 0
s 1424
+ 17 0
s 1426
= 1427 192
add0 5
law 1429
refl 1425
law 1431
subst 1428 1424 5 1430 1432
addS 5 0
law 1434
subst 1423 1425 6 1433 1435
refl 1417
law 1437
subst 1422 1417 6 1436 1438
subst 1416 1417 1316 1420 1439
refl 1413
law 1441
subst 1415 6 1316 1440 1442
* 1 167
= 1280 1444
= 1 1315
= 1315 1
+ 51 0
s 1448
= 1449 192
add0 51
law 1451
refl 1449
law 1453
subst 1450 1448 51 1452 1454
addS 51 0
law 1456
subst 1447 1449 353 1455 1457
refl 1315
law 1459
subst 1446 1315 353 1458 1460
refl 1302
law 1462
subst 1445 353 1315 1461 1463
subst 1314 1413 1317 1443 1464
subst 1314 1317 1312 1412 1465
subst 1313 1302 1312 1466 1463
+ 1311 51
+ 17 17
+ 51 1469
+ 1470 51
= 1471 1
+ 1310 51
+ 51 1473
+ 1469 51
+ 51 1475
= 1476 215
= 1475 1
+ 5 1417
+ 17 1421
= 1480 25
refl 1479
law 1482
subst 1481 1417 1316 1420 1483
+ 1469 1
+ 17 25
= 1485 1486
= 158 1332
all 1488
spec 23 5 890
spec 1489 5 1490
spec 1487 51 1491
subst 1478 1479 1324 1484 1492
subst 1478 1324 1311 1338 1493
refl 1474
law 1495
subst 1477 1473 1311 1494 1496
+ 1470 1
+ 51 1485
= 1498 1499
spec 1347 1310 1348
spec 1500 51 1501
subst 1472 1474 1312 1497 1502
s 1311
= 1 1471
+ 1311 0
s 1506
+ 1470 0
s 1508
= 1509 192
add0 1311
law 1511
refl 1507
law 1513
subst 1510 1506 1311 1512 1514
addS 1311 0
law 1516
subst 1472 1507 1504 1515 1517
refl 1468
law 1519
subst 1505 1468 1504 1518 1520
= 1231 192
+ 1 51
= 1027 1523
= 1026 1
* 1315 5
* 1315 17
= 1527 1
+ 1362 1362
+ 1364 1364
= 1530 1
+ 5 1362
+ 17 1364
= 1533 25
refl 1532
law 1535
subst 1534 1362 5 1370 1536
= 1530 1374
refl 1529
law 1539
subst 1538 1362 5 1370 1540
subst 1531 1532 1310 1537 1541
spec 1403 5 1409
subst 1528 1529 1310 1542 1543
* 1 17
= 1026 1545
refl 843
law 1547
subst 1546 353 1315 1461 1548
subst 1525 1526 1310 1544 1549
subst 1524 843 1310 1550 1160
subst 1029 1473 1311 1494 1551
refl 1276
law 1553
subst 1522 844 1311 1552 1554
subst 1306 1504 1468 1521 1555
subst 1306 1468 1312 1503 1556
subst 1306 1312 1302 1467 1557
mp 1305 1309 1558
mp 1289 1304 1559
= 985 1027
imp 1561 83
all 1562
imp 1563 83
= 1281 843
imp 1565 83
all 1566
imp 1567 83
= 1295 1026
imp 1569 83
all 1570
imp 1571 83
= 1031 5
imp 1573 83
all 1574
imp 1575 83
imp 1576 1299
imp 1572 1577
* 353 469
+ 1579 1
= 1580 17
imp 1581 83
all 1582
imp 1583 83
= 1580 5
imp 1585 83
all 1586
imp 1587 83
imp 107 1588
imp 1584 1589
all 1590
spec 124 1302 890
spec 1591 365 1592
spec 1578 844 1593
+ 353 1
= 1595 353
imp 1596 83
all 1597
imp 1598 83
= 492 5
imp 1600 83
all 1601
imp 1602 83
= 1295 843
imp 1604 83
all 1605
imp 1606 83
imp 1603 1607
imp 1599 1608
= 1031 843
imp 1610 83
all 1611
imp 1612 83
imp 107 1613
imp 1599 1614
all 1615
= 1595 111
imp 1617 83
all 1618
imp 1619 83
= 1031 147
imp 1621 83
all 1622
imp 1623 83
imp 107 1624
imp 1620 1625
all 1626
all 1627
spec 156 353 890
spec 1628 353 1629
spec 1616 6 1630
spec 1609 1 1631
spec 91 353 890
mp 1599 1632 1633
spec 467 1 890
spec 466 5 1635
mp 1230 1636 890
mp 185 1634 1637
mp 1568 1594 1638
= 843 1
imp 1640 1576
spec 109 365 890
spec 1641 844 1642
mp 845 1643 890
mp 1564 1639 1644
mp 1285 1560 1645
mp 1236 1279 1646
spec 91 844 890
mp 1242 1647 1648
mp 1236 1237 1649
mp 83 890 1650
intro 1651
s 1026
+ 1653 1
= 1654 1026
imp 1655 83
all 1656
imp 1657 83
spec 180 843 890
= 1031 1026
imp 1660 83
all 1661
imp 1662 83
s 1044
+ 1664 1
= 1665 1044
imp 1666 83
all 1667
imp 1668 83
= 1045 5
imp 1670 83
all 1671
imp 1672 83
= 1665 5
imp 1674 83
all 1675
imp 1676 83
imp 1673 1677
imp 1669 1678
s 1261
+ 1680 1
= 1681 17
imp 1682 83
all 1683
imp 1684 83
= 1681 5
imp 1686 83
all 1687
imp 1688 83
imp 107 1689
imp 1685 1690
all 1691
s 843
spec 124 1693 890
spec 1692 843 1694
spec 1679 843 1695
= 985 1026
imp 1697 83
all 1698
imp 1699 83
= 1654 843
imp 1701 83
all 1702
imp 1703 83
= 1665 1026
imp 1705 83
all 1706
imp 1707 83
imp 1576 1677
imp 1708 1709
spec 1692 365 1694
spec 1710 843 1711
= 1693 365
= 1653 1
imp 1714 1677
spec 109 1693 890
spec 1715 365 1716
= 1 843
refl 365
law 1719
subst 1718 365 844 890 1720
subst 1028 844 1311 1552 1160
s 1310
= 1 1475
+ 1310 0
s 1725
+ 1469 0
s 1727
= 1728 192
add0 1310
law 1730
refl 1726
law 1732
subst 1729 1725 1310 1731 1733
addS 1310 0
law 1735
subst 1478 1726 1723 1734 1736
refl 1473
law 1738
subst 1724 1473 1723 1737 1739
= 1653 192
refl 1693
law 1742
subst 1741 843 1310 1550 1743
subst 1714 1723 1473 1740 1744
subst 1714 1473 1311 1494 1745
subst 1714 1311 844 1722 1746
subst 1714 844 365 1721 1747
mp 1713 1717 1748
mp 1704 1712 1749
spec 1616 1 1630
spec 1615 5 1751
mp 1599 1752 1633
mp 203 1753 890
mp 1700 1750 1754
mp 1658 1696 1755
spec 91 843 890
mp 1663 1756 1757
mp 1658 1659 1758
mp 83 890 1759
intro 1760
mp 1230 1652 1761
intro 1762
dne 1763
intro 1764
gen 1765
gen 1766
mp 848 1229 1767
intro 1768
imp 1012 379
spec 381 5 890
spec 1770 1 1771
mp 377 1772 890
= 365 17
imp 1774 83
all 1775
imp 1776 83
imp 881 1777
imp 1777 881
imp 1779 83
imp 1778 1780
spec 396 5 890
mp 1779 890 890
intro 1783
intro 1784
mp 1781 1782 1785
intro 1786
dne 1787
imp 190 1777
imp 1777 190
imp 1790 83
imp 1789 1791
= 365 111
imp 1793 83
all 1794
imp 1795 83
imp 190 1796
imp 1796 190
imp 1798 83
imp 1797 1799
imp 1800 83
imp 1012 1801
= 70 126
imp 1803 83
all 1804
imp 1805 83
imp 190 1806
imp 1806 190
imp 1808 83
imp 1807 1809
imp 1810 83
imp 818 1811
all 1812
spec 796 5 890
spec 1813 353 1814
spec 1802 1 1815
mp 377 1816 890
mp 1789 890 890
intro 1818
intro 1819
mp 1792 1817 1820
intro 1821
dne 1822
mp 190 1823 890
mp 1777 1788 1824
mp 881 890 1825
intro 1826
mp 191 1773 1827
intro 1828
gen 1829
intro 1830
mp 837 890 1831
imp 377 83
all 1833
spec 348 1 890
spec 347 353 1835
= 0 51
= 215 51
imp 1838 83
all 1839
imp 1840 83
= 0 1
imp 1842 83
imp 219 1843
spec 188 0 890
spec 1844 51 1845
spec 225 0 890
mp 1841 1846 1847
imp 1012 378
spec 1849 1 890
mp 377 1850 890
imp 1012 190
all 1852
imp 881 1853
imp 1853 881
imp 1855 83
imp 1854 1856
spec 832 5 890
mp 1854 890 890
intro 1859
intro 1860
mp 1857 1858 1861
intro 1862
dne 1863
mp 881 1864 890
spec 1852 1 1865
mp 377 1866 890
subst 355 1 0 1867 1157
subst 1842 1 51 1851 1868
mp 1837 1848 1869
mp 83 890 1870
intro 1871
gen 1872
mp 1834 1836 1873
intro 1874
dne 1875
intro 1876
intro 1877
mp 838 1832 1878
intro 1879
gen 1880
mp 842 1769 1881
intro 1882
+ 17 843
+ 0 365
= 1884 1885
imp 1886 83
all 1887
imp 1888 83
imp 1889 83
all 1890
imp 1891 83
+ 111 69
+ 0 70
= 1893 1894
imp 1895 83
all 1896
imp 1897 83
imp 1898 83
all 1899
imp 1900 83
imp 344 190
all 1902
imp 219 1903
imp 1901 1904
spec 824 1 890
spec 823 0 1906
spec 1905 353 1907
imp 391 1892
spec 594 353 890
spec 1909 1 1910
spec 396 1 890
mp 392 890 890
intro 1913
intro 1914
mp 395 1912 1915
intro 1916
dne 1917
mp 387 1918 890
mp 391 1911 1919
mp 1892 1908 1920
= 1315 353
spec 358 51 890
= 1 353
refl 353
law 1925
subst 1924 353 1315 1461 1926
mp 1922 1923 1927
intro 1928
mp 360 1921 1929
intro 1930
mp 828 890 1931
mp 393 890 890
intro 1933
intro 1934
mp 395 1912 1935
intro 1936
dne 1937
imp 1892 391
spec 440 353 890
spec 1939 1 1940
+ 111 843
= 1942 1885
imp 1943 83
all 1944
imp 1945 83
imp 1946 83
all 1947
imp 1948 83
+ 126 843
+ 17 365
= 1950 1951
imp 1952 83
all 1953
imp 1954 83
imp 1955 83
all 1956
imp 1957 83
spec 1852 1 890
mp 377 1959 890
+ 111 365
= 1884 1961
imp 1962 83
all 1963
imp 1964 83
imp 1965 83
all 1966
imp 1967 83
= 1942 1951
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
all 1973
imp 1974 83
imp 1975 1968
all 1976
spec 464 353 890
spec 1977 1 1978
spec 1976 5 1979
+ 126 365
= 1884 1981
imp 1982 83
all 1983
imp 1984 83
imp 1985 83
all 1986
imp 1987 83
imp 1012 1988
+ 471 309
= 426 1990
imp 1991 83
all 1992
imp 1993 83
imp 1994 83
all 1995
imp 1996 83
imp 818 1997
all 1998
spec 548 5 890
spec 1999 353 2000
spec 1989 1 2001
mp 377 2002 890
mp 1968 1980 2003
subst 1958 1 0 1960 2004
mp 1949 890 2005
intro 2006
gen 2007
mp 1834 1836 2008
intro 2009
dne 2010
mp 1892 1941 2011
mp 391 1938 2012
intro 2013
mp 829 1932 2014
intro 2015
gen 2016
mp 833 1883 2017
intro 2018
= 492 17
imp 2020 83
all 2021
imp 2022 83
= 168 126
imp 2024 83
all 2025
imp 2026 83
imp 274 103
imp 2027 2028
imp 651 2029
all 2030
spec 641 5 890
spec 2031 1 2032
spec 639 17 2033
+ 471 147
= 2035 538
imp 2036 83
all 2037
imp 2038 83
imp 2039 83
all 2040
imp 2041 83
+ 728 444
= 443 2043
imp 2044 83
all 2045
imp 2046 83
imp 2047 83
all 2048
imp 2049 83
+ 728 442
= 2051 445
imp 2052 83
all 2053
imp 2054 83
imp 2055 83
all 2056
imp 2057 83
imp 2058 452
imp 2050 2059
+ 126 729
+ 111 731
= 2061 2062
imp 2063 83
all 2064
imp 2065 83
imp 2066 83
all 2067
imp 2068 83
+ 111 729
+ 17 731
= 2070 2071
imp 2072 83
all 2073
imp 2074 83
imp 2075 83
all 2076
imp 2077 83
= 2061 2071
imp 2079 83
all 2080
imp 2081 83
imp 2082 83
all 2083
imp 2084 83
imp 2078 2085
imp 2069 2086
all 2087
all 2088
spec 663 5 890
spec 2089 1 2090
spec 661 111 2091
spec 2060 17 2092
imp 264 1082
= 310 471
imp 2095 83
all 2096
imp 2097 83
imp 2098 83
imp 249 2099
imp 2100 83
imp 270 2101
imp 2102 83
imp 2094 2103
imp 2104 83
= 453 2043
imp 2106 83
all 2107
imp 2108 83
imp 2109 83
all 2110
imp 2111 83
imp 2105 2112
imp 265 1110
= 333 728
imp 2115 83
all 2116
imp 2117 83
imp 2118 83
imp 332 2119
imp 2120 83
imp 297 2121
imp 2122 83
imp 2114 2123
imp 2124 83
v n7
+ 2126 309
= 426 2127
imp 2128 83
all 2129
imp 2130 83
imp 2131 83
all 2132
imp 2133 83
imp 2125 2134
all 2135
spec 548 111 890
spec 2136 5 2137
spec 2113 1 2138
mp 818 2139 890
mp 1997 2093 2140
mp 2042 2141 890
mp 545 2034 2142
mp 815 890 890
intro 2144
intro 2145
mp 817 890 2146
intro 2147
dne 2148
= 215 227
imp 2150 83
all 2151
imp 2152 83
= 215 469
imp 2154 83
all 2155
imp 2156 83
= 470 5
imp 2158 83
all 2159
imp 2160 83
imp 2161 219
imp 2157 2162
imp 107 219
imp 297 2164
all 2165
spec 124 51 890
spec 2166 167 2167
spec 2163 5 2168
= 2 111
imp 2170 83
all 2171
imp 2172 83
imp 96 225
spec 174 0 890
spec 2174 17 2175
spec 96 17 890
mp 2173 2176 2177
mp 2153 2169 2178
mp 2023 2179 890
mp 297 2149 2180
mp 332 890 890
intro 2182
intro 2183
mp 813 2181 2184
intro 2185
dne 2186
mp 332 2143 2187
mp 2023 2188 890
intro 2189
gen 2190
intro 2191
intro 2192
gen 2193
gen 2194
gen 2195
mp 825 2019 2196
intro 2197
+ 126 147
= 2199 427
imp 2200 83
all 2201
imp 2202 83
imp 2203 83
all 2204
imp 2205 83
+ 0 444
= 453 2207
imp 2208 83
all 2209
imp 2210 83
imp 2211 83
all 2212
imp 2213 83
imp 2214 415
spec 440 5 890
spec 2215 17 2216
+ 471 442
= 2218 445
imp 2219 83
all 2220
imp 2221 83
imp 2222 83
all 2223
imp 2224 83
+ 17 562
= 2226 575
imp 2227 83
all 2228
imp 2229 83
imp 2230 83
all 2231
imp 2232 83
imp 651 2233
all 2234
spec 464 5 890
spec 2235 1 2236
spec 462 17 2237
+ 471 444
= 453 2239
imp 2240 83
all 2241
imp 2242 83
imp 2243 83
all 2244
imp 2245 83
imp 321 2246
imp 265 1082
= 333 471
imp 2249 83
all 2250
imp 2251 83
imp 2252 83
imp 332 2253
imp 2254 83
imp 297 2255
imp 2256 83
imp 2248 2257
imp 2258 83
+ 728 309
= 426 2260
imp 2261 83
all 2262
imp 2263 83
imp 2264 83
all 2265
imp 2266 83
imp 2259 2267
all 2268
spec 548 17 890
spec 2269 5 2270
spec 2247 1 2271
mp 344 2272 890
mp 545 2238 2273
subst 2225 1 0 890 2274
mp 2206 2217 2275
intro 2276
mp 789 890 2277
imp 264 190
= 310 0
imp 2280 83
all 2281
imp 2282 83
imp 2283 83
imp 249 2284
imp 2285 83
imp 270 2286
imp 2287 83
imp 2279 2288
imp 2289 83
imp 2290 83
all 2291
imp 781 83
all 2293
imp 2294 83
spec 348 0 890
spec 2295 5 2296
= 111 0
imp 2298 190
= 215 126
imp 2300 83
all 2301
imp 2302 83
+ 444 5
= 2304 0
imp 2305 83
all 2306
imp 2307 83
imp 2308 83
imp 274 2309
imp 2310 83
imp 2303 2311
imp 2312 83
imp 2299 2313
imp 2314 83
imp 2315 190
spec 783 17 890
spec 2316 1 2317
mp 2290 2318 890
= 2218 2207
imp 2320 83
all 2321
imp 2322 83
imp 2323 83
all 2324
imp 2325 83
imp 2326 103
imp 103 2326
imp 2328 83
imp 2327 2329
= 17 126
imp 2298 2331
= 492 126
imp 2333 83
all 2334
imp 2335 83
+ 444 111
= 2337 471
imp 2338 83
all 2339
imp 2340 83
imp 2341 83
imp 2336 2342
imp 2343 83
imp 2303 2344
imp 2345 83
imp 2332 2346
imp 2347 83
+ 728 562
+ 0 565
= 2349 2350
imp 2351 83
all 2352
imp 2353 83
imp 2354 83
all 2355
imp 2356 83
imp 2357 513
imp 513 2357
imp 2359 83
imp 2358 2360
imp 2361 83
imp 2315 2362
imp 2348 2363
= 5 471
imp 692 2365
= 703 728
imp 2367 83
all 2368
imp 2369 83
imp 2370 83
imp 702 2371
imp 2372 83
imp 698 2373
imp 2374 83
imp 2366 2375
imp 2376 83
imp 692 190
= 716 0
imp 2379 83
all 2380
imp 2381 83
imp 2382 83
imp 506 2383
imp 2384 83
imp 698 2385
imp 2386 83
imp 2378 2387
imp 2388 83
+ 2126 729
+ 0 731
= 2390 2391
imp 2392 83
all 2393
imp 2394 83
imp 2395 83
all 2396
imp 2397 83
imp 2398 103
imp 103 2398
imp 2400 83
imp 2399 2401
imp 2402 83
imp 2389 2403
imp 2377 2404
all 2405
= 471 0
= 5 728
imp 2407 2408
= 215 728
imp 2410 83
all 2411
imp 2412 83
= 168 728
imp 2414 83
all 2415
imp 2416 83
+ 731 17
= 2418 2126
imp 2419 83
all 2420
imp 2421 83
imp 2422 83
imp 2417 2423
imp 2424 83
imp 2413 2425
imp 2426 83
imp 2409 2427
imp 2428 83
imp 2407 327
= 7 728
imp 2431 83
all 2432
imp 2433 83
+ 731 5
= 2435 111
imp 2436 83
all 2437
imp 2438 83
imp 2439 83
imp 2434 2440
imp 2441 83
imp 2413 2442
imp 2443 83
imp 2430 2444
imp 2445 83
v n8
* 2126 5
+ 2447 2448
* 2126 1
+ 126 2450
= 2449 2451
imp 2452 83
all 2453
imp 2454 83
imp 2455 83
all 2456
imp 2457 83
imp 2458 103
imp 103 2458
imp 2460 83
imp 2459 2461
imp 2462 83
imp 2446 2463
imp 2429 2464
all 2465
all 2466
= 728 0
imp 2468 693
= 215 2126
imp 2470 83
all 2471
imp 2472 83
= 168 2126
imp 2474 83
all 2475
imp 2476 83
+ 2450 17
= 2478 126
imp 2479 83
all 2480
imp 2481 83
imp 2482 83
imp 2477 2483
imp 2484 83
imp 2473 2485
imp 2486 83
imp 2469 2487
imp 2488 83
imp 2468 327
= 7 2126
imp 2491 83
all 2492
imp 2493 83
+ 2450 5
= 2495 111
imp 2496 83
all 2497
imp 2498 83
imp 2499 83
imp 2494 2500
imp 2501 83
imp 2473 2502
imp 2503 83
imp 2490 2504
imp 2505 83
* 2447 5
+ 471 2507
* 2447 1
+ 126 2509
= 2508 2510
imp 2511 83
all 2512
imp 2513 83
imp 2514 83
all 2515
imp 2516 83
imp 2517 103
imp 103 2517
imp 2519 83
imp 2518 2520
imp 2521 83
imp 2506 2522
imp 2489 2523
all 2524
all 2525
all 2526
spec 750 17 890
spec 2527 111 2528
spec 2467 0 2529
spec 2406 5 2530
spec 2364 1 2531
mp 764 2532 890
mp 2290 2533 890
mp 2327 890 890
intro 2535
intro 2536
mp 2330 2534 2537
intro 2538
dne 2539
= 309 126
imp 2541 83
all 2542
imp 2543 83
= 444 5
imp 2545 83
all 2546
imp 2547 83
= 2226 2350
imp 2549 83
all 2550
imp 2551 83
imp 2552 83
all 2553
imp 2554 83
imp 2548 2555
spec 594 17 890
spec 2556 111 2557
mp 2544 2558 890
mp 2326 2540 2559
subst 513 1 0 2319 2560
mp 265 890 2561
intro 2562
gen 2563
mp 2292 2297 2564
intro 2565
dne 2566
intro 2567
mp 790 2278 2568
intro 2569
intro 2570
gen 2571
gen 2572
gen 2573
mp 797 2198 2574
intro 2575
= 0 0
imp 265 2577
+ 70 0
= 2579 0
imp 2580 83
all 2581
imp 2582 83
imp 2583 83
imp 297 2584
imp 2585 83
imp 297 2586
imp 2587 83
imp 2578 2588
imp 2589 83
= 753 0
imp 2591 83
all 2592
imp 2593 83
imp 2594 83
imp 636 2595
imp 2596 83
imp 270 2597
imp 2598 83
imp 266 2599
imp 2600 83
imp 2290 103
imp 2601 2602
imp 2298 265
+ 444 17
= 2605 0
imp 2606 83
all 2607
imp 2608 83
imp 2609 83
imp 2027 2610
imp 2611 83
imp 2303 2612
imp 2613 83
imp 2604 2614
imp 2615 83
imp 2315 103
imp 2616 2617
all 2618
all 2603
all 2620
spec 769 0 890
spec 2621 5 2622
spec 2619 1 2623
spec 2603 0 2624
mp 781 2625 890
refl 0
law 2627
intro 2628
mp 2578 890 2629
mp 297 890 890
* 5 0
+ 2632 0
= 2633 0
spec 2581 0 890
* 17 0
+ 2636 0
= 2637 1
+ 0 0
add0 0
law 2640
+ 1 0
= 2637 2642
mul0 5
law 2644
refl 2633
law 2646
subst 2643 2632 0 2645 2647
subst 2638 2639 0 2641 2648
mp 2634 2635 2649
intro 2650
mp 2583 2631 2651
intro 2652
intro 2653
mp 2587 2630 2654
intro 2655
mp 2590 2626 2656
intro 2657
gen 2658
gen 2659
mp 784 2576 2660
intro 2661
imp 264 83
imp 2336 755
imp 2664 83
= 2605 471
imp 2666 83
all 2667
imp 2668 83
imp 2669 83
imp 2027 2670
imp 2671 83
= 111 17
imp 496 2667
imp 2674 83
imp 2673 83
imp 103 2676
= 470 471
imp 2678 83
all 2679
imp 2680 83
+ 442 111
= 2682 471
imp 2683 83
imp 2681 2684
imp 2685 83
+ 472 1
= 2687 728
imp 2688 83
all 2689
imp 2690 83
* 471 17
+ 2692 126
= 2693 728
imp 2694 83
imp 2691 2695
imp 2696 83
+ 562 1
= 2698 728
imp 2699 83
imp 2434 2700
imp 2701 83
= 126 1
imp 2703 83
imp 37 2704
imp 2705 83
imp 2702 2706
imp 2697 2707
s 728
+ 2709 1
= 2710 2126
imp 2711 83
all 2712
imp 2713 83
* 728 111
+ 2715 471
= 2716 2126
imp 2717 83
imp 2714 2718
imp 2719 83
+ 729 1
= 2721 2126
imp 2722 83
imp 2494 2723
imp 2724 83
= 471 1
imp 2726 83
imp 512 2727
imp 2728 83
imp 2725 2729
imp 2720 2730
all 2731
= 492 2447
imp 2733 83
all 2734
imp 2735 83
* 2126 126
+ 2737 17
= 2738 2447
imp 2739 83
imp 2736 2740
imp 2741 83
= 7 2447
imp 2743 83
all 2744
imp 2745 83
+ 2448 1
= 2747 2447
imp 2748 83
imp 2746 2749
imp 2750 83
= 126 5
imp 2752 514
imp 2753 83
imp 2751 2754
imp 2742 2755
all 2756
all 2757
v n9
= 492 2759
imp 2760 83
all 2761
imp 2762 83
* 2447 111
+ 2764 17
= 2765 2759
imp 2766 83
imp 2763 2767
imp 2768 83
= 7 2759
imp 2770 83
all 2771
imp 2772 83
+ 2507 1
= 2774 2759
imp 2775 83
imp 2773 2776
imp 2777 83
imp 2778 516
imp 2769 2779
all 2780
all 2781
all 2782
v n10
= 498 2784
imp 2785 83
imp 496 2786
imp 2787 83
= 507 2784
imp 2789 83
imp 506 2790
imp 2791 83
imp 2792 516
imp 2788 2793
all 2794
all 2795
all 2796
all 2797
spec 523 471 890
spec 2798 126 2799
spec 2783 5 2800
spec 2758 111 2801
spec 2732 1 2802
spec 2708 17 2803
mp 2686 2804 890
mp 2675 2805 890
mp 2673 890 890
intro 2807
intro 2808
mp 2677 2806 2809
intro 2810
dne 2811
intro 2812
mp 496 890 890
mp 2666 2814 890
intro 2815
mp 2675 2813 2816
mp 2673 890 2817
intro 2818
gen 2819
mp 2668 890 2820
intro 2821
dne 2822
intro 2823
mp 2669 890 890
intro 2825
intro 2826
mp 2671 890 2827
intro 2828
dne 2829
mp 2669 2824 2830
intro 2831
mp 2027 890 890
intro 2833
intro 2834
mp 2671 890 2835
intro 2836
dne 2837
mp 2027 2832 2838
intro 2839
= 5 126
imp 2298 2841
imp 2303 2672
imp 2843 83
imp 2842 2844
mp 2843 890 890
intro 2846
intro 2847
mp 2845 890 2848
intro 2849
dne 2850
= 0 111
imp 2852 83
= 2 126
imp 2854 83
all 2855
imp 2856 83
imp 1843 219
imp 96 2858
spec 209 0 890
spec 2859 111 2860
spec 96 111 890
mp 2857 2861 2862
subst 190 0 111 890 2628
mp 2298 890 2864
intro 2865
mp 2853 2863 2866
mp 2303 2851 2867
mp 2672 2840 2868
intro 2869
mp 2336 890 890
mp 754 2871 890
intro 2872
mp 2665 2870 2873
mp 37 890 2874
intro 2875
gen 2876
mp 756 890 2877
intro 2878
dne 2879
intro 2880
mp 757 890 890
intro 2882
intro 2883
mp 759 890 2884
intro 2885
dne 2886
mp 757 2881 2887
intro 2888
mp 636 890 890
intro 2890
intro 2891
mp 759 890 2892
intro 2893
dne 2894
mp 636 2889 2895
intro 2896
mp 761 890 890
intro 2898
intro 2899
mp 763 890 2900
intro 2901
dne 2902
= 0 17
imp 2904 83
spec 2859 17 2860
mp 2173 2906 2177
subst 190 0 17 890 2628
mp 264 890 2908
intro 2909
mp 2905 2907 2910
mp 270 2903 2911
mp 760 2897 2912
mp 103 890 2913
intro 2914
mp 308 890 890
intro 2916
intro 2917
mp 320 890 2918
intro 2919
dne 2920
mp 264 2921 890
subst 355 1 111 2922 1157
mp 752 890 890
intro 2924
intro 2925
mp 763 890 2926
intro 2927
dne 2928
mp 264 2929 890
subst 513 111 1 2923 2930
mp 103 890 2931
intro 2932
mp 2663 2915 2933
intro 2934
dne 2935
intro 2936
intro 2937
gen 2938
gen 2939
gen 2940
gen 2941
mp 770 2662 2942
intro 2943
imp 692 83
+ 126 2448
+ 17 2450
= 2946 2947
imp 2948 83
all 2949
imp 2950 83
imp 2951 83
all 2952
imp 2953 83
= 492 728
imp 2955 83
all 2956
imp 2957 83
imp 2434 513
imp 2958 2959
imp 2954 2960
+ 111 2507
+ 17 2509
= 2962 2963
imp 2964 83
all 2965
imp 2966 83
imp 2967 83
all 2968
imp 2969 83
imp 2494 103
imp 2477 2971
imp 2970 2972
all 2973
spec 641 126 890
spec 2974 5 2975
spec 2961 1 2976
= 730 2071
imp 2978 83
all 2979
imp 2980 83
imp 2981 83
all 2982
imp 2983 83
+ 471 731
= 2070 2985
imp 2986 83
all 2987
imp 2988 83
imp 2989 83
all 2990
imp 2991 83
+ 728 2450
= 2946 2993
imp 2994 83
all 2995
imp 2996 83
imp 2997 83
all 2998
imp 2999 83
+ 728 2448
= 3001 2947
imp 3002 83
all 3003
imp 3004 83
imp 3005 83
all 3006
imp 3007 83
imp 3008 2954
imp 3000 3009
+ 111 2509
= 2508 3011
imp 3012 83
all 3013
imp 3014 83
imp 3015 83
all 3016
imp 3017 83
= 2508 2963
imp 3019 83
all 3020
imp 3021 83
imp 3022 83
all 3023
imp 3024 83
imp 2970 3025
imp 3018 3026
all 3027
* 2759 5
+ 126 3029
* 2759 1
+ 111 3031
= 3030 3032
imp 3033 83
all 3034
imp 3035 83
imp 3036 83
all 3037
imp 3038 83
+ 111 3029
+ 17 3031
= 3040 3041
imp 3042 83
all 3043
imp 3044 83
imp 3045 83
all 3046
imp 3047 83
= 3030 3041
imp 3049 83
all 3050
imp 3051 83
imp 3052 83
all 3053
imp 3054 83
imp 3048 3055
imp 3039 3056
all 3057
all 3058
spec 663 126 890
spec 3059 5 3060
spec 3028 111 3061
spec 3010 1 3062
imp 2407 1082
= 2435 471
imp 3065 83
all 3066
imp 3067 83
imp 3068 83
imp 2434 3069
imp 3070 83
imp 2413 3071
imp 3072 83
imp 3064 3073
imp 3074 83
+ 17 2448
= 3076 2993
imp 3077 83
all 3078
imp 3079 83
imp 3080 83
all 3081
imp 3082 83
imp 3075 3083
spec 2136 126 2137
spec 3084 5 3085
mp 714 3086 890
mp 2992 3063 3087
+ 471 2450
= 3001 3089
imp 3090 83
all 3091
imp 3092 83
imp 3093 83
all 3094
imp 3095 83
+ 471 2448
= 3097 2947
imp 3098 83
all 3099
imp 3100 83
imp 3101 83
all 3102
imp 3103 83
imp 3104 3008
imp 3096 3105
+ 2126 2507
= 3107 3011
imp 3108 83
all 3109
imp 3110 83
imp 3111 83
all 3112
imp 3113 83
= 3107 2963
imp 3115 83
all 3116
imp 3117 83
imp 3118 83
all 3119
imp 3120 83
imp 2970 3121
imp 3114 3122
all 3123
spec 3059 111 3060
spec 3124 17 3125
spec 3106 1 3126
mp 739 3127 890
+ 17 729
= 3129 732
imp 3130 83
all 3131
imp 3132 83
imp 3133 83
all 3134
imp 3135 83
+ 111 2448
= 3137 2947
imp 3138 83
all 3139
imp 3140 83
imp 3141 83
all 3142
imp 3143 83
+ 111 2450
= 3076 3145
imp 3146 83
all 3147
imp 3148 83
imp 3149 83
all 3150
imp 3151 83
imp 3144 3152
+ 17 2507
= 3154 3011
imp 3155 83
all 3156
imp 3157 83
imp 3158 83
all 3159
imp 3160 83
imp 2970 3161
all 3162
spec 464 126 890
spec 3163 1 3164
spec 3153 17 3165
imp 2407 307
= 2435 126
imp 3168 83
all 3169
imp 3170 83
imp 3171 83
imp 2434 3172
imp 3173 83
imp 2413 3174
imp 3175 83
imp 3167 3176
imp 3177 83
= 3076 3089
imp 3179 83
all 3180
imp 3181 83
imp 3182 83
all 3183
imp 3184 83
imp 3178 3185
spec 2269 126 2270
spec 3186 1 3187
mp 727 3188 890
mp 3136 3166 3189
mp 2085 3128 3190
mp 2984 3088 3191
mp 2078 2977 3192
mp 711 890 890
intro 3194
intro 3195
mp 713 890 3196
intro 3197
dne 3198
= 0 126
imp 3200 83
= 2 471
imp 3202 83
all 3203
imp 3204 83
spec 2859 126 2860
spec 96 126 890
mp 3205 3206 3207
subst 190 0 126 890 2628
mp 692 890 3209
intro 3210
mp 3201 3208 3211
mp 698 3199 3212
mp 702 890 890
intro 3214
intro 3215
mp 709 3213 3216
intro 3217
dne 3218
mp 702 3193 3219
mp 724 890 890
intro 3221
intro 3222
mp 726 890 3223
intro 3224
dne 3225
mp 698 3226 3212
mp 506 890 890
intro 3228
intro 3229
mp 722 3227 3230
intro 3231
dne 3232
mp 506 3220 3233
mp 103 890 3234
intro 3235
mp 715 890 890
intro 3237
intro 3238
mp 726 890 3239
intro 3240
dne 3241
mp 692 3242 890
subst 355 1 17 3243 1157
+ 471 675
+ 126 48
= 3245 3246
imp 3247 83
all 3248
imp 3249 83
imp 3250 83
all 3251
imp 3252 83
imp 3253 2673
imp 2673 3253
imp 3255 83
imp 3254 3256
+ 728 675
= 3258 677
imp 3259 83
all 3260
imp 3261 83
imp 3262 83
all 3263
imp 3264 83
imp 3265 2703
imp 2703 3265
imp 3267 83
imp 3266 3268
imp 3269 83
spec 690 111 890
spec 3270 17 3271
mp 3254 890 890
intro 3273
intro 3274
mp 3257 3272 3275
intro 3276
dne 3277
+ 728 69
+ 471 70
= 3279 3280
imp 3281 83
all 3282
imp 3283 83
imp 3284 83
all 3285
imp 3286 83
subst 3287 126 0 890 890
mp 3253 3278 3288
subst 2703 17 1 3244 3289
mp 694 890 890
intro 3291
intro 3292
mp 713 890 3293
intro 3294
dne 3295
mp 692 3296 890
subst 513 111 1 3290 3297
mp 103 890 3298
intro 3299
mp 2945 3236 3300
intro 3301
dne 3302
intro 3303
mp 740 890 3304
= 2070 732
imp 3306 83
all 3307
imp 3308 83
imp 3309 83
all 3310
imp 3311 83
= 730 2062
imp 3313 83
all 3314
imp 3315 83
imp 3316 83
all 3317
imp 3318 83
= 3001 2451
imp 3320 83
all 3321
imp 3322 83
imp 3323 83
all 3324
imp 3325 83
imp 2954 3008
imp 3326 3327
spec 3124 5 3125
spec 3328 17 3329
= 3076 2451
imp 3331 83
all 3332
imp 3333 83
imp 3334 83
all 3335
imp 3336 83
imp 2954 3337
spec 3163 5 3164
spec 3338 111 3339
mp 2992 3340 3087
mp 3319 3330 3341
subst 327 5 1 890 1181
subst 3185 1 5 3343 3189
mp 3312 3342 3344
intro 3345
mp 741 3305 3346
intro 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
gen 3354
mp 751 2944 3355
intro 3356
* 0 17
+ 126 3358
= 3359 1
= 676 1
add0 17
law 3362
= 676 112
spec 49 1 890
refl 677
law 3366
subst 3364 48 0 3365 3367
subst 3361 1426 17 3363 3368
subst 3360 677 17 3369 890
= 1 3359
+ 111 0
add0 111
law 3373
= 3359 127
spec 49 5 890
refl 676
law 3377
subst 3375 675 0 3376 3378
subst 3360 3372 111 3374 3379
subst 3371 676 111 3380 3378
subst 2703 676 17 3370 3381
mp 2673 890 3382
intro 3383
gen 3384
mp 680 890 3385
intro 3386
dne 3387
mp 37 890 3388
intro 3389
gen 3390
mp 683 890 3391
intro 3392
dne 3393
intro 3394
mp 685 890 3395
+ 126 675
= 3397 677
imp 3398 83
all 3399
imp 3400 83
imp 3401 83
all 3402
imp 3403 83
+ 17 675
= 3405 677
imp 3406 83
all 3407
imp 3408 83
imp 3409 83
all 3410
imp 3411 83
spec 673 0 890
spec 3412 5 3413
subst 3404 5 1 890 3414
intro 3415
mp 686 3396 3416
intro 3417
gen 3418
gen 3419
mp 691 3357 3420
intro 3421
+ 5 2636
+ 5 70
= 3423 3424
imp 3425 83
all 3426
imp 3427 83
spec 670 0 890
+ 1 2632
= 3430 3430
spec 3426 0 890
refl 3430
law 3433
mp 3431 3432 3434
intro 3435
mp 3428 3429 3436
intro 3437
gen 3438
gen 3439
mp 674 3422 3440
intro 3441
= 3097 2451
imp 3443 83
all 3444
imp 3445 83
imp 3446 83
all 3447
+ 471 2509
= 3107 3449
imp 3450 83
all 3451
imp 3452 83
imp 3453 83
all 3454
imp 3455 83
+ 2447 3029
+ 728 3031
= 3457 3458
imp 3459 83
all 3460
imp 3461 83
imp 3462 83
all 3463
imp 3464 83
* 2447 132
+ 2126 3466
= 3467 3449
imp 3468 83
all 3469
imp 3470 83
spec 3463 134 890
* 2126 134
+ 728 3473
* 2126 25
+ 126 3475
= 3474 3476
spec 3469 25 890
= 3467 1
* 2126 111
+ 728 3480
+ 3481 2448
* 2447 126
+ 2126 3483
* 2447 17
+ 3484 3485
= 3486 1
* 2126 17
+ 471 3488
+ 3489 2448
+ 728 2764
+ 3491 3485
= 3492 1
+ 3097 3488
+ 728 3485
+ 3495 2764
= 3496 1
+ 2451 3488
+ 2508 2764
= 3499 1
* 1 2126
* 17 2126
+ 3502 126
+ 3501 3503
* 2447 134
+ 471 3505
= 1 3506
= 3506 1
+ 3501 3502
+ 126 3509
* 5 2447
* 111 2447
+ 3511 3512
+ 471 3513
= 3514 1
+ 126 3502
+ 3501 3516
+ 471 3512
+ 3511 3518
+ 3511 1
= 3519 3520
+ 471 1
+ 1 471
= 3522 3523
spec 15 126 890
spec 3524 3502 3525
refl 3517
law 3527
subst 3521 3516 3503 3526 3528
+ 471 3520
+ 3511 3522
= 3530 3531
+ 728 8
+ 728 1
+ 5 3534
= 3533 3535
all 3536
spec 34 126 890
spec 3537 3501 3538
spec 3532 3502 3539
subst 3515 3517 3504 3529 3540
= 3506 3522
= 3505 1
* 2126 42
* 2447 623
= 3545 1
+ 2450 3488
+ 2507 2764
= 3548 1
+ 3501 3488
+ 3511 2764
= 3551 3520
* 1 2447
= 2509 3553
spec 66 2126 890
spec 3554 17 3555
refl 3550
law 3557
subst 3552 3488 3502 3556 3558
+ 1 2764
= 3548 3560
spec 3554 1 3555
refl 3547
law 3563
subst 3561 2450 3501 3562 3564
subst 3549 3550 3509 3559 3565
* 2447 8
+ 2507 2509
= 3567 3568
* 2759 8
+ 3029 3031
= 3570 3571
all 3572
spec 74 2126 890
spec 3573 1 3574
spec 3569 17 3575
subst 3546 3547 3509 3566 3576
= 3505 2509
+ 1 111
= 112 3579
spec 15 17 890
spec 3580 1 3581
refl 3475
law 3583
subst 3578 25 42 3582 3584
subst 3543 3544 3509 3577 3585
refl 3476
law 3587
subst 3542 3475 3509 3586 3588
subst 3508 3510 3504 3541 3589
subst 3507 3476 3504 3590 3588
+ 3501 126
+ 3592 3502
+ 3511 471
+ 3594 3512
= 3595 1
+ 3594 1
= 3597 3531
* 17 2759
+ 3599 5
+ 3600 1
+ 3599 8
= 3601 3602
all 3603
spec 23 3501 890
spec 3604 126 3605
spec 3598 3502 3606
subst 3596 3517 3504 3529 3607
+ 3592 3488
+ 3594 2764
= 3610 3597
refl 3609
law 3612
subst 3611 3488 3502 3556 3613
= 3499 3560
= 2508 1
+ 126 3501
spec 3524 3501 3525
= 2508 3522
refl 2451
law 3620
subst 3619 2450 3501 3562 3621
subst 3616 3617 3592 3618 3622
refl 3498
law 3624
subst 3615 2451 3592 3623 3625
subst 3500 3609 3593 3614 3626
subst 3500 3593 3504 3608 3627
subst 3500 3504 3476 3591 3628
= 3496 3560
refl 3494
law 3631
subst 3630 3097 2451 890 3632
subst 3497 3498 3476 3629 3633
* 5 2126
+ 3502 471
+ 3635 3636
= 1 3496
+ 3635 471
+ 3639 3502
* 17 2447
+ 3641 728
+ 3642 3512
= 3643 1
+ 471 3502
+ 3635 3645
+ 728 3512
+ 3641 3647
+ 3641 1
= 3648 3649
+ 1 728
= 3534 3651
spec 15 471 890
spec 3652 3502 3653
refl 3646
law 3655
subst 3650 3645 3636 3654 3656
+ 3642 1
+ 3641 3534
= 3658 3659
* 111 2759
+ 3661 5
+ 3662 1
+ 3661 8
= 3663 3664
all 3665
spec 23 3635 890
spec 3666 471 3667
spec 3660 3502 3668
subst 3644 3646 3637 3657 3669
+ 3639 3488
+ 3642 2764
= 3672 3658
refl 3671
law 3674
subst 3673 3488 3502 3556 3675
= 3495 1
+ 471 3635
spec 3652 3635 3653
= 3495 3534
spec 3554 5 3555
refl 3097
law 3682
subst 3680 2448 3635 3681 3683
subst 3677 3678 3639 3679 3684
subst 3630 3097 3639 3685 3632
subst 3497 3671 3640 3676 3686
subst 3497 3640 3637 3670 3687
subst 3638 3494 3637 3688 3632
+ 3636 3635
+ 3512 728
+ 3691 3641
= 3692 1
+ 3502 3639
+ 3512 3649
+ 3512 1
+ 3641 3696
= 3695 3697
* 126 2759
+ 3699 8
+ 3699 1
+ 5 3701
= 3700 3702
all 3703
spec 34 3502 890
spec 3704 3635 3705
spec 3698 471 3706
+ 3502 3678
+ 728 3641
+ 3512 3709
= 3710 3696
refl 3708
law 3712
subst 3711 3678 3639 3679 3713
+ 3691 1
+ 3512 3534
= 3715 3716
+ 3699 5
+ 3718 1
= 3719 3700
all 3720
spec 23 3502 890
spec 3721 471 3722
spec 3717 3635 3723
subst 3693 3708 3694 3714 3724
subst 3693 3694 3637 3707 3725
+ 3636 2448
+ 3691 3485
= 3728 3715
refl 3727
law 3730
subst 3729 2448 3635 3681 3731
+ 1 3485
= 3492 3733
= 3491 1
= 3491 3534
refl 3489
law 3737
subst 3736 3488 3502 3556 3738
subst 3735 3645 3636 3654 3739
refl 3490
law 3741
subst 3734 3489 3636 3740 3742
subst 3493 3727 3690 3732 3743
subst 3493 3690 3637 3726 3744
subst 3493 3637 3494 3689 3745
subst 3493 3494 3476 3634 3746
= 3486 3733
refl 3482
law 3749
subst 3748 3481 3489 890 3750
subst 3487 3490 3476 3747 3751
* 111 2126
+ 3753 728
+ 3635 3754
= 1 3486
+ 3754 3635
* 126 2447
+ 3758 2126
+ 3759 3641
= 3760 1
+ 3635 728
+ 3753 3762
+ 3758 3649
+ 3758 1
+ 3641 3765
= 3764 3766
* 471 2759
+ 3768 8
+ 3768 1
+ 5 3770
= 3769 3771
all 3772
spec 34 3753 890
spec 3773 3635 3774
spec 3767 728 3775
+ 728 3635
+ 3753 3777
+ 2126 3641
+ 3758 3779
= 3780 3765
+ 2126 1
+ 1 2126
= 3782 3783
spec 15 728 890
spec 3784 3635 3785
refl 3778
law 3787
subst 3781 3777 3762 3786 3788
+ 3759 1
+ 3758 3782
= 3790 3791
+ 3768 5
+ 3793 1
= 3794 3769
all 3795
spec 23 3753 890
spec 3796 728 3797
spec 3792 3635 3798
subst 3761 3778 3763 3789 3799
subst 3761 3763 3755 3776 3800
+ 3754 2448
+ 3759 3485
= 3803 3790
refl 3802
law 3805
subst 3804 2448 3635 3681 3806
= 3484 1
+ 728 3753
spec 3784 3753 3785
= 3484 3782
spec 3554 111 3555
refl 3481
law 3813
subst 3811 3480 3753 3812 3814
subst 3808 3809 3754 3810 3815
subst 3748 3481 3754 3816 3750
subst 3487 3802 3757 3807 3817
subst 3487 3757 3755 3801 3818
subst 3756 3482 3755 3819 3750
+ 3635 3753
+ 728 3821
+ 3641 3758
+ 2126 3823
= 3824 1
+ 3635 3809
+ 2126 3758
+ 3641 3827
= 3828 3649
refl 3826
law 3830
subst 3829 3809 3754 3810 3831
+ 2126 3649
+ 3641 3782
= 3833 3834
+ 2447 8
+ 2447 1
+ 5 3837
= 3836 3838
all 3839
spec 34 728 890
spec 3840 3635 3841
spec 3835 3753 3842
subst 3825 3826 3755 3832 3843
= 3467 3782
= 3466 1
* 2126 623
* 2447 561
= 3848 1
+ 2448 3480
+ 3485 3483
= 3851 1
+ 3635 3480
+ 3641 3483
= 3854 3649
refl 3853
law 3856
subst 3855 3480 3753 3812 3857
+ 1 3483
= 3851 3859
refl 3850
law 3861
subst 3860 2448 3635 3681 3862
subst 3852 3853 3821 3858 3863
* 2447 25
+ 3485 2509
= 3865 3866
spec 3573 5 3574
spec 3867 111 3868
subst 3849 3850 3821 3864 3869
= 3466 2509
+ 1 126
= 127 3872
spec 15 111 890
spec 3873 5 3874
refl 3473
law 3876
subst 3871 134 623 3875 3877
subst 3846 3847 3821 3870 3878
refl 3474
law 3880
subst 3845 3473 3821 3879 3881
subst 3479 3822 3755 3844 3882
subst 3479 3755 3482 3820 3883
subst 3479 3482 3476 3752 3884
mp 3477 3478 3885
intro 3886
mp 3471 3472 3887
intro 3888
mp 3465 890 3889
intro 3890
gen 3891
mp 3445 890 3892
intro 3893
dne 3894
mp 3456 890 3895
intro 3896
gen 3897
mp 3448 890 3898
intro 3899
dne 3900
mp 3326 890 3901
intro 3902
gen 3903
mp 578 890 3904
intro 3905
dne 3906
mp 3319 890 3907
intro 3908
gen 3909
mp 581 890 3910
intro 3911
dne 3912
intro 3913
intro 3914
gen 3915
gen 3916
gen 3917
gen 3918
mp 664 3442 3919
intro 3920
= 8 111
imp 3922 83
all 3923
imp 3924 83
imp 3925 513
imp 120 3926
spec 213 5 890
spec 3927 1 3928
+ 5 126
= 492 3930
imp 3931 83
all 3932
imp 3933 83
imp 3934 120
imp 658 3935
+ 5 471
= 168 3937
imp 3938 83
all 3939
imp 3940 83
imp 3941 107
imp 2078 3942
all 3943
spec 631 17 890
spec 3944 5 3945
spec 3936 1 3946
mp 452 3947 890
= 112 623
imp 3949 83
all 3950
imp 3951 83
= 127 5
imp 3953 83
all 3954
imp 3955 83
imp 3956 1603
imp 2336 3957
= 470 17
imp 3959 83
all 3960
imp 3961 83
imp 107 2161
imp 3962 3963
all 3964
spec 124 6 890
spec 3965 17 3966
spec 3958 42 3967
mp 636 3968 890
spec 3950 1 890
mp 1418 3970 3582
intro 3971
mp 3952 3969 3972
mp 627 3948 3973
mp 107 3929 3974
= 7 564
imp 3976 83
all 3977
imp 3978 83
= 168 3930
imp 3980 83
all 3981
imp 3982 83
imp 3983 107
imp 651 3984
spec 3944 1 3945
spec 3985 5 3986
+ 126 565
= 2226 3988
imp 3989 83
all 3990
imp 3991 83
imp 3992 83
all 3993
imp 3994 83
imp 658 3995
= 3129 2062
imp 3997 83
all 3998
imp 3999 83
imp 4000 83
all 4001
imp 4002 83
imp 2078 4003
all 4004
spec 464 17 890
spec 4005 5 4006
spec 3996 1 4007
mp 452 4008 890
mp 461 3987 4009
= 112 564
imp 4011 83
all 4012
imp 4013 83
imp 3956 185
imp 2027 4015
+ 5 17
imp 107 1603
imp 2023 4018
all 4019
spec 124 192 890
spec 4020 17 4021
spec 4016 4017 4022
mp 249 4023 890
= 18 4017
spec 4012 5 890
spec 3580 5 3581
mp 4025 4026 4027
intro 4028
mp 4014 4024 4029
mp 3979 4010 4030
mp 203 3975 4031
intro 4032
intro 4033
intro 4034
gen 4035
gen 4036
gen 4037
mp 642 3921 4038
intro 4039
= 168 17
imp 4041 83
all 4042
imp 4043 83
spec 180 5 890
+ 623 1
= 4046 17
imp 4047 83
all 4048
imp 4049 83
= 492 561
imp 4051 83
all 4052
imp 4053 83
+ 561 1
= 4055 5
imp 4056 83
all 4057
imp 4058 83
imp 4059 1603
imp 4054 4060
spec 3965 42 3966
spec 4061 5 4062
mp 627 4063 890
imp 185 4059
imp 651 4065
+ 17 471
+ 4067 1
= 4068 5
imp 4069 83
all 4070
imp 4071 83
imp 185 4072
imp 2078 4073
all 4074
spec 621 17 890
spec 4075 1 4076
spec 4066 5 4077
mp 461 4078 4009
imp 120 83
imp 4080 249
spec 467 5 890
spec 4081 1 4082
mp 199 4083 890
mp 332 4079 4084
mp 4050 4064 4085
mp 4044 4045 4086
intro 4087
dne 4088
intro 4089
intro 4090
gen 4091
gen 4092
gen 4093
mp 632 4040 4094
intro 4095
= 25 167
imp 4097 83
all 4098
imp 4099 83
= 112 227
imp 4101 83
all 4102
imp 4103 83
imp 1603 120
imp 4104 4105
= 127 17
imp 4107 83
all 4108
imp 4109 83
imp 107 3956
imp 4110 4111
all 4112
spec 124 5 890
spec 4113 6 4114
spec 4106 1 4115
spec 101 5 890
mp 4100 4116 4117
mp 185 4118 890
+ 111 126
+ 4120 1
= 4121 17
imp 4122 83
all 4123
imp 4124 83
= 158 17
imp 4126 83
all 4127
imp 4128 83
= 4121 134
imp 4130 83
all 4131
imp 4132 83
+ 126 471
+ 4134 1
= 4135 132
imp 4136 83
all 4137
imp 4138 83
= 133 5
imp 4140 83
all 4141
imp 4142 83
= 4135 5
imp 4144 83
all 4145
imp 4146 83
imp 4143 4147
imp 4139 4148
+ 471 728
+ 4150 1
= 4151 17
imp 4152 83
all 4153
imp 4154 83
= 4151 5
imp 4156 83
all 4157
imp 4158 83
imp 107 4159
imp 4155 4160
all 4161
spec 124 564 890
spec 4162 25 4163
spec 4149 5 4164
= 112 111
imp 4166 83
all 4167
imp 4168 83
= 127 126
imp 4170 83
all 4171
imp 4172 83
= 3522 5
imp 4174 83
all 4175
imp 4176 83
+ 126 5
= 4135 4178
imp 4179 83
all 4180
imp 4181 83
imp 4177 4182
imp 4173 4183
= 3522 471
imp 4185 83
all 4186
imp 4187 83
+ 471 17
+ 4189 1
+ 471 5
= 4190 4191
imp 4192 83
all 4193
imp 4194 83
imp 107 4195
imp 4188 4196
all 4197
= 3534 111
imp 4199 83
all 4200
imp 4201 83
+ 728 17
+ 4203 1
= 4204 134
imp 4205 83
all 4206
imp 4207 83
imp 107 4208
imp 4202 4209
all 4210
all 4211
spec 143 17 890
spec 4212 17 4213
spec 4198 111 4214
spec 4184 1 4215
spec 91 17 890
mp 4169 4216 4217
= 565 5
imp 4219 83
all 4220
imp 4221 83
imp 191 4177
imp 4222 4223
spec 559 111 890
spec 4224 1 4225
+ 132 565
= 574 4227
imp 4228 83
all 4229
imp 4230 83
imp 4231 83
all 4232
imp 4233 83
imp 4234 2548
imp 2548 4234
imp 4236 83
imp 4235 4237
+ 4189 731
= 730 4239
imp 4240 83
all 4241
imp 4242 83
imp 4243 83
all 4244
imp 4245 83
imp 4246 4222
imp 4222 4246
imp 4248 83
imp 4247 4249
imp 4250 83
+ 596 2450
= 3137 4252
imp 4253 83
all 4254
imp 4255 83
imp 4256 83
all 4257
imp 4258 83
= 731 5
imp 4260 83
all 4261
imp 4262 83
imp 4259 4263
imp 4263 4259
imp 4265 83
imp 4264 4266
imp 4267 83
all 4268
spec 611 111 890
spec 4269 17 4270
spec 4251 1 4271
mp 4235 890 890
intro 4273
intro 4274
mp 4238 4272 4275
intro 4276
dne 4277
= 1 134
refl 25
law 4280
subst 4279 25 5 890 4281
subst 2984 5 25 4282 890
mp 4234 4278 4283
mp 2548 4226 4284
mp 191 4285 890
mp 3956 4218 4286
mp 4133 4165 4287
= 134 1
imp 4289 4143
spec 109 25 890
spec 4290 5 4291
mp 104 4292 890
mp 4129 4288 4293
intro 4294
= 111 1
imp 4296 83
imp 2161 4297
spec 188 17 890
spec 4298 5 4299
mp 2023 4300 890
= 3372 1
= 3372 112
subst 355 1 0 890 1157
refl 1426
law 4305
subst 4303 0 1 4304 4306
subst 4302 25 5 890 4307
= 1 3372
subst 4309 1426 17 3363 4306
subst 4296 1426 5 4308 4310
mp 37 4301 4311
intro 4312
mp 191 4295 4313
mp 4125 890 4314
intro 4315
gen 4316
mp 106 4119 4317
intro 4318
dne 4319
intro 4320
intro 4321
gen 4322
gen 4323
gen 4324
mp 622 4096 4325
intro 4326
imp 2555 2548
spec 440 17 890
spec 4328 1 4329
+ 596 442
+ 3372 444
= 4331 4332
imp 4333 83
all 4334
imp 4335 83
imp 4336 83
all 4337
imp 4338 83
+ 564 562
+ 1426 565
= 4340 4341
imp 4342 83
all 4343
imp 4344 83
imp 4345 83
all 4346
imp 4347 83
= 643 2350
imp 4349 83
all 4350
imp 4351 83
imp 4352 83
all 4353
imp 4354 83
imp 4348 4355
+ 561 729
+ 564 731
= 4357 4358
imp 4359 83
all 4360
imp 4361 83
imp 4362 83
all 4363
imp 4364 83
imp 4365 2069
all 4366
+ 561 2448
+ 564 2450
= 4368 4369
imp 4370 83
all 4371
imp 4372 83
imp 4373 83
all 4374
imp 4375 83
= 2946 3145
imp 4377 83
all 4378
imp 4379 83
imp 4380 83
all 4381
imp 4382 83
imp 4376 4383
all 4384
all 4385
spec 586 17 890
spec 4386 1 4387
spec 4367 0 4388
spec 4356 5 4389
+ 126 111
+ 4391 562
= 4392 644
imp 4393 83
all 4394
imp 4395 83
imp 4396 83
all 4397
imp 4398 83
= 1 1426
refl 1424
law 4401
subst 4400 1424 5 1430 4402
refl 8
law 4404
spec 3996 8 4007
mp 604 4406 890
subst 3995 8 8 4405 4407
subst 4399 5 1424 4403 4408
mp 4339 4390 4409
mp 2214 4330 4410
intro 4411
mp 605 890 4412
= 4331 454
imp 4414 83
all 4415
imp 4416 83
imp 4417 83
all 4418
imp 4419 83
+ 4391 565
= 2226 4421
imp 4422 83
all 4423
imp 4424 83
imp 4425 83
all 4426
imp 4427 83
imp 4399 4428
spec 4005 8 4006
spec 4429 5 4430
+ 126 0
+ 4432 565
= 2226 4433
imp 4434 83
all 4435
imp 4436 83
imp 4437 83
all 4438
imp 4439 83
imp 4355 4348
imp 2069 4365
all 4442
imp 4383 4376
all 4444
all 4445
spec 591 17 890
spec 4446 1 4447
spec 4443 0 4448
spec 4441 5 4449
spec 2556 1 2557
mp 415 4451 890
mp 2214 4450 4452
subst 4440 8 8 4405 4453
subst 4399 1424 5 1430 4454
mp 4420 4431 4455
intro 4456
mp 606 4413 4457
intro 4458
gen 4459
gen 4460
gen 4461
mp 612 4327 4462
intro 4463
= 443 2207
imp 4465 83
all 4466
imp 4467 83
imp 4468 83
all 4469
imp 4470 83
* 111 0
+ 17 4472
= 4473 427
imp 4474 83
all 4475
imp 4476 83
spec 4469 0 890
= 3423 1894
spec 4475 1 890
= 4473 1
= 147 1
+ 0 147
= 1 4483
= 4483 1
+ 0 1545
spec 3 1545 890
= 4483 2
* 1 111
= 309 4489
spec 66 17 890
spec 4490 1 4491
refl 1894
law 4493
subst 4488 70 1545 4492 4494
subst 4485 4486 1545 4487 4495
subst 4484 1894 1545 4496 4494
subst 4482 1545 1894 4497 4492
= 1 147
refl 70
law 4500
subst 4499 70 5 890 4501
subst 513 70 1894 4498 4502
= 4473 25
mul0 17
law 4505
refl 3423
law 4507
subst 4504 2636 0 4506 4508
subst 4481 1424 5 1430 4509
subst 4481 5 1894 4503 4510
mp 4479 4480 4511
intro 4512
mp 4477 4478 4513
intro 4514
mp 4471 890 4515
intro 4516
gen 4517
mp 437 890 4518
intro 4519
dne 4520
intro 4521
gen 4522
gen 4523
mp 595 4464 4524
intro 4525
+ 111 471
+ 4527 729
+ 4120 731
= 4528 4529
imp 4530 83
all 4531
imp 4532 83
imp 4533 83
all 4534
imp 4535 83
+ 126 728
+ 4537 2448
+ 4134 2450
= 4538 4539
imp 4540 83
all 4541
imp 4542 83
imp 4543 83
all 4544
imp 4545 83
* 728 17
+ 4527 4547
= 4548 4529
imp 4549 83
all 4550
imp 4551 83
spec 4544 5 890
spec 4550 1 890
= 4548 1
+ 17 574
+ 471 4547
+ 111 4557
= 4558 1
+ 17 575
+ 111 2061
= 4561 1
* 1 471
+ 4563 564
+ 4120 729
= 1 4565
= 4565 1
+ 564 4563
* 5 728
+ 4120 4569
= 4570 1
+ 4563 111
+ 17 4572
+ 4569 1
+ 111 4574
+ 4569 112
= 4575 4576
+ 126 8
+ 5 127
= 4578 4579
all 4580
spec 34 17 890
spec 4581 4563 4582
spec 4577 111 4583
+ 111 4563
+ 17 4585
+ 126 4569
+ 111 4587
= 4588 112
spec 3873 4563 3874
refl 4586
law 4591
subst 4589 4585 4572 4590 4592
+ 111 127
= 4121 4594
+ 4178 1
= 4596 4578
all 4597
spec 23 17 890
spec 4598 111 4599
spec 4595 4563 4600
subst 4571 4586 4573 4593 4601
subst 4571 4573 4564 4584 4602
= 4565 4121
* 1 728
= 731 4605
spec 66 471 890
spec 4606 1 4607
refl 566
law 4609
subst 4604 565 4563 4608 4610
subst 4567 4568 4564 4603 4611
subst 4566 566 4564 4612 4610
= 4561 112
= 2061 1
= 2061 127
refl 575
law 4617
subst 4616 565 4563 4608 4618
subst 4615 4585 4572 4590 4619
refl 4560
law 4621
subst 4614 575 4572 4620 4622
subst 4562 4573 4564 4584 4623
subst 4562 4564 566 4613 4624
= 4558 112
refl 4556
law 4627
subst 4626 574 575 890 4628
subst 4559 4560 566 4625 4629
* 5 471
+ 4631 561
= 1 4558
+ 4631 126
+ 17 4634
* 17 728
+ 4636 1
+ 111 4637
+ 4636 112
= 4638 4639
spec 4581 4631 4582
spec 4640 126 4641
= 4557 1
+ 126 4631
spec 3524 4631 3525
= 4557 3522
spec 4606 5 4607
refl 574
law 4648
subst 4646 562 4631 4647 4649
subst 4643 4644 4634 4645 4650
subst 4626 574 4634 4651 4628
subst 4559 4635 4632 4642 4652
subst 4633 4556 4632 4653 4628
+ 561 4631
+ 4527 4636
= 4656 1
+ 17 4644
+ 471 4636
+ 111 4659
= 4660 112
refl 4658
law 4662
subst 4661 4644 4634 4645 4663
+ 4527 1
+ 111 3522
= 4665 4666
spec 4598 126 4599
spec 4667 4631 4668
subst 4657 4658 4635 4664 4669
subst 4657 4635 4632 4642 4670
= 4548 4665
refl 563
law 4673
subst 4672 562 4631 4647 4674
subst 4555 4655 4632 4671 4675
subst 4555 4632 4556 4654 4676
subst 4555 4556 566 4630 4677
mp 567 4554 4678
intro 4679
mp 4552 4553 4680
intro 4681
mp 4546 890 4682
intro 4683
gen 4684
mp 578 890 4685
intro 4686
dne 4687
mp 4536 890 4688
intro 4689
gen 4690
mp 581 890 4691
intro 4692
dne 4693
intro 4694
gen 4695
gen 4696
gen 4697
gen 4698
mp 592 4526 4699
intro 4700
= 4557 732
imp 4702 83
all 4703
imp 4704 83
spec 3094 5 890
spec 4703 1 890
= 4556 4560
+ 1 4557
+ 1 2061
= 4709 4710
= 4557 2061
imp 4711 4712
+ 1 3481
= 4714 13
= 3481 5
imp 4715 4716
all 4717
spec 46 574 890
spec 4718 575 4719
spec 4713 17 4720
= 1 4561
subst 4722 4560 4564 4624 4622
subst 4567 4564 4560 4723 4612
subst 4555 566 4560 4724 890
= 1 4548
subst 4726 563 4632 4676 4674
subst 4559 4632 563 4727 4653
subst 4559 563 4560 4725 4728
mp 4708 4721 4729
mp 576 4707 4730
intro 4731
mp 4705 4706 4732
intro 4733
mp 3096 890 4734
intro 4735
gen 4736
mp 569 890 4737
intro 4738
dne 4739
mp 739 890 4740
intro 4741
gen 4742
mp 572 890 4743
intro 4744
dne 4745
intro 4746
gen 4747
gen 4748
gen 4749
gen 4750
mp 587 4701 4751
intro 4752
+ 147 1
= 4754 17
imp 4755 83
all 4756
imp 4757 83
= 112 147
imp 4759 83
all 4760
imp 4761 83
= 127 145
imp 4763 83
all 4764
imp 4765 83
= 146 5
imp 4767 83
all 4768
imp 4769 83
imp 4770 3956
imp 4766 4771
= 3522 17
imp 4773 83
all 4774
imp 4775 83
imp 107 4177
imp 4776 4777
all 4778
spec 124 17 890
spec 4779 70 4780
spec 4772 5 4781
= 127 442
imp 4783 83
all 4784
imp 4785 83
imp 219 4786
spec 555 17 890
spec 4787 1 4788
spec 2859 1 2860
spec 96 1 890
mp 96 4790 4791
subst 190 0 1 890 2628
mp 190 890 4793
intro 4794
mp 1843 4792 4795
mp 219 4789 4796
mp 4762 4782 4797
imp 4482 4770
spec 109 70 890
spec 4799 5 4800
mp 435 4801 890
mp 4758 4798 4802
intro 4803
= 147 309
subst 4805 1 0 890 4501
subst 4482 2636 0 4506 4806
subst 513 70 0 4807 4502
mp 265 890 4808
intro 4809
mp 191 4804 4810
mp 116 890 4811
intro 4812
gen 4813
mp 437 890 4814
intro 4815
dne 4816
intro 4817
intro 4818
gen 4819
gen 4820
mp 560 4753 4821
intro 4822
* 17 51
+ 4824 1
= 4825 69
imp 4826 83
all 4827
imp 4828 83
= 25 4824
imp 4830 83
all 4831
imp 4832 83
* 111 51
= 112 4834
imp 4835 83
all 4836
imp 4837 83
+ 4834 1
= 4839 5
imp 4840 83
all 4841
imp 4842 83
imp 4843 120
imp 4838 4844
* 5 51
spec 4113 4846 4114
spec 4845 59 4847
= 5 4846
imp 513 120
spec 109 5 890
spec 4850 4846 4851
= 1 4824
spec 53 5 890
refl 4846
law 4855
subst 4853 4846 5 4854 4856
mp 4849 4852 4857
mp 4833 4848 4858
= 25 17
imp 4860 83
all 4861
imp 4862 83
= 4839 147
imp 4864 83
all 4865
imp 4866 83
imp 219 4867
imp 4169 4868
= 146 442
imp 4870 83
all 4871
imp 4872 83
imp 107 4873
imp 4173 4874
all 4875
= 3522 111
imp 4877 83
all 4878
imp 4879 83
+ 2692 1
= 4881 147
imp 4882 83
all 4883
imp 4884 83
imp 107 4885
imp 4880 4886
all 4887
all 4888
spec 156 5 890
spec 4889 5 4890
spec 4876 51 4891
spec 4869 1 4892
spec 91 5 890
mp 4863 4893 4894
mp 219 4895 890
mp 4829 4859 4896
intro 4897
gen 4898
gen 4899
mp 556 4823 4900
intro 4901
= 4754 126
imp 4903 83
imp 274 4904
imp 4905 83
imp 4906 83
all 4907
imp 4908 83
imp 270 4909
imp 4910 83
imp 2279 4911
imp 4912 83
imp 4913 83
all 4914
imp 1123 83
imp 249 4916
imp 4917 83
imp 4918 83
all 4919
imp 4920 83
imp 297 4921
imp 4922 83
imp 293 4923
imp 4924 83
imp 4925 83
all 4926
imp 4927 83
spec 305 17 890
spec 4928 5 4929
= 443 2239
imp 4931 83
all 4932
imp 4933 83
imp 4934 83
all 4935
imp 4936 83
spec 4935 1 890
+ 111 2636
= 3424 4939
spec 540 0 890
= 426 1
+ 147 17
= 4943 1
+ 126 4472
= 1 4945
= 4945 1
= 4945 127
refl 4939
law 4949
subst 4948 2636 0 4506 4950
subst 4947 3372 111 3374 4951
subst 4946 4939 111 4952 4950
= 146 471
imp 4954 83
imp 506 4955
imp 4956 83
imp 4957 83
all 4958
imp 4959 83
imp 2303 4960
imp 4961 83
imp 2604 4962
imp 4963 83
imp 2298 1082
= 2304 471
imp 4966 83
all 4967
imp 4968 83
imp 4969 83
imp 274 4970
imp 4971 83
imp 2303 4972
imp 4973 83
imp 4965 4974
imp 4975 83
imp 4976 4903
imp 4964 4977
imp 692 265
= 4881 728
imp 4980 83
imp 2434 4981
imp 4982 83
imp 4983 83
all 4984
imp 4985 83
imp 698 4986
imp 4987 83
imp 4979 4988
imp 4989 83
imp 692 1110
= 716 728
imp 4992 83
all 4993
imp 4994 83
imp 4995 83
imp 506 4996
imp 4997 83
imp 698 4998
imp 4999 83
imp 4991 5000
imp 5001 83
imp 5002 508
imp 4990 5003
all 5004
= 276 2126
imp 5006 83
imp 274 5007
imp 5008 83
imp 5009 83
all 5010
imp 5011 83
imp 270 5012
imp 5013 83
imp 266 5014
imp 5015 83
= 1 728
imp 264 5017
= 310 2126
imp 5019 83
all 5020
imp 5021 83
imp 5022 83
imp 249 5023
imp 5024 83
imp 270 5025
imp 5026 83
imp 5018 5027
imp 5028 83
= 250 728
imp 5029 5030
imp 5016 5031
all 5032
all 5033
spec 536 111 890
spec 5034 17 5035
spec 5005 1 5036
spec 4978 5 5037
mp 4913 5038 890
mp 764 5039 890
subst 4944 111 4939 4953 5040
+ 1545 5
= 1 4943
= 4943 42
refl 333
law 5045
subst 5044 70 1545 4492 5046
subst 5043 333 5042 5047 5046
+ 5 1545
spec 1418 1545 1419
= 426 25
refl 3424
law 5052
subst 5051 70 1545 4492 5053
subst 4942 5049 5042 5050 5054
subst 4942 5042 333 5048 5055
subst 4942 333 4939 5041 5056
mp 4940 4941 5057
intro 5058
mp 542 4938 5059
intro 5060
mp 4937 890 5061
intro 5062
gen 5063
mp 4915 4930 5064
intro 5065
dne 5066
intro 5067
gen 5068
gen 5069
gen 5070
mp 549 4902 5071
intro 5072
imp 2298 264
+ 497 1
= 5075 471
imp 5076 83
imp 506 5077
imp 5078 83
imp 5079 83
all 5080
imp 5081 83
imp 2303 5082
imp 5083 83
imp 5074 5084
imp 5085 83
imp 4976 280
imp 5086 5087
imp 2303 5088
imp 5002 511
imp 4990 5090
imp 698 5091
all 5092
imp 5030 83
imp 249 5094
imp 5095 83
imp 5029 5096
imp 5016 5097
imp 270 5098
all 5099
all 5100
spec 530 111 890
spec 5101 17 5102
spec 5093 5 5103
spec 5089 1 5104
mp 270 5105 2911
mp 287 5106 890
mp 321 5107 890
mp 251 890 890
intro 5109
intro 5110
mp 253 5108 5111
intro 5112
dne 5113
mp 251 890 5114
intro 5115
+ 275 5
= 5117 1
spec 3 1 890
= 5117 13
= 275 1
= 275 1545
refl 69
law 5123
subst 5122 17 0 890 5124
subst 5121 675 0 3376 5125
refl 250
law 5127
subst 5120 69 0 5126 5128
subst 5118 2 1 5119 5129
subst 5118 1 111 2922 5130
mp 251 890 5131
intro 5132
mp 2663 5116 5133
intro 5134
dne 5135
intro 5136
intro 5137
gen 5138
gen 5139
gen 5140
gen 5141
mp 537 5073 5142
intro 5143
mp 284 890 890
intro 5145
intro 5146
mp 286 890 5147
intro 5148
dne 5149
mp 270 5150 890
= 5117 126
imp 5152 83
imp 2027 5153
imp 5154 83
* 471 126
+ 5156 1
= 5157 728
imp 5158 83
imp 2434 5159
imp 5160 83
= 5 17
imp 5162 83
imp 4296 5163
+ 497 5
= 5165 471
imp 5166 83
imp 702 5167
imp 5168 83
+ 5156 17
= 5170 728
imp 5171 83
imp 2958 5172
imp 5173 83
imp 2702 2754
imp 5174 5175
= 470 2126
imp 5177 83
all 5178
imp 5179 83
* 728 471
+ 5181 111
= 5182 2126
imp 5183 83
imp 5180 5184
imp 5185 83
= 471 5
imp 5187 4297
imp 5188 83
imp 2725 5189
imp 5186 5190
all 5191
* 2126 728
+ 5193 17
= 5194 2447
imp 5195 83
imp 2736 5196
imp 5197 83
= 728 5
imp 5199 514
imp 5200 83
imp 2751 5201
imp 5198 5202
all 5203
all 5204
spec 2783 111 2800
spec 5205 5 5206
spec 5192 1 5207
spec 5176 17 5208
mp 5169 5209 890
mp 2675 5210 890
mp 5162 890 890
intro 5212
intro 5213
mp 5164 5211 5214
intro 5215
dne 5216
subst 5161 5 17 5217 890
intro 5218
mp 2675 5219 2816
mp 502 890 5220
intro 5221
gen 5222
mp 2668 890 5223
intro 5224
dne 5225
intro 5226
mp 2669 5227 2830
intro 5228
mp 2027 5229 2838
intro 5230
mp 2303 2851 890
mp 2672 5231 5232
intro 5233
mp 277 890 890
intro 5235
intro 5236
mp 279 890 5237
intro 5238
dne 5239
mp 277 5234 5240
intro 5241
mp 274 890 890
intro 5243
intro 5244
mp 279 890 5245
intro 5246
dne 5247
mp 274 5242 5248
intro 5249
mp 280 5250 890
mp 5155 890 5251
intro 5252
gen 5253
mp 282 5151 5254
intro 5255
dne 5256
intro 5257
intro 5258
intro 5259
gen 5260
gen 5261
gen 5262
gen 5263
mp 531 5144 5264
intro 5265
= 471 192
imp 5267 83
all 5268
spec 220 126 890
spec 2163 126 2168
mp 2153 5271 2178
intro 2814
intro 5273
mp 501 890 5274
intro 5275
dne 5276
mp 496 5272 5277
mp 698 5270 5278
= 126 17
imp 512 83
imp 5280 5281
imp 5282 83
= 470 6
imp 5284 83
all 5285
imp 5286 83
* 192 126
+ 5288 111
= 5289 728
imp 5290 83
imp 5287 5291
imp 5292 83
* 192 17
+ 5294 5
= 5295 728
imp 5296 83
imp 172 5297
imp 5298 83
= 112 471
imp 5300 83
all 5301
imp 5302 83
= 3534 5
imp 5304 83
all 5305
imp 5306 83
= 8 728
imp 5308 83
all 5309
imp 5310 83
imp 5311 2726
imp 5307 5312
spec 213 126 890
spec 5313 17 5314
= 492 167
imp 5316 83
all 5317
imp 5318 83
* 6 111
+ 5320 17
= 5321 2126
+ 58 126
= 5323 2126
= 8 126
imp 5325 83
all 5326
imp 5327 83
imp 5324 5328
imp 5322 5329
imp 5319 5330
= 470 227
imp 5332 83
all 5333
imp 5334 83
* 167 5
+ 5336 111
= 5337 2447
* 167 1
+ 5339 471
= 5340 2447
imp 5341 203
imp 5338 5342
imp 5335 5343
all 5344
= 2687 469
imp 5346 83
all 5347
imp 5348 83
* 227 5
+ 5350 126
= 5351 2759
+ 232 17
= 5353 2759
imp 5354 203
imp 5352 5355
imp 5349 5356
all 5357
all 5358
= 478 2784
= 481 2784
imp 5361 203
imp 5360 5362
imp 476 5363
all 5364
all 5365
all 5366
v n11
= 478 5368
= 481 5368
imp 5370 203
imp 5369 5371
imp 476 5372
all 5373
all 5374
all 5375
all 5376
spec 490 728 890
spec 5377 1 5378
spec 5367 5 5379
spec 5359 111 5380
spec 5345 17 5381
spec 5331 126 5382
mp 172 5383 890
mp 5296 5384 890
mp 5290 5385 890
mp 4880 5315 5386
= 2687 167
imp 5388 83
all 5389
imp 5390 83
* 6 471
+ 5392 126
= 5393 2126
+ 58 17
= 5395 2126
imp 5396 5311
imp 5394 5397
imp 5391 5398
= 2710 227
imp 5400 83
all 5401
imp 5402 83
+ 5336 471
= 5404 2447
+ 5339 111
= 5406 2447
imp 5407 203
imp 5405 5408
imp 5403 5409
all 5410
s 2126
+ 5412 1
= 5413 469
imp 5414 83
all 5415
imp 5416 83
+ 5350 728
= 5418 2759
imp 5419 5355
imp 5417 5420
all 5421
all 5422
spec 5367 111 5379
spec 5423 5 5424
spec 5411 126 5425
spec 5399 17 5426
mp 5287 5427 890
mp 5290 5428 890
mp 5296 5429 890
mp 5303 5387 5430
mp 5280 890 5431
+ 5288 5
= 5289 5433
= 3872 42
imp 5435 5280
= 3523 13
imp 5437 5187
all 5438
spec 46 111 890
spec 5439 5 5440
spec 5436 5288 5441
= 5393 1
= 2126 1
= 5321 5395
refl 126
law 5446
subst 1110 126 17 5431 5447
refl 5295
law 5449
subst 5445 17 126 5448 5450
= 1 5321
subst 5452 5295 728 890 5450
subst 5444 5295 5433 5451 5453
subst 5443 728 5433 5454 890
mp 5434 5442 5455
mp 512 5432 5456
intro 5457
intro 5458
mp 5296 890 890
intro 5460
intro 5461
mp 5298 890 5462
intro 5463
dne 5464
mp 5296 5459 5465
intro 5466
mp 172 890 890
intro 5468
intro 5469
mp 5298 890 5470
intro 5471
dne 5472
mp 172 5467 5473
intro 5474
+ 4489 17
= 5476 2126
imp 5477 83
imp 1603 5478
imp 5479 83
subst 5480 471 192 890 890
mp 5299 5475 5481
intro 5482
mp 5290 890 890
intro 5484
intro 5485
mp 5292 890 5486
intro 5487
dne 5488
mp 5290 5483 5489
intro 5490
mp 5287 890 890
intro 5492
intro 5493
mp 5292 890 5494
intro 5495
dne 5496
mp 5287 5491 5497
intro 5498
= 2687 5
imp 5500 83
all 5501
imp 5502 83
+ 4563 126
= 5504 2126
imp 5505 83
imp 5503 5506
imp 5507 83
subst 5508 471 192 890 890
mp 5293 5499 5509
mp 5283 890 5510
intro 5511
gen 5512
mp 5269 5279 5513
intro 5514
dne 5515
intro 5516
intro 5517
gen 5518
gen 5519
gen 5520
gen 5521
gen 5522
gen 5523
mp 524 5266 5524
intro 5525
* 472 17
+ 5527 126
s 5528
+ 5529 1
= 5530 5528
imp 5531 83
all 5532
imp 5533 83
spec 180 478 890
* 472 5
+ 5536 111
+ 5537 1
= 5538 5528
imp 5539 83
all 5540
imp 5541 83
= 5530 5537
imp 5543 83
all 5544
imp 5545 83
* 2709 111
+ 5547 471
s 5548
+ 5549 1
* 2709 17
+ 5551 126
= 5550 5552
imp 5553 83
all 5554
imp 5555 83
+ 5552 1
= 5557 5
imp 5558 83
all 5559
imp 5560 83
= 5550 5
imp 5562 83
all 5563
imp 5564 83
imp 5561 5565
imp 5556 5566
* 5412 126
+ 5568 728
s 5569
+ 5570 1
= 5571 17
imp 5572 83
all 5573
imp 5574 83
= 5571 5
imp 5576 83
all 5577
imp 5578 83
imp 107 5579
imp 5575 5580
all 5581
s 478
spec 124 5583 890
spec 5582 481 5584
spec 5567 478 5585
+ 5527 472
+ 5587 1
= 5588 5537
imp 5589 83
all 5590
imp 5591 83
= 5530 5587
imp 5593 83
all 5594
imp 5595 83
+ 5547 2709
= 5550 5597
imp 5598 83
all 5599
imp 5600 83
+ 5597 1
= 5602 5
imp 5603 83
all 5604
imp 5605 83
imp 5606 5565
imp 5601 5607
+ 477 469
spec 5582 5609 5584
spec 5608 481 5610
+ 5527 469
+ 5612 1
= 5613 5587
imp 5614 83
all 5615
imp 5616 83
= 5530 5612
imp 5618 83
all 5619
imp 5620 83
+ 5547 472
= 5550 5622
imp 5623 83
all 5624
imp 5625 83
+ 5622 1
= 5627 5
imp 5628 83
all 5629
imp 5630 83
imp 5631 5565
imp 5626 5632
+ 477 227
spec 5582 5634 5584
spec 5633 5609 5635
= 5583 5634
= 5529 1
imp 5638 5565
spec 109 5583 890
spec 5639 5634 5640
= 1 5612
addS 477 111
law 5643
refl 5634
law 5645
subst 5642 5634 5583 5644 5646
mp 5637 5641 5647
mp 5621 5636 5648
+ 5527 1
= 5650 5527
imp 5651 83
all 5652
imp 5653 83
+ 5547 1
= 5655 5547
imp 5656 83
all 5657
imp 5658 83
+ 5547 5
= 5627 5660
imp 5661 83
all 5662
imp 5663 83
imp 5503 5664
imp 5659 5665
+ 5568 1
= 5667 5568
imp 5668 83
all 5669
imp 5670 83
+ 5568 17
+ 5672 1
+ 5568 5
= 5673 5674
imp 5675 83
all 5676
imp 5677 83
imp 107 5678
imp 5671 5679
all 5680
s 2447
* 5682 471
+ 5683 1
= 5684 111
imp 5685 83
all 5686
imp 5687 83
+ 5683 17
+ 5689 1
= 5690 134
imp 5691 83
all 5692
imp 5693 83
imp 107 5694
imp 5688 5695
all 5696
all 5697
spec 143 477 890
spec 5698 477 5699
spec 5681 227 5700
spec 5666 469 5701
spec 91 477 890
mp 5654 5702 5703
mp 476 5704 890
mp 5617 5649 5705
mp 5596 5611 5706
+ 5536 1
= 5708 5537
imp 5709 83
all 5710
imp 5711 83
= 5588 5536
imp 5713 83
all 5714
imp 5715 83
= 5602 5551
imp 5717 83
all 5718
imp 5719 83
+ 5551 1
= 5721 5
imp 5722 83
all 5723
imp 5724 83
imp 5725 5606
imp 5720 5726
+ 5568 5412
+ 5728 1
= 5729 17
imp 5730 83
all 5731
imp 5732 83
= 5729 5
imp 5734 83
all 5735
imp 5736 83
imp 107 5737
imp 5733 5738
all 5739
spec 124 5609 890
spec 5740 480 5741
spec 5727 481 5742
* 472 167
+ 5744 1
= 5745 5536
imp 5746 83
all 5747
imp 5748 83
= 5588 5744
imp 5750 83
all 5751
imp 5752 83
* 2709 227
= 5602 5754
imp 5755 83
all 5756
imp 5757 83
+ 5754 1
= 5759 5
imp 5760 83
all 5761
imp 5762 83
imp 5763 5606
imp 5758 5764
* 469 6
spec 5740 5766 5741
spec 5765 480 5767
= 5609 5766
= 5587 1
imp 5770 5606
spec 109 5609 890
spec 5771 5766 5772
= 1 5744
mulS 469 5
law 5775
refl 5766
law 5777
subst 5774 5766 5609 5776 5778
mp 5769 5773 5779
mp 5753 5768 5780
= 2687 472
imp 5782 83
all 5783
imp 5784 83
= 2710 2709
imp 5786 83
all 5787
imp 5788 83
* 2709 5
= 5759 5790
imp 5791 83
all 5792
imp 5793 83
imp 1603 5794
imp 5789 5795
= 5413 5412
imp 5797 83
all 5798
imp 5799 83
* 5412 17
+ 5801 1
* 5412 5
= 5802 5803
imp 5804 83
all 5805
imp 5806 83
imp 107 5807
imp 5800 5808
all 5809
+ 5682 1
= 5811 111
imp 5812 83
all 5813
imp 5814 83
* 5682 17
+ 5816 1
= 5817 147
imp 5818 83
all 5819
imp 5820 83
imp 107 5821
imp 5815 5822
all 5823
all 5824
spec 156 469 890
spec 5825 469 5826
spec 5810 6 5827
spec 5796 1 5828
spec 91 469 890
mp 5785 5829 5830
mp 185 5831 890
mp 5749 5781 5832
mp 5716 5743 5833
= 481 481
spec 5710 17 890
refl 481
law 5837
mp 5835 5836 5838
intro 5839
mp 5712 5834 5840
mp 5592 5707 5841
mp 5546 5586 5842
= 481 478
= 5537 1
imp 5845 5561
spec 109 481 890
spec 5846 478 5847
= 1 5528
refl 478
law 5850
subst 5849 478 471 890 5851
subst 5845 471 478 5852 890
mp 5844 5848 5853
mp 5542 5843 5854
mp 5534 5535 5855
intro 5856
mp 185 5857 1637
intro 5858
dne 5859
intro 5860
intro 5861
intro 5862
gen 5863
gen 5864
gen 5865
gen 5866
gen 5867
gen 5868
mp 491 5526 5869
intro 5870
imp 355 83
spec 209 1 890
spec 208 5 5873
imp 4080 3925
spec 205 5 890
spec 5875 1 5876
mp 199 5877 890
mp 203 5874 5878
spec 4850 1 4851
subst 355 1 5 890 1157
mp 103 5880 5881
mp 107 890 5882
intro 5883
mp 5872 5879 5884
intro 5885
gen 5886
gen 5887
mp 468 5871 5888
intro 5889
= 643 3988
imp 5891 83
all 5892
imp 5893 83
imp 5894 83
all 5895
imp 5896 83
= 2061 2985
imp 5898 83
all 5899
imp 5900 83
imp 5901 83
all 5902
imp 5903 83
spec 5902 1 890
= 445 443
spec 5892 5 890
+ 126 2692
= 1 5908
refl 443
law 5910
subst 5909 443 445 890 5911
mp 5906 5907 5912
intro 5913
mp 5894 5905 5914
intro 5915
mp 5904 890 5916
intro 5917
gen 5918
mp 448 890 5919
intro 5920
dne 5921
mp 5897 890 5922
intro 5923
gen 5924
mp 451 890 5925
intro 5926
dne 5927
intro 5928
gen 5929
gen 5930
gen 5931
mp 465 5890 5932
intro 5933
= 444 111
imp 5935 83
all 5936
imp 5937 83
+ 111 145
= 444 5939
imp 5940 83
all 5941
imp 5942 83
= 444 145
imp 5944 83
all 5945
imp 5946 83
= 565 4178
imp 5948 83
all 5949
imp 5950 83
= 565 126
imp 5952 83
all 5953
imp 5954 83
imp 5951 5955
imp 4222 5956
= 731 18
imp 5958 83
all 5959
imp 5960 83
= 731 17
imp 5962 83
all 5963
imp 5964 83
imp 5961 5965
imp 4263 5966
all 5967
spec 424 111 890
spec 5968 17 5969
spec 5957 147 5970
= 147 147
spec 5945 5 890
refl 147
law 5974
mp 5972 5973 5975
intro 5976
mp 5947 5971 5977
= 309 426
spec 5941 1 890
= 442 1
= 1 5939
refl 426
law 5983
subst 5982 426 427 890 5984
+ 0 442
= 1 5986
= 5986 1
+ 0 4489
spec 3 4489 890
= 5986 2
* 1 126
= 444 5992
spec 66 111 890
spec 5993 1 5994
refl 427
law 5996
subst 5991 309 4489 5995 5997
subst 5988 5989 4489 5990 5998
subst 5987 427 4489 5999 5997
subst 5981 4489 427 6000 5995
subst 5981 427 426 5985 6001
mp 5979 5980 6002
intro 6003
mp 5943 5978 6004
mp 5938 890 6005
intro 6006
gen 6007
mp 430 890 6008
intro 6009
dne 6010
mp 407 890 6011
intro 6012
gen 6013
mp 433 890 6014
intro 6015
dne 6016
intro 6017
gen 6018
gen 6019
mp 441 5934 6020
intro 6021
= 309 4017
imp 6023 83
all 6024
imp 6025 83
= 444 17
imp 6027 83
all 6028
imp 6029 83
= 444 18
imp 6031 83
all 6032
imp 6033 83
imp 6034 2548
imp 6030 6035
= 565 17
imp 6037 83
all 6038
imp 6039 83
= 565 18
imp 6041 83
all 6042
imp 6043 83
imp 6044 4222
imp 6040 6045
all 6046
spec 419 17 890
spec 6047 1 6048
spec 6036 5 6049
mp 415 6050 890
spec 1418 1 1419
subst 2548 8 13 6052 890
mp 6026 6051 6053
intro 6054
intro 6055
gen 6056
gen 6057
gen 6058
mp 425 6022 6059
intro 6060
= 444 596
imp 6062 83
all 6063
= 565 111
imp 6065 83
all 6066
imp 6067 83
+ 4391 1
= 6069 126
imp 6070 83
all 6071
imp 6072 83
refl 17
law 6074
subst 307 17 0 890 6075
spec 86 126 890
subst 4263 0 17 6076 6077
intro 6078
= 112 0
imp 6080 83
all 6081
imp 6082 83
spec 402 17 890
+ 0 126
= 4121 6085
imp 6086 83
all 6087
imp 6088 83
+ 0 5
= 4596 6090
imp 6091 83
all 6092
imp 6093 83
= 127 0
imp 6095 83
all 6096
imp 6097 83
imp 6094 6098
+ 4191 1
= 6100 18
imp 6101 83
all 6102
imp 6103 83
imp 6104 4776
all 6105
spec 165 17 890
spec 6106 0 6107
spec 6099 111 6108
= 6069 6085
imp 6110 83
all 6111
imp 6112 83
= 4121 4391
imp 6114 83
all 6115
imp 6116 83
+ 471 126
= 4135 6118
imp 6119 83
all 6120
imp 6121 83
+ 6118 1
= 6123 5
imp 6124 83
all 6125
imp 6126 83
imp 6127 4147
imp 6122 6128
+ 0 111
spec 4162 596 4163
spec 6129 6130 6131
= 564 596
= 4120 1
imp 6134 4147
spec 109 564 890
spec 6135 596 6136
= 1 4391
spec 3873 17 3874
refl 596
law 6140
subst 6138 596 564 6139 6141
mp 6133 6137 6142
mp 6117 6132 6143
= 127 6085
imp 6145 83
all 6146
imp 6147 83
= 6123 471
imp 6149 83
all 6150
imp 6151 83
imp 4177 6127
imp 6152 6153
+ 728 471
+ 6155 1
= 6156 17
imp 6157 83
all 6158
imp 6159 83
= 6156 5
imp 6161 83
all 6162
imp 6163 83
imp 107 6164
imp 6160 6165
all 6166
spec 124 596 890
spec 6167 111 6168
spec 6154 6130 6169
mp 6073 6170 890
= 111 6130
imp 2703 4177
spec 109 111 890
spec 6173 6130 6174
= 1 6085
spec 3 111 890
refl 6130
law 6178
subst 6176 6130 111 6177 6179
mp 6172 6175 6180
mp 6148 6171 6181
mp 6113 6144 6182
mp 6089 6109 6183
mp 6083 6084 6184
mp 264 6079 6185
intro 6186
= 2698 126
imp 6188 83
all 6189
imp 6190 83
= 6069 562
imp 6192 83
all 6193
imp 6194 83
= 6123 4547
imp 6196 83
all 6197
imp 6198 83
+ 4547 1
= 6200 5
imp 6201 83
all 6202
imp 6203 83
imp 6204 6127
imp 6199 6205
spec 6167 444 6168
spec 6206 111 6207
= 596 444
= 4391 1
imp 6210 6127
spec 109 596 890
spec 6211 444 6212
= 1 562
refl 444
law 6215
subst 6214 444 596 890 6216
mp 6209 6213 6217
mp 6195 6208 6218
= 4881 126
imp 6220 83
all 6221
imp 6222 83
= 2698 2692
imp 6224 83
all 6225
imp 6226 83
= 6200 2715
imp 6228 83
all 6229
imp 6230 83
+ 2715 1
= 6232 5
imp 6233 83
all 6234
imp 6235 83
imp 6236 6204
imp 6231 6237
+ 3480 1
= 6239 17
imp 6240 83
all 6241
imp 6242 83
= 6239 5
imp 6244 83
all 6245
imp 6246 83
imp 107 6247
imp 6243 6248
all 6249
spec 124 444 890
spec 6250 442 6251
spec 6238 111 6252
= 3534 728
imp 6254 83
all 6255
imp 6256 83
= 6200 729
imp 6258 83
all 6259
imp 6260 83
imp 107 6261
imp 6257 6262
= 3782 2126
imp 6264 83
all 6265
imp 6266 83
+ 3488 1
= 6268 2448
imp 6269 83
all 6270
imp 6271 83
imp 107 6272
imp 6267 6273
all 6274
= 3837 111
imp 6276 83
all 6277
imp 6278 83
+ 3485 1
= 6280 147
imp 6281 83
all 6282
imp 6283 83
imp 107 6284
imp 6279 6285
all 6286
all 6287
spec 156 126 890
spec 6288 126 6289
spec 6275 1 6290
spec 6263 5 6291
spec 91 126 890
mp 4188 6292 6293
mp 203 6294 5878
mp 6227 6253 6295
= 442 111
= 2692 1
imp 6298 6236
spec 109 442 890
spec 6299 111 6300
mp 6297 6301 890
mp 6223 6296 6302
mp 6191 6219 6303
mp 6073 6187 6304
mp 6068 890 6305
intro 6306
= 731 126
imp 6308 83
all 6309
imp 6310 83
spec 6309 1 890
= 3988 4391
+ 1 729
= 6314 3872
= 729 126
imp 6315 6316
+ 1 3488
= 6318 13
= 3488 5
imp 6319 6320
all 6321
spec 46 565 890
spec 6322 111 6323
spec 6317 126 6324
= 730 1
+ 2692 565
+ 2715 729
= 6328 1
* 471 25
* 728 134
= 6331 1
= 6331 731
refl 6330
law 6334
subst 6333 25 5 890 6335
subst 6332 562 4391 890 6336
= 1 6331
* 728 112
+ 2715 731
= 6339 6340
* 2126 8
+ 2448 2450
= 6342 6343
all 6344
spec 74 471 890
spec 6345 17 6346
spec 6341 1 6347
subst 6338 6330 6327 6348 6335
subst 6329 6330 4391 6337 6349
= 730 6314
= 1 2715
refl 2692
law 6353
subst 6352 2692 126 890 6354
refl 3988
law 6356
subst 6351 126 2692 6355 6357
subst 6326 6327 4391 6350 6358
mp 6313 6325 6359
mp 6065 6312 6360
intro 6361
mp 6311 890 6362
intro 6363
gen 6364
mp 106 890 6365
intro 6366
dne 6367
mp 6068 890 6368
intro 6369
mp 199 6307 6370
intro 6371
dne 6372
mp 6068 890 6373
intro 6374
gen 6375
mp 6064 890 6376
intro 6377
dne 6378
mp 6030 890 6379
intro 6380
gen 6381
mp 406 890 6382
intro 6383
dne 6384
intro 6385
intro 6386
gen 6387
gen 6388
gen 6389
mp 420 6061 6390
intro 6391
spec 213 1 890
spec 212 0 6393
mp 401 6394 890
mp 96 6395 4791
intro 6396
gen 6397
mp 403 6392 6398
intro 6399
spec 1775 1 890
subst 327 5 383 890 1181
= 1526 1
= 1529 1
+ 1 55
= 1532 8
spec 56 1 890
refl 6405
law 6408
subst 6406 55 1 6407 6409
+ 1 1362
= 1529 6411
refl 1402
law 6413
subst 6412 55 1 6407 6414
subst 6404 6405 383 6410 6415
spec 1403 1 1409
subst 6403 1402 383 6416 6417
= 843 64
subst 6419 353 1315 1461 1720
subst 1640 1401 383 6418 6420
subst 1640 383 5 6402 6421
mp 388 6401 6422
intro 6423
mp 1777 890 6424
intro 6425
gen 6426
mp 386 890 6427
intro 6428
dne 6429
intro 6430
mp 392 890 6431
spec 879 1 890
subst 1718 365 5 890 1720
subst 513 365 383 6421 6434
mp 384 6433 6435
intro 6436
mp 881 890 6437
intro 6438
gen 6439
mp 390 890 6440
intro 6441
dne 6442
intro 6443
mp 393 6432 6444
intro 6445
gen 6446
mp 397 6400 6447
intro 6448
= 8 51
imp 6450 83
all 6451
imp 6452 83
spec 212 51 6393
spec 351 1 890
spec 350 51 6455
mp 374 890 890
intro 6457
intro 6458
mp 376 890 6459
intro 6460
dne 6461
spec 225 51 890
mp 360 6462 6463
mp 364 890 890
intro 6465
intro 6466
mp 372 6464 6467
intro 6468
dne 6469
mp 364 6456 6470
mp 6453 6454 6471
mp 219 6472 4796
intro 6473
intro 6474
gen 6475
gen 6476
mp 382 6449 6477
intro 6478
+ 1421 1
= 6480 1417
imp 6481 83
all 6482
imp 6483 83
= 4596 18
imp 6485 83
all 6486
imp 6487 83
imp 6488 4110
all 6489
spec 165 5 890
spec 6490 1 6491
spec 163 51 6492
= 168 1417
imp 6494 83
all 6495
imp 6496 83
= 6480 167
imp 6498 83
all 6499
imp 6500 83
+ 111 51
+ 6502 1
= 6503 227
imp 6504 83
all 6505
imp 6506 83
= 6503 5
imp 6508 83
all 6509
imp 6510 83
imp 1603 6511
imp 6507 6512
+ 126 51
+ 6514 1
= 6515 17
imp 6516 83
all 6517
imp 6518 83
= 6515 5
imp 6520 83
all 6521
imp 6522 83
imp 107 6523
imp 6519 6524
all 6525
spec 124 1417 890
spec 6526 6 6527
spec 6513 1523 6528
= 1417 6
imp 1423 6511
spec 109 1417 890
spec 6531 6 6532
= 1 167
refl 6
law 6535
subst 6534 6 1316 1440 6536
subst 1423 1316 6 6537 1420
mp 6530 6533 6538
mp 6501 6529 6539
= 7 1417
imp 6541 83
all 6542
imp 6543 83
imp 185 1603
imp 5319 6545
spec 3965 192 3966
spec 6546 1523 6547
mp 172 6548 890
= 192 1523
= 6 1
imp 6551 185
spec 109 192 890
spec 6552 1523 6553
= 1 1417
spec 15 1 890
spec 14 51 6556
refl 1523
law 6558
subst 6555 1523 215 6557 6559
= 1417 1
s 2642
= 1425 192
add0 1
law 6564
refl 6562
law 6566
subst 6563 2642 1 6565 6567
addS 1 0
law 6569
subst 6561 6562 192 6568 6570
subst 6555 1523 192 6571 6559
subst 6551 1523 215 6557 6572
subst 6551 215 1523 6560 6573
mp 6550 6554 6574
mp 6544 6549 6575
mp 6497 6540 6576
mp 6484 6493 6577
intro 6578
gen 6579
gen 6580
mp 352 6479 6581
intro 6582
= 250 126
imp 6584 83
imp 249 6585
imp 6586 83
imp 6587 83
all 6588
imp 6589 83
imp 6590 83
all 6591
imp 6592 83
imp 219 6593
spec 262 5 890
spec 6594 1 6595
mp 219 6596 4796
imp 321 83
all 6598
imp 6599 83
imp 4976 83
all 6601
imp 6602 83
spec 6601 1 890
imp 280 4976
imp 511 5002
all 6606
imp 5096 5029
all 6608
all 6609
spec 325 111 890
spec 6610 17 6611
spec 6607 5 6612
spec 6605 1 6613
mp 254 6614 890
mp 321 6604 6615
intro 6616
mp 6603 890 6617
intro 6618
gen 6619
mp 256 890 6620
intro 6621
dne 6622
mp 6600 890 6623
intro 6624
gen 6625
mp 259 6597 6626
intro 6627
dne 6628
mp 347 890 6629
intro 6630
= 5 5
imp 190 6632
+ 59 17
= 6634 17
imp 6635 83
all 6636
imp 6637 83
imp 6638 83
imp 185 6639
imp 6640 83
imp 219 6641
imp 6642 83
imp 6633 6643
imp 6644 83
spec 345 5 890
intro 1181
mp 6633 890 6647
spec 1844 1 1845
mp 219 6649 890
mp 1842 6650 4304
intro 6651
dne 6652
intro 6653
mp 6642 6648 6654
intro 6655
mp 6645 6646 6656
intro 6657
mp 347 890 6658
intro 6659
mp 191 6631 6660
intro 6661
dne 6662
gen 6663
gen 6664
mp 349 6583 6665
intro 6666
spec 1844 17 1845
= 215 167
imp 6669 83
all 6670
imp 6671 83
imp 185 219
imp 6672 6673
spec 2166 192 2167
spec 6674 17 6675
spec 2174 1 2175
mp 96 6677 4791
mp 225 6676 6678
mp 249 890 890
intro 6680
intro 6681
mp 253 890 6682
intro 6683
dne 6684
mp 249 6679 6685
mp 270 6668 6686
mp 2904 6687 6076
intro 6688
dne 6689
intro 6690
mp 308 890 6691
mp 249 890 6685
spec 312 5 890
mp 253 890 5111
intro 6695
dne 6696
mp 251 6694 6697
intro 6698
mp 314 6693 6699
intro 6700
intro 6701
mp 318 6692 6702
intro 6703
intro 6704
gen 6705
gen 6706
gen 6707
gen 6708
mp 326 6667 6709
intro 6710
imp 4915 83
imp 511 83
all 6713
imp 6714 83
imp 2303 6715
imp 6716 83
imp 2299 6717
imp 6718 83
imp 6719 83
all 6720
imp 6721 83
spec 6720 5 890
imp 280 5086
imp 511 4990
all 6725
imp 5096 5016
all 6727
all 6728
spec 291 111 890
spec 6729 17 6730
spec 6726 5 6731
spec 6724 1 6732
mp 254 6733 890
mp 287 6723 6734
intro 6735
mp 6722 890 6736
intro 6737
gen 6738
mp 256 890 6739
intro 6740
dne 6741
mp 6712 890 6742
intro 6743
gen 6744
mp 259 6597 6745
intro 6746
dne 6747
mp 304 890 6748
intro 6749
imp 190 2577
+ 2632 1
= 6752 17
imp 6753 83
imp 332 6754
imp 6755 83
imp 6756 83
all 6757
imp 6758 83
imp 219 6759
imp 6760 83
imp 6751 6761
imp 6762 83
spec 302 0 890
mp 6751 890 2629
mp 6760 6765 6654
intro 6766
mp 6763 6764 6767
intro 6768
mp 304 890 6769
intro 6770
mp 191 6750 6771
intro 6772
dne 6773
gen 6774
gen 6775
mp 306 6711 6776
intro 6777
mp 266 890 6691
spec 281 1 890
mp 254 6780 890
intro 6781
intro 6782
mp 284 6779 6783
intro 6784
intro 6785
gen 6786
gen 6787
gen 6788
gen 6789
mp 292 6778 6790
intro 6791
spec 220 1 890
mp 219 6793 890
imp 4909 83
all 6795
imp 6796 83
imp 4921 83
all 6798
imp 6799 83
subst 327 5 192 890 1181
= 7 167
imp 6802 83
all 6803
imp 6804 83
+ 5339 5
= 6806 126
imp 6807 83
all 6808
imp 6809 83
imp 6810 83
imp 6805 6811
imp 6812 83
imp 6813 83
all 6814
spec 244 1 890
spec 243 17 6816
= 7 469
imp 6818 83
all 6819
imp 6820 83
+ 5350 1
= 6822 471
imp 6823 83
imp 6821 6824
imp 6825 83
imp 6826 83
all 6827
imp 6828 83
imp 6829 83
all 6830
imp 6831 83
= 7 472
imp 6833 83
all 6834
imp 6835 83
+ 477 1
= 6837 728
imp 6838 83
imp 6836 6839
imp 6840 83
imp 6841 83
all 6842
imp 6843 83
imp 6844 83
all 6845
imp 6846 83
spec 6845 1 890
= 168 227
imp 6849 83
all 6850
imp 6851 83
imp 6852 6808
imp 6853 83
spec 6827 5 890
mp 6852 890 890
mp 6807 6856 890
intro 6857
mp 6854 6855 6858
intro 6859
mp 6829 6848 6860
intro 6861
mp 6847 890 6862
intro 6863
gen 6864
mp 6809 890 6865
intro 6866
dne 6867
intro 6868
mp 6810 890 890
intro 6870
intro 6871
mp 6812 890 6872
intro 6873
dne 6874
mp 6810 6869 6875
intro 6876
mp 6805 890 890
intro 6878
intro 6879
mp 6812 890 6880
intro 6881
dne 6882
mp 6805 6877 6883
intro 6884
mp 6813 6885 890
mp 6832 890 6886
intro 6887
gen 6888
mp 6815 6817 6889
intro 6890
dne 6891
subst 6800 192 5 6801 6892
mp 6797 890 6893
intro 6894
gen 6895
mp 195 6794 6896
intro 6897
dne 6898
intro 6899
gen 6900
gen 6901
mp 263 6792 6902
intro 6903
= 233 167
imp 6905 83
all 6906
imp 6907 83
imp 6908 83
imp 231 6909
imp 6910 83
imp 6911 83
all 6912
imp 6913 83
imp 243 6914
all 6915
= 6806 0
imp 6917 83
all 6918
imp 6919 83
imp 6920 83
imp 6805 6921
imp 6922 83
imp 6923 83
all 6924
imp 6925 83
ind 243
+ 58 0
= 6928 0
imp 6929 83
all 6930
imp 6931 83
imp 6932 83
imp 225 6933
imp 6934 83
spec 6924 0 890
spec 225 1 890
mp 225 890 6937
* 192 0
+ 6939 0
= 6940 0
spec 6930 0 890
* 6 0
+ 6943 0
= 6944 1
mul0 192
law 6946
add0 6939
law 6948
subst 6945 6939 0 6947 6949
mp 6941 6942 6950
intro 6951
mp 6932 6938 6952
intro 6953
mp 6935 6936 6954
intro 6955
mp 6926 6927 6956
+ 480 5
= 6958 227
imp 6959 83
all 6960
imp 6961 83
imp 6962 83
imp 6821 6963
imp 6964 83
imp 6965 83
all 6966
imp 6967 83
mp 237 890 890
intro 6969
intro 6970
mp 239 890 6971
intro 6972
dne 6973
* 472 1
+ 6975 5
= 6976 469
imp 6977 83
all 6978
imp 6979 83
imp 6980 83
imp 6836 6981
imp 6982 83
imp 6983 83
all 6984
imp 6985 83
= 6 227
imp 6987 83
s 167
+ 6989 1
= 6990 469
imp 6991 83
all 6992
imp 6993 83
+ 480 167
= 6995 227
imp 6996 83
all 6997
imp 6998 83
imp 6999 83
imp 6994 7000
imp 7001 83
spec 6984 6 890
= 168 469
imp 7004 83
all 7005
imp 7006 83
imp 1416 83
s 227
+ 7009 1
= 7010 5
imp 7011 83
all 7012
imp 7013 83
imp 7008 7014
imp 1603 7015
spec 209 6 890
spec 7016 227 7017
mp 7007 7018 890
mp 6988 7019 890
mp 6994 890 7020
+ 232 6
= 7022 167
spec 6997 1 890
+ 477 167
= 7025 1
s 233
+ 477 17
s 7028
= 7029 192
refl 7027
law 7031
subst 7030 233 17 890 7032
addS 232 5
law 7034
subst 7026 7027 167 7033 7035
mp 7023 7024 7036
intro 7037
mp 6999 7021 7038
intro 7039
mp 7002 7003 7040
intro 7041
mp 6986 890 7042
intro 7043
+ 480 0
= 7045 227
imp 7046 83
all 7047
imp 7048 83
imp 7049 83
imp 2157 7050
imp 7051 83
spec 6984 0 890
spec 225 111 890
mp 2157 890 7054
* 227 192
+ 7056 0
= 7057 167
spec 7047 192 890
+ 5766 0
= 7060 1
+ 232 227
= 5609 1
+ 64 1
+ 64 167
= 7064 7065
= 1 469
subst 6534 6 227 890 6536
refl 227
law 7069
subst 7067 227 6 7068 7070
+ 58 6
refl 7072
law 7073
subst 7066 6 227 7071 7074
subst 7063 7022 167 7036 7075
mulS 227 1
law 7077
add0 7056
law 7079
subst 7061 7056 7062 7078 7080
subst 7061 7062 167 7076 7081
mp 7058 7059 7082
intro 7083
mp 7049 7055 7084
intro 7085
mp 7052 7053 7086
intro 7087
mp 6986 890 7088
intro 7089
mp 6988 7044 7090
intro 7091
dne 7092
mp 6986 890 7093
intro 7094
gen 7095
mp 236 6974 7096
intro 7097
dne 7098
intro 7099
mp 231 890 890
intro 7101
intro 7102
mp 239 890 7103
intro 7104
dne 7105
mp 231 7100 7106
mp 6968 890 7107
intro 7108
gen 7109
mp 242 890 7110
intro 7111
dne 7112
intro 7113
gen 7114
mp 6916 6957 7115
gen 7116
mp 245 6904 7117
intro 7118
gen 6678
mp 226 7119 7120
intro 7121
spec 197 1 890
mp 191 7123 6652
intro 7124
gen 7125
mp 221 7122 7126
intro 7127
spec 3965 1 3966
spec 4019 5 7129
imp 514 1603
imp 120 7131
spec 209 5 890
spec 7132 1 7133
mp 107 7134 890
mp 186 7135 890
mp 185 7130 7136
mp 203 7137 890
mp 4044 4045 7138
intro 7139
dne 7140
intro 7141
intro 7142
gen 7143
gen 7144
mp 214 7128 7145
intro 7146
mp 191 7123 890
= 470 111
imp 7149 83
all 7150
imp 7151 83
spec 7150 1 890
+ 469 5
= 7154 1
= 1 132
refl 134
law 7157
subst 7156 134 17 890 7158
subst 307 17 134 7159 6075
= 7154 127
+ 51 3579
+ 111 192
+ 126 6
= 1 7164
= 7164 1
+ 111 215
+ 126 1316
= 7168 1
+ 51 112
+ 51 4178
= 7171 215
spec 3873 1 3874
refl 7170
law 7174
subst 7172 112 3579 7173 7175
+ 126 215
+ 51 127
= 7177 7178
+ 471 8
+ 5 3522
= 7180 7181
all 7182
spec 34 111 890
spec 7183 51 7184
spec 7179 1 7185
subst 7169 7170 7162 7176 7186
= 7164 127
refl 7163
law 7189
subst 7188 192 215 6573 7190
subst 7166 7167 7162 7187 7191
subst 7165 7163 7162 7192 7190
+ 51 111
+ 7194 1
+ 51 126
+ 7196 5
= 7197 1
+ 7196 1
= 7199 7178
spec 1347 111 1348
spec 7200 1 7201
subst 7198 7170 7162 7176 7202
= 7154 13
= 469 1
spec 3873 51 3874
= 1 6514
= 6514 1
s 3372
s 4432
= 7210 192
refl 7209
law 7212
subst 7211 3372 111 3374 7213
addS 111 0
law 7215
subst 7208 7209 227 7214 7216
refl 6502
law 7218
subst 7207 6502 227 7217 7219
subst 7205 6502 7194 7206 7220
refl 492
law 7222
subst 7204 227 7194 7221 7223
subst 7155 7195 7162 7203 7224
subst 7155 7162 7163 7193 7225
subst 7161 192 5 6801 7226
subst 7155 134 17 7160 7227
mp 2020 7153 7228
intro 7229
mp 7152 890 7230
intro 7231
gen 7232
mp 195 7148 7233
intro 7234
dne 7235
mp 2023 890 7236
intro 7237
= 111 112
subst 7239 0 1 4304 4310
subst 4296 25 5 890 7240
mp 37 890 7241
intro 7242
dne 7243
mp 2023 890 7244
intro 7245
mp 191 7238 7246
intro 7247
dne 7248
mp 2023 890 7249
intro 7250
gen 7251
mp 106 890 7252
intro 7253
dne 7254
intro 7255
intro 7256
gen 7257
gen 7258
mp 210 7147 7259
intro 7260
imp 185 83
= 8 167
imp 7263 83
all 7264
imp 7265 83
imp 7262 7266
all 7267
imp 205 7268
all 7269
imp 96 83
imp 7271 401
all 7272
ind 205
mp 96 890 4791
intro 7275
dne 7276
intro 7277
gen 7278
mp 7273 7274 7279
= 25 227
imp 7281 83
all 7282
imp 7283 83
= 8 469
imp 7285 83
all 7286
imp 7287 83
spec 174 1 890
spec 173 17 7289
imp 3956 83
imp 7291 5328
spec 7292 1 890
imp 3956 5287
spec 174 17 890
spec 7294 1 7295
mp 120 7296 890
subst 2161 192 5 6801 7297
mp 2023 890 7298
intro 7299
mp 4080 7293 7300
mp 3925 7290 7301
subst 7288 192 5 6801 7302
mp 7284 890 7303
intro 7304
gen 7305
mp 195 7148 7306
intro 7307
dne 7308
mp 7266 890 7309
intro 7310
= 8 227
imp 7312 83
all 7313
imp 7314 83
spec 96 6 890
subst 7315 0 1 4304 7316
mp 7266 890 7317
intro 7318
mp 191 7311 7319
intro 7320
dne 7321
intro 7322
gen 7323
intro 7324
gen 7325
mp 7270 7280 7326
mp 206 7261 7327
intro 7328
= 192 0
imp 7330 83
= 6 192
imp 7332 83
all 7333
imp 7334 83
imp 7331 7335
imp 197 7336
all 7337
imp 2577 83
= 0 192
imp 7340 83
all 7341
imp 7342 83
imp 7339 7343
ind 197
mp 2577 890 2628
intro 7346
dne 7347
intro 7348
mp 7344 7345 7349
= 192 192
spec 7333 1 890
refl 192
law 7353
mp 7351 7352 7354
intro 7355
intro 7356
intro 7357
gen 7358
mp 7338 7350 7359
mp 198 7329 7360
intro 7361
mp 185 7130 890
spec 109 1 890
spec 108 5 7364
mp 355 7365 3343
mp 203 7363 7366
mp 4044 4045 7367
intro 7368
intro 7369
gen 7370
gen 7371
mp 189 7362 7372
intro 7373
nz 1
law 7375
+ 5 192
= 7377 1424
+ 1 6
= 7379 2642
= 6 0
imp 7380 7381
+ 1 167
= 7383 13
= 167 5
imp 7384 7385
all 7386
spec 46 192 890
spec 7387 0 7388
spec 7382 5 7389
+ 17 6
= 7391 1
+ 167 5
= 7393 1
subst 7394 5 1424 4403 890
+ 51 13
= 1 7393
+ 1318 5
= 7398 1
+ 51 18
= 7400 215
refl 1345
law 7402
subst 7401 8 13 6052 7403
spec 1343 1 1349
subst 7399 1345 7396 7404 7405
= 7393 13
refl 7
law 7408
subst 7407 6 1316 1440 7409
subst 7394 1344 7396 7406 7410
subst 7397 7 7396 7411 7409
+ 5 215
+ 17 1316
= 7414 1
spec 1331 1 1337
subst 7415 1345 7396 7404 7416
= 7391 25
refl 7377
law 7419
subst 7418 192 215 6573 7420
subst 7392 7413 7396 7417 7421
subst 7392 7396 7 7412 7422
subst 7392 7 1424 7395 7423
mp 7378 7390 7424
mp 7330 7376 7425
mp 83 890 7426
intro 7427
gen 7428
mp 178 890 7429
intro 7430
dne 7431
intro 7432
gen 7433
mp 181 7374 7434
intro 7435
spec 5317 1 890
+ 227 5
= 7438 192
subst 327 5 25 4282 1181
= 7438 1
+ 51 42
s 25
s 134
= 1 7444
= 7444 1
+ 42 51
+ 623 51
= 7448 1
+ 1 1318
= 7413 1345
spec 34 1 890
spec 33 51 7452
spec 7451 17 7453
+ 1 1421
+ 5 6502
= 7456 8
spec 3580 51 3581
refl 7455
law 7459
subst 7457 1421 1318 7458 7460
= 4046 1333
spec 23 1 890
spec 22 17 7463
spec 7462 51 7464
subst 7449 7455 7450 7461 7465
subst 7449 7450 7442 7454 7466
s 42
= 1 7448
+ 42 0
s 7470
+ 623 0
s 7472
= 7473 192
add0 42
law 7475
refl 7471
law 7477
subst 7474 7470 42 7476 7478
addS 42 0
law 7480
subst 7449 7471 7468 7479 7481
refl 7447
law 7483
subst 7469 7447 7468 7482 7484
= 7444 192
refl 7443
law 7487
subst 7486 25 42 3582 7488
subst 7446 7468 7447 7485 7489
subst 7446 7447 7442 7467 7490
subst 7445 7443 7442 7491 7488
+ 7194 5
= 7493 1
+ 51 134
= 7495 215
refl 1330
law 7497
subst 7496 25 42 3582 7498
= 7195 7170
spec 1347 17 1348
spec 7500 1 7501
subst 7494 1330 7442 7499 7502
= 7438 13
= 227 1
= 1 6502
= 6502 1
= 7209 192
refl 1427
law 7509
subst 7508 1426 17 3363 7510
addS 17 0
law 7512
subst 7507 1427 167 7511 7513
refl 1421
law 7515
subst 7506 1421 167 7514 7516
subst 7505 1421 1318 7458 7517
refl 168
law 7519
subst 7504 167 1318 7518 7520
subst 7441 1342 7442 7503 7521
subst 7441 7442 7443 7492 7522
subst 7439 25 5 7440 7523
mp 169 7437 7524
intro 7525
mp 5319 890 7526
intro 7527
gen 7528
mp 106 890 7529
intro 7530
dne 7531
intro 7532
gen 7533
gen 7534
mp 175 7436 7535
intro 7536
spec 129 1 890
+ 112 5
= 7539 18
= 4596 112
= 4178 111
imp 7541 7542
= 4190 8
= 4189 5
imp 7544 7545
all 7546
spec 40 112 890
spec 7547 17 7548
spec 7543 5 7549
+ 4178 17
= 7551 1
+ 1 623
+ 132 5
= 1 7554
= 7554 1
+ 561 5
= 7557 1
+ 5 3579
spec 1335 1 1336
spec 32 111 7560
+ 17 4178
= 7562 25
refl 1333
law 7564
subst 7563 112 3579 7173 7565
+ 17 127
= 4055 7567
spec 1489 111 1490
spec 7568 1 7569
subst 7558 1333 7559 7566 7570
subst 7558 7559 7553 7561 7571
= 7554 13
refl 158
law 7574
subst 7573 134 623 3875 7575
subst 7556 4046 7553 7572 7576
subst 7555 158 7553 7577 7575
+ 3579 5
+ 3930 17
= 7580 1
+ 1 134
+ 5 132
= 7583 8
refl 7582
law 7585
subst 7584 134 623 3875 7586
+ 3930 1
= 7588 4579
spec 22 111 7463
spec 7589 5 7590
subst 7581 7582 7553 7587 7591
= 7551 42
refl 7539
law 7594
subst 7593 112 3579 7173 7595
subst 7552 7579 7553 7592 7596
subst 7552 7553 158 7578 7597
subst 7552 158 18 890 7598
mp 7540 7550 7599
mp 113 7538 7600
intro 7601
mp 131 890 7602
intro 7603
gen 7604
mp 161 890 7605
intro 7606
dne 7607
intro 7608
gen 7609
gen 7610
gen 7611
mp 166 7537 7612
intro 7613
* 471 111
+ 7615 1
= 7616 145
imp 7617 83
all 7618
imp 7619 83
* 728 126
+ 7621 1
= 7622 7615
imp 7623 83
all 7624
imp 7625 83
* 5 111
+ 7627 444
+ 7615 7628
= 7629 145
spec 7624 7628 890
* 17 126
+ 7632 64
+ 7621 7633
= 7634 4489
= 1 4203
refl 4191
law 7637
subst 7636 4191 126 890 7638
subst 1110 126 4191 7639 5447
* 4203 5
+ 7632 7641
+ 7621 7642
* 4203 1
= 7643 7644
= 1 4178
refl 112
law 7647
subst 7646 112 17 890 7648
subst 307 17 112 7649 6075
= 7643 1
* 111 471
+ 7627 7652
+ 4563 7653
+ 64 7654
* 4191 112
* 4203 4178
= 1 7657
= 7657 1
* 3937 3579
+ 17 728
* 7661 3930
= 7662 1
+ 64 7627
+ 4563 7652
+ 7664 7665
* 5 17
+ 7667 7632
* 126 728
+ 4569 7669
+ 7668 7670
= 7671 1
+ 7627 7665
+ 64 7673
+ 7632 7670
+ 7667 7675
+ 7667 1
= 7676 7677
+ 7632 4574
+ 7632 1
+ 4569 7680
= 7679 7681
+ 7652 8
+ 7652 1
+ 5 7684
= 7683 7685
all 7686
spec 34 7627 890
spec 7687 4563 7688
spec 7682 7652 7689
refl 7674
law 7691
subst 7678 7673 7654 7690 7692
+ 7668 1
+ 7667 7680
= 7694 7695
* 17 111
+ 7697 5
+ 7698 1
+ 7697 8
= 7699 7700
all 7701
spec 23 64 890
spec 7702 7627 7703
spec 7696 7665 7704
subst 7672 7674 7655 7693 7705
* 5 3579
* 471 3579
+ 7707 7708
* 17 3930
* 728 3930
+ 7710 7711
= 7712 1
+ 7664 7708
+ 7668 7711
= 7715 7694
= 7711 1
+ 565 7615
+ 729 7621
= 7719 1
+ 4563 7615
+ 4569 7621
= 7722 4574
spec 4606 111 4607
refl 7721
law 7725
subst 7723 7615 7652 7724 7726
+ 1 7621
= 7719 7728
refl 7718
law 7730
subst 7729 565 4563 4608 7731
subst 7720 7721 7665 7727 7732
* 728 8
+ 729 731
= 7734 7735
spec 6345 1 6346
spec 7736 111 7737
subst 7717 7718 7665 7733 7738
refl 7714
law 7740
subst 7716 7708 7665 7739 7741
+ 1 7711
= 7712 7743
= 7710 1
+ 59 7627
+ 69 7632
+ 1 7632
= 7747 7748
= 70 1545
spec 66 5 890
spec 7750 1 7751
refl 7746
law 7753
subst 7749 59 64 7752 7754
* 111 8
+ 147 309
= 7756 7757
all 7758
spec 74 5 890
spec 7759 1 7760
spec 72 111 7761
subst 7745 7746 7664 7755 7762
refl 7709
law 7764
subst 7744 7707 7664 7763 7765
subst 7713 7714 7666 7742 7766
* 7661 1
+ 70 731
= 7768 7769
* 134 1
+ 309 59
= 7771 7772
all 7773
spec 80 5 890
spec 7774 471 7775
spec 7770 3579 7776
subst 7663 7709 7666 7767 7777
subst 7663 7666 7655 7706 7778
* 3937 112
* 7661 4178
= 7781 7768
refl 7780
law 7783
subst 7782 112 3579 7173 7784
* 1 4178
= 7657 7786
spec 3652 5 3653
refl 7656
law 7789
subst 7787 4191 3937 7788 7790
subst 7659 7780 7660 7785 7791
subst 7659 7660 7655 7779 7792
subst 7658 7656 7655 7793 7790
+ 4563 7627
+ 64 7795
+ 7652 7796
+ 4569 7632
+ 7667 7798
+ 7669 7799
= 7800 1
+ 7652 7795
+ 64 7802
+ 7669 7798
+ 7667 7804
= 7805 7677
= 7804 1
+ 7652 7627
+ 4563 7808
+ 7669 7632
+ 4569 7810
= 7811 4574
+ 7669 1
+ 1 7669
= 7813 7814
spec 15 7652 890
spec 7815 7627 7816
refl 7809
law 7818
subst 7812 7808 7653 7817 7819
+ 7669 4574
+ 4569 7813
= 7821 7822
* 471 2126
+ 7824 8
+ 7824 1
+ 5 7826
= 7825 7827
all 7828
spec 34 7652 890
spec 7829 4563 7830
spec 7823 7627 7831
subst 7807 7809 7654 7820 7832
refl 7803
law 7834
subst 7806 7802 7654 7833 7835
+ 7669 7677
+ 7667 7813
= 7837 7838
spec 7829 64 7830
spec 7839 7795 7840
subst 7801 7803 7655 7836 7841
* 4191 1
+ 7627 7843
+ 7652 7844
+ 7669 7642
= 7846 7813
= 7642 1
+ 64 4563
+ 7627 7849
+ 7667 4569
+ 7632 7851
= 7852 1
+ 7627 4563
+ 64 7854
+ 7632 4569
+ 7667 7856
= 7857 7677
= 7680 7748
spec 15 7627 890
spec 7859 4563 7860
refl 7855
law 7862
subst 7858 7854 7795 7861 7863
+ 7632 7677
= 7865 7695
spec 7687 64 7688
spec 7866 4563 7867
subst 7853 7855 7796 7864 7868
= 7642 7680
= 7641 1
* 3937 1
* 7661 5
= 7873 1
+ 59 565
+ 69 729
= 7876 1
+ 64 565
+ 7667 729
= 7879 7677
refl 7878
law 7881
subst 7880 565 4563 4608 7882
= 7876 6314
refl 7875
law 7885
subst 7884 59 64 7752 7886
subst 7877 7878 7849 7883 7887
spec 7770 1 7776
subst 7874 7875 7849 7888 7889
= 7641 64
refl 7843
law 7892
subst 7891 4191 3937 7788 7893
subst 7871 7872 7849 7890 7894
refl 7844
law 7896
subst 7870 7843 7849 7895 7897
subst 7848 7850 7796 7869 7898
refl 7845
law 7900
subst 7847 7844 7796 7899 7901
+ 1 7642
= 7643 7903
+ 7615 7844
refl 7905
law 7906
subst 7904 7615 7652 7724 7907
subst 7651 7845 7797 7902 7908
subst 7651 7797 7655 7842 7909
subst 7651 7655 7656 7794 7910
subst 7645 112 17 7650 7911
subst 7635 4191 126 7640 7912
mp 7630 7631 7913
intro 7914
mp 7626 890 7915
intro 7916
gen 7917
mp 115 890 7918
intro 7919
dne 7920
mp 7620 890 7921
intro 7922
gen 7923
mp 130 890 7924
intro 7925
dne 7926
intro 7927
intro 7928
gen 7929
gen 7930
gen 7931
gen 7932
mp 157 7614 7933
intro 7934
+ 471 111
+ 7936 1
= 7937 132
imp 7938 83
all 7939
imp 7940 83
+ 728 126
+ 7942 1
= 7943 7936
imp 7944 83
all 7945
imp 7946 83
+ 7936 8
= 7948 132
spec 7945 8 890
+ 7942 18
= 7951 3579
= 7951 4204
= 7951 1
+ 5 4527
+ 1 7955
+ 4191 112
+ 4203 4178
= 1 7958
= 7958 1
+ 3937 3579
+ 7661 3930
= 7962 1
+ 1 4527
+ 5 7964
spec 32 4527 7560
+ 471 3579
+ 5 7967
+ 728 3930
+ 17 7969
= 7970 25
= 7969 1
+ 1 7936
+ 5 7942
= 7974 8
spec 3652 111 3653
refl 7973
law 7977
subst 7975 7936 4527 7976 7978
+ 2126 8
+ 5 3782
= 7980 7981
all 7982
spec 34 471 890
spec 7983 1 7984
spec 3536 111 7985
subst 7972 7973 7964 7979 7986
refl 7968
law 7988
subst 7971 7967 7964 7987 7989
+ 7661 1
+ 17 3534
= 7991 7992
spec 1489 471 1490
spec 7993 3579 7994
subst 7963 7968 7965 7990 7995
subst 7963 7965 7956 7966 7996
+ 3937 112
+ 7661 4178
= 7999 7991
refl 7998
law 8001
subst 8000 112 3579 7173 8002
+ 1 4178
= 7958 8004
refl 7957
law 8006
subst 8005 4191 3937 7788 8007
subst 7960 7998 7961 8003 8008
subst 7960 7961 7956 7997 8009
subst 7959 7957 7956 8010 8007
+ 4527 13
+ 4537 4017
= 8013 1
+ 1 3937
+ 111 8015
+ 5 7661
+ 126 8017
= 8018 1
+ 111 3937
+ 1 8020
+ 126 7661
+ 5 8022
= 8023 8
+ 126 25
= 8025 7567
spec 7183 5 7184
spec 8026 471 8027
refl 8021
law 8029
subst 8024 8020 7955 8028 8030
spec 7183 1 7184
spec 4580 3937 8032
subst 8019 8021 7956 8031 8033
+ 471 13
+ 111 8035
+ 728 4017
+ 126 8037
= 8038 127
= 8037 1
+ 1 4191
+ 5 4203
= 8042 8
refl 8041
law 8044
subst 8043 4191 3937 7788 8045
spec 3536 5 7985
subst 8040 8041 8015 8046 8047
refl 8036
law 8049
subst 8039 8035 8015 8048 8050
+ 4537 1
+ 126 3534
= 8052 8053
= 6100 7180
all 8055
spec 23 111 890
spec 8056 471 8057
spec 8054 13 8058
subst 8014 8036 8016 8051 8059
subst 8014 8016 7956 8034 8060
+ 4527 8
+ 4537 18
= 8063 8052
refl 8062
law 8065
subst 8064 8 13 6052 8066
+ 1 18
= 7951 8068
refl 7948
law 8070
subst 8069 7936 4527 7976 8071
subst 7954 8062 8012 8067 8072
subst 7954 8012 7956 8061 8073
subst 7954 7956 7957 8011 8074
subst 7953 112 17 7650 8075
subst 7952 4191 126 7640 8076
mp 7949 7950 8077
intro 8078
mp 7947 890 8079
intro 8080
gen 8081
mp 115 890 8082
intro 8083
dne 8084
mp 7941 890 8085
intro 8086
gen 8087
mp 130 890 8088
intro 8089
dne 8090
intro 8091
intro 8092
gen 8093
gen 8094
gen 8095
gen 8096
mp 144 7935 8097
intro 8098
= 4578 17
spec 4878 8 890
+ 471 18
= 8102 1
= 8102 13
= 1 4189
refl 4178
law 8106
subst 8105 4178 111 890 8107
refl 111
law 8109
subst 1082 111 4178 8108 8110
+ 1 3930
+ 4189 5
= 1 8113
= 8113 1
+ 4067 5
= 8116 1
+ 5 3872
spec 32 126 7560
+ 17 4191
= 8120 25
spec 3524 1 3525
refl 4579
law 8123
subst 8121 127 3872 8122 8124
+ 17 3522
= 4068 8126
spec 1489 126 1490
spec 8127 1 8128
subst 8117 4579 8118 8125 8129
subst 8117 8118 8112 8119 8130
= 8113 13
spec 3524 5 3525
refl 4596
law 8134
subst 8132 4178 3930 8133 8135
subst 8115 7588 8112 8131 8136
subst 8114 4596 8112 8137 8135
+ 126 13
+ 471 4017
= 8140 1
+ 5 4189
= 8142 8
refl 8004
law 8144
subst 8143 4178 3930 8133 8145
spec 3537 1 3538
spec 7182 5 8147
subst 8141 8004 8112 8146 8148
= 8102 3522
refl 4578
law 8151
subst 8150 8 13 6052 8152
subst 8103 8139 8112 8149 8153
subst 8103 8112 4596 8138 8154
subst 8104 4178 111 8111 8155
subst 8103 112 17 7650 8156
mp 8100 8101 8157
intro 8158
mp 4880 890 8159
intro 8160
gen 8161
mp 115 890 8162
intro 8163
dne 8164
mp 4110 890 8165
intro 8166
gen 8167
mp 115 890 8168
intro 8169
dne 8170
intro 8171
intro 8172
gen 8173
gen 8174
gen 8175
mp 125 8099 8176
intro 8177
= 1424 1
spec 105 0 890
= 1426 1
subst 8181 5 1 890 1430
mp 8179 8180 8182
intro 8183
intro 8184
gen 8185
gen 8186
mp 110 8178 8187
intro 8188
= 1523 192
spec 99 51 890
= 1 6
subst 8192 192 215 6573 7354
subst 6561 215 192 8193 6557
mp 8190 8191 8194
intro 8195
gen 8196
mp 102 8189 8197
intro 8198
spec 94 1 890
mp 3 8200 5119
intro 8201
gen 8202
mp 97 8199 8203
intro 8204
= 2642 1
spec 89 0 890
mp 8206 8207 6565
intro 8208
gen 8209
mp 92 8205 8210
intro 8211
* 1 0
= 8213 0
spec 84 0 890
mul0 1
law 8216
mp 8214 8215 8217
intro 8218
gen 8219
mp 87 8212 8220
intro 8221
* 596 5
= 8223 1
* 1 18
* 5 596
= 8226 1
+ 1545 64
+ 7627 7667
= 8229 1
+ 70 64
+ 147 7667
= 8232 4754
spec 66 1 890
spec 65 5 8234
refl 8231
law 8236
subst 8233 64 59 8235 8237
+ 1 7667
= 8229 8239
spec 65 17 8234
refl 8228
law 8242
subst 8240 1545 70 8241 8243
subst 8230 8231 77 8238 8244
* 5 112
+ 7627 59
= 8246 8247
spec 74 1 890
spec 73 17 8249
spec 8248 5 8250
subst 8227 8228 77 8245 8251
* 596 1
* 1 596
= 8253 8254
spec 66 18 890
spec 8255 1 8256
subst 8224 8225 77 8252 8257
gen 8258
gen 8259
gen 8260
mp 81 8222 8261
intro 8262
* 17 7377
* 17 192
+ 69 8265
= 8264 8266
imp 72 8267
all 8268
* 5 2642
+ 59 2632
= 8270 8271
ind 72
* 17 1424
= 8274 1
= 69 1
+ 59 0
+ 69 0
= 8278 250
= 1 2636
refl 2632
law 8281
subst 8280 2632 0 2645 8282
refl 8277
law 8284
subst 8279 0 2632 8283 8285
= 1 8278
add0 59
law 8288
subst 8287 8277 59 8289 8285
subst 8276 8277 8271 8286 8290
= 8274 70
refl 8270
law 8293
subst 8292 2642 1 6565 8294
subst 8275 59 8271 8291 8295
mp 8272 8273 8296
* 111 7391
= 8298 1
* 17 9
s 18
* 111 8301
= 8302 1
+ 68 17
* 111 18
+ 8305 111
= 8306 1
+ 71 17
+ 275 147
+ 8309 111
= 8310 1
+ 70 17
+ 69 8312
+ 147 111
+ 275 8314
= 8315 276
* 111 6
= 1 8317
mulS 17 1
law 8319
refl 8265
law 8321
subst 8318 8265 8312 8320 8322
refl 8313
law 8324
subst 8316 8312 8265 8323 8325
+ 8309 1
+ 275 4754
= 8327 8328
+ 5165 1
+ 497 8
= 8330 8331
all 8332
spec 23 69 890
spec 8333 70 8334
spec 8329 17 8335
subst 8311 8313 8266 8326 8336
= 8306 3579
refl 8304
law 8339
subst 8338 68 71 890 8340
subst 8307 8308 8266 8337 8341
mulS 17 8
law 8343
subst 8303 8304 8266 8342 8344
= 8298 309
addS 5 1
law 8347
refl 8264
law 8349
subst 8346 7377 9 8348 8350
subst 8299 8300 8266 8345 8351
intro 8352
gen 8353
mp 8269 8297 8354
gen 8355
gen 8356
mp 75 8263 8357
intro 8358
* 5 192
* 192 5
= 8360 8361
imp 65 8362
all 8363
= 8213 48
ind 65
= 2632 1
= 1 675
refl 48
law 8369
subst 8368 48 0 3365 8370
subst 8367 0 48 8371 8217
mp 8365 8366 8372
* 17 6
= 8374 1
+ 59 5
+ 69 17
= 8377 1
+ 64 5
* 6 17
= 1 8380
spec 62 1 890
spec 61 5 8382
refl 8361
law 8384
subst 8381 8361 8379 8383 8385
= 8377 42
refl 8376
law 8388
subst 8387 59 64 890 8389
subst 8378 8379 8361 8386 8390
mulS 5 1
law 8392
subst 8375 8376 8361 8391 8393
intro 8394
gen 8395
mp 8364 8373 8396
gen 8397
mp 67 8359 8398
intro 8399
* 6 192
+ 8360 192
= 8401 8402
imp 61 8403
all 8404
+ 8213 0
= 6939 8406
ind 61
= 6943 1
= 1 2633
add0 8213
law 8411
refl 8406
law 8413
subst 8410 8406 8213 8412 8414
= 1 2632
refl 8213
law 8417
subst 8416 8213 0 8217 8418
subst 1842 8213 8406 8415 8419
subst 8409 0 8406 8420 6947
mp 8407 8408 8421
* 167 6
= 8423 1
+ 5336 167
= 8425 1
+ 60 6
+ 69 5
+ 8428 167
= 8429 1
+ 60 5
s 8431
+ 8428 17
s 8433
= 8434 1
+ 8376 1
s 8436
+ 8377 5
s 8438
= 8439 1
+ 8376 192
+ 8377 6
= 8442 7379
= 1 8374
refl 8360
law 8445
subst 8444 8360 8376 8393 8446
refl 8441
law 8448
subst 8443 8376 8360 8447 8449
= 1 8442
addS 8376 1
law 8452
subst 8451 8441 8437 8453 8449
subst 8440 8441 8402 8450 8454
= 8434 192
+ 8428 1
+ 250 5
= 8457 8458
+ 5117 1
+ 276 5
= 8460 8461
all 8462
spec 29 59 890
spec 8463 1 8464
spec 8459 5 8465
refl 8432
law 8467
subst 8456 8431 8436 8466 8468
subst 8435 8437 8402 8455 8469
addS 60 5
law 8471
subst 8430 8432 8402 8470 8472
= 8425 7383
subst 8474 58 60 890 7074
subst 8426 8427 8402 8473 8475
mulS 6 1
law 8477
subst 8424 7072 8402 8476 8478
intro 8479
gen 8480
mp 8405 8422 8481
gen 8482
mp 63 8400 8483
intro 8484
* 51 192
= 8486 192
imp 56 8487
all 8488
* 51 0
= 8490 0
ind 56
mul0 51
law 8493
mp 8491 8492 8494
* 51 6
= 8496 1
+ 55 51
+ 1362 51
= 8499 1
+ 55 0
s 8501
+ 1362 0
s 8503
= 8504 1
s 55
s 1362
= 8507 192
refl 8506
law 8509
subst 8508 55 1 890 8510
= 8504 192
add0 55
law 8513
refl 8502
law 8515
subst 8512 8501 55 8514 8516
subst 8505 8506 192 8511 8517
addS 55 0
law 8519
subst 8500 8502 192 8518 8520
mulS 51 1
law 8522
subst 8497 8498 192 8521 8523
intro 8524
gen 8525
mp 8489 8495 8526
mp 57 8485 8527
intro 8528
= 4846 1
+ 8213 1
+ 2632 5
= 8532 1
= 8532 13
refl 8531
law 8535
subst 8534 8213 0 8217 8536
subst 8533 2 1 5119 8537
mulS 1 0
law 8539
subst 8530 8531 1 8538 8540
gen 8541
mp 54 8529 8542
intro 8543
* 0 192
= 8545 0
imp 49 8546
all 8547
* 0 0
= 8549 0
ind 49
mul0 0
law 8552
mp 8550 8551 8553
* 0 6
= 8555 1
+ 48 0
+ 675 0
= 8558 1
add0 48
law 8560
subst 8559 48 0 890 8561
mulS 0 1
law 8563
subst 8556 8557 0 8562 8564
intro 8565
gen 8566
mp 8548 8554 8567
mp 50 8544 8568
intro 8569
= 112 25
imp 8571 2673
= 127 8
imp 8573 2752
all 8574
spec 40 17 890
spec 8575 5 8576
spec 8572 1 8577
= 623 1
spec 14 5 6556
subst 8579 13 8 8580 890
subst 4289 42 8 8581 3582
mp 36 8578 8582
intro 8583
gen 8584
gen 8585
gen 8586
mp 47 8570 8587
intro 8588
+ 17 192
= 8590 7377
imp 8591 37
imp 38 8592
all 8593
= 1424 2642
imp 8595 103
ind 38
subst 8181 2642 1 6565 890
subst 513 1424 1 8598 4403
intro 8599
mp 8596 8597 8600
= 7443 9
inj 25 8
law 8603
+ 111 6
= 8605 1
subst 8606 7377 9 8348 890
= 1 8605
addS 17 1
law 8609
refl 8590
law 8611
subst 8608 8590 7443 8610 8612
subst 7446 8590 9 8607 8613
mp 8602 8604 8614
mp 36 890 8615
intro 8616
intro 8617
gen 8618
mp 8594 8601 8619
gen 8620
gen 8621
mp 41 8589 8622
intro 8623
+ 111 18
= 8625 1
+ 596 5
= 8627 1
+ 4017 1
+ 17 112
= 613 8630
spec 1489 17 1490
spec 8631 1 8632
= 8627 13
refl 19
law 8635
subst 8634 18 4017 4027 8636
subst 8628 8629 31 8633 8637
= 1 8627
+ 596 1
+ 111 25
= 8640 8641
spec 4598 5 4599
spec 8642 1 8643
subst 8639 19 20 8644 8636
subst 8626 19 31 8638 8645
gen 8646
gen 8647
gen 8648
mp 35 8624 8649
intro 8650
+ 17 13
+ 134 17
= 1 8653
spec 4598 1 4599
spec 1488 5 8655
refl 26
law 8657
subst 8654 26 8652 8656 8658
= 8625 112
refl 20
law 8661
subst 8660 8 13 6052 8662
subst 8626 8652 26 8659 8663
subst 8628 20 26 8664 8644
gen 8665
gen 8666
gen 8667
mp 30 8651 8668
intro 8669
+ 18 192
+ 17 7377
= 8671 8672
imp 21 8673
all 8674
+ 8 0
+ 5 2642
= 8676 8677
ind 21
+ 18 0
= 8680 1
= 18 25
= 1 1424
refl 2642
law 8684
subst 8683 2642 1 6565 8685
subst 8682 1 2642 8686 4405
add0 8
law 8688
subst 8681 8 8677 8687 8689
mp 8678 8679 8690
+ 596 6
= 8692 1
s 19
s 8627
= 8695 1
s 20
s 8625
= 8698 1
+ 17 9
+ 111 8301
= 8701 112
= 1 7391
subst 8703 7377 9 8348 7420
refl 8700
law 8705
subst 8702 9 7377 8704 8706
= 1 8701
addS 17 8
law 8709
subst 8708 8700 8697 8710 8706
subst 8699 8700 8672 8707 8711
= 8695 192
refl 8694
law 8714
subst 8713 19 20 890 8715
subst 8696 8697 8672 8712 8716
addS 18 1
law 8718
subst 8693 8694 8672 8717 8719
intro 8720
gen 8721
mp 8675 8691 8722
gen 8723
gen 8724
mp 24 8670 8725
intro 8726
+ 192 5
= 7377 8728
imp 14 8729
all 8730
= 2642 2
ind 14
= 1 6090
refl 2
law 8735
subst 8734 2 1 5119 8736
subst 8179 1 2 8737 6565
mp 8732 8733 8738
= 8301 1
s 13
+ 6 17
= 1 8742
spec 11 1 890
spec 10 5 8744
refl 8728
law 8746
subst 8743 8728 8741 8745 8747
= 8301 192
refl 9
law 8750
subst 8749 8 13 890 8751
subst 8740 8741 8728 8748 8752
subst 7392 9 8728 8753 8348
intro 8754
gen 8755
mp 8731 8739 8756
gen 8757
mp 16 8727 8758
intro 8759
+ 6 192
s 7377
= 8761 8762
imp 10 8763
all 8764
+ 192 0
= 8766 6562
ind 10
+ 6 0
= 8769 1
subst 7332 1 2642 8686 7354
add0 192
law 8772
subst 8770 192 6562 8771 8773
mp 8767 8768 8774
+ 167 6
= 8776 1
s 7
s 7393
= 8779 1
s 9
s 8301
= 8782 192
refl 8781
law 8784
subst 8783 9 7377 8704 8785
= 8779 192
refl 8778
law 8788
subst 8787 7 9 890 8789
subst 8780 8781 8762 8786 8790
addS 6 1
law 8792
subst 8777 8778 8762 8791 8793
intro 8794
gen 8795
mp 8765 8775 8796
gen 8797
mp 12 8760 8798
intro 8799
+ 0 192
= 8801 192
imp 3 8802
all 8803
= 2639 0
ind 3
mp 8805 8806 2641
+ 0 6
= 8808 1
s 2
s 6090
= 8811 192
refl 8810
law 8813
subst 8812 2 1 890 8814
addS 0 1
law 8816
subst 8809 8810 192 8815 8817
intro 8818
gen 8819
mp 8804 8807 8820
mp 4 8800 8821"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False) → False) → (((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False) → ((((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2))))) → False) → (((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) → ((((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) ∧ (((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2))))))) → False))) :=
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
