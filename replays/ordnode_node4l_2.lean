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
  peanis_table% "v n3
v n2
+ 0 1
z
s 3
+ 2 4
v n0
+ 5 6
s 4
s 8
v n1
* 9 10
= 7 11
bot
imp 12 13
all 14
imp 15 13
+ 1 6
= 17 11
imp 18 13
all 19
imp 20 13
imp 16 21
all 22
all 23
all 24"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 5 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 8 0
= 28 8
imp 101 95
all 102
imp 103 95
imp 100 104
all 105
all 106
v n3
+ 108 0
= 109 20
imp 110 95
all 111
imp 112 95
= 109 8
imp 114 95
all 115
imp 116 95
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 0
= 124 108
imp 125 95
all 126
imp 127 95
+ 123 20
+ 129 0
+ 108 8
= 130 131
imp 132 95
all 133
imp 134 95
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
s 20
+ 142 0
= 143 9
imp 144 95
all 145
imp 146 95
imp 104 147
all 148
all 149
= 10 8
imp 151 95
all 152
imp 153 95
imp 154 95
all 155
= 0 1
imp 157 95
s 0
= 8 159
imp 160 95
all 161
imp 162 95
imp 158 163
all 164
imp 104 95
= 11 20
imp 167 95
all 168
imp 169 95
imp 166 170
all 171
all 172
imp 100 95
= 143 8
imp 175 95
all 176
imp 177 95
imp 174 178
imp 104 179
all 180
all 181
= 10 20
imp 183 95
all 184
imp 185 95
imp 166 186
all 187
all 188
imp 178 95
imp 190 170
all 191
all 192
= 108 8
= 20 0
+ 108 20
= 196 11
imp 195 197
imp 194 198
all 199
all 200
all 201
all 202
+ 57 0
= 159 204
all 205
* 1 20
+ 207 0
= 8 208
imp 100 209
all 210
all 211
all 212
* 108 20
= 214 65
imp 195 215
imp 194 216
all 217
all 218
all 219
all 220
v n5
* 222 123
= 223 20
* 222 108
= 225 8
* 123 0
+ 227 108
* 222 228
+ 76 8
= 229 230
imp 226 231
imp 224 232
all 233
all 234
all 235
all 236
all 237
all 238
v n6
+ 240 222
= 241 20
+ 123 108
= 243 8
* 240 0
+ 245 123
* 222 0
+ 247 108
+ 246 248
= 249 230
imp 244 250
imp 242 251
all 252
all 253
all 254
all 255
all 256
all 257
all 258
s 57
s 260
* 261 8
s 262
+ 263 0
= 264 20
imp 265 95
all 266
imp 267 95
imp 268 95
* 261 20
s 270
+ 271 0
= 272 8
imp 273 95
all 274
imp 275 95
imp 276 95
= 11 270
imp 278 95
all 279
imp 280 95
imp 277 281
* 261 0
hyp
spec 192 283 284
spec 282 8 285
+ 262 20
s 287
+ 288 0
= 289 287
imp 290 95
all 291
imp 292 95
+ 283 8
spec 155 294 284
+ 196 57
+ 296 263
+ 297 0
= 298 287
imp 299 95
all 300
imp 301 95
= 289 297
imp 303 95
all 304
imp 305 95
+ 270 108
s 307
+ 308 0
+ 243 57
+ 310 271
= 309 311
imp 312 95
all 313
imp 314 95
+ 311 0
= 316 8
imp 317 95
all 318
imp 319 95
= 309 8
imp 321 95
all 322
imp 323 95
imp 320 324
imp 315 325
* 261 108
+ 327 123
s 328
+ 329 0
= 330 20
imp 331 95
all 332
imp 333 95
= 330 8
imp 335 95
all 336
imp 337 95
imp 104 338
imp 334 339
all 340
+ 21 57
s 283
+ 342 343
s 294
spec 121 345 284
spec 341 344 346
spec 326 294 347
+ 57 20
+ 345 349
= 350 344
spec 304 349 284
+ 57 108
+ 288 353
= 354 0
* 57 8
* 57 20
+ 357 260
+ 356 358
+ 283 359
= 0 297
= 297 0
+ 357 57
+ 356 363
+ 54 364
* 1 8
+ 207 57
+ 366 367
+ 283 368
+ 365 369
+ 364 368
= 371 359
+ 1 261
= 373 261
* 57 108
+ 375 57
+ 357 376
* 1 108
+ 378 57
+ 207 379
+ 377 380
+ 375 260
+ 357 382
= 381 383
+ 54 377
+ 283 380
+ 385 386
+ 283 383
= 387 388
imp 384 389
imp 374 390
* 57 123
+ 392 57
+ 375 393
* 1 123
+ 395 57
+ 378 396
+ 394 397
= 398 8
+ 54 394
+ 283 397
+ 400 401
= 402 294
imp 399 403
imp 374 404
all 405
= 373 20
* 57 222
+ 408 57
+ 392 409
* 1 222
+ 411 57
+ 395 412
+ 410 413
= 414 8
+ 54 410
+ 283 413
+ 416 417
= 418 230
imp 415 419
imp 407 420
all 421
all 422
* 57 240
+ 424 57
+ 408 425
+ 426 108
= 427 8
+ 54 426
+ 283 108
+ 429 430
= 431 230
imp 428 432
imp 407 433
all 434
all 435
all 436
+ 54 123
+ 438 430
= 439 230
imp 244 440
imp 407 441
all 442
all 443
all 444
all 445
+ 1 222
= 447 20
+ 438 248
= 449 230
imp 244 450
imp 448 451
all 452
all 453
all 454
all 455
all 456
spec 258 1 284
spec 457 261 458
spec 446 364 459
spec 437 368 460
spec 423 261 461
spec 406 359 462
spec 391 0 463
spec 6 261 284
mp 374 464 465
+ 363 367
= 467 358
+ 57 1
= 469 57
+ 376 379
= 471 382
+ 61 376
+ 54 379
+ 473 474
+ 61 382
= 475 476
imp 472 477
imp 470 478
+ 393 396
= 480 8
+ 61 393
+ 54 396
+ 482 483
+ 61 8
= 484 485
imp 481 486
imp 470 487
all 488
= 469 20
+ 409 412
= 491 8
+ 61 409
+ 54 412
+ 493 494
= 495 230
imp 492 496
imp 490 497
all 498
all 499
+ 425 108
= 501 8
+ 61 425
+ 54 108
+ 503 504
= 505 230
imp 502 506
imp 490 507
all 508
all 509
all 510
+ 61 123
+ 512 504
= 513 230
imp 244 514
imp 490 515
all 516
all 517
all 518
all 519
+ 57 222
= 521 20
+ 512 248
= 523 230
imp 244 524
imp 522 525
all 526
all 527
all 528
all 529
all 530
spec 258 57 284
spec 531 1 532
spec 520 363 533
spec 511 367 534
spec 500 57 535
spec 489 358 536
spec 479 8 537
spec 3 57 284
mp 470 538 539
+ 57 57
= 541 260
+ 61 57
+ 54 57
+ 543 544
+ 61 260
= 545 546
imp 542 547
imp 470 548
= 541 8
= 545 485
imp 550 551
imp 470 552
all 553
= 545 230
imp 550 555
imp 490 556
all 557
all 558
= 353 8
+ 543 504
= 561 230
imp 560 562
imp 490 563
all 564
all 565
all 566
spec 520 57 533
spec 567 57 568
spec 559 57 569
spec 554 260 570
spec 549 20 571
mp 470 572 539
= 541 0
s 469
= 575 159
refl 575
law 577
subst 576 469 57 539 578
addS 57 1
law 580
subst 574 575 260 579 581
mp 542 573 582
mp 468 540 583
mp 372 466 584
= 343 369
= 342 365
+ 366 377
= 296 588
= 263 0
+ 588 0
= 297 591
imp 590 592
imp 589 593
= 310 8
= 271 0
= 311 11
imp 596 597
imp 595 598
all 599
+ 222 123
+ 601 57
= 602 8
+ 602 20
= 604 11
imp 195 605
imp 603 606
all 607
all 608
spec 202 342 284
spec 609 343 610
spec 600 365 611
spec 594 369 612
= 296 0
+ 357 1
+ 356 615
+ 54 616
+ 54 368
+ 617 618
+ 616 368
= 620 364
+ 1 1
= 622 1
+ 375 1
+ 357 624
+ 625 380
= 626 377
+ 54 625
+ 54 380
+ 628 629
= 630 385
imp 627 631
imp 623 632
+ 392 1
+ 375 634
+ 635 397
= 636 8
+ 54 635
+ 54 397
+ 638 639
+ 54 8
= 640 641
imp 637 642
imp 623 643
all 644
= 622 20
+ 408 1
+ 392 647
+ 648 413
= 649 8
+ 54 648
+ 54 413
+ 651 652
= 653 230
imp 650 654
imp 646 655
all 656
all 657
+ 424 1
+ 408 659
+ 660 108
= 661 8
+ 54 660
+ 663 504
= 664 230
imp 662 665
imp 646 666
all 667
all 668
all 669
+ 438 504
= 671 230
imp 244 672
imp 646 673
all 674
all 675
all 676
all 677
spec 457 1 458
spec 678 616 679
spec 670 368 680
spec 658 1 681
spec 645 364 682
spec 633 0 683
spec 3 1 284
mp 623 684 685
+ 615 367
= 687 363
+ 624 379
= 689 376
+ 61 624
+ 691 474
= 692 473
imp 690 693
imp 470 694
+ 634 396
= 696 8
+ 61 634
+ 698 483
= 699 485
imp 697 700
imp 470 701
all 702
+ 647 412
= 704 8
+ 61 647
+ 706 494
= 707 230
imp 705 708
imp 490 709
all 710
all 711
+ 659 108
= 713 8
+ 61 659
+ 715 504
= 716 230
imp 714 717
imp 490 718
all 719
all 720
all 721
spec 520 615 533
spec 722 367 723
spec 712 57 724
spec 703 363 725
spec 695 8 726
mp 470 727 539
+ 1 57
= 729 57
+ 61 1
+ 731 544
= 732 543
imp 730 733
imp 470 734
= 729 8
= 732 485
imp 736 737
imp 470 738
all 739
= 732 230
imp 736 741
imp 490 742
all 743
all 744
+ 1 108
= 746 8
+ 731 504
= 748 230
imp 747 749
imp 490 750
all 751
all 752
all 753
spec 520 1 533
spec 754 57 755
spec 745 57 756
spec 740 57 757
spec 735 20 758
mp 470 759 539
spec 6 57 284
mp 730 760 761
mp 688 728 762
mp 621 686 763
= 57 618
= 21 617
+ 366 625
= 196 767
= 57 0
+ 767 0
= 296 770
imp 769 771
imp 768 772
= 310 11
imp 769 774
imp 244 775
all 776
= 601 8
+ 601 20
= 779 11
imp 195 780
imp 778 781
all 782
all 783
spec 202 21 284
spec 784 57 785
spec 777 617 786
spec 773 618 787
= 196 0
+ 366 615
+ 54 790
+ 207 1
+ 356 792
+ 54 793
+ 791 794
+ 790 793
= 796 616
+ 207 624
+ 378 1
+ 357 799
+ 798 800
= 801 625
+ 54 798
+ 54 800
+ 803 804
= 805 628
imp 802 806
imp 623 807
+ 378 634
+ 395 1
+ 375 810
+ 809 811
= 812 8
+ 54 809
+ 54 811
+ 814 815
= 816 641
imp 813 817
imp 623 818
all 819
+ 395 647
+ 411 1
+ 392 822
+ 821 823
= 824 8
+ 54 821
+ 54 823
+ 826 827
= 828 230
imp 825 829
imp 646 830
all 831
all 832
+ 411 659
+ 834 108
= 835 8
+ 54 834
+ 837 504
= 838 230
imp 836 839
imp 646 840
all 841
all 842
all 843
spec 678 790 679
spec 844 793 845
spec 833 1 846
spec 820 616 847
spec 808 0 848
mp 623 849 685
+ 615 792
= 851 615
+ 624 799
= 853 624
+ 54 624
+ 61 799
+ 855 856
= 857 691
imp 854 858
imp 730 859
+ 634 810
= 861 8
+ 54 634
+ 61 810
+ 863 864
= 865 485
imp 862 866
imp 730 867
all 868
= 729 20
+ 647 822
= 871 8
+ 54 647
+ 61 822
+ 873 874
= 875 230
imp 872 876
imp 870 877
all 878
all 879
+ 54 659
+ 61 108
+ 881 882
= 883 230
imp 714 884
imp 870 885
all 886
all 887
all 888
+ 438 882
= 890 230
imp 244 891
imp 870 892
all 893
all 894
all 895
all 896
spec 457 57 458
spec 897 615 898
spec 889 792 899
spec 880 57 900
spec 869 615 901
spec 860 8 902
mp 730 903 761
+ 54 1
+ 731 905
= 906 731
imp 623 907
imp 470 908
= 622 8
= 906 485
imp 910 911
imp 470 912
all 913
= 906 230
imp 910 915
imp 490 916
all 917
all 918
spec 754 1 755
spec 919 57 920
spec 914 1 921
spec 909 20 922
mp 470 923 539
mp 623 924 685
mp 852 904 925
mp 797 850 926
= 8 794
= 20 791
+ 366 798
= 108 930
+ 930 0
= 196 932
imp 195 933
imp 931 934
= 123 8
= 108 0
= 243 11
imp 937 938
imp 936 939
all 940
= 222 8
+ 222 20
= 943 11
imp 195 944
imp 942 945
all 946
all 947
spec 202 20 284
spec 948 8 949
spec 941 791 950
spec 935 794 951
= 0 930
= 930 0
+ 1 20
spec 6 20 284
+ 1 790
+ 1 798
= 958 5
= 798 0
+ 1 615
+ 1 624
= 962 5
= 624 0
+ 20 1
add0 20
law 966
= 624 2
spec 62 20 284
refl 615
law 970
subst 968 357 20 969 971
subst 964 965 20 967 972
refl 961
law 974
subst 963 615 20 973 975
+ 0 624
= 798 977
spec 55 8 284
refl 790
law 980
subst 978 366 1 979 981
subst 960 961 955 976 982
subst 960 955 20 956 983
refl 957
law 985
subst 959 790 20 984 986
+ 0 798
= 930 988
spec 55 0 284
refl 791
law 991
subst 989 54 1 990 992
subst 954 957 955 987 993
subst 954 955 20 956 994
subst 953 791 20 995 992
mp 929 952 996
+ 366 800
= 0 998
= 998 0
+ 1 8
spec 6 8 284
+ 1 793
+ 1 800
= 1004 5
= 800 0
+ 8 1
add0 8
law 1008
+ 8 792
+ 20 799
= 1011 28
= 799 0
add0 1
law 1014
= 799 2
spec 55 20 284
refl 792
law 1018
subst 1016 207 1 1017 1019
subst 1013 622 1 1015 1020
refl 1010
law 1022
subst 1012 792 1 1021 1023
+ 0 799
= 800 1025
spec 62 8 284
refl 793
law 1028
subst 1026 356 8 1027 1029
subst 1006 1010 1007 1024 1030
subst 1006 1007 8 1009 1031
refl 1003
law 1033
subst 1005 793 8 1032 1034
+ 0 800
= 998 1036
refl 794
law 1038
subst 1037 54 1 990 1039
subst 1000 1003 1001 1035 1040
subst 1000 1001 8 1002 1041
subst 999 794 8 1042 1039
mp 928 997 1043
subst 789 795 617 927 1044
mp 766 788 1045
= 57 368
+ 366 0
= 57 1048
imp 769 1049
spec 212 0 284
spec 211 57 1051
spec 1050 368 1052
= 57 367
= 57 208
imp 769 1055
+ 378 0
= 8 1057
imp 100 1058
all 1059
spec 212 8 284
spec 1060 57 1061
spec 1056 367 1062
= 57 57
= 57 1057
imp 769 1065
+ 395 0
= 8 1067
imp 100 1068
all 1069
spec 212 20 284
spec 1070 57 1071
spec 1066 57 1072
refl 57
law 1074
mp 1064 1073 1075
mp 1054 1063 1076
mp 1047 1053 1077
mp 765 1046 1078
subst 614 619 365 764 1079
mp 587 613 1080
+ 57 283
+ 57 262
= 1083 0
+ 366 792
+ 283 1085
+ 618 1086
+ 368 1085
= 1088 368
+ 207 799
+ 380 1090
= 1091 380
+ 283 1090
+ 629 1093
= 1094 386
imp 1092 1095
imp 374 1096
+ 378 810
+ 397 1098
= 1099 8
+ 283 1098
+ 639 1101
= 1102 294
imp 1100 1103
imp 374 1104
all 1105
+ 395 822
+ 413 1107
= 1108 8
+ 283 1107
+ 652 1110
= 1111 230
imp 1109 1112
imp 407 1113
all 1114
all 1115
* 1 240
+ 1117 57
+ 411 1118
+ 1119 108
= 1120 8
+ 54 1119
+ 1122 430
= 1123 230
imp 1121 1124
imp 407 1125
all 1126
all 1127
all 1128
spec 446 368 459
spec 1129 1085 1130
spec 1116 261 1131
spec 1106 368 1132
spec 1097 0 1133
mp 374 1134 465
+ 367 792
= 1136 367
+ 379 799
= 1138 379
+ 54 799
+ 474 1140
= 1141 474
imp 1139 1142
imp 623 1143
+ 396 810
= 1145 8
+ 54 810
+ 483 1147
= 1148 641
imp 1146 1149
imp 623 1150
all 1151
+ 412 822
= 1153 8
+ 54 822
+ 494 1155
= 1156 230
imp 1154 1157
imp 646 1158
all 1159
all 1160
+ 1118 108
= 1162 8
+ 54 1118
+ 1164 504
= 1165 230
imp 1163 1166
imp 646 1167
all 1168
all 1169
all 1170
spec 678 367 679
spec 1171 792 1172
spec 1161 1 1173
spec 1152 367 1174
spec 1144 8 1175
mp 623 1176 685
+ 544 905
= 1178 544
imp 470 1179
imp 623 1180
= 469 8
= 1178 641
imp 1182 1183
imp 623 1184
all 1185
= 1178 230
imp 1182 1187
imp 646 1188
all 1189
all 1190
+ 544 504
= 1192 230
imp 560 1193
imp 646 1194
all 1195
all 1196
all 1197
spec 678 57 679
spec 1198 1 1199
spec 1191 1 1200
spec 1186 57 1201
spec 1181 20 1202
mp 623 1203 685
mp 470 1204 539
mp 1137 1177 1205
mp 1089 1135 1206
= 283 1086
+ 366 380
= 57 1209
= 262 0
+ 1209 0
= 1083 1212
imp 1211 1213
imp 1210 1214
= 57 8
= 270 0
+ 57 270
= 1218 11
imp 1217 1219
imp 1216 1220
all 1221
= 349 11
imp 195 1223
imp 1216 1224
all 1225
all 1226
spec 202 57 284
spec 1227 283 1228
spec 1222 618 1229
spec 1215 1086 1230
mp 765 1231 1078
+ 61 1085
* 261 1233
* 261 1085
= 1235 1085
* 261 57
= 1237 261
* 261 1090
= 1239 1090
+ 61 1090
* 261 1241
= 1242 1093
imp 1240 1243
imp 1238 1244
* 261 1098
= 1246 8
+ 61 1098
* 261 1248
= 1249 294
imp 1247 1250
imp 1238 1251
all 1252
= 1237 20
* 261 1107
= 1255 8
+ 61 1107
* 261 1257
= 1258 230
imp 1256 1259
imp 1254 1260
all 1261
all 1262
= 327 8
* 261 882
= 1265 230
imp 1264 1266
imp 1254 1267
all 1268
all 1269
all 1270
* 261 123
= 1272 20
* 261 228
= 1274 230
imp 1264 1275
imp 1273 1276
all 1277
all 1278
all 1279
all 1280
spec 238 261 284
spec 1281 57 1282
spec 1271 1085 1283
spec 1263 261 1284
spec 1253 1085 1285
spec 1245 0 1286
spec 59 261 284
mp 1238 1287 1288
* 261 792
= 1290 792
* 261 1
= 1292 1
* 261 799
= 1294 799
* 261 1140
= 1296 1140
imp 1295 1297
imp 1293 1298
* 261 810
= 1300 8
* 261 1147
= 1302 641
imp 1301 1303
imp 1293 1304
all 1305
= 1292 20
* 261 822
= 1308 8
* 261 1155
= 1310 230
imp 1309 1311
imp 1307 1312
all 1313
all 1314
* 261 504
= 1316 230
imp 1264 1317
imp 1307 1318
all 1319
all 1320
all 1321
spec 1281 1 1282
spec 1322 792 1323
spec 1315 1 1324
spec 1306 792 1325
spec 1299 8 1326
spec 52 261 284
mp 1293 1327 1328
* 261 905
= 1330 905
imp 1293 1331
imp 1293 1332
= 1292 8
= 1330 641
imp 1334 1335
imp 1293 1336
all 1337
= 1330 230
imp 1334 1339
imp 1307 1340
all 1341
all 1342
spec 1322 1 1323
spec 1343 1 1344
spec 1338 1 1345
spec 1333 20 1346
mp 1293 1347 1328
mp 1293 1348 1328
mp 1291 1329 1349
mp 1236 1289 1350
= 0 1233
= 261 261
= 262 283
imp 100 1354
imp 1353 1355
= 261 8
= 270 65
imp 195 1358
imp 1357 1359
all 1360
all 1361
spec 220 261 284
spec 1362 0 1363
spec 1361 261 1364
spec 1356 1233 1365
refl 261
law 1367
mp 1353 1366 1368
+ 356 1090
= 0 1370
= 1370 0
add0 0
law 1373
+ 0 1085
+ 8 1090
= 1376 11
= 1090 0
+ 1 792
+ 1 799
= 1380 5
refl 1379
law 1382
subst 1381 792 1 1021 1383
= 1090 1025
refl 1085
law 1386
subst 1385 366 1 979 1387
subst 1378 1379 622 1384 1388
subst 1378 622 1 1015 1389
refl 1375
law 1391
subst 1377 1085 1 1390 1392
+ 0 1090
= 1370 1394
spec 62 0 284
refl 1233
law 1397
subst 1395 61 0 1396 1398
subst 1372 1375 2 1393 1399
subst 1372 2 0 1374 1400
subst 1371 1233 0 1401 1398
mp 1352 1369 1402
subst 1211 1234 1086 1351 1403
mp 1208 1232 1404
subst 1084 1087 369 1207 1405
spec 205 283 284
subst 590 1082 369 1406 1407
mp 586 1081 1408
subst 362 370 360 585 1409
refl 344
law 1411
subst 361 344 360 1410 1412
+ 356 367
+ 283 1414
+ 366 363
+ 54 1416
+ 1415 1417
+ 1414 1416
= 1419 359
+ 261 1
= 1421 261
+ 357 379
+ 207 376
+ 1423 1424
= 1425 383
+ 283 1423
+ 54 1424
+ 1427 1428
= 1429 388
imp 1426 1430
imp 1422 1431
+ 375 396
+ 378 393
+ 1433 1434
= 1435 8
+ 283 1433
+ 54 1434
+ 1437 1438
= 1439 294
imp 1436 1440
imp 1422 1441
all 1442
= 1421 20
+ 392 412
+ 395 409
+ 1445 1446
= 1447 8
+ 283 1445
+ 54 1446
+ 1449 1450
= 1451 230
imp 1448 1452
imp 1444 1453
all 1454
all 1455
+ 408 1118
+ 1457 108
= 1458 8
+ 283 1457
+ 1460 504
= 1461 230
imp 1459 1462
imp 1444 1463
all 1464
all 1465
all 1466
+ 283 123
+ 1468 504
= 1469 230
imp 244 1470
imp 1444 1471
all 1472
all 1473
all 1474
all 1475
+ 261 222
= 1477 20
+ 1468 248
= 1479 230
imp 244 1480
imp 1478 1481
all 1482
all 1483
all 1484
all 1485
all 1486
spec 258 261 284
spec 1487 1 1488
spec 1476 1414 1489
spec 1467 1416 1490
spec 1456 261 1491
spec 1443 359 1492
spec 1432 0 1493
spec 3 261 284
mp 1422 1494 1495
+ 367 363
= 1497 358
+ 379 376
= 1499 382
+ 61 379
+ 54 376
+ 1501 1502
= 1503 476
imp 1500 1504
imp 470 1505
+ 396 393
= 1507 8
+ 61 396
+ 54 393
+ 1509 1510
= 1511 485
imp 1508 1512
imp 470 1513
all 1514
+ 412 409
= 1516 8
+ 61 412
+ 54 409
+ 1518 1519
= 1520 230
imp 1517 1521
imp 490 1522
all 1523
all 1524
+ 61 1118
+ 1526 504
= 1527 230
imp 1163 1528
imp 490 1529
all 1530
all 1531
all 1532
spec 520 367 533
spec 1533 363 1534
spec 1525 57 1535
spec 1515 358 1536
spec 1506 8 1537
mp 470 1538 539
+ 544 543
= 1540 546
imp 542 1541
imp 730 1542
= 1540 485
imp 550 1544
imp 730 1545
all 1546
= 1540 230
imp 550 1548
imp 870 1549
all 1550
all 1551
+ 544 882
= 1553 230
imp 560 1554
imp 870 1555
all 1556
all 1557
all 1558
spec 897 57 898
spec 1559 57 1560
spec 1552 57 1561
spec 1547 260 1562
spec 1543 20 1563
mp 730 1564 761
mp 542 1565 582
mp 1498 1539 1566
mp 1420 1496 1567
= 349 1417
= 345 1415
+ 262 1423
= 288 1571
= 353 0
+ 1571 0
= 354 1574
imp 1573 1575
imp 1572 1576
= 308 8
+ 57 123
= 1579 0
+ 308 1579
= 1581 11
imp 1580 1582
imp 1578 1583
all 1584
= 329 8
+ 329 20
= 1587 11
imp 195 1588
imp 1586 1589
all 1590
all 1591
spec 202 345 284
spec 1592 349 1593
spec 1585 1415 1594
spec 1577 1417 1595
= 288 0
+ 57 294
+ 57 287
= 1599 0
+ 283 793
+ 618 1601
+ 368 793
= 1603 1414
+ 380 800
= 1605 1423
+ 283 800
+ 629 1607
= 1608 1427
imp 1606 1609
imp 374 1610
+ 397 811
= 1612 8
+ 283 811
+ 639 1614
= 1615 294
imp 1613 1616
imp 374 1617
all 1618
+ 413 823
= 1620 8
+ 283 823
+ 652 1622
= 1623 230
imp 1621 1624
imp 407 1625
all 1626
all 1627
spec 1129 793 1130
spec 1628 261 1629
spec 1619 1414 1630
spec 1611 0 1631
mp 374 1632 465
+ 474 856
= 1634 1501
imp 1139 1635
imp 730 1636
+ 483 864
= 1638 485
imp 1146 1639
imp 730 1640
all 1641
+ 494 874
= 1643 230
imp 1154 1644
imp 870 1645
all 1646
all 1647
+ 1164 882
= 1649 230
imp 1163 1650
imp 870 1651
all 1652
all 1653
all 1654
spec 897 367 898
spec 1655 792 1656
spec 1648 57 1657
spec 1642 367 1658
spec 1637 8 1659
mp 730 1660 761
mp 1137 1661 1205
mp 1604 1633 1662
= 294 1601
= 287 0
= 1599 1212
imp 1665 1666
imp 1210 1667
= 307 0
+ 57 307
= 1670 11
imp 1669 1671
imp 1216 1672
all 1673
spec 1227 294 1228
spec 1674 618 1675
spec 1668 1601 1676
mp 765 1677 1078
+ 1086 794
+ 1085 793
= 1680 793
+ 1090 800
= 1682 800
+ 1093 804
= 1684 1607
imp 1683 1685
imp 1422 1686
+ 1098 811
= 1688 8
+ 1101 815
= 1690 294
imp 1689 1691
imp 1422 1692
all 1693
+ 1107 823
= 1695 8
+ 1110 827
= 1697 230
imp 1696 1698
imp 1444 1699
all 1700
all 1701
+ 1117 1
+ 411 1703
+ 1704 108
= 1705 8
+ 283 1704
+ 1707 504
= 1708 230
imp 1706 1709
imp 1444 1710
all 1711
all 1712
all 1713
spec 1476 1085 1489
spec 1714 793 1715
spec 1702 261 1716
spec 1694 793 1717
spec 1687 0 1718
mp 1422 1719 1495
+ 792 792
= 1721 792
+ 799 799
= 1723 799
+ 1140 856
= 1725 856
imp 1724 1726
imp 730 1727
+ 810 810
= 1729 8
+ 1147 864
= 1731 485
imp 1730 1732
imp 730 1733
all 1734
+ 822 822
= 1736 8
+ 1155 874
= 1738 230
imp 1737 1739
imp 870 1740
all 1741
all 1742
+ 1703 108
= 1744 8
+ 54 1703
+ 1746 882
= 1747 230
imp 1745 1748
imp 870 1749
all 1750
all 1751
all 1752
spec 897 792 898
spec 1753 792 1754
spec 1743 57 1755
spec 1735 792 1756
spec 1728 8 1757
mp 730 1758 761
+ 905 905
= 1760 905
imp 623 1761
imp 623 1762
= 1760 641
imp 910 1764
imp 623 1765
all 1766
= 1760 230
imp 910 1768
imp 646 1769
all 1770
all 1771
+ 905 504
= 1773 230
imp 747 1774
imp 646 1775
all 1776
all 1777
all 1778
spec 678 1 679
spec 1779 1 1780
spec 1772 1 1781
spec 1767 1 1782
spec 1763 20 1783
mp 623 1784 685
mp 623 1785 685
mp 1722 1759 1786
mp 1681 1720 1787
+ 262 1090
= 262 1789
+ 1789 0
= 287 1791
imp 195 1792
imp 1790 1793
= 270 8
= 307 11
imp 937 1796
imp 1795 1797
all 1798
+ 327 20
= 1800 11
imp 195 1801
imp 1264 1802
all 1803
all 1804
spec 202 283 284
spec 1805 8 1806
spec 1799 1086 1807
spec 1794 794 1808
mp 1208 1809 1404
mp 928 1810 1043
subst 1665 1679 1601 1788 1811
mp 1664 1678 1812
subst 1600 1602 1415 1663 1813
spec 205 294 284
subst 1597 1598 1415 1814 1815
mp 1570 1596 1816
+ 618 791
+ 368 790
= 1819 1416
+ 380 798
= 1821 1424
+ 629 803
= 1823 1428
imp 1822 1824
imp 623 1825
+ 397 809
= 1827 8
+ 639 814
= 1829 641
imp 1828 1830
imp 623 1831
all 1832
+ 413 821
= 1834 8
+ 652 826
= 1836 230
imp 1835 1837
imp 646 1838
all 1839
all 1840
+ 1122 504
= 1842 230
imp 1121 1843
imp 646 1844
all 1845
all 1846
all 1847
spec 678 368 679
spec 1848 790 1849
spec 1841 1 1850
spec 1833 1416 1851
spec 1826 0 1852
mp 623 1853 685
+ 367 615
= 1855 363
+ 379 624
= 1857 376
+ 474 855
= 1859 1502
imp 1858 1860
imp 623 1861
+ 396 634
= 1863 8
+ 483 863
= 1865 641
imp 1864 1866
imp 623 1867
all 1868
+ 412 647
= 1870 8
+ 494 873
= 1872 230
imp 1871 1873
imp 646 1874
all 1875
all 1876
spec 1171 615 1172
spec 1877 1 1878
spec 1869 363 1879
spec 1862 8 1880
mp 623 1881 685
+ 544 731
= 1883 543
imp 470 1884
imp 730 1885
= 1883 485
imp 1182 1887
imp 730 1888
all 1889
= 1883 230
imp 1182 1891
imp 870 1892
all 1893
all 1894
spec 1559 1 1560
spec 1895 57 1896
spec 1890 57 1897
spec 1886 20 1898
mp 730 1899 761
mp 470 1900 539
mp 1856 1882 1901
mp 1820 1854 1902
= 353 1212
imp 937 1904
imp 1210 1905
= 123 0
= 1579 11
imp 1907 1908
imp 1216 1909
all 1910
spec 1227 20 1228
spec 1911 618 1912
spec 1906 791 1913
mp 765 1914 1078
mp 929 1915 996
subst 1573 1818 1417 1903 1916
mp 1569 1817 1917
subst 355 1418 360 1568 1918
subst 355 360 344 1413 1919
mp 351 352 1920
intro 1921
mp 306 348 1922
+ 296 0
= 1924 262
imp 1925 95
all 1926
imp 1927 95
+ 310 0
= 1929 270
imp 1930 95
all 1931
imp 1932 95
+ 270 8
= 316 1934
imp 1935 95
all 1936
imp 1937 95
imp 276 1938
imp 1933 1939
+ 602 0
= 1941 327
imp 1942 95
all 1943
imp 1944 95
+ 604 0
+ 327 8
= 1946 1947
imp 1948 95
all 1949
imp 1950 95
imp 104 1951
imp 1945 1952
all 1953
+ 241 57
+ 1955 0
= 1956 108
imp 1957 95
all 1958
imp 1959 95
+ 1955 20
+ 1961 0
= 1962 131
imp 1963 95
all 1964
imp 1965 95
imp 104 1966
imp 1960 1967
all 1968
all 1969
spec 140 342 284
spec 1970 283 1971
spec 1954 343 1972
spec 1940 8 1973
mp 1928 1974 284
mp 268 1975 284
mp 302 1923 1976
mp 293 295 1977
intro 1978
mp 269 286 1979
intro 1980
gen 1981
gen 1982
gen 1983
intro 1984
v n7
* 1986 8
+ 1987 222
* 240 8
+ 1989 123
+ 1988 1990
= 1991 0
* 241 0
+ 1993 243
+ 1986 240
* 1995 8
+ 1996 601
= 1997 0
+ 76 243
* 108 8
+ 2000 601
+ 2000 0
= 2001 2002
refl 1999
law 2004
subst 2003 243 8 284 2005
+ 70 601
= 1997 2007
refl 1994
law 2009
subst 2008 241 20 284 2010
subst 1998 1999 230 2006 2011
* 0 222
* 0 240
+ 108 123
+ 2014 2015
+ 2013 2016
= 0 1997
+ 2013 2014
+ 2019 2015
* 8 240
* 8 1986
+ 2021 2022
+ 2023 0
+ 2022 0
+ 2021 2025
= 2024 2026
* 20 1986
+ 2028 8
+ 2029 0
+ 2028 11
= 2030 2031
all 2032
spec 26 2013 284
spec 2033 2014 2034
spec 2027 2015 2035
+ 2019 243
+ 2023 601
= 2038 2024
+ 222 0
+ 0 222
= 2040 2041
spec 18 123 284
spec 2042 108 2043
refl 2037
law 2045
subst 2039 243 2015 2044 2046
+ 0 601
= 1997 2048
= 1996 0
+ 222 240
* 2051 0
+ 240 1986
* 2053 8
= 2054 0
+ 247 245
+ 1989 1987
= 2057 0
+ 2013 245
+ 2021 1987
+ 2021 0
= 2060 2061
* 1986 0
* 0 1986
= 2063 2064
spec 72 240 284
spec 2065 0 2066
refl 2059
law 2068
subst 2062 245 2014 2067 2069
+ 0 1987
= 2057 2071
= 245 2014
spec 72 222 284
spec 2073 0 2074
refl 2056
law 2076
subst 2072 247 2013 2075 2077
subst 2058 2059 2019 2070 2078
* 2053 0
+ 245 2063
= 2080 2081
+ 1986 8
* 2083 0
+ 2063 65
= 2084 2085
all 2086
spec 86 222 284
spec 2087 240 2088
spec 2082 0 2089
subst 2055 2056 2019 2079 2090
= 1996 70
+ 1986 0
+ 0 1986
= 2093 2094
spec 18 240 284
spec 2095 222 2096
refl 1993
law 2098
subst 2092 241 2051 2097 2099
subst 2050 2052 2019 2091 2100
subst 2049 1993 2019 2101 2010
subst 1998 2037 2020 2047 2102
subst 1998 2020 2017 2036 2103
subst 2018 1994 2017 2104 2010
+ 2014 123
+ 2013 108
+ 2106 2107
+ 2022 222
+ 2021 123
+ 2109 2110
= 2111 0
+ 2013 2015
+ 2014 2113
+ 2022 2061
= 2115 2026
v n8
* 20 2117
+ 2118 11
+ 2118 0
+ 8 2120
= 2119 2121
all 2122
spec 37 2014 284
spec 2123 2013 2124
spec 2116 2015 2125
+ 123 2107
+ 2014 2127
+ 222 2110
+ 2022 2129
= 2130 2025
= 2129 0
+ 2013 243
+ 2021 601
= 2134 2061
refl 2133
law 2136
subst 2135 243 2015 2044 2137
+ 222 2061
+ 2021 2040
= 2139 2140
+ 240 11
+ 240 0
+ 8 2143
= 2142 2144
all 2145
spec 37 123 284
spec 2146 2013 2147
spec 2141 108 2148
subst 2132 2133 2113 2138 2149
refl 2128
law 2151
subst 2131 2127 2113 2150 2152
+ 2109 0
+ 2022 2040
= 2154 2155
+ 2118 8
+ 2157 0
= 2158 2119
all 2159
spec 26 2014 284
spec 2160 123 2161
spec 2156 2107 2162
subst 2112 2128 2114 2153 2163
subst 2112 2114 2017 2126 2164
+ 2106 248
+ 2109 1990
= 2167 2154
+ 0 123
= 1990 2169
refl 248
law 2171
subst 2170 247 2013 2075 2172
refl 2166
law 2174
subst 2168 248 2107 2173 2175
+ 0 1990
= 1991 2177
= 1988 2041
refl 246
law 2180
subst 2179 245 2014 2067 2181
refl 249
law 2183
subst 2178 246 2106 2182 2184
subst 1992 2166 2108 2176 2185
subst 1992 2108 2017 2165 2186
subst 1992 2017 1994 2105 2187
subst 1992 1994 230 2012 2188
intro 2189
intro 2190
gen 2191
gen 2192
gen 2193
gen 2194
gen 2195
gen 2196
gen 2197
mp 259 1985 2198
intro 2199
* 222 8
+ 2201 123
* 240 2202
= 2203 0
* 223 0
+ 2205 225
* 240 222
* 2207 8
* 240 123
+ 2208 2209
= 2210 0
+ 76 225
+ 2000 2209
= 2213 2002
refl 2212
law 2215
subst 2214 225 8 284 2216
+ 70 2209
= 2210 2218
refl 2206
law 2220
subst 2219 223 20 284 2221
subst 2211 2212 230 2217 2222
* 123 222
* 0 2224
* 108 222
+ 2225 2226
= 0 2210
+ 2225 225
* 222 240
* 8 2230
+ 2231 2209
+ 2231 0
= 2232 2233
spec 2073 108 2074
refl 2229
law 2236
subst 2234 225 2226 2235 2237
+ 0 2209
= 2210 2239
= 2208 0
* 2224 0
* 2230 8
= 2243 0
* 123 2013
* 222 2021
= 2246 0
* 0 123
* 2248 222
* 8 222
* 2250 0
* 8 247
= 2251 2252
spec 92 0 284
spec 91 123 2254
spec 2253 222 2255
* 227 222
* 2201 240
= 2258 2014
= 247 2013
spec 72 123 284
spec 2260 0 2261
refl 2257
law 2263
subst 2259 227 2248 2262 2264
= 0 2258
* 2201 0
* 222 65
= 2267 2268
* 1989 0
* 240 65
= 2270 2271
all 2272
spec 92 123 284
spec 2273 0 2274
spec 2269 222 2275
subst 2266 2257 2245 2276 2264
subst 2247 2257 2249 2265 2277
subst 2247 2249 2225 2256 2278
* 123 247
* 222 1989
= 2281 247
refl 2280
law 2283
subst 2282 247 2013 2075 2284
* 2230 0
* 222 245
= 2286 2287
spec 2273 222 2274
spec 2288 0 2289
subst 2244 2280 2245 2285 2290
subst 2244 2245 2225 2279 2291
= 2208 70
spec 2073 123 2074
refl 2205
law 2295
subst 2293 223 2224 2294 2296
subst 2241 2242 2225 2292 2297
subst 2240 2205 2225 2298 2221
subst 2211 2229 2227 2238 2299
subst 2228 2206 2227 2300 2221
+ 2248 108
* 222 2302
+ 2250 123
* 240 2304
= 2305 0
* 222 2248
+ 2307 225
* 240 2250
+ 2309 2209
= 2310 0
= 2310 2239
= 2309 0
* 0 223
* 8 2207
= 2315 65
refl 2314
law 2317
subst 2316 223 2224 2294 2318
* 2013 123
* 2021 0
* 8 245
= 2321 2322
spec 91 222 2254
spec 2323 123 2324
* 247 123
* 1989 222
= 2327 2013
refl 2326
law 2329
subst 2328 247 2013 2075 2330
= 0 2327
* 1987 0
* 1986 65
= 2333 2334
all 2335
spec 92 222 284
spec 2336 0 2337
spec 2272 123 2338
subst 2332 2326 2307 2339 2330
subst 2313 2326 2320 2331 2340
subst 2313 2320 2314 2325 2341
subst 2313 2314 2225 2319 2342
refl 2308
law 2344
subst 2312 2307 2225 2343 2345
subst 2311 2229 2227 2238 2346
+ 2250 0
* 240 2348
+ 2309 245
= 2349 2350
* 1986 11
+ 1987 2063
= 2352 2353
all 2354
spec 80 222 284
spec 2355 2248 2356
spec 2351 108 2357
subst 2306 2308 2227 2347 2358
= 2203 245
= 2202 2169
refl 228
law 2362
subst 2361 227 2248 2262 2363
refl 229
law 2365
subst 2360 228 2302 2364 2366
subst 2204 2303 2227 2359 2367
subst 2204 2227 2206 2301 2368
subst 2204 2206 230 2223 2369
intro 2370
intro 2371
gen 2372
gen 2373
gen 2374
gen 2375
gen 2376
gen 2377
mp 239 2200 2378
intro 2379
* 123 108
= 2381 0
* 8 20
* 20 108
= 2384 76
refl 2383
law 2386
subst 2385 20 0 284 2387
* 0 108
= 2381 2389
refl 214
law 2391
subst 2390 108 8 284 2392
subst 2382 2383 65 2388 2393
intro 2394
intro 2395
gen 2396
gen 2397
gen 2398
gen 2399
mp 221 2380 2400
intro 2401
+ 378 8
= 0 2403
= 2403 0
spec 6 0 284
= 2403 16
refl 208
law 2408
subst 2407 207 1 1017 2409
subst 2405 5 0 2406 2410
subst 2404 208 0 2411 2409
subst 195 0 208 2412 284
intro 2413
gen 2414
gen 2415
gen 2416
mp 213 2402 2417
intro 2418
= 9 0
+ 0 57
spec 18 0 284
spec 17 57 2422
+ 8 57
= 0 2424
= 2424 0
s 2
s 1007
= 2428 159
refl 2427
law 2430
subst 2429 2 0 1374 2431
addS 0 1
law 2433
subst 2426 2427 159 2432 2434
refl 2421
law 2436
subst 2425 2421 159 2435 2437
subst 2420 2421 204 2423 2438
gen 2439
mp 206 2419 2440
intro 2441
= 243 0
+ 8 20
+ 20 108
= 2445 28
refl 2444
law 2447
subst 2446 20 0 284 2448
+ 0 108
= 243 2450
refl 196
law 2452
subst 2451 108 8 284 2453
subst 2443 2444 11 2449 2454
intro 2455
intro 2456
gen 2457
gen 2458
gen 2459
gen 2460
mp 203 2442 2461
intro 2462
imp 170 95
spec 188 0 284
spec 187 8 2465
mp 2464 2466 284
mp 178 284 2467
intro 2468
dne 2469
intro 2470
gen 2471
gen 2472
mp 193 2463 2473
intro 2474
= 0 8
imp 2476 95
spec 181 0 284
spec 180 8 2478
imp 117 95
= 11 108
imp 2481 95
all 2482
imp 2483 95
imp 2480 2484
spec 172 8 284
spec 2485 0 2486
mp 166 2487 284
mp 170 2479 2488
imp 195 117
spec 106 8 284
spec 2490 0 2491
refl 0
law 2493
subst 2476 0 8 284 2494
mp 100 2492 2495
mp 104 284 2496
intro 2497
mp 2477 2489 2498
intro 2499
gen 2500
gen 2501
mp 189 2475 2502
intro 2503
s 108
+ 2505 0
= 2506 20
imp 2507 95
all 2508
imp 2509 95
spec 164 0 284
mp 158 2511 284
s 123
+ 2513 0
= 2514 108
imp 2515 95
all 2516
imp 2517 95
spec 2516 0 284
+ 2513 8
= 2520 0
= 0 108
= 0 129
refl 131
law 2524
subst 2523 131 20 284 2525
refl 20
law 2527
subst 2522 20 131 2526 2528
= 2520 124
= 0 20
refl 8
law 2532
subst 2531 8 159 284 2533
+ 57 2450
+ 108 159
+ 123 9
= 0 2537
= 2537 0
+ 108 204
+ 57 8
+ 123 2541
= 2542 0
+ 57 109
+ 123 8
+ 57 2545
= 2546 204
= 124 2169
spec 18 108 284
spec 2548 0 2549
refl 2544
law 2551
subst 2547 109 2450 2550 2552
+ 123 204
+ 57 124
= 2554 2555
+ 222 11
+ 8 2040
= 2557 2558
all 2559
spec 37 108 284
spec 2560 57 2561
spec 2556 0 2562
subst 2543 2544 2535 2553 2563
= 2537 124
refl 2536
law 2566
subst 2565 159 204 2439 2567
subst 2539 2540 2535 2564 2568
subst 2538 2536 2535 2569 2567
+ 353 0
+ 1579 8
= 2572 0
+ 1579 0
= 2574 2555
+ 2541 0
+ 57 11
= 2576 2577
all 2578
spec 26 57 284
spec 2579 108 2580
spec 2575 0 2581
subst 2573 2544 2535 2553 2582
= 2520 16
= 2513 0
+ 108 57
spec 2548 57 2549
+ 123 57
= 0 2588
= 2588 0
+ 108 1
s 2591
+ 123 1
s 2593
= 2594 159
add0 108
law 2596
refl 2592
law 2598
subst 2595 2591 108 2597 2599
addS 108 1
law 2601
subst 2590 2592 2505 2600 2602
refl 2586
law 2604
subst 2589 2586 2505 2603 2605
subst 2585 2586 353 2587 2606
refl 2506
law 2608
subst 2584 2505 353 2607 2609
subst 2521 2571 2535 2583 2610
subst 2521 2535 2536 2570 2611
subst 2530 159 8 2534 2612
subst 2521 131 20 2529 2613
mp 2507 2519 2614
intro 2615
mp 2518 284 2616
intro 2617
gen 2618
mp 162 2512 2619
intro 2620
dne 2621
mp 2510 284 2622
intro 2623
= 108 109
subst 2476 0 1 284 2494
= 0 2591
refl 965
law 2628
subst 2627 965 20 967 2629
subst 2625 1 0 2626 2630
subst 937 28 8 284 2631
mp 40 284 2632
intro 2633
dne 2634
mp 2510 284 2635
intro 2636
mp 158 2624 2637
intro 2638
dne 2639
mp 2510 284 2640
intro 2641
gen 2642
mp 103 284 2643
intro 2644
dne 2645
intro 2646
intro 2647
gen 2648
gen 2649
mp 182 2504 2650
intro 2651
= 11 142
imp 2653 95
all 2654
imp 2655 95
imp 190 2656
all 2657
imp 172 2658
all 2659
imp 98 95
= 11 1
imp 2662 95
all 2663
imp 2664 95
imp 2661 2665
all 2666
ind 172
spec 98 0 284
mp 98 284 2669
intro 2670
dne 2671
intro 2672
gen 2673
mp 2667 2668 2674
= 28 2505
imp 2676 95
all 2677
imp 2678 95
= 11 2513
imp 2680 95
all 2681
imp 2682 95
spec 149 0 284
spec 148 20 2684
= 124 8
imp 2686 95
all 2687
imp 2688 95
imp 2689 95
= 11 123
imp 2691 95
all 2692
imp 2693 95
imp 2690 2694
spec 2695 0 284
= 2514 8
imp 2697 95
all 2698
imp 2699 95
= 2514 9
imp 2701 95
all 2702
imp 2703 95
imp 2689 2704
spec 149 20 284
spec 2705 0 2706
mp 117 2707 284
subst 2700 159 8 2534 2708
mp 2510 284 2709
intro 2710
mp 2480 2696 2711
mp 2484 2685 2712
subst 2683 159 8 2534 2713
mp 2679 284 2714
intro 2715
gen 2716
mp 162 2512 2717
intro 2718
dne 2719
mp 2656 284 2720
intro 2721
= 11 2505
imp 2723 95
all 2724
imp 2725 95
spec 98 9 284
subst 2726 1 0 2626 2727
mp 2656 284 2728
intro 2729
mp 158 2722 2730
intro 2731
dne 2732
intro 2733
gen 2734
intro 2735
gen 2736
mp 2660 2675 2737
mp 173 2652 2738
intro 2739
= 159 1
imp 2741 95
= 9 159
imp 2743 95
all 2744
imp 2745 95
imp 2742 2746
imp 164 2747
all 2748
= 1 1
imp 2750 95
= 1 159
imp 2752 95
all 2753
imp 2754 95
imp 2751 2755
ind 164
refl 1
law 2758
mp 2750 284 2759
intro 2760
dne 2761
intro 2762
mp 2756 2757 2763
= 159 159
spec 2744 0 284
refl 159
law 2767
mp 2765 2766 2768
intro 2769
intro 2770
intro 2771
gen 2772
mp 2749 2764 2773
mp 165 2740 2774
intro 2775
nz 0
law 2777
+ 8 159
= 2779 1007
+ 0 9
= 2781 2
= 9 1
imp 2782 2783
+ 0 142
= 2785 16
= 142 8
imp 2786 2787
all 2788
spec 49 159 284
spec 2789 1 2790
spec 2784 8 2791
+ 20 9
= 2793 0
+ 142 8
= 2795 0
= 0 965
refl 1007
law 2798
subst 2797 1007 8 1009 2799
subst 2796 8 1007 2800 284
+ 57 16
= 0 2795
+ 349 8
= 2804 0
+ 57 21
= 2806 204
= 28 45
spec 18 8 284
spec 2808 0 2809
refl 2577
law 2811
subst 2807 11 16 2810 2812
+ 349 0
+ 57 28
= 2814 2815
spec 2579 8 2580
spec 2816 0 2817
subst 2805 2577 2802 2813 2818
= 2795 16
= 142 0
spec 2808 57 2809
+ 20 57
= 0 2823
= 2823 0
s 965
= 2826 159
refl 2428
law 2828
subst 2827 1007 8 1009 2829
addS 8 1
law 2831
subst 2825 2428 9 2830 2832
refl 2424
law 2834
subst 2824 2424 9 2833 2835
subst 2821 2424 2541 2822 2836
refl 10
law 2838
subst 2820 9 2541 2837 2839
subst 2796 2576 2802 2819 2840
subst 2803 10 2802 2841 2839
+ 8 204
+ 20 2541
= 2844 0
+ 20 204
= 2846 2815
+ 108 11
+ 8 109
= 2848 2849
all 2850
spec 37 8 284
spec 2851 57 2852
spec 2847 0 2853
subst 2845 2577 2802 2813 2854
= 2793 28
refl 2779
law 2857
subst 2856 159 204 2439 2858
subst 2794 2843 2802 2855 2859
subst 2794 2802 10 2842 2860
subst 2794 10 1007 2801 2861
mp 2780 2792 2862
mp 2741 2778 2863
mp 95 284 2864
intro 2865
gen 2866
mp 153 284 2867
intro 2868
dne 2869
intro 2870
gen 2871
mp 156 2776 2872
intro 2873
= 2506 142
imp 2875 95
all 2876
imp 2877 95
spec 2876 0 284
+ 2505 8
= 2880 159
= 0 131
refl 28
law 2883
subst 2882 28 8 284 2884
subst 2531 8 28 2885 2533
= 2880 0
+ 57 45
s 28
s 131
= 0 2890
= 2890 0
+ 45 57
+ 8 108
+ 2894 57
= 2895 0
+ 0 349
= 2843 2577
spec 37 0 284
spec 36 57 2899
spec 2898 20 2900
+ 0 2823
+ 8 2586
= 2903 11
= 109 2450
spec 18 20 284
spec 2905 57 2906
refl 2902
law 2908
subst 2904 2823 349 2907 2909
+ 2894 0
= 2911 2849
spec 26 0 284
spec 25 20 2913
spec 2912 57 2914
subst 2896 2902 2897 2910 2915
subst 2896 2897 2888 2901 2916
s 45
= 0 2895
+ 45 1
s 2920
+ 2894 1
s 2922
= 2923 159
add0 45
law 2925
refl 2921
law 2927
subst 2924 2920 45 2926 2928
addS 45 1
law 2930
subst 2896 2921 2918 2929 2931
refl 2893
law 2933
subst 2919 2893 2918 2932 2934
= 2890 159
spec 2905 0 2906
refl 2889
law 2938
subst 2936 28 45 2937 2939
subst 2892 2918 2893 2935 2940
subst 2892 2893 2888 2917 2941
subst 2891 2889 2888 2942 2939
+ 353 8
= 2944 0
+ 57 131
= 2946 204
refl 2815
law 2948
subst 2947 28 45 2937 2949
= 2571 2544
spec 2579 20 2580
spec 2951 0 2952
subst 2945 2815 2888 2950 2953
= 2880 16
= 2505 0
= 0 2586
= 2586 0
= 2592 159
refl 2826
law 2960
subst 2959 965 20 967 2961
addS 20 1
law 2963
subst 2958 2826 142 2962 2964
refl 2823
law 2966
subst 2957 2823 142 2965 2967
subst 2956 2823 349 2907 2968
refl 143
law 2970
subst 2955 142 349 2969 2971
subst 2887 2814 2888 2954 2972
subst 2887 2888 2889 2943 2973
subst 2881 28 8 2886 2974
mp 144 2879 2975
intro 2976
mp 2878 284 2977
intro 2978
gen 2979
mp 103 284 2980
intro 2981
dne 2982
intro 2983
gen 2984
gen 2985
mp 150 2874 2986
intro 2987
+ 222 108
+ 2989 0
= 2990 129
imp 2991 95
all 2992
imp 2993 95
+ 240 123
+ 2995 0
= 2996 2989
imp 2997 95
all 2998
imp 2999 95
+ 2989 11
= 3001 129
spec 2998 11 284
+ 2995 21
= 3004 2450
+ 222 8
= 0 222
+ 240 20
= 0 3008
refl 3006
law 3010
subst 3009 3006 123 284 3011
refl 123
law 3013
subst 3007 123 3006 3012 3014
+ 3008 0
= 3004 3016
= 0 2545
refl 109
law 3019
subst 3018 109 20 284 3020
subst 2522 20 109 3021 2528
= 3004 0
+ 108 222
+ 8 3024
+ 0 3025
+ 3006 109
+ 3008 2545
= 0 3028
= 3028 0
+ 8 222
+ 3031 2450
+ 20 240
+ 8 123
+ 3033 3034
= 3035 0
+ 0 3024
+ 8 3037
spec 2851 0 2852
spec 35 3024 3039
+ 222 2450
+ 8 3041
+ 240 3034
+ 20 3043
= 3044 28
= 3043 0
+ 0 2989
+ 8 2995
= 3048 11
+ 0 240
= 2143 3050
spec 18 222 284
spec 3051 108 3052
refl 3047
law 3054
subst 3049 2989 3024 3053 3055
+ 1986 11
+ 8 2093
= 3057 3058
all 3059
spec 37 222 284
spec 3060 0 3061
spec 2145 108 3062
subst 3046 3047 3037 3056 3063
refl 3042
law 3065
subst 3045 3041 3037 3064 3066
+ 3033 0
+ 20 2143
= 3068 3069
+ 131 0
= 3071 2848
all 3072
spec 26 8 284
spec 3073 222 3074
spec 3070 2450 3075
subst 3036 3042 3038 3067 3076
subst 3036 3038 3026 3040 3077
+ 3031 109
+ 3033 2545
= 3080 3068
refl 3079
law 3082
subst 3081 109 2450 2550 3083
+ 0 2545
= 3028 3085
spec 3051 8 3052
refl 3027
law 3088
subst 3086 3006 3031 3087 3089
subst 3030 3079 3032 3084 3090
subst 3030 3032 3026 3078 3091
subst 3029 3027 3026 3092 3089
+ 3024 16
+ 123 240
+ 3095 2444
= 3096 0
+ 0 3031
+ 108 3098
+ 8 3033
+ 123 3100
= 3101 0
+ 108 3031
+ 0 3103
+ 123 3033
+ 8 3105
= 3106 11
+ 123 28
+ 20 124
= 3108 3109
spec 2560 8 2561
spec 3110 222 3111
refl 3104
law 3113
subst 3107 3103 3025 3112 3114
+ 123 11
+ 8 124
= 3116 3117
spec 2560 0 2561
spec 3118 3031 3119
subst 3102 3104 3026 3115 3120
+ 222 16
+ 108 3122
+ 240 2444
+ 123 3124
= 3125 124
= 3124 0
+ 0 3006
+ 8 3008
= 3129 11
refl 3128
law 3131
subst 3130 3006 3031 3087 3132
spec 2145 8 3062
subst 3127 3128 3098 3133 3134
refl 3123
law 3136
subst 3126 3122 3098 3135 3137
+ 3095 0
+ 123 2143
= 3139 3140
+ 3006 0
= 3142 2557
all 3143
spec 26 108 284
spec 3144 222 3145
spec 3141 16 3146
subst 3097 3123 3099 3138 3147
subst 3097 3099 3026 3121 3148
+ 3024 11
+ 3095 21
= 3151 3139
refl 3150
law 3153
subst 3152 11 16 2810 3154
+ 0 21
= 3004 3156
refl 3001
law 3158
subst 3157 2989 3024 3053 3159
subst 3023 3150 3094 3155 3160
subst 3023 3094 3026 3149 3161
subst 3023 3026 3027 3093 3162
subst 3017 109 20 3022 3163
subst 3005 3006 123 3015 3164
mp 3002 3003 3165
intro 3166
mp 3000 284 3167
intro 3168
gen 3169
mp 112 284 3170
intro 3171
dne 3172
mp 2994 284 3173
intro 3174
gen 3175
mp 127 284 3176
intro 3177
dne 3178
intro 3179
intro 3180
gen 3181
gen 3182
gen 3183
gen 3184
mp 141 2988 3185
intro 3186
= 124 20
imp 3188 95
all 3189
imp 3190 95
= 2040 108
imp 3192 95
all 3193
imp 3194 95
= 3116 20
spec 3193 11 284
+ 222 21
= 3198 0
= 3198 16
= 0 123
= 0 943
refl 2545
law 3203
subst 3202 2545 108 284 3204
refl 108
law 3206
subst 3201 108 2545 3205 3207
+ 0 3034
+ 2545 0
+ 943 8
= 0 3211
= 3211 0
+ 3034 0
+ 20 222
+ 3215 8
= 3216 0
+ 8 2169
spec 35 123 3039
+ 20 3006
= 3220 28
spec 2042 0 2043
refl 3117
law 3223
subst 3221 124 2169 3222 3224
+ 3215 0
+ 20 2040
= 3226 3227
spec 3073 123 3074
spec 3228 0 3229
subst 3217 3117 3218 3225 3230
subst 3217 3218 3209 3219 3231
= 3211 16
spec 2042 8 2043
refl 3210
law 3235
subst 3233 2545 3034 3234 3236
subst 3213 3214 3209 3232 3237
subst 3212 3210 3209 3238 3236
+ 123 16
+ 222 2444
= 3241 0
+ 8 943
= 3243 11
refl 3085
law 3245
subst 3244 2545 3034 3234 3246
spec 2146 0 2147
spec 2559 8 3248
subst 3242 3085 3209 3247 3249
= 3198 2040
refl 3116
law 3252
subst 3251 11 16 2810 3253
subst 3199 3240 3209 3250 3254
subst 3199 3209 3210 3239 3255
subst 3200 2545 108 3208 3256
subst 3199 109 20 3022 3257
mp 3196 3197 3258
intro 3259
mp 3195 284 3260
intro 3261
gen 3262
mp 112 284 3263
intro 3264
dne 3265
mp 3191 284 3266
intro 3267
gen 3268
mp 112 284 3269
intro 3270
dne 3271
intro 3272
intro 3273
gen 3274
gen 3275
gen 3276
mp 122 3187 3277
intro 3278
= 1007 0
spec 102 1 284
= 965 0
subst 3282 8 0 284 1009
mp 3280 3281 3283
intro 3284
intro 3285
gen 3286
gen 3287
mp 107 3279 3288
intro 3289
spec 96 0 284
mp 6 3291 2406
intro 3292
gen 3293
mp 99 3290 3294
intro 3295
* 75 159
* 8 159
* 20 3298
= 3297 3299
imp 90 3300
all 3301
* 65 1
* 8 51
= 3303 3304
ind 90
* 75 1
= 3307 0
= 1 0
* 8 1
* 20 1
= 3311 76
= 0 3310
mul0 0
law 3314
refl 51
law 3316
subst 3313 51 1 3315 3317
refl 3310
law 3319
subst 3312 1 51 3318 3320
= 0 3311
mul0 8
law 3323
subst 3322 3310 1 3324 3320
subst 3309 3310 3304 3321 3325
mul0 65
law 3327
subst 3308 1 3304 3326 3328
mp 3305 3306 3329
* 214 9
= 3331 0
+ 88 75
* 214 8
+ 3334 214
= 3335 0
+ 89 75
* 108 75
+ 3338 214
= 3339 0
+ 65 8
* 20 3341
+ 75 20
* 108 3343
* 108 0
= 3344 3345
* 20 9
= 0 3347
mulS 8 0
law 3349
refl 3298
law 3351
subst 3348 3298 3341 3350 3352
refl 3342
law 3354
subst 3346 3341 3298 3353 3355
= 0 3344
+ 75 0
* 108 3358
+ 3338 3345
= 3359 3360
* 123 11
* 123 8
+ 3363 227
= 3362 3364
all 3365
spec 80 20 284
spec 3366 65 3367
spec 3361 8 3368
subst 3357 3342 3337 3369 3355
subst 3340 3342 3299 3356 3370
+ 0 214
= 3335 3372
refl 3333
law 3374
subst 3373 88 89 284 3375
subst 3336 3337 3299 3371 3376
mulS 75 0
law 3378
subst 3332 3333 3299 3377 3379
intro 3380
gen 3381
mp 3302 3330 3382
gen 3383
gen 3384
mp 93 3296 3385
intro 3386
* 196 8
= 3388 0
* 0 21
* 8 196
= 3391 0
* 0 20
+ 3393 70
* 8 108
+ 3395 2383
= 3396 0
+ 76 70
+ 2000 2383
= 3399 2002
spec 72 0 284
spec 71 8 3401
refl 3398
law 3403
subst 3400 70 65 3402 3404
+ 0 2383
= 3396 3406
spec 71 20 3401
refl 3394
law 3409
subst 3407 3393 76 3408 3410
subst 3397 3398 83 3405 3411
* 8 109
+ 3395 65
= 3413 3414
spec 80 0 284
spec 79 20 3416
spec 3415 8 3417
subst 3392 3394 83 3412 3418
* 196 0
* 0 196
= 3420 3421
spec 72 21 284
spec 3422 0 3423
subst 3389 3390 83 3419 3424
gen 3425
gen 3426
gen 3427
mp 87 3387 3428
intro 3429
* 20 2779
* 20 159
+ 75 3432
= 3431 3433
imp 78 3434
all 3435
* 8 2
+ 65 3310
= 3437 3438
ind 78
* 20 1007
= 3441 0
= 75 0
+ 65 1
+ 75 1
= 3445 3358
refl 3444
law 3447
subst 3446 1 3310 3325 3448
= 0 3445
add0 65
law 3451
subst 3450 3444 65 3452 3448
subst 3443 3444 3438 3449 3453
= 3441 76
refl 3437
law 3456
subst 3455 2 0 1374 3457
subst 3442 65 3438 3454 3458
mp 3439 3440 3459
* 108 2793
= 3461 0
* 20 12
s 21
* 108 3464
= 3465 0
+ 74 20
* 108 21
+ 3468 108
= 3469 0
+ 77 20
+ 214 2000
+ 3472 108
= 3473 0
+ 76 20
+ 75 3475
+ 2000 108
+ 214 3477
+ 214 0
= 3478 3479
* 108 9
= 0 3481
mulS 20 0
law 3483
refl 3432
law 3485
subst 3482 3432 3475 3484 3486
refl 3476
law 3488
subst 3480 3475 3432 3487 3489
+ 3472 0
+ 214 2002
= 3491 3492
+ 2381 8
+ 3494 0
+ 2381 11
= 3495 3496
all 3497
spec 26 75 284
spec 3498 76 3499
spec 3493 20 3500
subst 3474 3476 3433 3490 3501
= 3469 2450
refl 3467
law 3504
subst 3503 74 77 284 3505
subst 3470 3471 3433 3502 3506
mulS 20 11
law 3508
subst 3466 3467 3433 3507 3509
= 3461 3345
addS 8 0
law 3512
refl 3431
law 3514
subst 3511 2779 12 3513 3515
subst 3462 3463 3433 3510 3516
intro 3517
gen 3518
mp 3436 3460 3519
gen 3520
gen 3521
mp 81 3430 3522
intro 3523
* 159 8
= 3298 3525
imp 71 3526
all 3527
= 51 54
ind 71
= 3310 0
= 0 366
refl 54
law 3533
subst 3532 54 1 990 3534
subst 3531 1 54 3535 3315
mp 3529 3530 3536
= 3347 0
= 3343 0
+ 70 8
* 9 20
= 0 3541
spec 68 0 284
spec 67 8 3543
refl 3525
law 3545
subst 3542 3525 3540 3544 3546
= 3343 45
refl 3341
law 3549
subst 3548 65 70 284 3550
subst 3539 3540 3525 3547 3551
subst 3538 3341 3525 3552 3350
intro 3553
gen 3554
mp 3528 3537 3555
gen 3556
mp 73 3524 3557
intro 3558
* 9 159
+ 3298 159
= 3560 3561
imp 67 3562
all 3563
* 159 1
+ 51 1
= 3565 3566
ind 67
* 9 1
= 3569 0
+ 3310 1
= 0 3571
add0 51
law 3573
refl 3566
law 3575
subst 3572 3566 51 3574 3576
subst 3309 51 3566 3577 3318
mul0 159
law 3579
subst 3570 1 3566 3578 3580
mp 3567 3568 3581
* 142 9
= 3583 0
+ 64 9
* 142 8
+ 3586 142
= 3587 0
+ 66 9
+ 75 8
+ 3590 142
= 3591 0
+ 66 8
s 3593
+ 3590 20
s 3595
= 3596 0
+ 3341 0
s 3598
+ 3343 8
s 3600
= 3601 0
+ 3341 159
+ 3343 9
= 3604 2781
refl 3603
law 3606
subst 3605 3341 3298 3353 3607
= 0 3604
addS 3341 0
law 3610
subst 3609 3603 3599 3611 3607
subst 3602 3603 3561 3608 3612
= 3596 159
+ 3590 0
+ 3358 8
= 3615 3616
+ 214 8
+ 3618 0
+ 3479 8
= 3619 3620
all 3621
spec 32 65 284
spec 3622 0 3623
spec 3617 8 3624
refl 3594
law 3626
subst 3614 3593 3598 3625 3627
subst 3597 3599 3561 3613 3628
addS 66 8
law 3630
subst 3592 3594 3561 3629 3631
= 3587 2785
refl 3585
law 3634
subst 3633 64 66 284 3635
subst 3588 3589 3561 3632 3636
mulS 9 0
law 3638
subst 3584 3585 3561 3637 3639
intro 3640
gen 3641
mp 3564 3582 3642
gen 3643
mp 69 3559 3644
intro 3645
* 57 159
= 3647 159
imp 62 3648
all 3649
* 57 1
= 3651 1
ind 62
mul0 57
law 3654
mp 3652 3653 3655
* 57 9
= 3657 0
+ 356 57
= 3659 0
s 731
+ 356 1
s 3662
= 3663 0
s 61
s 356
= 3666 159
refl 3665
law 3668
subst 3667 61 0 284 3669
= 3663 159
add0 61
law 3672
refl 3661
law 3674
subst 3671 731 61 3673 3675
subst 3664 3665 159 3670 3676
addS 61 1
law 3678
subst 3660 3661 159 3677 3679
mulS 57 0
law 3681
subst 3658 543 159 3680 3682
intro 3683
gen 3684
mp 3650 3656 3685
mp 63 3646 3686
intro 3687
* 8 57
= 3689 0
+ 51 0
+ 3310 8
= 3692 0
= 3692 16
refl 3691
law 3695
subst 3694 51 1 3315 3696
subst 3693 5 0 2406 3697
mulS 0 1
law 3699
subst 3690 3691 0 3698 3700
gen 3701
mp 60 3688 3702
intro 3703
* 1 159
= 3705 1
imp 55 3706
all 3707
* 1 1
= 3709 1
ind 55
mul0 1
law 3712
mp 3710 3711 3713
* 1 9
= 3715 0
+ 366 1
= 3717 0
add0 54
law 3719
subst 3718 54 1 284 3720
mulS 1 0
law 3722
subst 3716 905 1 3721 3723
intro 3724
gen 3725
mp 3708 3714 3726
mp 56 3704 3727
intro 3728
gen 3315
mp 53 3729 3730
intro 3731
= 109 28
= 108 20
imp 3733 3734
= 124 11
imp 3736 936
all 3737
spec 43 20 284
spec 3738 8 3739
spec 3735 0 3740
= 131 0
= 2894 0
spec 17 8 2422
subst 3743 16 11 3744 284
subst 3742 45 11 3745 2937
mp 39 3741 3746
intro 3747
gen 3748
gen 3749
gen 3750
mp 50 3732 3751
intro 3752
+ 20 159
= 3754 2779
imp 3755 40
imp 41 3756
all 3757
= 1007 2
imp 3759 100
ind 41
subst 3282 2 0 1374 284
subst 195 1007 0 3762 2800
intro 3763
mp 3760 3761 3764
= 2889 12
inj 28 11
law 3767
+ 108 9
= 3769 0
subst 3770 2779 12 3513 284
= 0 3769
addS 20 0
law 3773
refl 3754
law 3775
subst 3772 3754 2889 3774 3776
subst 2892 3754 12 3771 3777
mp 3766 3768 3778
mp 39 284 3779
intro 3780
intro 3781
gen 3782
mp 3758 3765 3783
gen 3784
gen 3785
mp 44 3753 3786
intro 3787
+ 108 21
= 3789 0
+ 196 8
= 3791 0
+ 2444 0
+ 2445 0
+ 20 109
= 3794 3795
spec 3073 20 3074
spec 3796 0 3797
= 3791 16
spec 2905 8 2906
refl 22
law 3801
subst 3799 21 2444 3800 3802
subst 3792 3793 34 3798 3803
= 0 3791
+ 196 0
+ 108 28
= 3806 3807
= 3210 3116
all 3809
spec 26 20 284
spec 3810 8 3811
spec 3808 0 3812
subst 3805 22 23 3813 3802
subst 3790 22 34 3804 3814
gen 3815
gen 3816
gen 3817
mp 38 3788 3818
intro 3819
+ 20 16
+ 131 20
= 0 3822
spec 3810 0 3811
spec 3072 8 3824
refl 29
law 3826
subst 3823 29 3821 3825 3827
= 3789 109
refl 23
law 3830
subst 3829 11 16 2810 3831
subst 3790 3821 29 3828 3832
subst 3792 23 29 3833 3813
gen 3834
gen 3835
gen 3836
mp 33 3820 3837
intro 3838
+ 21 159
+ 20 2779
= 3840 3841
imp 24 3842
all 3843
+ 11 1
+ 8 2
= 3845 3846
ind 24
+ 21 1
= 3849 0
= 21 28
= 0 1007
refl 2
law 3853
subst 3852 2 0 1374 3854
refl 11
law 3856
subst 3851 0 2 3855 3857
add0 11
law 3859
subst 3850 11 3846 3858 3860
mp 3847 3848 3861
+ 196 9
= 3863 0
s 22
s 3791
= 3866 0
s 23
s 3789
= 3869 0
+ 20 12
+ 108 3464
= 3872 109
= 0 2793
subst 3874 2779 12 3513 2858
refl 3871
law 3876
subst 3873 12 2779 3875 3877
= 0 3872
addS 20 11
law 3880
subst 3879 3871 3868 3881 3877
subst 3870 3871 3841 3878 3882
= 3866 159
refl 3865
law 3885
subst 3884 22 23 284 3886
subst 3867 3868 3841 3883 3887
addS 21 0
law 3889
subst 3864 3865 3841 3888 3890
intro 3891
gen 3892
mp 3844 3862 3893
gen 3894
gen 3895
mp 27 3839 3896
intro 3897
+ 159 8
= 2779 3899
imp 17 3900
all 3901
= 2 5
ind 17
= 0 1001
refl 5
law 3906
subst 3905 5 0 2406 3907
subst 3280 0 5 3908 1374
mp 3903 3904 3909
= 3464 0
s 16
+ 9 20
= 0 3913
spec 14 0 284
spec 13 8 3915
refl 3899
law 3917
subst 3914 3899 3912 3916 3918
= 3464 159
refl 12
law 3921
subst 3920 11 16 284 3922
subst 3911 3912 3899 3919 3923
subst 2794 12 3899 3924 3513
intro 3925
gen 3926
mp 3902 3910 3927
gen 3928
mp 19 3898 3929
intro 3930
+ 9 159
s 2779
= 3932 3933
imp 13 3934
all 3935
+ 159 1
= 3937 2427
ind 13
+ 9 1
= 3940 0
subst 2743 0 2 3855 2768
add0 159
law 3943
subst 3941 159 2427 3942 3944
mp 3938 3939 3945
+ 142 9
= 3947 0
s 10
s 2795
= 3950 0
s 12
s 3464
= 3953 159
refl 3952
law 3955
subst 3954 12 2779 3875 3956
= 3950 159
refl 3949
law 3959
subst 3958 10 12 284 3960
subst 3951 3952 3933 3957 3961
addS 9 0
law 3963
subst 3948 3949 3933 3962 3964
intro 3965
gen 3966
mp 3936 3946 3967
gen 3968
mp 15 3931 3969
intro 3970
+ 1 159
= 3972 159
imp 6 3973
all 3974
ind 6
mp 623 3976 1015
+ 1 9
= 3978 0
s 5
s 1001
= 3981 159
refl 3980
law 3983
subst 3982 5 0 284 3984
addS 1 0
law 3986
subst 3979 3980 159 3985 3987
intro 3988
gen 3989
mp 3975 3977 3990
mp 7 3971 3991
intro 3992
gen 1374
mp 4 3993 3994"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((((n0 + n1) + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((((n0 + n1) + (Nat.succ 0)) + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → (∃ n3 : Nat, ((n1 + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))))))) :=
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
