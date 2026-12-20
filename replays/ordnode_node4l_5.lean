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
s 2
v n3
v n2
+ 4 5
+ 6 1
v n1
+ 7 8
* 3 9
v n0
+ 10 11
s 3
s 13
s 14
s 15
s 16
s 17
s 18
s 19
s 20
s 21
s 22
s 23
s 24
v n4
* 25 26
+ 27 18
= 12 28
bot
imp 29 30
all 31
imp 32 30
* 2 8
+ 34 11
= 35 7
imp 36 30
all 37
imp 38 30
+ 5 11
* 3 4
= 40 41
imp 42 30
all 43
imp 44 30
+ 5 8
+ 46 1
+ 47 11
+ 26 4
+ 49 1
* 3 50
= 48 51
imp 52 30
all 53
imp 54 30
imp 45 55
imp 39 56
imp 33 57
all 58
all 59
all 60
all 61"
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
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
= 10 20
imp 201 95
all 202
imp 203 95
imp 184 204
all 205
all 206
imp 196 95
imp 208 188
all 209
all 210
= 113 8
= 20 0
+ 113 20
= 214 11
imp 213 215
imp 212 216
all 217
all 218
all 219
all 220
+ 57 0
= 177 222
all 223
* 1 20
+ 225 0
= 8 226
imp 105 227
all 228
all 229
all 230
* 113 20
= 232 65
imp 213 233
imp 212 234
all 235
all 236
all 237
all 238
v n5
* 240 128
= 241 20
* 240 113
= 243 8
* 128 0
+ 245 113
* 240 246
+ 76 8
= 247 248
imp 244 249
imp 242 250
all 251
all 252
all 253
all 254
all 255
all 256
v n6
+ 258 240
= 259 20
+ 128 113
= 261 8
* 258 0
+ 263 128
* 240 0
+ 265 113
+ 264 266
= 267 248
imp 262 268
imp 260 269
all 270
all 271
all 272
all 273
all 274
all 275
all 276
s 57
s 278
+ 261 57
* 279 280
s 281
+ 282 0
+ 21 57
= 283 284
imp 285 95
all 286
imp 287 95
imp 288 95
+ 240 128
+ 290 57
* 279 291
s 292
+ 293 0
= 294 8
imp 295 95
all 296
imp 297 95
imp 298 95
= 11 292
imp 300 95
all 301
imp 302 95
imp 299 303
+ 11 57
+ 214 57
* 279 306
hyp
spec 210 307 308
spec 304 305 309
s 279
s 311
s 312
s 313
s 314
s 315
s 316
s 317
s 318
s 319
s 320
s 321
s 322
* 323 128
+ 324 316
* 325 313
* 306 314
+ 326 327
* 279 113
s 323
s 330
s 331
s 332
s 333
* 329 334
+ 328 335
s 334
s 337
s 338
s 339
s 340
s 341
s 342
s 343
s 344
s 345
s 346
* 284 347
+ 336 348
s 349
+ 350 0
= 351 349
imp 352 95
all 353
imp 354 95
* 323 113
+ 356 316
* 357 313
* 284 314
+ 358 359
* 279 20
* 361 334
+ 360 362
* 305 347
+ 363 364
spec 173 365 308
+ 306 8
* 279 367
* 368 313
* 278 8
* 370 314
+ 369 371
* 20 334
+ 372 373
* 282 347
+ 374 375
+ 376 0
= 377 349
imp 378 95
all 379
imp 380 95
= 351 376
imp 382 95
all 383
imp 384 95
* 323 240
+ 386 316
* 387 313
* 280 314
+ 388 389
* 279 128
* 391 334
+ 390 392
* 306 347
+ 393 394
s 395
+ 396 0
+ 280 20
* 279 398
* 399 313
* 278 20
* 401 314
+ 400 402
* 113 334
+ 403 404
* 293 347
+ 405 406
= 397 407
imp 408 95
all 409
imp 410 95
+ 407 0
= 412 8
imp 413 95
all 414
imp 415 95
= 397 8
imp 417 95
all 418
imp 419 95
imp 416 420
imp 411 421
* 323 258
+ 423 316
* 424 313
* 291 314
+ 425 426
* 279 240
* 428 334
+ 427 429
* 280 347
+ 430 431
s 432
+ 433 0
= 434 20
imp 435 95
all 436
imp 437 95
= 434 8
imp 439 95
all 440
imp 441 95
imp 109 442
imp 438 443
all 444
+ 284 0
* 279 446
* 447 313
* 278 0
* 449 314
+ 448 450
* 8 334
+ 451 452
s 307
* 454 347
+ 453 455
s 365
spec 126 457 308
spec 445 456 458
spec 422 365 459
s 347
s 461
s 462
s 463
s 464
s 465
s 466
s 467
s 468
s 469
s 470
s 471
s 472
s 473
s 474
s 475
s 476
s 477
s 478
s 479
* 472 20
+ 480 481
+ 457 482
= 483 456
spec 383 482 308
* 472 113
+ 480 486
+ 350 487
= 488 0
* 347 0
* 467 8
s 480
s 492
s 493
s 494
s 495
s 496
s 497
s 498
s 499
s 500
s 501
s 502
s 503
s 504
s 505
s 506
s 507
s 508
s 509
s 510
s 511
s 512
s 513
s 514
s 515
s 516
s 517
s 518
s 519
s 520
s 521
s 522
s 523
s 524
s 525
s 526
s 527
s 528
s 529
s 530
s 531
s 532
s 533
s 534
s 535
s 536
s 537
s 538
s 539
s 540
s 541
s 542
s 543
s 544
s 545
s 546
s 547
s 548
s 549
s 550
s 551
s 552
* 553 20
* 535 113
s 553
s 556
s 557
s 558
s 559
s 560
s 561
s 562
s 563
s 564
s 565
s 566
s 567
s 568
s 569
s 570
s 571
s 572
s 573
s 574
s 575
s 576
s 577
s 578
s 579
s 580
s 581
s 582
s 583
s 584
s 585
s 586
+ 555 587
+ 554 588
+ 491 589
+ 490 590
= 0 376
= 376 0
* 331 20
* 1 113
+ 595 331
+ 594 596
+ 491 597
+ 490 598
* 1 8
* 535 20
+ 555 569
+ 601 602
+ 600 603
+ 54 604
+ 599 605
+ 598 604
= 607 590
+ 347 1
= 609 347
* 467 20
* 331 113
* 1 128
+ 613 331
+ 612 614
+ 611 615
* 535 128
+ 617 569
+ 555 618
+ 225 619
+ 616 620
* 553 113
+ 617 587
+ 622 623
+ 611 624
= 621 625
+ 490 616
+ 54 620
+ 627 628
+ 490 625
= 629 630
imp 626 631
imp 610 632
* 467 113
* 331 128
* 1 240
+ 636 331
+ 635 637
+ 634 638
* 535 240
+ 640 569
+ 617 641
+ 595 642
+ 639 643
= 644 8
+ 490 639
+ 54 643
+ 646 647
+ 490 8
= 648 649
imp 645 650
imp 610 651
all 652
= 609 20
* 467 128
* 331 240
* 1 258
+ 657 331
+ 656 658
+ 655 659
* 535 258
+ 661 569
+ 640 662
+ 613 663
+ 660 664
= 665 8
+ 490 660
+ 54 664
+ 667 668
= 669 248
imp 666 670
imp 654 671
all 672
all 673
* 467 240
* 331 258
v n7
* 1 677
+ 678 331
+ 676 679
+ 675 680
+ 681 113
= 682 8
+ 490 681
+ 54 113
+ 684 685
= 686 248
imp 683 687
imp 654 688
all 689
all 690
all 691
+ 490 128
+ 693 685
= 694 248
imp 262 695
imp 654 696
all 697
all 698
all 699
all 700
+ 347 240
= 702 20
+ 693 266
= 704 248
imp 262 705
imp 703 706
all 707
all 708
all 709
all 710
all 711
spec 276 347 308
spec 712 1 713
spec 701 598 714
spec 692 604 715
spec 674 347 716
spec 653 590 717
spec 633 0 718
spec 3 347 308
mp 610 719 720
+ 597 603
= 722 589
+ 467 1
= 724 467
+ 615 619
= 726 624
* 467 0
+ 728 615
+ 54 619
+ 729 730
+ 728 624
= 731 732
imp 727 733
imp 725 734
+ 638 642
= 736 8
+ 728 638
+ 54 642
+ 738 739
+ 728 8
= 740 741
imp 737 742
imp 725 743
all 744
= 724 20
+ 659 663
= 747 8
+ 728 659
+ 54 663
+ 749 750
= 751 248
imp 748 752
imp 746 753
all 754
all 755
+ 680 113
= 757 8
+ 728 680
+ 759 685
= 760 248
imp 758 761
imp 746 762
all 763
all 764
all 765
+ 728 128
+ 767 685
= 768 248
imp 262 769
imp 746 770
all 771
all 772
all 773
all 774
+ 467 240
= 776 20
+ 767 266
= 778 248
imp 262 779
imp 777 780
all 781
all 782
all 783
all 784
all 785
spec 276 467 308
spec 786 1 787
spec 775 597 788
spec 766 603 789
spec 756 467 790
spec 745 589 791
spec 735 8 792
spec 3 467 308
mp 725 793 794
+ 596 602
= 796 588
+ 331 535
= 798 553
+ 614 618
= 800 623
* 331 0
+ 802 614
* 535 0
+ 804 618
+ 803 805
* 553 0
+ 807 623
= 806 808
imp 801 809
imp 799 810
+ 637 641
= 812 8
+ 802 637
+ 804 641
+ 814 815
+ 807 8
= 816 817
imp 813 818
imp 799 819
all 820
= 798 20
+ 658 662
= 823 8
+ 802 658
+ 804 662
+ 825 826
= 827 248
imp 824 828
imp 822 829
all 830
all 831
+ 679 113
= 833 8
+ 802 679
+ 804 113
+ 835 836
= 837 248
imp 834 838
imp 822 839
all 840
all 841
all 842
+ 802 128
+ 844 836
= 845 248
imp 262 846
imp 822 847
all 848
all 849
all 850
all 851
+ 331 240
= 853 20
+ 844 266
= 855 248
imp 262 856
imp 854 857
all 858
all 859
all 860
all 861
all 862
spec 276 331 308
spec 863 535 864
spec 852 596 865
spec 843 602 866
spec 832 553 867
spec 821 588 868
spec 811 20 869
= 798 0
+ 535 331
= 872 0
+ 535 330
s 874
= 875 177
= 874 0
+ 535 323
s 878
= 879 177
= 878 0
+ 535 322
s 882
= 883 177
= 882 0
+ 535 321
s 886
= 887 177
= 886 0
+ 535 320
s 890
= 891 177
= 890 0
+ 535 319
s 894
= 895 177
= 894 0
+ 535 318
s 898
= 899 177
= 898 0
+ 535 317
s 902
= 903 177
= 902 0
+ 535 316
s 906
= 907 177
= 906 0
+ 535 315
s 910
= 911 177
= 910 0
+ 535 314
s 914
= 915 177
= 914 0
+ 535 313
s 918
= 919 177
= 918 0
+ 535 312
s 922
= 923 177
= 922 0
+ 535 311
s 926
= 927 177
= 926 0
+ 535 279
s 930
= 931 177
= 930 0
+ 535 278
s 934
= 935 177
= 934 0
+ 535 57
s 938
= 939 177
= 938 0
+ 535 1
s 942
= 943 177
spec 3 535 308
refl 943
law 946
subst 944 942 535 945 947
addS 535 1
law 949
subst 941 943 536 948 950
refl 939
law 952
subst 940 938 536 951 953
addS 535 57
law 955
subst 937 939 537 954 956
refl 935
law 958
subst 936 934 537 957 959
addS 535 278
law 961
subst 933 935 538 960 962
refl 931
law 964
subst 932 930 538 963 965
addS 535 279
law 967
subst 929 931 539 966 968
refl 927
law 970
subst 928 926 539 969 971
addS 535 311
law 973
subst 925 927 540 972 974
refl 923
law 976
subst 924 922 540 975 977
addS 535 312
law 979
subst 921 923 541 978 980
refl 919
law 982
subst 920 918 541 981 983
addS 535 313
law 985
subst 917 919 542 984 986
refl 915
law 988
subst 916 914 542 987 989
addS 535 314
law 991
subst 913 915 543 990 992
refl 911
law 994
subst 912 910 543 993 995
addS 535 315
law 997
subst 909 911 544 996 998
refl 907
law 1000
subst 908 906 544 999 1001
addS 535 316
law 1003
subst 905 907 545 1002 1004
refl 903
law 1006
subst 904 902 545 1005 1007
addS 535 317
law 1009
subst 901 903 546 1008 1010
refl 899
law 1012
subst 900 898 546 1011 1013
addS 535 318
law 1015
subst 897 899 547 1014 1016
refl 895
law 1018
subst 896 894 547 1017 1019
addS 535 319
law 1021
subst 893 895 548 1020 1022
refl 891
law 1024
subst 892 890 548 1023 1025
addS 535 320
law 1027
subst 889 891 549 1026 1028
refl 887
law 1030
subst 888 886 549 1029 1031
addS 535 321
law 1033
subst 885 887 550 1032 1034
refl 883
law 1036
subst 884 882 550 1035 1037
addS 535 322
law 1039
subst 881 883 551 1038 1040
refl 879
law 1042
subst 880 878 551 1041 1043
addS 535 323
law 1045
subst 877 879 552 1044 1046
refl 875
law 1048
subst 876 874 552 1047 1049
addS 535 330
law 1051
subst 873 875 553 1050 1052
+ 331 0
+ 0 331
= 1054 1055
spec 18 331 308
spec 1056 535 1057
subst 871 872 553 1053 1058
mp 799 870 1059
+ 331 569
= 1061 587
+ 1 535
= 1063 535
+ 54 331
+ 804 569
+ 1065 1066
+ 804 587
= 1067 1068
imp 1062 1069
imp 1064 1070
= 1061 8
+ 804 8
= 1067 1073
imp 1072 1074
imp 1064 1075
all 1076
= 1063 20
= 1067 248
imp 1072 1079
imp 1078 1080
all 1081
all 1082
+ 331 113
= 1084 8
+ 1065 836
= 1086 248
imp 1085 1087
imp 1078 1088
all 1089
all 1090
all 1091
+ 54 128
+ 1093 836
= 1094 248
imp 262 1095
imp 1078 1096
all 1097
all 1098
all 1099
all 1100
+ 1 240
= 1102 20
+ 1093 266
= 1104 248
imp 262 1105
imp 1103 1106
all 1107
all 1108
all 1109
all 1110
all 1111
spec 276 1 308
spec 1112 535 1113
spec 1101 331 1114
spec 1092 569 1115
spec 1083 535 1116
spec 1077 587 1117
spec 1071 113 1118
spec 6 535 308
mp 1064 1119 1120
= 1061 0
+ 569 331
= 1123 0
+ 569 330
s 1125
= 1126 177
= 1125 0
+ 569 323
s 1129
= 1130 177
= 1129 0
+ 569 322
s 1133
= 1134 177
= 1133 0
+ 569 321
s 1137
= 1138 177
= 1137 0
+ 569 320
s 1141
= 1142 177
= 1141 0
+ 569 319
s 1145
= 1146 177
= 1145 0
+ 569 318
s 1149
= 1150 177
= 1149 0
+ 569 317
s 1153
= 1154 177
= 1153 0
+ 569 316
s 1157
= 1158 177
= 1157 0
+ 569 315
s 1161
= 1162 177
= 1161 0
+ 569 314
s 1165
= 1166 177
= 1165 0
+ 569 313
s 1169
= 1170 177
= 1169 0
+ 569 312
s 1173
= 1174 177
= 1173 0
+ 569 311
s 1177
= 1178 177
= 1177 0
+ 569 279
s 1181
= 1182 177
= 1181 0
+ 569 278
s 1185
= 1186 177
= 1185 0
+ 569 57
s 1189
= 1190 177
= 1189 0
+ 569 1
s 1193
= 1194 177
spec 3 569 308
refl 1194
law 1197
subst 1195 1193 569 1196 1198
addS 569 1
law 1200
subst 1192 1194 570 1199 1201
refl 1190
law 1203
subst 1191 1189 570 1202 1204
addS 569 57
law 1206
subst 1188 1190 571 1205 1207
refl 1186
law 1209
subst 1187 1185 571 1208 1210
addS 569 278
law 1212
subst 1184 1186 572 1211 1213
refl 1182
law 1215
subst 1183 1181 572 1214 1216
addS 569 279
law 1218
subst 1180 1182 573 1217 1219
refl 1178
law 1221
subst 1179 1177 573 1220 1222
addS 569 311
law 1224
subst 1176 1178 574 1223 1225
refl 1174
law 1227
subst 1175 1173 574 1226 1228
addS 569 312
law 1230
subst 1172 1174 575 1229 1231
refl 1170
law 1233
subst 1171 1169 575 1232 1234
addS 569 313
law 1236
subst 1168 1170 576 1235 1237
refl 1166
law 1239
subst 1167 1165 576 1238 1240
addS 569 314
law 1242
subst 1164 1166 577 1241 1243
refl 1162
law 1245
subst 1163 1161 577 1244 1246
addS 569 315
law 1248
subst 1160 1162 578 1247 1249
refl 1158
law 1251
subst 1159 1157 578 1250 1252
addS 569 316
law 1254
subst 1156 1158 579 1253 1255
refl 1154
law 1257
subst 1155 1153 579 1256 1258
addS 569 317
law 1260
subst 1152 1154 580 1259 1261
refl 1150
law 1263
subst 1151 1149 580 1262 1264
addS 569 318
law 1266
subst 1148 1150 581 1265 1267
refl 1146
law 1269
subst 1147 1145 581 1268 1270
addS 569 319
law 1272
subst 1144 1146 582 1271 1273
refl 1142
law 1275
subst 1143 1141 582 1274 1276
addS 569 320
law 1278
subst 1140 1142 583 1277 1279
refl 1138
law 1281
subst 1139 1137 583 1280 1282
addS 569 321
law 1284
subst 1136 1138 584 1283 1285
refl 1134
law 1287
subst 1135 1133 584 1286 1288
addS 569 322
law 1290
subst 1132 1134 585 1289 1291
refl 1130
law 1293
subst 1131 1129 585 1292 1294
addS 569 323
law 1296
subst 1128 1130 586 1295 1297
refl 1126
law 1299
subst 1127 1125 586 1298 1300
addS 569 330
law 1302
subst 1124 1126 587 1301 1303
spec 1056 569 1057
subst 1122 1123 587 1304 1305
mp 1062 1121 1306
mp 797 1060 1307
mp 723 795 1308
mp 608 721 1309
= 455 605
= 453 599
* 347 8
+ 1313 616
= 374 1314
= 375 0
+ 1314 0
= 376 1317
imp 1316 1318
imp 1315 1319
= 405 8
= 406 0
= 407 11
imp 1322 1323
imp 1321 1324
all 1325
+ 291 113
* 279 1327
* 1328 313
* 278 113
* 1330 314
+ 1329 1331
* 128 334
+ 1332 1333
= 1334 8
+ 1334 20
= 1336 11
imp 213 1337
imp 1335 1338
all 1339
all 1340
spec 220 453 308
spec 1341 455 1342
spec 1326 599 1343
spec 1320 605 1344
= 374 0
* 331 8
+ 1347 597
+ 490 1348
* 334 8
+ 595 1
+ 225 1351
+ 1350 1352
+ 54 1353
+ 1349 1354
+ 1348 1353
= 1356 598
+ 594 615
* 334 20
+ 613 1
+ 595 1360
+ 1359 1361
+ 1358 1362
= 1363 616
+ 490 1358
+ 54 1362
+ 1365 1366
= 1367 627
imp 1364 1368
imp 610 1369
+ 612 638
* 334 113
+ 636 1
+ 613 1373
+ 1372 1374
+ 1371 1375
= 1376 8
+ 490 1371
+ 54 1375
+ 1378 1379
= 1380 649
imp 1377 1381
imp 610 1382
all 1383
+ 635 659
* 334 128
+ 657 1
+ 636 1387
+ 1386 1388
+ 1385 1389
= 1390 8
+ 490 1385
+ 54 1389
+ 1392 1393
= 1394 248
imp 1391 1395
imp 654 1396
all 1397
all 1398
+ 656 680
+ 1400 113
= 1401 8
+ 490 1400
+ 1403 685
= 1404 248
imp 1402 1405
imp 654 1406
all 1407
all 1408
all 1409
spec 701 1348 714
spec 1410 1353 1411
spec 1399 347 1412
spec 1384 598 1413
spec 1370 0 1414
mp 610 1415 720
+ 597 1352
= 1417 597
+ 331 334
= 1419 467
+ 615 1361
= 1421 615
+ 802 615
* 334 0
+ 1424 1361
+ 1423 1425
= 1426 729
imp 1422 1427
imp 1420 1428
+ 638 1374
= 1430 8
+ 802 638
+ 1424 1374
+ 1432 1433
= 1434 741
imp 1431 1435
imp 1420 1436
all 1437
= 1419 20
+ 659 1388
= 1440 8
+ 802 659
+ 1424 1388
+ 1442 1443
= 1444 248
imp 1441 1445
imp 1439 1446
all 1447
all 1448
+ 802 680
+ 1424 113
+ 1450 1451
= 1452 248
imp 758 1453
imp 1439 1454
all 1455
all 1456
all 1457
+ 844 1451
= 1459 248
imp 262 1460
imp 1439 1461
all 1462
all 1463
all 1464
all 1465
spec 863 334 864
spec 1466 597 1467
spec 1458 1352 1468
spec 1449 467 1469
spec 1438 597 1470
spec 1429 8 1471
= 1419 0
+ 334 331
= 1474 0
+ 334 330
s 1476
= 1477 177
= 1476 0
+ 334 323
s 1480
= 1481 177
= 1480 0
+ 334 322
s 1484
= 1485 177
= 1484 0
+ 334 321
s 1488
= 1489 177
= 1488 0
+ 334 320
s 1492
= 1493 177
= 1492 0
+ 334 319
s 1496
= 1497 177
= 1496 0
+ 334 318
s 1500
= 1501 177
= 1500 0
+ 334 317
s 1504
= 1505 177
= 1504 0
+ 334 316
s 1508
= 1509 177
= 1508 0
+ 334 315
s 1512
= 1513 177
= 1512 0
+ 334 314
s 1516
= 1517 177
= 1516 0
+ 334 313
s 1520
= 1521 177
= 1520 0
+ 334 312
s 1524
= 1525 177
= 1524 0
+ 334 311
s 1528
= 1529 177
= 1528 0
+ 334 279
s 1532
= 1533 177
= 1532 0
+ 334 278
s 1536
= 1537 177
= 1536 0
+ 334 57
s 1540
= 1541 177
= 1540 0
+ 334 1
s 1544
= 1545 177
spec 3 334 308
refl 1545
law 1548
subst 1546 1544 334 1547 1549
addS 334 1
law 1551
subst 1543 1545 337 1550 1552
refl 1541
law 1554
subst 1542 1540 337 1553 1555
addS 334 57
law 1557
subst 1539 1541 338 1556 1558
refl 1537
law 1560
subst 1538 1536 338 1559 1561
addS 334 278
law 1563
subst 1535 1537 339 1562 1564
refl 1533
law 1566
subst 1534 1532 339 1565 1567
addS 334 279
law 1569
subst 1531 1533 340 1568 1570
refl 1529
law 1572
subst 1530 1528 340 1571 1573
addS 334 311
law 1575
subst 1527 1529 341 1574 1576
refl 1525
law 1578
subst 1526 1524 341 1577 1579
addS 334 312
law 1581
subst 1523 1525 342 1580 1582
refl 1521
law 1584
subst 1522 1520 342 1583 1585
addS 334 313
law 1587
subst 1519 1521 343 1586 1588
refl 1517
law 1590
subst 1518 1516 343 1589 1591
addS 334 314
law 1593
subst 1515 1517 344 1592 1594
refl 1513
law 1596
subst 1514 1512 344 1595 1597
addS 334 315
law 1599
subst 1511 1513 345 1598 1600
refl 1509
law 1602
subst 1510 1508 345 1601 1603
addS 334 316
law 1605
subst 1507 1509 346 1604 1606
refl 1505
law 1608
subst 1506 1504 346 1607 1609
addS 334 317
law 1611
subst 1503 1505 347 1610 1612
refl 1501
law 1614
subst 1502 1500 347 1613 1615
addS 334 318
law 1617
subst 1499 1501 461 1616 1618
refl 1497
law 1620
subst 1498 1496 461 1619 1621
addS 334 319
law 1623
subst 1495 1497 462 1622 1624
refl 1493
law 1626
subst 1494 1492 462 1625 1627
addS 334 320
law 1629
subst 1491 1493 463 1628 1630
refl 1489
law 1632
subst 1490 1488 463 1631 1633
addS 334 321
law 1635
subst 1487 1489 464 1634 1636
refl 1485
law 1638
subst 1486 1484 464 1637 1639
addS 334 322
law 1641
subst 1483 1485 465 1640 1642
refl 1481
law 1644
subst 1482 1480 465 1643 1645
addS 334 323
law 1647
subst 1479 1481 466 1646 1648
refl 1477
law 1650
subst 1478 1476 466 1649 1651
addS 334 330
law 1653
subst 1475 1477 467 1652 1654
spec 1056 334 1057
subst 1473 1474 467 1655 1656
mp 1420 1472 1657
+ 596 1351
= 1659 596
+ 331 1
= 1661 331
+ 614 1360
= 1663 614
+ 54 1360
+ 803 1665
= 1666 803
imp 1664 1667
imp 1662 1668
+ 637 1373
= 1670 8
+ 54 1373
+ 814 1672
+ 802 8
= 1673 1674
imp 1671 1675
imp 1662 1676
all 1677
= 1661 20
+ 658 1387
= 1680 8
+ 54 1387
+ 825 1682
= 1683 248
imp 1681 1684
imp 1679 1685
all 1686
all 1687
+ 835 685
= 1689 248
imp 834 1690
imp 1679 1691
all 1692
all 1693
all 1694
+ 844 685
= 1696 248
imp 262 1697
imp 1679 1698
all 1699
all 1700
all 1701
all 1702
spec 863 1 864
spec 1703 596 1704
spec 1695 1351 1705
spec 1688 331 1706
spec 1678 596 1707
spec 1669 20 1708
spec 3 331 308
mp 1662 1709 1710
+ 1 1
= 1712 1
+ 54 1
+ 1065 1714
= 1715 1065
imp 1662 1716
imp 1713 1717
= 1661 8
+ 54 8
= 1715 1720
imp 1719 1721
imp 1713 1722
all 1723
= 1712 20
= 1715 248
imp 1719 1726
imp 1725 1727
all 1728
all 1729
+ 1065 685
= 1731 248
imp 1085 1732
imp 1725 1733
all 1734
all 1735
all 1736
+ 1093 685
= 1738 248
imp 262 1739
imp 1725 1740
all 1741
all 1742
all 1743
all 1744
spec 1112 1 1113
spec 1745 331 1746
spec 1737 1 1747
spec 1730 1 1748
spec 1724 331 1749
spec 1718 113 1750
spec 3 1 308
mp 1713 1751 1752
mp 1662 1753 1710
mp 1660 1711 1754
mp 1418 1658 1755
mp 1357 1416 1756
= 452 1354
= 451 1349
+ 1313 1358
= 372 1760
= 373 0
+ 1760 0
= 374 1763
imp 1762 1764
imp 1761 1765
= 403 8
= 404 0
= 405 11
imp 1768 1769
imp 1767 1770
all 1771
= 1332 8
+ 1332 20
= 1774 11
imp 213 1775
imp 1773 1776
all 1777
all 1778
spec 220 451 308
spec 1779 452 1780
spec 1772 1349 1781
spec 1766 1354 1782
= 372 0
+ 802 1348
* 321 0
+ 600 1352
+ 1786 1787
+ 1785 1788
+ 1348 1787
= 1790 1348
+ 331 321
= 1792 347
+ 225 1361
+ 1358 1794
= 1795 1358
+ 802 1358
+ 1786 1794
+ 1797 1798
= 1799 1365
imp 1796 1800
imp 1793 1801
+ 595 1374
+ 1371 1803
= 1804 8
+ 802 1371
+ 1786 1803
+ 1806 1807
= 1808 649
imp 1805 1809
imp 1793 1810
all 1811
= 1792 20
+ 613 1388
+ 1385 1814
= 1815 8
+ 802 1385
+ 1786 1814
+ 1817 1818
= 1819 248
imp 1816 1820
imp 1813 1821
all 1822
all 1823
+ 802 1400
+ 1786 113
+ 1825 1826
= 1827 248
imp 1402 1828
imp 1813 1829
all 1830
all 1831
all 1832
+ 844 1826
= 1834 248
imp 262 1835
imp 1813 1836
all 1837
all 1838
all 1839
all 1840
spec 863 321 864
spec 1841 1348 1842
spec 1833 1787 1843
spec 1824 347 1844
spec 1812 1348 1845
spec 1802 0 1846
= 1792 0
+ 331 320
s 1849
= 1850 177
= 1849 0
+ 331 319
s 1853
= 1854 177
= 1853 0
+ 331 318
s 1857
= 1858 177
= 1857 0
+ 331 317
s 1861
= 1862 177
= 1861 0
+ 331 316
s 1865
= 1866 177
= 1865 0
+ 331 315
s 1869
= 1870 177
= 1869 0
+ 331 314
s 1873
= 1874 177
= 1873 0
+ 331 313
s 1877
= 1878 177
= 1877 0
+ 331 312
s 1881
= 1882 177
= 1881 0
+ 331 311
s 1885
= 1886 177
= 1885 0
+ 331 279
s 1889
= 1890 177
= 1889 0
+ 331 278
s 1893
= 1894 177
= 1893 0
+ 331 57
s 1897
= 1898 177
= 1897 0
s 1661
= 1901 177
refl 1901
law 1903
subst 1902 1661 331 1710 1904
addS 331 1
law 1906
subst 1900 1901 332 1905 1907
refl 1898
law 1909
subst 1899 1897 332 1908 1910
addS 331 57
law 1912
subst 1896 1898 333 1911 1913
refl 1894
law 1915
subst 1895 1893 333 1914 1916
addS 331 278
law 1918
subst 1892 1894 334 1917 1919
refl 1890
law 1921
subst 1891 1889 334 1920 1922
addS 331 279
law 1924
subst 1888 1890 337 1923 1925
refl 1886
law 1927
subst 1887 1885 337 1926 1928
addS 331 311
law 1930
subst 1884 1886 338 1929 1931
refl 1882
law 1933
subst 1883 1881 338 1932 1934
addS 331 312
law 1936
subst 1880 1882 339 1935 1937
refl 1878
law 1939
subst 1879 1877 339 1938 1940
addS 331 313
law 1942
subst 1876 1878 340 1941 1943
refl 1874
law 1945
subst 1875 1873 340 1944 1946
addS 331 314
law 1948
subst 1872 1874 341 1947 1949
refl 1870
law 1951
subst 1871 1869 341 1950 1952
addS 331 315
law 1954
subst 1868 1870 342 1953 1955
refl 1866
law 1957
subst 1867 1865 342 1956 1958
addS 331 316
law 1960
subst 1864 1866 343 1959 1961
refl 1862
law 1963
subst 1863 1861 343 1962 1964
addS 331 317
law 1966
subst 1860 1862 344 1965 1967
refl 1858
law 1969
subst 1859 1857 344 1968 1970
addS 331 318
law 1972
subst 1856 1858 345 1971 1973
refl 1854
law 1975
subst 1855 1853 345 1974 1976
addS 331 319
law 1978
subst 1852 1854 346 1977 1979
refl 1850
law 1981
subst 1851 1849 346 1980 1982
addS 331 320
law 1984
subst 1848 1850 347 1983 1985
mp 1793 1847 1986
+ 54 1361
+ 1423 1988
= 1989 1423
imp 1422 1990
imp 1662 1991
+ 54 1374
+ 1432 1993
= 1994 1674
imp 1431 1995
imp 1662 1996
all 1997
+ 54 1388
+ 1442 1999
= 2000 248
imp 1441 2001
imp 1679 2002
all 2003
all 2004
+ 1450 685
= 2006 248
imp 758 2007
imp 1679 2008
all 2009
all 2010
all 2011
spec 1703 597 1704
spec 2012 1352 2013
spec 2005 331 2014
spec 1998 597 2015
spec 1992 8 2016
mp 1662 2017 1710
mp 1418 2018 1755
mp 1791 1987 2019
= 450 1788
= 448 1785
+ 1347 1358
= 369 2023
= 371 0
+ 2023 0
= 372 2026
imp 2025 2027
imp 2024 2028
= 400 8
= 402 0
= 403 11
imp 2031 2032
imp 2030 2033
all 2034
= 1329 8
+ 1329 20
= 2037 11
imp 213 2038
imp 2036 2039
all 2040
all 2041
spec 220 448 308
spec 2042 450 2043
spec 2035 1785 2044
spec 2029 1788 2045
= 369 0
* 313 447
* 313 368
= 2049 0
* 279 0
* 279 8
+ 595 279
+ 361 2053
+ 2052 2054
+ 2051 2055
* 313 2056
* 313 2055
= 2058 1348
* 313 279
= 2060 331
+ 613 279
+ 329 2062
+ 361 2063
* 313 2064
= 2065 1358
+ 2051 2064
* 313 2067
= 2068 1797
imp 2066 2069
imp 2061 2070
+ 636 279
+ 391 2072
+ 329 2073
* 313 2074
= 2075 8
+ 2051 2074
* 313 2077
= 2078 1674
imp 2076 2079
imp 2061 2080
all 2081
= 2060 20
+ 657 279
+ 428 2084
+ 391 2085
* 313 2086
= 2087 8
+ 2051 2086
* 313 2089
= 2090 248
imp 2088 2091
imp 2083 2092
all 2093
all 2094
* 313 113
= 2096 8
+ 2051 113
* 313 2098
= 2099 248
imp 2097 2100
imp 2083 2101
all 2102
all 2103
all 2104
* 313 128
= 2106 20
* 313 246
= 2108 248
imp 2097 2109
imp 2107 2110
all 2111
all 2112
all 2113
all 2114
spec 256 313 308
spec 2115 279 2116
spec 2105 2055 2117
spec 2095 331 2118
spec 2082 1348 2119
spec 2071 0 2120
= 2060 0
* 313 278
+ 2123 313
= 2124 0
+ 319 313
= 2126 0
+ 319 312
s 2128
= 2129 177
= 2128 0
+ 319 311
s 2132
= 2133 177
= 2132 0
+ 319 279
s 2136
= 2137 177
= 2136 0
+ 319 278
s 2140
= 2141 177
= 2140 0
+ 319 57
s 2144
= 2145 177
= 2144 0
+ 319 1
s 2148
= 2149 177
spec 3 319 308
refl 2149
law 2152
subst 2150 2148 319 2151 2153
addS 319 1
law 2155
subst 2147 2149 320 2154 2156
refl 2145
law 2158
subst 2146 2144 320 2157 2159
addS 319 57
law 2161
subst 2143 2145 321 2160 2162
refl 2141
law 2164
subst 2142 2140 321 2163 2165
addS 319 278
law 2167
subst 2139 2141 322 2166 2168
refl 2137
law 2170
subst 2138 2136 322 2169 2171
addS 319 279
law 2173
subst 2135 2137 323 2172 2174
refl 2133
law 2176
subst 2134 2132 323 2175 2177
addS 319 311
law 2179
subst 2131 2133 330 2178 2180
refl 2129
law 2182
subst 2130 2128 330 2181 2183
addS 319 312
law 2185
subst 2127 2129 331 2184 2186
= 313 313
= 2123 319
= 313 0
+ 319 0
= 2124 2191
imp 2190 2192
imp 2189 2193
= 2123 8
= 2124 11
imp 2190 2196
imp 2195 2197
all 2198
+ 2123 20
= 2200 11
imp 213 2201
imp 2195 2202
all 2203
all 2204
spec 220 2123 308
spec 2205 313 2206
spec 2199 319 2207
spec 2194 313 2208
= 2123 0
* 313 57
+ 2211 313
= 2212 0
+ 313 313
= 2214 0
+ 313 312
s 2216
= 2217 177
= 2216 0
+ 313 311
s 2220
= 2221 177
= 2220 0
+ 313 279
s 2224
= 2225 177
= 2224 0
+ 313 278
s 2228
= 2229 177
= 2228 0
+ 313 57
s 2232
= 2233 177
= 2232 0
+ 313 1
s 2236
= 2237 177
spec 3 313 308
refl 2237
law 2240
subst 2238 2236 313 2239 2241
addS 313 1
law 2243
subst 2235 2237 314 2242 2244
refl 2233
law 2246
subst 2234 2232 314 2245 2247
addS 313 57
law 2249
subst 2231 2233 315 2248 2250
refl 2229
law 2252
subst 2230 2228 315 2251 2253
addS 313 278
law 2255
subst 2227 2229 316 2254 2256
refl 2225
law 2258
subst 2226 2224 316 2257 2259
addS 313 279
law 2261
subst 2223 2225 317 2260 2262
refl 2221
law 2264
subst 2222 2220 317 2263 2265
addS 313 311
law 2267
subst 2219 2221 318 2266 2268
refl 2217
law 2270
subst 2218 2216 318 2269 2271
addS 313 312
law 2273
subst 2215 2217 319 2272 2274
= 2211 313
+ 313 0
= 2212 2277
imp 2190 2278
imp 2276 2279
= 2211 8
= 2212 11
imp 2190 2282
imp 2281 2283
all 2284
+ 2211 20
= 2286 11
imp 213 2287
imp 2281 2288
all 2289
all 2290
spec 220 2211 308
spec 2291 313 2292
spec 2285 313 2293
spec 2280 313 2294
spec 59 313 308
mp 2276 2295 2296
refl 313
law 2298
mp 2188 2297 2299
subst 2213 2214 319 2275 2300
mulS 313 57
law 2302
subst 2210 2212 319 2301 2303
mp 2189 2209 2304
mp 2188 2305 2299
subst 2125 2126 331 2187 2306
mulS 313 278
law 2308
subst 2122 2124 331 2307 2309
mp 2061 2121 2310
* 313 2054
= 2312 597
* 313 2063
= 2314 615
+ 2051 2063
* 313 2316
= 2317 1423
imp 2315 2318
imp 2061 2319
* 313 2073
= 2321 8
+ 2051 2073
* 313 2323
= 2324 1674
imp 2322 2325
imp 2061 2326
all 2327
* 313 2085
= 2329 8
+ 2051 2085
* 313 2331
= 2332 248
imp 2330 2333
imp 2083 2334
all 2335
all 2336
spec 2105 2054 2117
spec 2337 331 2338
spec 2328 597 2339
spec 2320 8 2340
mp 2061 2341 2310
* 313 2053
= 2343 596
* 313 2062
= 2345 614
+ 2051 2062
* 313 2347
= 2348 803
imp 2346 2349
imp 2061 2350
* 313 2072
= 2352 8
+ 2051 2072
* 313 2354
= 2355 1674
imp 2353 2356
imp 2061 2357
all 2358
* 313 2084
= 2360 8
+ 2051 2084
* 313 2362
= 2363 248
imp 2361 2364
imp 2083 2365
all 2366
all 2367
spec 2105 2053 2117
spec 2368 331 2369
spec 2359 596 2370
spec 2351 20 2371
mp 2061 2372 2310
* 313 1
= 2374 1
+ 54 279
* 313 2376
= 2377 1065
imp 2061 2378
imp 2375 2379
= 2060 8
= 2377 1720
imp 2381 2382
imp 2375 2383
all 2384
= 2374 20
= 2377 248
imp 2381 2387
imp 2386 2388
all 2389
all 2390
* 313 685
= 2392 248
imp 2097 2393
imp 2386 2394
all 2395
all 2396
all 2397
spec 2115 1 2116
spec 2398 279 2399
spec 2391 1 2400
spec 2385 331 2401
spec 2380 113 2402
spec 52 313 308
mp 2375 2403 2404
mp 2061 2405 2310
mp 2344 2373 2406
mp 2313 2342 2407
mp 2059 2311 2408
= 447 2056
= 368 0
* 313 0
= 2049 2412
imp 2411 2413
imp 2188 2414
= 313 8
= 399 0
* 313 399
= 2418 65
imp 2417 2419
imp 2416 2420
all 2421
* 313 20
= 2423 65
imp 213 2424
imp 2416 2425
all 2426
all 2427
spec 238 313 308
spec 2428 447 2429
spec 2422 313 2430
spec 2415 2056 2431
mp 2188 2432 2299
* 57 8
* 57 20
+ 595 57
+ 2435 2436
+ 2434 2437
+ 61 2438
* 279 2439
* 279 2438
= 2441 2055
* 279 57
= 2443 279
* 57 113
+ 613 57
+ 2445 2446
+ 2435 2447
* 279 2448
= 2449 2064
+ 61 2448
* 279 2451
= 2452 2067
imp 2450 2453
imp 2444 2454
* 57 128
+ 636 57
+ 2456 2457
+ 2445 2458
* 279 2459
= 2460 8
+ 61 2459
* 279 2462
+ 2051 8
= 2463 2464
imp 2461 2465
imp 2444 2466
all 2467
= 2443 20
* 57 240
+ 657 57
+ 2470 2471
+ 2456 2472
* 279 2473
= 2474 8
+ 61 2473
* 279 2476
= 2477 248
imp 2475 2478
imp 2469 2479
all 2480
all 2481
= 329 8
+ 61 113
* 279 2484
= 2485 248
imp 2483 2486
imp 2469 2487
all 2488
all 2489
all 2490
= 391 20
* 279 246
= 2493 248
imp 2483 2494
imp 2492 2495
all 2496
all 2497
all 2498
all 2499
spec 256 279 308
spec 2500 57 2501
spec 2491 2438 2502
spec 2482 279 2503
spec 2468 2055 2504
spec 2455 0 2505
spec 59 279 308
mp 2444 2506 2507
* 279 2437
= 2509 2054
* 279 2447
= 2511 2063
+ 61 2447
* 279 2513
= 2514 2316
imp 2512 2515
imp 2444 2516
* 279 2458
= 2518 8
+ 61 2458
* 279 2520
= 2521 2464
imp 2519 2522
imp 2444 2523
all 2524
* 279 2472
= 2526 8
+ 61 2472
* 279 2528
= 2529 248
imp 2527 2530
imp 2469 2531
all 2532
all 2533
spec 2491 2437 2502
spec 2534 279 2535
spec 2525 2054 2536
spec 2517 8 2537
mp 2444 2538 2507
* 279 2436
= 2540 2053
* 279 2446
= 2542 2062
+ 61 2446
* 279 2544
= 2545 2347
imp 2543 2546
imp 2444 2547
* 279 2457
= 2549 8
+ 61 2457
* 279 2551
= 2552 2464
imp 2550 2553
imp 2444 2554
all 2555
* 279 2471
= 2557 8
+ 61 2471
* 279 2559
= 2560 248
imp 2558 2561
imp 2469 2562
all 2563
all 2564
spec 2491 2436 2502
spec 2565 279 2566
spec 2556 2053 2567
spec 2548 20 2568
mp 2444 2569 2507
* 279 1
= 2571 1
+ 54 57
* 279 2573
= 2574 2376
imp 2444 2575
imp 2572 2576
= 2443 8
= 2574 1720
imp 2578 2579
imp 2572 2580
all 2581
= 2571 20
= 2574 248
imp 2578 2584
imp 2583 2585
all 2586
all 2587
* 279 685
= 2589 248
imp 2483 2590
imp 2583 2591
all 2592
all 2593
all 2594
spec 2500 1 2501
spec 2595 57 2596
spec 2588 1 2597
spec 2582 279 2598
spec 2577 113 2599
spec 52 279 308
mp 2572 2600 2601
mp 2444 2602 2507
mp 2541 2570 2603
mp 2510 2539 2604
mp 2442 2508 2605
= 446 2439
= 279 279
= 367 0
= 368 2051
imp 2609 2610
imp 2608 2611
= 279 8
= 398 0
= 399 65
imp 2614 2615
imp 2613 2616
all 2617
= 361 65
imp 213 2619
imp 2613 2620
all 2621
all 2622
spec 238 279 308
spec 2623 446 2624
spec 2618 279 2625
spec 2612 2439 2626
refl 279
law 2628
mp 2608 2627 2629
+ 54 2438
+ 61 1787
+ 2631 2632
+ 2438 1787
= 2634 2438
+ 1 57
= 2636 57
+ 2448 1794
= 2638 2448
+ 54 2448
+ 61 1794
+ 2640 2641
= 2642 2451
imp 2639 2643
imp 2637 2644
+ 2459 1803
= 2646 8
+ 54 2459
+ 61 1803
+ 2648 2649
+ 61 8
= 2650 2651
imp 2647 2652
imp 2637 2653
all 2654
= 2636 20
+ 2473 1814
= 2657 8
+ 54 2473
+ 61 1814
+ 2659 2660
= 2661 248
imp 2658 2662
imp 2656 2663
all 2664
all 2665
* 57 258
+ 678 57
+ 2667 2668
+ 2470 2669
+ 2670 113
= 2671 8
+ 54 2670
+ 2673 2484
= 2674 248
imp 2672 2675
imp 2656 2676
all 2677
all 2678
all 2679
+ 1093 2484
= 2681 248
imp 262 2682
imp 2656 2683
all 2684
all 2685
all 2686
all 2687
spec 1112 57 1113
spec 2688 2438 2689
spec 2680 1787 2690
spec 2666 57 2691
spec 2655 2438 2692
spec 2645 0 2693
spec 6 57 308
mp 2637 2694 2695
+ 2437 1352
= 2697 2437
+ 57 1
= 2699 57
+ 2447 1361
= 2701 2447
+ 2513 1988
= 2703 2513
imp 2702 2704
imp 2700 2705
+ 2458 1374
= 2707 8
+ 2520 1993
= 2709 2651
imp 2708 2710
imp 2700 2711
all 2712
= 2699 20
+ 2472 1388
= 2715 8
+ 2528 1999
= 2717 248
imp 2716 2718
imp 2714 2719
all 2720
all 2721
+ 2669 113
= 2723 8
+ 61 2669
+ 2725 685
= 2726 248
imp 2724 2727
imp 2714 2728
all 2729
all 2730
all 2731
+ 61 128
+ 2733 685
= 2734 248
imp 262 2735
imp 2714 2736
all 2737
all 2738
all 2739
all 2740
+ 57 240
= 2742 20
+ 2733 266
= 2744 248
imp 262 2745
imp 2743 2746
all 2747
all 2748
all 2749
all 2750
all 2751
spec 276 57 308
spec 2752 1 2753
spec 2741 2437 2754
spec 2732 1352 2755
spec 2722 57 2756
spec 2713 2437 2757
spec 2706 8 2758
spec 3 57 308
mp 2700 2759 2760
+ 2436 1351
= 2762 2436
+ 2446 1360
= 2764 2446
+ 2544 1665
= 2766 2544
imp 2765 2767
imp 2700 2768
+ 2457 1373
= 2770 8
+ 2551 1672
= 2772 2651
imp 2771 2773
imp 2700 2774
all 2775
+ 2471 1387
= 2777 8
+ 2559 1682
= 2779 248
imp 2778 2780
imp 2714 2781
all 2782
all 2783
+ 2668 113
= 2785 8
+ 61 2668
+ 2787 685
= 2788 248
imp 2786 2789
imp 2714 2790
all 2791
all 2792
all 2793
spec 2741 2436 2754
spec 2794 1351 2795
spec 2784 57 2796
spec 2776 2436 2797
spec 2769 20 2798
mp 2700 2799 2760
+ 2573 1714
= 2801 2573
imp 2700 2802
imp 1713 2803
= 2699 8
= 2801 1720
imp 2805 2806
imp 1713 2807
all 2808
= 2801 248
imp 2805 2810
imp 1725 2811
all 2812
all 2813
+ 57 113
= 2815 8
+ 2573 685
= 2817 248
imp 2816 2818
imp 1725 2819
all 2820
all 2821
all 2822
spec 1745 57 1746
spec 2823 1 2824
spec 2814 1 2825
spec 2809 57 2826
spec 2804 113 2827
mp 1713 2828 1752
mp 2700 2829 2760
mp 2763 2800 2830
mp 2698 2761 2831
mp 2635 2696 2832
= 0 2632
= 284 2631
+ 600 2448
= 306 2836
+ 2836 0
= 367 2838
imp 105 2839
imp 2837 2840
= 280 8
= 398 11
imp 213 2843
imp 2842 2844
all 2845
= 291 8
+ 291 20
= 2848 11
imp 213 2849
imp 2847 2850
all 2851
all 2852
spec 220 284 308
spec 2853 0 2854
spec 2846 2631 2855
spec 2841 2632 2856
= 306 0
+ 2435 1351
+ 2434 2859
+ 54 2860
+ 225 2436
+ 600 2862
+ 54 2863
+ 2861 2864
+ 2860 2863
= 2866 2438
+ 2445 1360
+ 2435 2868
+ 595 2446
+ 225 2870
+ 2869 2871
= 2872 2448
+ 54 2869
+ 54 2871
+ 2874 2875
= 2876 2640
imp 2873 2877
imp 1713 2878
+ 2456 1373
+ 2445 2880
+ 613 2457
+ 595 2882
+ 2881 2883
= 2884 8
+ 54 2881
+ 54 2883
+ 2886 2887
= 2888 1720
imp 2885 2889
imp 1713 2890
all 2891
+ 2470 1387
+ 2456 2893
+ 636 2471
+ 613 2895
+ 2894 2896
= 2897 8
+ 54 2894
+ 54 2896
+ 2899 2900
= 2901 248
imp 2898 2902
imp 1725 2903
all 2904
all 2905
+ 678 1
+ 2667 2907
+ 2470 2908
+ 2909 113
= 2910 8
+ 54 2909
+ 2912 685
= 2913 248
imp 2911 2914
imp 1725 2915
all 2916
all 2917
all 2918
spec 1745 2860 1746
spec 2919 2863 2920
spec 2906 1 2921
spec 2892 2438 2922
spec 2879 0 2923
mp 1713 2924 1752
+ 2859 2862
= 2926 2437
+ 2868 2870
= 2928 2447
+ 61 2868
+ 54 2870
+ 2930 2931
= 2932 2513
imp 2929 2933
imp 2700 2934
+ 2880 2882
= 2936 8
+ 61 2880
+ 54 2882
+ 2938 2939
= 2940 2651
imp 2937 2941
imp 2700 2942
all 2943
+ 2893 2895
= 2945 8
+ 61 2893
+ 54 2895
+ 2947 2948
= 2949 248
imp 2946 2950
imp 2714 2951
all 2952
all 2953
+ 2908 113
= 2955 8
+ 61 2908
+ 2957 685
= 2958 248
imp 2956 2959
imp 2714 2960
all 2961
all 2962
all 2963
spec 2741 2859 2754
spec 2964 2862 2965
spec 2954 57 2966
spec 2944 2437 2967
spec 2935 8 2968
mp 2700 2969 2760
+ 1351 2436
= 2971 2436
+ 1360 2446
= 2973 2446
+ 61 1360
+ 54 2446
+ 2975 2976
= 2977 2544
imp 2974 2978
imp 2700 2979
+ 1373 2457
= 2981 8
+ 61 1373
+ 54 2457
+ 2983 2984
= 2985 2651
imp 2982 2986
imp 2700 2987
all 2988
+ 1387 2471
= 2990 8
+ 61 1387
+ 54 2471
+ 2992 2993
= 2994 248
imp 2991 2995
imp 2714 2996
all 2997
all 2998
+ 2907 113
= 3000 8
+ 61 2907
+ 3002 685
= 3003 248
imp 3001 3004
imp 2714 3005
all 3006
all 3007
all 3008
spec 2741 1351 2754
spec 3009 2436 3010
spec 2999 57 3011
spec 2989 2436 3012
spec 2980 20 3013
mp 2700 3014 2760
+ 1714 2573
= 3016 2573
imp 2637 3017
imp 1713 3018
= 2636 8
= 3016 1720
imp 3020 3021
imp 1713 3022
all 3023
= 3016 248
imp 3020 3025
imp 1725 3026
all 3027
all 3028
+ 1 113
= 3030 8
+ 1714 685
= 3032 248
imp 3031 3033
imp 1725 3034
all 3035
all 3036
all 3037
spec 1745 1 1746
spec 3038 57 3039
spec 3029 1 3040
spec 3024 57 3041
spec 3019 113 3042
mp 1713 3043 1752
mp 2637 3044 2695
mp 2972 3015 3045
mp 2927 2970 3046
mp 2867 2925 3047
= 57 2864
= 21 2861
+ 600 2869
= 214 3051
= 57 0
+ 3051 0
= 306 3054
imp 3053 3055
imp 3052 3056
= 280 11
imp 3053 3058
imp 262 3059
all 3060
= 290 8
+ 290 20
= 3063 11
imp 213 3064
imp 3062 3065
all 3066
all 3067
spec 220 21 308
spec 3068 57 3069
spec 3061 2861 3070
spec 3057 2864 3071
= 214 0
+ 600 2859
+ 54 3074
+ 2434 1352
+ 54 3076
+ 3075 3077
+ 3074 3076
= 3079 2860
+ 225 2868
+ 2435 1361
+ 3081 3082
= 3083 2869
+ 54 3081
+ 54 3082
+ 3085 3086
= 3087 2874
imp 3084 3088
imp 1713 3089
+ 595 2880
+ 2445 1374
+ 3091 3092
= 3093 8
+ 54 3091
+ 54 3092
+ 3095 3096
= 3097 1720
imp 3094 3098
imp 1713 3099
all 3100
+ 613 2893
+ 2456 1388
+ 3102 3103
= 3104 8
+ 54 3102
+ 54 3103
+ 3106 3107
= 3108 248
imp 3105 3109
imp 1725 3110
all 3111
all 3112
+ 636 2908
+ 3114 113
= 3115 8
+ 54 3114
+ 3117 685
= 3118 248
imp 3116 3119
imp 1725 3120
all 3121
all 3122
all 3123
spec 1745 3074 1746
spec 3124 3076 3125
spec 3113 1 3126
spec 3101 2860 3127
spec 3090 0 3128
mp 1713 3129 1752
+ 2859 1352
= 3131 2859
+ 2868 1361
= 3133 2868
+ 54 2868
+ 61 1361
+ 3135 3136
= 3137 2930
imp 3134 3138
imp 2637 3139
+ 2880 1374
= 3141 8
+ 54 2880
+ 61 1374
+ 3143 3144
= 3145 2651
imp 3142 3146
imp 2637 3147
all 3148
+ 2893 1388
= 3150 8
+ 54 2893
+ 61 1388
+ 3152 3153
= 3154 248
imp 3151 3155
imp 2656 3156
all 3157
all 3158
+ 54 2908
+ 3160 2484
= 3161 248
imp 2956 3162
imp 2656 3163
all 3164
all 3165
all 3166
spec 2688 2859 2689
spec 3167 1352 3168
spec 3159 57 3169
spec 3149 2859 3170
spec 3140 8 3171
mp 2637 3172 2695
+ 1351 1351
= 3174 1351
+ 1360 1360
= 3176 1360
+ 2975 1665
= 3178 2975
imp 3177 3179
imp 2700 3180
+ 1373 1373
= 3182 8
+ 2983 1672
= 3184 2651
imp 3183 3185
imp 2700 3186
all 3187
+ 1387 1387
= 3189 8
+ 2992 1682
= 3191 248
imp 3190 3192
imp 2714 3193
all 3194
all 3195
spec 3009 1351 3010
spec 3196 57 3197
spec 3188 1351 3198
spec 3181 20 3199
mp 2700 3200 2760
+ 1714 1714
= 3202 1714
imp 1713 3203
imp 1713 3204
= 1712 8
= 3202 1720
imp 3206 3207
imp 1713 3208
all 3209
= 3202 248
imp 3206 3211
imp 1725 3212
all 3213
all 3214
spec 3038 1 3039
spec 3215 1 3216
spec 3210 1 3217
spec 3205 113 3218
mp 1713 3219 1752
mp 1713 3220 1752
mp 3175 3201 3221
mp 3132 3173 3222
mp 3080 3130 3223
= 8 3077
= 20 3075
+ 600 3081
= 113 3227
+ 3227 0
= 214 3229
imp 213 3230
imp 3228 3231
= 128 8
= 113 0
= 261 11
imp 3234 3235
imp 3233 3236
all 3237
= 240 8
+ 240 20
= 3240 11
imp 213 3241
imp 3239 3242
all 3243
all 3244
spec 220 20 308
spec 3245 8 3246
spec 3238 3075 3247
spec 3232 3077 3248
= 0 3227
= 3227 0
+ 1 20
spec 6 20 308
+ 1 3074
+ 1 3081
= 3255 5
= 3081 0
+ 1 2859
+ 1 2868
= 3259 5
= 2868 0
+ 20 1
add0 20
law 3263
+ 20 1351
+ 113 1360
= 3266 114
= 1360 0
add0 1
law 3269
= 1360 2
spec 55 113 308
refl 1351
law 3273
subst 3271 595 1 3272 3274
subst 3268 1712 1 3270 3275
refl 3265
law 3277
subst 3267 1351 1 3276 3278
+ 0 1360
= 2868 3280
spec 62 20 308
refl 2859
law 3283
subst 3281 2435 20 3282 3284
subst 3261 3265 3262 3279 3285
subst 3261 3262 20 3264 3286
refl 3258
law 3288
subst 3260 2859 20 3287 3289
+ 0 2868
= 3081 3291
spec 55 8 308
refl 3074
law 3294
subst 3292 600 1 3293 3295
subst 3257 3258 3252 3290 3296
subst 3257 3252 20 3253 3297
refl 3254
law 3299
subst 3256 3074 20 3298 3300
+ 0 3081
= 3227 3302
spec 55 0 308
refl 3075
law 3305
subst 3303 54 1 3304 3306
subst 3251 3254 3252 3301 3307
subst 3251 3252 20 3253 3308
subst 3250 3075 20 3309 3306
mp 3226 3249 3310
+ 600 3082
= 0 3312
= 3312 0
+ 1 8
spec 6 8 308
+ 1 3076
+ 1 3082
= 3318 5
= 3082 0
+ 8 1
add0 8
law 3322
+ 8 1352
+ 20 1361
= 3325 28
= 1361 0
+ 1 1351
+ 1 1360
= 3329 5
refl 3328
law 3331
subst 3330 1351 1 3276 3332
= 1361 3280
spec 55 20 308
refl 1352
law 3336
subst 3334 225 1 3335 3337
subst 3327 3328 1712 3333 3338
subst 3327 1712 1 3270 3339
refl 3324
law 3341
subst 3326 1352 1 3340 3342
+ 0 1361
= 3082 3344
spec 62 8 308
refl 3076
law 3347
subst 3345 2434 8 3346 3348
subst 3320 3324 3321 3343 3349
subst 3320 3321 8 3323 3350
refl 3317
law 3352
subst 3319 3076 8 3351 3353
+ 0 3082
= 3312 3355
refl 3077
law 3357
subst 3356 54 1 3304 3358
subst 3314 3317 3315 3354 3359
subst 3314 3315 8 3316 3360
subst 3313 3077 8 3361 3358
mp 3225 3311 3362
subst 3073 3078 2861 3224 3363
mp 3050 3072 3364
= 57 2863
+ 600 0
= 57 3367
imp 3053 3368
spec 230 0 308
spec 229 57 3370
spec 3369 2863 3371
= 57 2862
= 57 226
imp 3053 3374
+ 595 0
= 8 3376
imp 105 3377
all 3378
spec 230 8 308
spec 3379 57 3380
spec 3375 2862 3381
= 57 2436
= 57 3376
imp 3053 3384
+ 613 0
= 8 3386
imp 105 3387
all 3388
spec 230 20 308
spec 3389 57 3390
spec 3385 2436 3391
= 57 57
= 57 3386
imp 3053 3394
+ 636 0
= 8 3396
imp 105 3397
all 3398
spec 230 113 308
spec 3399 57 3400
spec 3395 57 3401
refl 57
law 3403
mp 3393 3402 3404
mp 3383 3392 3405
mp 3373 3382 3406
mp 3366 3372 3407
mp 3049 3365 3408
subst 2858 2865 2631 3048 3409
mp 2835 2857 3410
+ 2434 1794
= 0 3412
= 3412 0
add0 0
law 3415
+ 0 1787
+ 8 1794
= 3418 11
= 1794 0
+ 1 1352
+ 1 1361
= 3422 5
refl 3421
law 3424
subst 3423 1352 1 3340 3425
= 1794 3344
refl 1787
law 3428
subst 3427 600 1 3293 3429
subst 3420 3421 1712 3426 3430
subst 3420 1712 1 3270 3431
refl 3417
law 3433
subst 3419 1787 1 3432 3434
+ 0 1794
= 3412 3436
spec 62 0 308
refl 2632
law 3439
subst 3437 61 0 3438 3440
subst 3414 3417 2 3435 3441
subst 3414 2 0 3416 3442
subst 3413 2632 0 3443 3440
mp 2834 3411 3444
subst 2609 2633 2439 2833 3445
mp 2607 2630 3446
subst 2411 2440 2056 2606 3447
mp 2410 2433 3448
subst 2050 2057 1785 2409 3449
* 368 0
* 0 368
= 3451 3452
spec 72 447 308
spec 3453 313 3454
subst 2047 2048 1785 3450 3455
mp 2022 2046 3456
* 314 449
* 314 370
= 3459 0
+ 449 1787
* 314 3461
* 314 1787
= 3463 1787
* 314 278
= 3465 321
* 314 1794
= 3467 1794
+ 449 1794
* 314 3469
= 3470 1798
imp 3468 3471
imp 3466 3472
* 314 1803
= 3474 8
+ 449 1803
* 314 3476
+ 1786 8
= 3477 3478
imp 3475 3479
imp 3466 3480
all 3481
= 3465 20
* 314 1814
= 3484 8
+ 449 1814
* 314 3486
= 3487 248
imp 3485 3488
imp 3483 3489
all 3490
all 3491
* 314 113
= 3493 8
+ 449 113
* 314 3495
= 3496 248
imp 3494 3497
imp 3483 3498
all 3499
all 3500
all 3501
* 314 128
= 3503 20
* 314 246
= 3505 248
imp 3494 3506
imp 3504 3507
all 3508
all 3509
all 3510
all 3511
spec 256 314 308
spec 3512 278 3513
spec 3502 1787 3514
spec 3492 321 3515
spec 3482 1787 3516
spec 3473 0 3517
= 3465 0
* 314 57
+ 3520 314
= 3521 0
+ 314 314
= 3523 0
+ 314 313
s 3525
= 3526 177
= 3525 0
+ 314 312
s 3529
= 3530 177
= 3529 0
+ 314 311
s 3533
= 3534 177
= 3533 0
+ 314 279
s 3537
= 3538 177
= 3537 0
+ 314 278
s 3541
= 3542 177
= 3541 0
+ 314 57
s 3545
= 3546 177
= 3545 0
+ 314 1
s 3549
= 3550 177
spec 3 314 308
refl 3550
law 3553
subst 3551 3549 314 3552 3554
addS 314 1
law 3556
subst 3548 3550 315 3555 3557
refl 3546
law 3559
subst 3547 3545 315 3558 3560
addS 314 57
law 3562
subst 3544 3546 316 3561 3563
refl 3542
law 3565
subst 3543 3541 316 3564 3566
addS 314 278
law 3568
subst 3540 3542 317 3567 3569
refl 3538
law 3571
subst 3539 3537 317 3570 3572
addS 314 279
law 3574
subst 3536 3538 318 3573 3575
refl 3534
law 3577
subst 3535 3533 318 3576 3578
addS 314 311
law 3580
subst 3532 3534 319 3579 3581
refl 3530
law 3583
subst 3531 3529 319 3582 3584
addS 314 312
law 3586
subst 3528 3530 320 3585 3587
refl 3526
law 3589
subst 3527 3525 320 3588 3590
addS 314 313
law 3592
subst 3524 3526 321 3591 3593
= 314 314
= 3520 314
= 314 0
+ 314 0
= 3521 3598
imp 3597 3599
imp 3596 3600
= 3520 8
= 3521 11
imp 3597 3603
imp 3602 3604
all 3605
+ 3520 20
= 3607 11
imp 213 3608
imp 3602 3609
all 3610
all 3611
spec 220 3520 308
spec 3612 314 3613
spec 3606 314 3614
spec 3601 314 3615
spec 59 314 308
mp 3596 3616 3617
refl 314
law 3619
mp 3595 3618 3620
subst 3522 3523 321 3594 3621
mulS 314 57
law 3623
subst 3519 3521 321 3622 3624
mp 3466 3518 3625
* 314 1352
= 3627 1352
* 314 1
= 3629 1
* 314 1361
= 3631 1361
* 314 1988
= 3633 1988
imp 3632 3634
imp 3630 3635
* 314 1374
= 3637 8
* 314 1993
= 3639 1720
imp 3638 3640
imp 3630 3641
all 3642
= 3629 20
* 314 1388
= 3645 8
* 314 1999
= 3647 248
imp 3646 3648
imp 3644 3649
all 3650
all 3651
* 314 685
= 3653 248
imp 3494 3654
imp 3644 3655
all 3656
all 3657
all 3658
spec 3512 1 3513
spec 3659 1352 3660
spec 3652 1 3661
spec 3643 1352 3662
spec 3636 8 3663
spec 52 314 308
mp 3630 3664 3665
* 314 1351
= 3667 1351
* 314 1360
= 3669 1360
* 314 1665
= 3671 1665
imp 3670 3672
imp 3630 3673
* 314 1373
= 3675 8
* 314 1672
= 3677 1720
imp 3676 3678
imp 3630 3679
all 3680
* 314 1387
= 3682 8
* 314 1682
= 3684 248
imp 3683 3685
imp 3644 3686
all 3687
all 3688
spec 3659 1351 3660
spec 3689 1 3690
spec 3681 1351 3691
spec 3674 20 3692
mp 3630 3693 3665
* 314 1714
= 3695 1714
imp 3630 3696
imp 3630 3697
= 3629 8
= 3695 1720
imp 3699 3700
imp 3630 3701
all 3702
= 3695 248
imp 3699 3704
imp 3644 3705
all 3706
all 3707
spec 3659 1 3660
spec 3708 1 3709
spec 3703 1 3710
spec 3698 113 3711
mp 3630 3712 3665
mp 3630 3713 3665
mp 3668 3694 3714
mp 3628 3666 3715
mp 3464 3626 3716
= 449 3461
= 370 0
* 314 0
= 3459 3720
imp 3719 3721
imp 3595 3722
= 314 8
= 401 0
* 314 401
= 3726 65
imp 3725 3727
imp 3724 3728
all 3729
* 314 20
= 3731 65
imp 213 3732
imp 3724 3733
all 3734
all 3735
spec 238 314 308
spec 3736 449 3737
spec 3730 314 3738
spec 3723 3461 3739
mp 3595 3740 3620
* 278 2632
* 278 1787
= 3743 1787
* 278 57
= 3745 278
* 278 1794
= 3747 1794
* 278 2641
= 3749 3469
imp 3748 3750
imp 3746 3751
* 278 1803
= 3753 8
* 278 2649
+ 449 8
= 3755 3756
imp 3754 3757
imp 3746 3758
all 3759
= 3745 20
* 278 1814
= 3762 8
* 278 2660
= 3764 248
imp 3763 3765
imp 3761 3766
all 3767
all 3768
= 1330 8
* 278 2484
= 3771 248
imp 3770 3772
imp 3761 3773
all 3774
all 3775
all 3776
* 278 128
= 3778 20
* 278 246
= 3780 248
imp 3770 3781
imp 3779 3782
all 3783
all 3784
all 3785
all 3786
spec 256 278 308
spec 3787 57 3788
spec 3777 1787 3789
spec 3769 278 3790
spec 3760 1787 3791
spec 3752 0 3792
spec 59 278 308
mp 3746 3793 3794
* 278 1352
= 3796 1352
* 278 1
= 3798 1
* 278 1361
= 3800 1361
* 278 1988
= 3802 1988
imp 3801 3803
imp 3799 3804
* 278 1374
= 3806 8
* 278 1993
= 3808 1720
imp 3807 3809
imp 3799 3810
all 3811
= 3798 20
* 278 1388
= 3814 8
* 278 1999
= 3816 248
imp 3815 3817
imp 3813 3818
all 3819
all 3820
* 278 685
= 3822 248
imp 3770 3823
imp 3813 3824
all 3825
all 3826
all 3827
spec 3787 1 3788
spec 3828 1352 3829
spec 3821 1 3830
spec 3812 1352 3831
spec 3805 8 3832
spec 52 278 308
mp 3799 3833 3834
* 278 1351
= 3836 1351
* 278 1360
= 3838 1360
* 278 1665
= 3840 1665
imp 3839 3841
imp 3799 3842
* 278 1373
= 3844 8
* 278 1672
= 3846 1720
imp 3845 3847
imp 3799 3848
all 3849
* 278 1387
= 3851 8
* 278 1682
= 3853 248
imp 3852 3854
imp 3813 3855
all 3856
all 3857
spec 3828 1351 3829
spec 3858 1 3859
spec 3850 1351 3860
spec 3843 20 3861
mp 3799 3862 3834
* 278 1714
= 3864 1714
imp 3799 3865
imp 3799 3866
= 3798 8
= 3864 1720
imp 3868 3869
imp 3799 3870
all 3871
= 3864 248
imp 3868 3873
imp 3813 3874
all 3875
all 3876
spec 3828 1 3829
spec 3877 1 3878
spec 3872 1 3879
spec 3867 113 3880
mp 3799 3881 3834
mp 3799 3882 3834
mp 3837 3863 3883
mp 3797 3835 3884
mp 3744 3795 3885
= 278 278
= 370 449
imp 105 3888
imp 3887 3889
= 278 8
= 401 65
imp 213 3892
imp 3891 3893
all 3894
all 3895
spec 238 278 308
spec 3896 0 3897
spec 3895 278 3898
spec 3890 2632 3899
refl 278
law 3901
mp 3887 3900 3902
mp 2834 3903 3444
subst 3719 3742 3461 3886 3904
mp 3718 3741 3905
subst 3460 3462 1788 3717 3906
* 370 0
* 0 370
= 3908 3909
spec 72 449 308
spec 3910 314 3911
subst 2025 3458 1788 3907 3912
mp 2021 3457 3913
subst 1784 1789 1349 2020 3914
mp 1759 1783 3915
= 1359 0
* 334 3077
* 334 3076
= 3919 1353
* 334 1
= 3921 1
* 334 3082
= 3923 1362
* 334 3086
= 3925 1366
imp 3924 3926
imp 3922 3927
* 334 3092
= 3929 8
* 334 3096
= 3931 1720
imp 3930 3932
imp 3922 3933
all 3934
= 3921 20
* 334 3103
= 3937 8
* 334 3107
= 3939 248
imp 3938 3940
imp 3936 3941
all 3942
all 3943
= 1372 8
* 334 685
= 3946 248
imp 3945 3947
imp 3936 3948
all 3949
all 3950
all 3951
= 1386 20
* 334 246
= 3954 248
imp 3945 3955
imp 3953 3956
all 3957
all 3958
all 3959
all 3960
spec 256 334 308
spec 3961 1 3962
spec 3952 3076 3963
spec 3944 1 3964
spec 3935 1353 3965
spec 3928 0 3966
spec 52 334 308
mp 3922 3967 3968
* 334 1352
= 3970 1352
* 334 57
= 3972 334
* 334 1361
= 3974 1361
* 334 3136
= 3976 1425
imp 3975 3977
imp 3973 3978
* 334 1374
= 3980 8
* 334 3144
+ 1424 8
= 3982 3983
imp 3981 3984
imp 3973 3985
all 3986
= 3972 20
* 334 1388
= 3989 8
* 334 3153
= 3991 248
imp 3990 3992
imp 3988 3993
all 3994
all 3995
* 334 2484
= 3997 248
imp 3945 3998
imp 3988 3999
all 4000
all 4001
all 4002
spec 3961 57 3962
spec 4003 1352 4004
spec 3996 334 4005
spec 3987 1352 4006
spec 3979 8 4007
spec 59 334 308
mp 3973 4008 4009
* 334 1351
= 4011 1351
* 334 1360
= 4013 1360
* 334 1665
= 4015 1665
imp 4014 4016
imp 3922 4017
* 334 1373
= 4019 8
* 334 1672
= 4021 1720
imp 4020 4022
imp 3922 4023
all 4024
* 334 1387
= 4026 8
* 334 1682
= 4028 248
imp 4027 4029
imp 3936 4030
all 4031
all 4032
spec 3952 1351 3963
spec 4033 1 4034
spec 4025 1351 4035
spec 4018 20 4036
mp 3922 4037 3968
* 334 1714
= 4039 1714
imp 3922 4040
imp 3922 4041
= 3921 8
= 4039 1720
imp 4043 4044
imp 3922 4045
all 4046
= 4039 248
imp 4043 4048
imp 3936 4049
all 4050
all 4051
spec 3952 1 3963
spec 4052 1 4053
spec 4047 1 4054
spec 4042 113 4055
mp 3922 4056 3968
mp 3922 4057 3968
mp 4012 4038 4058
mp 3971 4010 4059
mp 3920 3969 4060
= 334 334
= 1359 1424
imp 213 4063
imp 4062 4064
= 334 8
= 1372 65
imp 3234 4067
imp 4066 4068
all 4069
= 1359 65
imp 213 4071
imp 4066 4072
all 4073
all 4074
spec 238 334 308
spec 4075 8 4076
spec 4070 334 4077
spec 4065 3077 4078
refl 334
law 4080
mp 4062 4079 4081
mp 3225 4082 3362
subst 3917 3918 1354 4061 4083
* 0 20
= 76 4085
spec 72 8 308
spec 4086 334 4087
subst 1762 1350 1354 4084 4088
mp 1758 3916 4089
subst 1346 1355 599 1757 4090
mp 1312 1345 4091
* 347 454
* 347 282
= 4094 0
+ 329 311
+ 361 4096
+ 600 4097
+ 54 4098
* 347 4099
* 347 4098
= 4101 604
* 347 1
= 4103 1
+ 391 311
+ 329 4105
+ 225 4106
* 347 4107
= 4108 620
+ 54 4107
* 347 4110
= 4111 628
imp 4109 4112
imp 4104 4113
+ 428 311
+ 391 4115
+ 595 4116
* 347 4117
= 4118 8
+ 54 4117
* 347 4120
= 4121 1720
imp 4119 4122
imp 4104 4123
all 4124
= 4103 20
* 279 258
+ 4127 311
+ 428 4128
+ 613 4129
* 347 4130
= 4131 8
+ 54 4130
* 347 4133
= 4134 248
imp 4132 4135
imp 4126 4136
all 4137
all 4138
* 347 113
= 4140 8
* 347 685
= 4142 248
imp 4141 4143
imp 4126 4144
all 4145
all 4146
all 4147
* 347 128
= 4149 20
* 347 246
= 4151 248
imp 4141 4152
imp 4150 4153
all 4154
all 4155
all 4156
all 4157
spec 256 347 308
spec 4158 1 4159
spec 4148 4098 4160
spec 4139 1 4161
spec 4125 604 4162
spec 4114 0 4163
spec 52 347 308
mp 4104 4164 4165
* 347 4097
= 4167 603
* 347 4106
= 4169 619
+ 54 4106
* 347 4171
= 4172 730
imp 4170 4173
imp 4104 4174
* 347 4116
= 4176 8
+ 54 4116
* 347 4178
= 4179 1720
imp 4177 4180
imp 4104 4181
all 4182
* 347 4129
= 4184 8
+ 54 4129
* 347 4186
= 4187 248
imp 4185 4188
imp 4126 4189
all 4190
all 4191
spec 4148 4097 4160
spec 4192 1 4193
spec 4183 603 4194
spec 4175 8 4195
mp 4104 4196 4165
* 347 4096
= 4198 602
* 347 279
= 4200 535
* 347 4105
= 4202 618
+ 2051 4105
* 347 4204
= 4205 805
imp 4203 4206
imp 4201 4207
* 347 4115
= 4209 8
+ 2051 4115
* 347 4211
= 4212 1073
imp 4210 4213
imp 4201 4214
all 4215
= 4200 20
* 347 4128
= 4218 8
+ 2051 4128
* 347 4220
= 4221 248
imp 4219 4222
imp 4217 4223
all 4224
all 4225
* 347 2098
= 4227 248
imp 4141 4228
imp 4217 4229
all 4230
all 4231
all 4232
spec 4158 279 4159
spec 4233 4096 4234
spec 4226 535 4235
spec 4216 602 4236
spec 4208 20 4237
= 4200 0
* 347 278
+ 4240 347
= 4241 0
+ 503 347
= 4243 0
+ 503 346
s 4245
= 4246 177
= 4245 0
+ 503 345
s 4249
= 4250 177
= 4249 0
+ 503 344
s 4253
= 4254 177
= 4253 0
+ 503 343
s 4257
= 4258 177
= 4257 0
+ 503 342
s 4261
= 4262 177
= 4261 0
+ 503 341
s 4265
= 4266 177
= 4265 0
+ 503 340
s 4269
= 4270 177
= 4269 0
+ 503 339
s 4273
= 4274 177
= 4273 0
+ 503 338
s 4277
= 4278 177
= 4277 0
+ 503 337
s 4281
= 4282 177
= 4281 0
+ 503 334
s 4285
= 4286 177
= 4285 0
+ 503 333
s 4289
= 4290 177
= 4289 0
+ 503 332
s 4293
= 4294 177
= 4293 0
+ 503 331
s 4297
= 4298 177
= 4297 0
+ 503 330
s 4301
= 4302 177
= 4301 0
+ 503 323
s 4305
= 4306 177
= 4305 0
+ 503 322
s 4309
= 4310 177
= 4309 0
+ 503 321
s 4313
= 4314 177
= 4313 0
+ 503 320
s 4317
= 4318 177
= 4317 0
+ 503 319
s 4321
= 4322 177
= 4321 0
+ 503 318
s 4325
= 4326 177
= 4325 0
+ 503 317
s 4329
= 4330 177
= 4329 0
+ 503 316
s 4333
= 4334 177
= 4333 0
+ 503 315
s 4337
= 4338 177
= 4337 0
+ 503 314
s 4341
= 4342 177
= 4341 0
+ 503 313
s 4345
= 4346 177
= 4345 0
+ 503 312
s 4349
= 4350 177
= 4349 0
+ 503 311
s 4353
= 4354 177
= 4353 0
+ 503 279
s 4357
= 4358 177
= 4357 0
+ 503 278
s 4361
= 4362 177
= 4361 0
+ 503 57
s 4365
= 4366 177
= 4365 0
+ 503 1
s 4369
= 4370 177
spec 3 503 308
refl 4370
law 4373
subst 4371 4369 503 4372 4374
addS 503 1
law 4376
subst 4368 4370 504 4375 4377
refl 4366
law 4379
subst 4367 4365 504 4378 4380
addS 503 57
law 4382
subst 4364 4366 505 4381 4383
refl 4362
law 4385
subst 4363 4361 505 4384 4386
addS 503 278
law 4388
subst 4360 4362 506 4387 4389
refl 4358
law 4391
subst 4359 4357 506 4390 4392
addS 503 279
law 4394
subst 4356 4358 507 4393 4395
refl 4354
law 4397
subst 4355 4353 507 4396 4398
addS 503 311
law 4400
subst 4352 4354 508 4399 4401
refl 4350
law 4403
subst 4351 4349 508 4402 4404
addS 503 312
law 4406
subst 4348 4350 509 4405 4407
refl 4346
law 4409
subst 4347 4345 509 4408 4410
addS 503 313
law 4412
subst 4344 4346 510 4411 4413
refl 4342
law 4415
subst 4343 4341 510 4414 4416
addS 503 314
law 4418
subst 4340 4342 511 4417 4419
refl 4338
law 4421
subst 4339 4337 511 4420 4422
addS 503 315
law 4424
subst 4336 4338 512 4423 4425
refl 4334
law 4427
subst 4335 4333 512 4426 4428
addS 503 316
law 4430
subst 4332 4334 513 4429 4431
refl 4330
law 4433
subst 4331 4329 513 4432 4434
addS 503 317
law 4436
subst 4328 4330 514 4435 4437
refl 4326
law 4439
subst 4327 4325 514 4438 4440
addS 503 318
law 4442
subst 4324 4326 515 4441 4443
refl 4322
law 4445
subst 4323 4321 515 4444 4446
addS 503 319
law 4448
subst 4320 4322 516 4447 4449
refl 4318
law 4451
subst 4319 4317 516 4450 4452
addS 503 320
law 4454
subst 4316 4318 517 4453 4455
refl 4314
law 4457
subst 4315 4313 517 4456 4458
addS 503 321
law 4460
subst 4312 4314 518 4459 4461
refl 4310
law 4463
subst 4311 4309 518 4462 4464
addS 503 322
law 4466
subst 4308 4310 519 4465 4467
refl 4306
law 4469
subst 4307 4305 519 4468 4470
addS 503 323
law 4472
subst 4304 4306 520 4471 4473
refl 4302
law 4475
subst 4303 4301 520 4474 4476
addS 503 330
law 4478
subst 4300 4302 521 4477 4479
refl 4298
law 4481
subst 4299 4297 521 4480 4482
addS 503 331
law 4484
subst 4296 4298 522 4483 4485
refl 4294
law 4487
subst 4295 4293 522 4486 4488
addS 503 332
law 4490
subst 4292 4294 523 4489 4491
refl 4290
law 4493
subst 4291 4289 523 4492 4494
addS 503 333
law 4496
subst 4288 4290 524 4495 4497
refl 4286
law 4499
subst 4287 4285 524 4498 4500
addS 503 334
law 4502
subst 4284 4286 525 4501 4503
refl 4282
law 4505
subst 4283 4281 525 4504 4506
addS 503 337
law 4508
subst 4280 4282 526 4507 4509
refl 4278
law 4511
subst 4279 4277 526 4510 4512
addS 503 338
law 4514
subst 4276 4278 527 4513 4515
refl 4274
law 4517
subst 4275 4273 527 4516 4518
addS 503 339
law 4520
subst 4272 4274 528 4519 4521
refl 4270
law 4523
subst 4271 4269 528 4522 4524
addS 503 340
law 4526
subst 4268 4270 529 4525 4527
refl 4266
law 4529
subst 4267 4265 529 4528 4530
addS 503 341
law 4532
subst 4264 4266 530 4531 4533
refl 4262
law 4535
subst 4263 4261 530 4534 4536
addS 503 342
law 4538
subst 4260 4262 531 4537 4539
refl 4258
law 4541
subst 4259 4257 531 4540 4542
addS 503 343
law 4544
subst 4256 4258 532 4543 4545
refl 4254
law 4547
subst 4255 4253 532 4546 4548
addS 503 344
law 4550
subst 4252 4254 533 4549 4551
refl 4250
law 4553
subst 4251 4249 533 4552 4554
addS 503 345
law 4556
subst 4248 4250 534 4555 4557
refl 4246
law 4559
subst 4247 4245 534 4558 4560
addS 503 346
law 4562
subst 4244 4246 535 4561 4563
= 347 347
= 4240 503
= 347 0
+ 503 0
= 4241 4568
imp 4567 4569
imp 4566 4570
= 4240 8
= 4241 11
imp 4567 4573
imp 4572 4574
all 4575
+ 4240 20
= 4577 11
imp 213 4578
imp 4572 4579
all 4580
all 4581
spec 220 4240 308
spec 4582 347 4583
spec 4576 503 4584
spec 4571 347 4585
= 4240 0
* 347 57
+ 4588 347
= 4589 0
+ 347 347
= 4591 0
+ 347 346
s 4593
= 4594 177
= 4593 0
+ 347 345
s 4597
= 4598 177
= 4597 0
+ 347 344
s 4601
= 4602 177
= 4601 0
+ 347 343
s 4605
= 4606 177
= 4605 0
+ 347 342
s 4609
= 4610 177
= 4609 0
+ 347 341
s 4613
= 4614 177
= 4613 0
+ 347 340
s 4617
= 4618 177
= 4617 0
+ 347 339
s 4621
= 4622 177
= 4621 0
+ 347 338
s 4625
= 4626 177
= 4625 0
+ 347 337
s 4629
= 4630 177
= 4629 0
+ 347 334
s 4633
= 4634 177
= 4633 0
+ 347 333
s 4637
= 4638 177
= 4637 0
+ 347 332
s 4641
= 4642 177
= 4641 0
+ 347 331
s 4645
= 4646 177
= 4645 0
+ 347 330
s 4649
= 4650 177
= 4649 0
+ 347 323
s 4653
= 4654 177
= 4653 0
+ 347 322
s 4657
= 4658 177
= 4657 0
+ 347 321
s 4661
= 4662 177
= 4661 0
+ 347 320
s 4665
= 4666 177
= 4665 0
+ 347 319
s 4669
= 4670 177
= 4669 0
+ 347 318
s 4673
= 4674 177
= 4673 0
+ 347 317
s 4677
= 4678 177
= 4677 0
+ 347 316
s 4681
= 4682 177
= 4681 0
+ 347 315
s 4685
= 4686 177
= 4685 0
+ 347 314
s 4689
= 4690 177
= 4689 0
+ 347 313
s 4693
= 4694 177
= 4693 0
+ 347 312
s 4697
= 4698 177
= 4697 0
+ 347 311
s 4701
= 4702 177
= 4701 0
+ 347 279
s 4705
= 4706 177
= 4705 0
+ 347 278
s 4709
= 4710 177
= 4709 0
+ 347 57
s 4713
= 4714 177
= 4713 0
s 609
= 4717 177
refl 4717
law 4719
subst 4718 609 347 720 4720
addS 347 1
law 4722
subst 4716 4717 461 4721 4723
refl 4714
law 4725
subst 4715 4713 461 4724 4726
addS 347 57
law 4728
subst 4712 4714 462 4727 4729
refl 4710
law 4731
subst 4711 4709 462 4730 4732
addS 347 278
law 4734
subst 4708 4710 463 4733 4735
refl 4706
law 4737
subst 4707 4705 463 4736 4738
addS 347 279
law 4740
subst 4704 4706 464 4739 4741
refl 4702
law 4743
subst 4703 4701 464 4742 4744
addS 347 311
law 4746
subst 4700 4702 465 4745 4747
refl 4698
law 4749
subst 4699 4697 465 4748 4750
addS 347 312
law 4752
subst 4696 4698 466 4751 4753
refl 4694
law 4755
subst 4695 4693 466 4754 4756
addS 347 313
law 4758
subst 4692 4694 467 4757 4759
refl 4690
law 4761
subst 4691 4689 467 4760 4762
addS 347 314
law 4764
subst 4688 4690 468 4763 4765
refl 4686
law 4767
subst 4687 4685 468 4766 4768
addS 347 315
law 4770
subst 4684 4686 469 4769 4771
refl 4682
law 4773
subst 4683 4681 469 4772 4774
addS 347 316
law 4776
subst 4680 4682 470 4775 4777
refl 4678
law 4779
subst 4679 4677 470 4778 4780
addS 347 317
law 4782
subst 4676 4678 471 4781 4783
refl 4674
law 4785
subst 4675 4673 471 4784 4786
addS 347 318
law 4788
subst 4672 4674 472 4787 4789
refl 4670
law 4791
subst 4671 4669 472 4790 4792
addS 347 319
law 4794
subst 4668 4670 473 4793 4795
refl 4666
law 4797
subst 4667 4665 473 4796 4798
addS 347 320
law 4800
subst 4664 4666 474 4799 4801
refl 4662
law 4803
subst 4663 4661 474 4802 4804
addS 347 321
law 4806
subst 4660 4662 475 4805 4807
refl 4658
law 4809
subst 4659 4657 475 4808 4810
addS 347 322
law 4812
subst 4656 4658 476 4811 4813
refl 4654
law 4815
subst 4655 4653 476 4814 4816
addS 347 323
law 4818
subst 4652 4654 477 4817 4819
refl 4650
law 4821
subst 4651 4649 477 4820 4822
addS 347 330
law 4824
subst 4648 4650 478 4823 4825
refl 4646
law 4827
subst 4647 4645 478 4826 4828
addS 347 331
law 4830
subst 4644 4646 479 4829 4831
refl 4642
law 4833
subst 4643 4641 479 4832 4834
addS 347 332
law 4836
subst 4640 4642 480 4835 4837
refl 4638
law 4839
subst 4639 4637 480 4838 4840
addS 347 333
law 4842
subst 4636 4638 492 4841 4843
refl 4634
law 4845
subst 4635 4633 492 4844 4846
addS 347 334
law 4848
subst 4632 4634 493 4847 4849
refl 4630
law 4851
subst 4631 4629 493 4850 4852
addS 347 337
law 4854
subst 4628 4630 494 4853 4855
refl 4626
law 4857
subst 4627 4625 494 4856 4858
addS 347 338
law 4860
subst 4624 4626 495 4859 4861
refl 4622
law 4863
subst 4623 4621 495 4862 4864
addS 347 339
law 4866
subst 4620 4622 496 4865 4867
refl 4618
law 4869
subst 4619 4617 496 4868 4870
addS 347 340
law 4872
subst 4616 4618 497 4871 4873
refl 4614
law 4875
subst 4615 4613 497 4874 4876
addS 347 341
law 4878
subst 4612 4614 498 4877 4879
refl 4610
law 4881
subst 4611 4609 498 4880 4882
addS 347 342
law 4884
subst 4608 4610 499 4883 4885
refl 4606
law 4887
subst 4607 4605 499 4886 4888
addS 347 343
law 4890
subst 4604 4606 500 4889 4891
refl 4602
law 4893
subst 4603 4601 500 4892 4894
addS 347 344
law 4896
subst 4600 4602 501 4895 4897
refl 4598
law 4899
subst 4599 4597 501 4898 4900
addS 347 345
law 4902
subst 4596 4598 502 4901 4903
refl 4594
law 4905
subst 4595 4593 502 4904 4906
addS 347 346
law 4908
subst 4592 4594 503 4907 4909
= 4588 347
+ 347 0
= 4589 4912
imp 4567 4913
imp 4911 4914
= 4588 8
= 4589 11
imp 4567 4917
imp 4916 4918
all 4919
+ 4588 20
= 4921 11
imp 213 4922
imp 4916 4923
all 4924
all 4925
spec 220 4588 308
spec 4926 347 4927
spec 4920 347 4928
spec 4915 347 4929
spec 59 347 308
mp 4911 4930 4931
refl 347
law 4933
mp 4565 4932 4934
subst 4590 4591 503 4910 4935
mulS 347 57
law 4937
subst 4587 4589 503 4936 4938
mp 4566 4586 4939
mp 4565 4940 4934
subst 4242 4243 535 4564 4941
mulS 347 278
law 4943
subst 4239 4241 535 4942 4944
mp 4201 4238 4945
* 347 311
= 4947 569
+ 2051 311
* 347 4949
= 4950 1066
imp 4948 4951
imp 4201 4952
= 4947 8
= 4950 1073
imp 4954 4955
imp 4201 4956
all 4957
= 4950 248
imp 4954 4959
imp 4217 4960
all 4961
all 4962
spec 4233 311 4234
spec 4963 535 4964
spec 4958 569 4965
spec 4953 113 4966
mp 4201 4967 4945
= 4947 0
+ 4200 347
= 4970 0
+ 535 347
= 4972 0
+ 535 346
s 4974
= 4975 177
= 4974 0
+ 535 345
s 4978
= 4979 177
= 4978 0
+ 535 344
s 4982
= 4983 177
= 4982 0
+ 535 343
s 4986
= 4987 177
= 4986 0
+ 535 342
s 4990
= 4991 177
= 4990 0
+ 535 341
s 4994
= 4995 177
= 4994 0
+ 535 340
s 4998
= 4999 177
= 4998 0
+ 535 339
s 5002
= 5003 177
= 5002 0
+ 535 338
s 5006
= 5007 177
= 5006 0
+ 535 337
s 5010
= 5011 177
= 5010 0
+ 535 334
s 5014
= 5015 177
= 5014 0
+ 535 333
s 5018
= 5019 177
= 5018 0
+ 535 332
s 5022
= 5023 177
= 5022 0
s 872
= 5026 177
refl 5026
law 5028
subst 5027 872 553 1053 5029
addS 535 331
law 5031
subst 5025 5026 556 5030 5032
refl 5023
law 5034
subst 5024 5022 556 5033 5035
addS 535 332
law 5037
subst 5021 5023 557 5036 5038
refl 5019
law 5040
subst 5020 5018 557 5039 5041
addS 535 333
law 5043
subst 5017 5019 558 5042 5044
refl 5015
law 5046
subst 5016 5014 558 5045 5047
addS 535 334
law 5049
subst 5013 5015 559 5048 5050
refl 5011
law 5052
subst 5012 5010 559 5051 5053
addS 535 337
law 5055
subst 5009 5011 560 5054 5056
refl 5007
law 5058
subst 5008 5006 560 5057 5059
addS 535 338
law 5061
subst 5005 5007 561 5060 5062
refl 5003
law 5064
subst 5004 5002 561 5063 5065
addS 535 339
law 5067
subst 5001 5003 562 5066 5068
refl 4999
law 5070
subst 5000 4998 562 5069 5071
addS 535 340
law 5073
subst 4997 4999 563 5072 5074
refl 4995
law 5076
subst 4996 4994 563 5075 5077
addS 535 341
law 5079
subst 4993 4995 564 5078 5080
refl 4991
law 5082
subst 4992 4990 564 5081 5083
addS 535 342
law 5085
subst 4989 4991 565 5084 5086
refl 4987
law 5088
subst 4988 4986 565 5087 5089
addS 535 343
law 5091
subst 4985 4987 566 5090 5092
refl 4983
law 5094
subst 4984 4982 566 5093 5095
addS 535 344
law 5097
subst 4981 4983 567 5096 5098
refl 4979
law 5100
subst 4980 4978 567 5099 5101
addS 535 345
law 5103
subst 4977 4979 568 5102 5104
refl 4975
law 5106
subst 4976 4974 568 5105 5107
addS 535 346
law 5109
subst 4973 4975 569 5108 5110
+ 535 0
= 4970 5112
imp 4567 5113
imp 4201 5114
= 4200 8
= 4970 11
imp 4567 5117
imp 5116 5118
all 5119
+ 4200 20
= 5121 11
imp 213 5122
imp 5116 5123
all 5124
all 5125
spec 220 4200 308
spec 5126 347 5127
spec 5120 535 5128
spec 5115 347 5129
mp 4201 5130 4945
mp 4565 5131 4934
subst 4971 4972 569 5111 5132
mulS 347 279
law 5134
subst 4969 4970 569 5133 5135
mp 4948 4968 5136
mp 4199 4946 5137
mp 4168 4197 5138
mp 4102 4166 5139
= 454 4099
= 282 0
= 4094 490
imp 5142 5143
imp 4565 5144
= 347 8
= 293 0
* 347 293
= 5148 65
imp 5147 5149
imp 5146 5150
all 5151
* 347 20
= 5153 65
imp 213 5154
imp 5146 5155
all 5156
all 5157
spec 238 347 308
spec 5158 454 5159
spec 5152 347 5160
spec 5145 4099 5161
mp 4565 5162 4934
+ 57 307
+ 57 281
= 5165 0
+ 329 279
+ 361 5167
+ 600 5168
+ 54 5169
+ 2864 5170
+ 2863 5169
= 5172 4098
+ 391 279
+ 329 5174
+ 225 5175
+ 2871 5176
= 5177 4107
+ 54 5176
+ 2875 5179
= 5180 4110
imp 5178 5181
imp 1713 5182
+ 428 279
+ 391 5184
+ 595 5185
+ 2883 5186
= 5187 8
+ 54 5186
+ 2887 5189
= 5190 1720
imp 5188 5191
imp 1713 5192
all 5193
+ 4127 279
+ 428 5195
+ 613 5196
+ 2896 5197
= 5198 8
+ 54 5197
+ 2900 5200
= 5201 248
imp 5199 5202
imp 1725 5203
all 5204
all 5205
+ 657 2668
+ 636 5207
+ 5208 113
= 5209 8
+ 54 5208
+ 5211 685
= 5212 248
imp 5210 5213
imp 1725 5214
all 5215
all 5216
all 5217
spec 1745 2863 1746
spec 5218 5169 5219
spec 5206 1 5220
spec 5194 4098 5221
spec 5183 0 5222
mp 1713 5223 1752
+ 2862 5168
= 5225 4097
+ 2870 5175
= 5227 4106
+ 54 5175
+ 2931 5229
= 5230 4171
imp 5228 5231
imp 1713 5232
+ 2882 5185
= 5234 8
+ 54 5185
+ 2939 5236
= 5237 1720
imp 5235 5238
imp 1713 5239
all 5240
+ 2895 5196
= 5242 8
+ 54 5196
+ 2948 5244
= 5245 248
imp 5243 5246
imp 1725 5247
all 5248
all 5249
+ 5207 113
= 5251 8
+ 54 5207
+ 5253 685
= 5254 248
imp 5252 5255
imp 1725 5256
all 5257
all 5258
all 5259
spec 1745 2862 1746
spec 5260 5168 5261
spec 5250 1 5262
spec 5241 4097 5263
spec 5233 8 5264
mp 1713 5265 1752
+ 2436 5167
= 5267 4096
+ 1 279
= 5269 279
+ 2446 5174
= 5271 4105
+ 2051 5174
+ 2976 5273
= 5274 4204
imp 5272 5275
imp 5270 5276
+ 2457 5184
= 5278 8
+ 2051 5184
+ 2984 5280
= 5281 2464
imp 5279 5282
imp 5270 5283
all 5284
= 5269 20
+ 2471 5195
= 5287 8
+ 2051 5195
+ 2993 5289
= 5290 248
imp 5288 5291
imp 5286 5292
all 5293
all 5294
+ 54 2668
+ 5296 2098
= 5297 248
imp 2786 5298
imp 5286 5299
all 5300
all 5301
all 5302
+ 1093 2098
= 5304 248
imp 262 5305
imp 5286 5306
all 5307
all 5308
all 5309
all 5310
spec 1112 279 1113
spec 5311 2436 5312
spec 5303 5167 5313
spec 5295 279 5314
spec 5285 4096 5315
spec 5277 20 5316
spec 6 279 308
mp 5270 5317 5318
+ 57 279
= 5320 311
+ 2051 279
+ 2573 5322
= 5323 4949
imp 5321 5324
imp 5270 5325
= 5320 8
= 5323 2464
imp 5327 5328
imp 5270 5329
all 5330
= 5323 248
imp 5327 5332
imp 5286 5333
all 5334
all 5335
+ 2573 2098
= 5337 248
imp 2816 5338
imp 5286 5339
all 5340
all 5341
all 5342
spec 5311 57 5312
spec 5343 279 5344
spec 5336 279 5345
spec 5331 311 5346
spec 5326 113 5347
mp 5270 5348 5318
= 5320 0
+ 279 57
= 5351 0
+ 279 1
s 5353
= 5354 177
spec 3 279 308
refl 5354
law 5357
subst 5355 5353 279 5356 5358
addS 279 1
law 5360
subst 5352 5354 311 5359 5361
+ 0 57
= 222 5363
spec 18 57 308
spec 5364 279 5365
subst 5350 5351 311 5362 5366
mp 5321 5349 5367
mp 5268 5319 5368
mp 5226 5266 5369
mp 5173 5224 5370
= 307 5170
+ 600 2871
= 57 5373
= 281 0
+ 5373 0
= 5165 5376
imp 5375 5377
imp 5374 5378
= 57 8
= 292 0
+ 57 292
= 5382 11
imp 5381 5383
imp 5380 5384
all 5385
+ 57 20
= 5387 11
imp 213 5388
imp 5380 5389
all 5390
all 5391
spec 220 57 308
spec 5392 307 5393
spec 5386 2864 5394
spec 5379 5170 5395
mp 3049 5396 3408
+ 2445 57
+ 2435 5398
+ 600 5399
+ 54 5400
* 279 5401
* 279 5400
= 5403 5169
+ 2456 57
+ 2445 5405
+ 225 5406
* 279 5407
= 5408 5176
+ 54 5407
* 279 5410
= 5411 5179
imp 5409 5412
imp 2572 5413
+ 2470 57
+ 2456 5415
+ 595 5416
* 279 5417
= 5418 8
+ 54 5417
* 279 5420
= 5421 1720
imp 5419 5422
imp 2572 5423
all 5424
+ 2667 57
+ 2470 5426
+ 613 5427
* 279 5428
= 5429 8
+ 54 5428
* 279 5431
= 5432 248
imp 5430 5433
imp 2583 5434
all 5435
all 5436
spec 2595 5400 2596
spec 5437 1 5438
spec 5425 5169 5439
spec 5414 0 5440
mp 2572 5441 2601
* 279 5399
= 5443 5168
* 279 5406
= 5445 5175
+ 54 5406
* 279 5447
= 5448 5229
imp 5446 5449
imp 2572 5450
* 279 5416
= 5452 8
+ 54 5416
* 279 5454
= 5455 1720
imp 5453 5456
imp 2572 5457
all 5458
* 279 5427
= 5460 8
+ 54 5427
* 279 5462
= 5463 248
imp 5461 5464
imp 2583 5465
all 5466
all 5467
spec 2595 5399 2596
spec 5468 1 5469
spec 5459 5168 5470
spec 5451 8 5471
mp 2572 5472 2601
* 279 5398
= 5474 5167
* 279 5405
= 5476 5174
+ 61 5405
* 279 5478
= 5479 5273
imp 5477 5480
imp 2444 5481
* 279 5415
= 5483 8
+ 61 5415
* 279 5485
= 5486 2464
imp 5484 5487
imp 2444 5488
all 5489
* 279 5426
= 5491 8
+ 61 5426
* 279 5493
= 5494 248
imp 5492 5495
imp 2469 5496
all 5497
all 5498
spec 2491 5398 2502
spec 5499 279 5500
spec 5490 5167 5501
spec 5482 20 5502
mp 2444 5503 2507
+ 61 57
* 279 5505
= 5506 5322
imp 2444 5507
imp 2444 5508
= 5506 2464
imp 2578 5510
imp 2444 5511
all 5512
= 5506 248
imp 2578 5514
imp 2469 5515
all 5516
all 5517
spec 2491 57 2502
spec 5518 279 5519
spec 5513 279 5520
spec 5509 113 5521
mp 2444 5522 2507
mp 2444 5523 2507
mp 5475 5504 5524
mp 5444 5473 5525
mp 5404 5442 5526
= 306 5401
= 280 0
= 281 2051
imp 5529 5530
imp 2608 5531
= 291 0
= 292 65
imp 5533 5534
imp 2613 5535
all 5536
spec 2623 306 2624
spec 5537 279 5538
spec 5532 5401 5539
mp 2608 5540 2629
+ 2445 1
+ 2435 5542
+ 600 5543
+ 54 5544
+ 5545 2864
+ 5544 2863
= 5547 5400
+ 2456 1
+ 2445 5549
+ 225 5550
+ 5551 2871
= 5552 5407
+ 54 5551
+ 5554 2875
= 5555 5410
imp 5553 5556
imp 1713 5557
+ 2470 1
+ 2456 5559
+ 595 5560
+ 5561 2883
= 5562 8
+ 54 5561
+ 5564 2887
= 5565 1720
imp 5563 5566
imp 1713 5567
all 5568
+ 2667 1
+ 2470 5570
+ 613 5571
+ 5572 2896
= 5573 8
+ 54 5572
+ 5575 2900
= 5576 248
imp 5574 5577
imp 1725 5578
all 5579
all 5580
* 57 677
+ 5582 1
+ 2667 5583
+ 636 5584
+ 5585 113
= 5586 8
+ 54 5585
+ 5588 685
= 5589 248
imp 5587 5590
imp 1725 5591
all 5592
all 5593
all 5594
spec 1745 5544 1746
spec 5595 2863 5596
spec 5581 1 5597
spec 5569 5400 5598
spec 5558 0 5599
mp 1713 5600 1752
+ 5543 2862
= 5602 5399
+ 5550 2870
= 5604 5406
+ 54 5550
+ 5606 2931
= 5607 5447
imp 5605 5608
imp 1713 5609
+ 5560 2882
= 5611 8
+ 54 5560
+ 5613 2939
= 5614 1720
imp 5612 5615
imp 1713 5616
all 5617
+ 5571 2895
= 5619 8
+ 54 5571
+ 5621 2948
= 5622 248
imp 5620 5623
imp 1725 5624
all 5625
all 5626
+ 5584 113
= 5628 8
+ 54 5584
+ 5630 685
= 5631 248
imp 5629 5632
imp 1725 5633
all 5634
all 5635
all 5636
spec 1745 5543 1746
spec 5637 2862 5638
spec 5627 1 5639
spec 5618 5399 5640
spec 5610 8 5641
mp 1713 5642 1752
+ 5542 2436
= 5644 5398
+ 5549 2446
= 5646 5405
+ 61 5549
+ 5648 2976
= 5649 5478
imp 5647 5650
imp 2700 5651
+ 5559 2457
= 5653 8
+ 61 5559
+ 5655 2984
= 5656 2651
imp 5654 5657
imp 2700 5658
all 5659
+ 5570 2471
= 5661 8
+ 61 5570
+ 5663 2993
= 5664 248
imp 5662 5665
imp 2714 5666
all 5667
all 5668
+ 5583 113
= 5670 8
+ 61 5583
+ 5672 685
= 5673 248
imp 5671 5674
imp 2714 5675
all 5676
all 5677
all 5678
spec 2741 5542 2754
spec 5679 2436 5680
spec 5669 57 5681
spec 5660 5398 5682
spec 5652 20 5683
mp 2700 5684 2760
+ 61 1
+ 5686 2573
= 5687 5505
imp 2637 5688
imp 2700 5689
= 5687 2651
imp 3020 5691
imp 2700 5692
all 5693
= 5687 248
imp 3020 5695
imp 2714 5696
all 5697
all 5698
+ 5686 685
= 5700 248
imp 3031 5701
imp 2714 5702
all 5703
all 5704
all 5705
spec 2741 1 2754
spec 5706 57 5707
spec 5699 57 5708
spec 5694 57 5709
spec 5690 113 5710
mp 2700 5711 2760
mp 2637 5712 2695
mp 5645 5685 5713
mp 5603 5643 5714
mp 5548 5601 5715
= 214 5545
+ 600 5551
= 261 5718
+ 5718 0
= 280 5720
imp 3053 5721
imp 5719 5722
= 291 11
imp 3053 5724
imp 3062 5725
all 5726
= 259 8
+ 259 20
= 5729 11
imp 213 5730
imp 5728 5731
all 5732
all 5733
spec 220 214 308
spec 5734 57 5735
spec 5727 5545 5736
spec 5723 2864 5737
= 261 0
+ 225 5542
+ 600 5740
+ 54 5741
+ 5742 3075
+ 5741 3074
= 5744 5544
+ 595 5549
+ 225 5746
+ 5747 3081
= 5748 5551
+ 54 5747
+ 5750 3085
= 5751 5554
imp 5749 5752
imp 1713 5753
+ 613 5559
+ 595 5755
+ 5756 3091
= 5757 8
+ 54 5756
+ 5759 3095
= 5760 1720
imp 5758 5761
imp 1713 5762
all 5763
+ 636 5570
+ 613 5765
+ 5766 3102
= 5767 8
+ 54 5766
+ 5769 3106
= 5770 248
imp 5768 5771
imp 1725 5772
all 5773
all 5774
+ 657 5583
+ 636 5776
+ 5777 113
= 5778 8
+ 54 5777
+ 5780 685
= 5781 248
imp 5779 5782
imp 1725 5783
all 5784
all 5785
all 5786
spec 1745 5741 1746
spec 5787 3074 5788
spec 5775 1 5789
spec 5764 5544 5790
spec 5754 0 5791
mp 1713 5792 1752
+ 5740 2859
= 5794 5543
+ 5746 2868
= 5796 5550
+ 54 5746
+ 5798 3135
= 5799 5606
imp 5797 5800
imp 1713 5801
+ 5755 2880
= 5803 8
+ 54 5755
+ 5805 3143
= 5806 1720
imp 5804 5807
imp 1713 5808
all 5809
+ 5765 2893
= 5811 8
+ 54 5765
+ 5813 3152
= 5814 248
imp 5812 5815
imp 1725 5816
all 5817
all 5818
+ 5776 113
= 5820 8
+ 54 5776
+ 5822 685
= 5823 248
imp 5821 5824
imp 1725 5825
all 5826
all 5827
all 5828
spec 1745 5740 1746
spec 5829 2859 5830
spec 5819 1 5831
spec 5810 5543 5832
spec 5802 8 5833
mp 1713 5834 1752
+ 5542 1351
= 5836 5542
+ 5549 1360
= 5838 5549
+ 54 5549
+ 5840 2975
= 5841 5648
imp 5839 5842
imp 2637 5843
+ 5559 1373
= 5845 8
+ 54 5559
+ 5847 2983
= 5848 2651
imp 5846 5849
imp 2637 5850
all 5851
+ 5570 1387
= 5853 8
+ 54 5570
+ 5855 2992
= 5856 248
imp 5854 5857
imp 2656 5858
all 5859
all 5860
+ 54 5583
+ 5862 2484
= 5863 248
imp 5671 5864
imp 2656 5865
all 5866
all 5867
all 5868
spec 2688 5542 2689
spec 5869 1351 5870
spec 5861 57 5871
spec 5852 5542 5872
spec 5844 20 5873
mp 2637 5874 2695
+ 5686 1714
= 5876 5686
imp 1713 5877
imp 2700 5878
= 5876 2651
imp 3206 5880
imp 2700 5881
all 5882
= 5876 248
imp 3206 5884
imp 2714 5885
all 5886
all 5887
spec 5706 1 5707
spec 5888 57 5889
spec 5883 1 5890
spec 5879 113 5891
mp 2700 5892 2760
mp 1713 5893 1752
mp 5837 5875 5894
mp 5795 5835 5895
mp 5745 5793 5896
= 113 5742
+ 600 5747
= 128 5899
+ 5899 0
= 261 5901
imp 3234 5902
imp 5900 5903
= 128 0
= 290 11
imp 5905 5906
imp 3239 5907
all 5908
= 258 8
+ 258 20
= 5911 11
imp 213 5912
imp 5910 5913
all 5914
all 5915
spec 220 113 308
spec 5916 20 5917
spec 5909 5742 5918
spec 5904 3075 5919
= 0 5899
= 5899 0
spec 6 113 308
+ 1 5741
+ 1 5747
= 5925 5
= 5747 0
+ 1 5740
+ 1 5746
= 5929 5
= 5746 0
+ 1 5542
+ 1 5549
= 5933 5
= 5549 0
+ 113 1
add0 113
law 5937
= 5549 2
spec 62 113 308
refl 5542
law 5941
subst 5939 2445 113 5940 5942
subst 5935 5936 113 5938 5943
refl 5932
law 5945
subst 5934 5542 113 5944 5946
+ 0 5549
= 5746 5948
refl 5740
law 5950
subst 5949 225 1 3335 5951
subst 5931 5932 3030 5947 5952
subst 5931 3030 113 5923 5953
refl 5928
law 5955
subst 5930 5740 113 5954 5956
+ 0 5746
= 5747 5958
refl 5741
law 5960
subst 5959 600 1 3293 5961
subst 5927 5928 3030 5957 5962
subst 5927 3030 113 5923 5963
refl 5924
law 5965
subst 5926 5741 113 5964 5966
+ 0 5747
= 5899 5968
refl 5742
law 5970
subst 5969 54 1 3304 5971
subst 5922 5924 3030 5967 5972
subst 5922 3030 113 5923 5973
subst 5921 5742 113 5974 5971
mp 5898 5920 5975
mp 3226 5976 3310
subst 5739 5743 5545 5897 5977
mp 5717 5738 5978
mp 3049 5979 3408
subst 5529 5546 5401 5716 5980
mp 5528 5541 5981
subst 5375 5402 5170 5527 5982
mp 5372 5397 5983
subst 5166 5171 4099 5371 5984
spec 223 307 308
subst 5142 5164 4099 5985 5986
mp 5141 5163 5987
subst 4095 4100 605 5140 5988
* 282 0
* 0 282
= 5990 5991
spec 72 454 308
spec 5992 347 5993
subst 1316 4093 605 5989 5994
mp 1311 4092 5995
subst 593 606 591 1310 5996
refl 456
law 5998
subst 592 456 591 5997 5999
* 509 20
+ 555 533
+ 6001 6002
+ 491 6003
+ 490 6004
+ 595 480
+ 481 6006
+ 600 6007
+ 54 6008
+ 6005 6009
+ 6004 6008
= 6011 590
* 509 113
+ 617 533
+ 6013 6014
+ 611 6015
+ 613 480
+ 486 6017
+ 225 6018
+ 6016 6019
= 6020 625
+ 490 6016
+ 54 6019
+ 6022 6023
= 6024 630
imp 6021 6025
imp 610 6026
* 509 128
+ 640 533
+ 6028 6029
+ 634 6030
* 472 128
+ 636 480
+ 6032 6033
+ 595 6034
+ 6031 6035
= 6036 8
+ 490 6031
+ 54 6035
+ 6038 6039
= 6040 649
imp 6037 6041
imp 610 6042
all 6043
* 509 240
+ 661 533
+ 6045 6046
+ 655 6047
* 472 240
+ 657 480
+ 6049 6050
+ 613 6051
+ 6048 6052
= 6053 8
+ 490 6048
+ 54 6052
+ 6055 6056
= 6057 248
imp 6054 6058
imp 654 6059
all 6060
all 6061
* 509 258
* 535 677
+ 6064 533
+ 6063 6065
+ 675 6066
+ 6067 113
= 6068 8
+ 490 6067
+ 6070 685
= 6071 248
imp 6069 6072
imp 654 6073
all 6074
all 6075
all 6076
spec 701 6004 714
spec 6077 6008 6078
spec 6062 347 6079
spec 6044 590 6080
spec 6027 0 6081
mp 610 6082 720
+ 6003 6007
= 6084 589
+ 6015 6018
= 6086 624
+ 728 6015
+ 54 6018
+ 6088 6089
= 6090 732
imp 6087 6091
imp 725 6092
+ 6030 6034
= 6094 8
+ 728 6030
+ 54 6034
+ 6096 6097
= 6098 741
imp 6095 6099
imp 725 6100
all 6101
+ 6047 6051
= 6103 8
+ 728 6047
+ 54 6051
+ 6105 6106
= 6107 248
imp 6104 6108
imp 746 6109
all 6110
all 6111
+ 6066 113
= 6113 8
+ 728 6066
+ 6115 685
= 6116 248
imp 6114 6117
imp 746 6118
all 6119
all 6120
all 6121
spec 775 6003 788
spec 6122 6007 6123
spec 6112 467 6124
spec 6102 589 6125
spec 6093 8 6126
mp 725 6127 794
+ 6002 6006
= 6129 588
+ 509 472
= 6131 553
+ 6014 6017
= 6133 623
* 509 0
+ 6135 6014
* 472 0
+ 6137 6017
+ 6136 6138
= 6139 808
imp 6134 6140
imp 6132 6141
+ 6029 6033
= 6143 8
+ 6135 6029
+ 6137 6033
+ 6145 6146
= 6147 817
imp 6144 6148
imp 6132 6149
all 6150
= 6131 20
+ 6046 6050
= 6153 8
+ 6135 6046
+ 6137 6050
+ 6155 6156
= 6157 248
imp 6154 6158
imp 6152 6159
all 6160
all 6161
+ 6065 113
= 6163 8
+ 6135 6065
+ 6137 113
+ 6165 6166
= 6167 248
imp 6164 6168
imp 6152 6169
all 6170
all 6171
all 6172
+ 6135 128
+ 6174 6166
= 6175 248
imp 262 6176
imp 6152 6177
all 6178
all 6179
all 6180
all 6181
+ 509 240
= 6183 20
+ 6174 266
= 6185 248
imp 262 6186
imp 6184 6187
all 6188
all 6189
all 6190
all 6191
all 6192
spec 276 509 308
spec 6193 472 6194
spec 6182 6002 6195
spec 6173 6006 6196
spec 6162 553 6197
spec 6151 588 6198
spec 6142 20 6199
= 6131 0
+ 509 471
s 6202
= 6203 177
= 6202 0
+ 509 470
s 6206
= 6207 177
= 6206 0
+ 509 469
s 6210
= 6211 177
= 6210 0
+ 509 468
s 6214
= 6215 177
= 6214 0
+ 509 467
s 6218
= 6219 177
= 6218 0
+ 509 466
s 6222
= 6223 177
= 6222 0
+ 509 465
s 6226
= 6227 177
= 6226 0
+ 509 464
s 6230
= 6231 177
= 6230 0
+ 509 463
s 6234
= 6235 177
= 6234 0
+ 509 462
s 6238
= 6239 177
= 6238 0
+ 509 461
s 6242
= 6243 177
= 6242 0
+ 509 347
s 6246
= 6247 177
= 6246 0
+ 509 346
s 6250
= 6251 177
= 6250 0
+ 509 345
s 6254
= 6255 177
= 6254 0
+ 509 344
s 6258
= 6259 177
= 6258 0
+ 509 343
s 6262
= 6263 177
= 6262 0
+ 509 342
s 6266
= 6267 177
= 6266 0
+ 509 341
s 6270
= 6271 177
= 6270 0
+ 509 340
s 6274
= 6275 177
= 6274 0
+ 509 339
s 6278
= 6279 177
= 6278 0
+ 509 338
s 6282
= 6283 177
= 6282 0
+ 509 337
s 6286
= 6287 177
= 6286 0
+ 509 334
s 6290
= 6291 177
= 6290 0
+ 509 333
s 6294
= 6295 177
= 6294 0
+ 509 332
s 6298
= 6299 177
= 6298 0
+ 509 331
s 6302
= 6303 177
= 6302 0
+ 509 330
s 6306
= 6307 177
= 6306 0
+ 509 323
s 6310
= 6311 177
= 6310 0
+ 509 322
s 6314
= 6315 177
= 6314 0
+ 509 321
s 6318
= 6319 177
= 6318 0
+ 509 320
s 6322
= 6323 177
= 6322 0
+ 509 319
s 6326
= 6327 177
= 6326 0
+ 509 318
s 6330
= 6331 177
= 6330 0
+ 509 317
s 6334
= 6335 177
= 6334 0
+ 509 316
s 6338
= 6339 177
= 6338 0
+ 509 315
s 6342
= 6343 177
= 6342 0
+ 509 314
s 6346
= 6347 177
= 6346 0
+ 509 313
s 6350
= 6351 177
= 6350 0
+ 509 312
s 6354
= 6355 177
= 6354 0
+ 509 311
s 6358
= 6359 177
= 6358 0
+ 509 279
s 6362
= 6363 177
= 6362 0
+ 509 278
s 6366
= 6367 177
= 6366 0
+ 509 57
s 6370
= 6371 177
= 6370 0
+ 509 1
s 6374
= 6375 177
spec 3 509 308
refl 6375
law 6378
subst 6376 6374 509 6377 6379
addS 509 1
law 6381
subst 6373 6375 510 6380 6382
refl 6371
law 6384
subst 6372 6370 510 6383 6385
addS 509 57
law 6387
subst 6369 6371 511 6386 6388
refl 6367
law 6390
subst 6368 6366 511 6389 6391
addS 509 278
law 6393
subst 6365 6367 512 6392 6394
refl 6363
law 6396
subst 6364 6362 512 6395 6397
addS 509 279
law 6399
subst 6361 6363 513 6398 6400
refl 6359
law 6402
subst 6360 6358 513 6401 6403
addS 509 311
law 6405
subst 6357 6359 514 6404 6406
refl 6355
law 6408
subst 6356 6354 514 6407 6409
addS 509 312
law 6411
subst 6353 6355 515 6410 6412
refl 6351
law 6414
subst 6352 6350 515 6413 6415
addS 509 313
law 6417
subst 6349 6351 516 6416 6418
refl 6347
law 6420
subst 6348 6346 516 6419 6421
addS 509 314
law 6423
subst 6345 6347 517 6422 6424
refl 6343
law 6426
subst 6344 6342 517 6425 6427
addS 509 315
law 6429
subst 6341 6343 518 6428 6430
refl 6339
law 6432
subst 6340 6338 518 6431 6433
addS 509 316
law 6435
subst 6337 6339 519 6434 6436
refl 6335
law 6438
subst 6336 6334 519 6437 6439
addS 509 317
law 6441
subst 6333 6335 520 6440 6442
refl 6331
law 6444
subst 6332 6330 520 6443 6445
addS 509 318
law 6447
subst 6329 6331 521 6446 6448
refl 6327
law 6450
subst 6328 6326 521 6449 6451
addS 509 319
law 6453
subst 6325 6327 522 6452 6454
refl 6323
law 6456
subst 6324 6322 522 6455 6457
addS 509 320
law 6459
subst 6321 6323 523 6458 6460
refl 6319
law 6462
subst 6320 6318 523 6461 6463
addS 509 321
law 6465
subst 6317 6319 524 6464 6466
refl 6315
law 6468
subst 6316 6314 524 6467 6469
addS 509 322
law 6471
subst 6313 6315 525 6470 6472
refl 6311
law 6474
subst 6312 6310 525 6473 6475
addS 509 323
law 6477
subst 6309 6311 526 6476 6478
refl 6307
law 6480
subst 6308 6306 526 6479 6481
addS 509 330
law 6483
subst 6305 6307 527 6482 6484
refl 6303
law 6486
subst 6304 6302 527 6485 6487
addS 509 331
law 6489
subst 6301 6303 528 6488 6490
refl 6299
law 6492
subst 6300 6298 528 6491 6493
addS 509 332
law 6495
subst 6297 6299 529 6494 6496
refl 6295
law 6498
subst 6296 6294 529 6497 6499
addS 509 333
law 6501
subst 6293 6295 530 6500 6502
refl 6291
law 6504
subst 6292 6290 530 6503 6505
addS 509 334
law 6507
subst 6289 6291 531 6506 6508
refl 6287
law 6510
subst 6288 6286 531 6509 6511
addS 509 337
law 6513
subst 6285 6287 532 6512 6514
refl 6283
law 6516
subst 6284 6282 532 6515 6517
addS 509 338
law 6519
subst 6281 6283 533 6518 6520
refl 6279
law 6522
subst 6280 6278 533 6521 6523
addS 509 339
law 6525
subst 6277 6279 534 6524 6526
refl 6275
law 6528
subst 6276 6274 534 6527 6529
addS 509 340
law 6531
subst 6273 6275 535 6530 6532
refl 6271
law 6534
subst 6272 6270 535 6533 6535
addS 509 341
law 6537
subst 6269 6271 536 6536 6538
refl 6267
law 6540
subst 6268 6266 536 6539 6541
addS 509 342
law 6543
subst 6265 6267 537 6542 6544
refl 6263
law 6546
subst 6264 6262 537 6545 6547
addS 509 343
law 6549
subst 6261 6263 538 6548 6550
refl 6259
law 6552
subst 6260 6258 538 6551 6553
addS 509 344
law 6555
subst 6257 6259 539 6554 6556
refl 6255
law 6558
subst 6256 6254 539 6557 6559
addS 509 345
law 6561
subst 6253 6255 540 6560 6562
refl 6251
law 6564
subst 6252 6250 540 6563 6565
addS 509 346
law 6567
subst 6249 6251 541 6566 6568
refl 6247
law 6570
subst 6248 6246 541 6569 6571
addS 509 347
law 6573
subst 6245 6247 542 6572 6574
refl 6243
law 6576
subst 6244 6242 542 6575 6577
addS 509 461
law 6579
subst 6241 6243 543 6578 6580
refl 6239
law 6582
subst 6240 6238 543 6581 6583
addS 509 462
law 6585
subst 6237 6239 544 6584 6586
refl 6235
law 6588
subst 6236 6234 544 6587 6589
addS 509 463
law 6591
subst 6233 6235 545 6590 6592
refl 6231
law 6594
subst 6232 6230 545 6593 6595
addS 509 464
law 6597
subst 6229 6231 546 6596 6598
refl 6227
law 6600
subst 6228 6226 546 6599 6601
addS 509 465
law 6603
subst 6225 6227 547 6602 6604
refl 6223
law 6606
subst 6224 6222 547 6605 6607
addS 509 466
law 6609
subst 6221 6223 548 6608 6610
refl 6219
law 6612
subst 6220 6218 548 6611 6613
addS 509 467
law 6615
subst 6217 6219 549 6614 6616
refl 6215
law 6618
subst 6216 6214 549 6617 6619
addS 509 468
law 6621
subst 6213 6215 550 6620 6622
refl 6211
law 6624
subst 6212 6210 550 6623 6625
addS 509 469
law 6627
subst 6209 6211 551 6626 6628
refl 6207
law 6630
subst 6208 6206 551 6629 6631
addS 509 470
law 6633
subst 6205 6207 552 6632 6634
refl 6203
law 6636
subst 6204 6202 552 6635 6637
addS 509 471
law 6639
subst 6201 6203 553 6638 6640
mp 6132 6200 6641
+ 533 480
= 6643 587
= 942 535
+ 804 533
+ 54 480
+ 6646 6647
= 6648 1068
imp 6644 6649
imp 6645 6650
= 6643 8
= 6648 1073
imp 6652 6653
imp 6645 6654
all 6655
= 942 20
= 6648 248
imp 6652 6658
imp 6657 6659
all 6660
all 6661
+ 533 113
= 6663 8
+ 6646 685
= 6665 248
imp 6664 6666
imp 6657 6667
all 6668
all 6669
all 6670
+ 804 128
+ 6672 685
= 6673 248
imp 262 6674
imp 6657 6675
all 6676
all 6677
all 6678
all 6679
+ 535 240
= 6681 20
+ 6672 266
= 6683 248
imp 262 6684
imp 6682 6685
all 6686
all 6687
all 6688
all 6689
all 6690
spec 276 535 308
spec 6691 1 6692
spec 6680 533 6693
spec 6671 480 6694
spec 6662 535 6695
spec 6656 587 6696
spec 6651 113 6697
mp 6645 6698 945
= 6643 0
+ 533 479
s 6701
= 6702 177
= 6701 0
+ 533 478
s 6705
= 6706 177
= 6705 0
+ 533 477
s 6709
= 6710 177
= 6709 0
+ 533 476
s 6713
= 6714 177
= 6713 0
+ 533 475
s 6717
= 6718 177
= 6717 0
+ 533 474
s 6721
= 6722 177
= 6721 0
+ 533 473
s 6725
= 6726 177
= 6725 0
+ 533 472
s 6729
= 6730 177
= 6729 0
+ 533 471
s 6733
= 6734 177
= 6733 0
+ 533 470
s 6737
= 6738 177
= 6737 0
+ 533 469
s 6741
= 6742 177
= 6741 0
+ 533 468
s 6745
= 6746 177
= 6745 0
+ 533 467
s 6749
= 6750 177
= 6749 0
+ 533 466
s 6753
= 6754 177
= 6753 0
+ 533 465
s 6757
= 6758 177
= 6757 0
+ 533 464
s 6761
= 6762 177
= 6761 0
+ 533 463
s 6765
= 6766 177
= 6765 0
+ 533 462
s 6769
= 6770 177
= 6769 0
+ 533 461
s 6773
= 6774 177
= 6773 0
+ 533 347
s 6777
= 6778 177
= 6777 0
+ 533 346
s 6781
= 6782 177
= 6781 0
+ 533 345
s 6785
= 6786 177
= 6785 0
+ 533 344
s 6789
= 6790 177
= 6789 0
+ 533 343
s 6793
= 6794 177
= 6793 0
+ 533 342
s 6797
= 6798 177
= 6797 0
+ 533 341
s 6801
= 6802 177
= 6801 0
+ 533 340
s 6805
= 6806 177
= 6805 0
+ 533 339
s 6809
= 6810 177
= 6809 0
+ 533 338
s 6813
= 6814 177
= 6813 0
+ 533 337
s 6817
= 6818 177
= 6817 0
+ 533 334
s 6821
= 6822 177
= 6821 0
+ 533 333
s 6825
= 6826 177
= 6825 0
+ 533 332
s 6829
= 6830 177
= 6829 0
+ 533 331
s 6833
= 6834 177
= 6833 0
+ 533 330
s 6837
= 6838 177
= 6837 0
+ 533 323
s 6841
= 6842 177
= 6841 0
+ 533 322
s 6845
= 6846 177
= 6845 0
+ 533 321
s 6849
= 6850 177
= 6849 0
+ 533 320
s 6853
= 6854 177
= 6853 0
+ 533 319
s 6857
= 6858 177
= 6857 0
+ 533 318
s 6861
= 6862 177
= 6861 0
+ 533 317
s 6865
= 6866 177
= 6865 0
+ 533 316
s 6869
= 6870 177
= 6869 0
+ 533 315
s 6873
= 6874 177
= 6873 0
+ 533 314
s 6877
= 6878 177
= 6877 0
+ 533 313
s 6881
= 6882 177
= 6881 0
+ 533 312
s 6885
= 6886 177
= 6885 0
+ 533 311
s 6889
= 6890 177
= 6889 0
+ 533 279
s 6893
= 6894 177
= 6893 0
+ 533 278
s 6897
= 6898 177
= 6897 0
+ 533 57
s 6901
= 6902 177
= 6901 0
+ 533 1
s 6905
= 6906 177
spec 3 533 308
refl 6906
law 6909
subst 6907 6905 533 6908 6910
addS 533 1
law 6912
subst 6904 6906 534 6911 6913
refl 6902
law 6915
subst 6903 6901 534 6914 6916
addS 533 57
law 6918
subst 6900 6902 535 6917 6919
refl 6898
law 6921
subst 6899 6897 535 6920 6922
addS 533 278
law 6924
subst 6896 6898 536 6923 6925
refl 6894
law 6927
subst 6895 6893 536 6926 6928
addS 533 279
law 6930
subst 6892 6894 537 6929 6931
refl 6890
law 6933
subst 6891 6889 537 6932 6934
addS 533 311
law 6936
subst 6888 6890 538 6935 6937
refl 6886
law 6939
subst 6887 6885 538 6938 6940
addS 533 312
law 6942
subst 6884 6886 539 6941 6943
refl 6882
law 6945
subst 6883 6881 539 6944 6946
addS 533 313
law 6948
subst 6880 6882 540 6947 6949
refl 6878
law 6951
subst 6879 6877 540 6950 6952
addS 533 314
law 6954
subst 6876 6878 541 6953 6955
refl 6874
law 6957
subst 6875 6873 541 6956 6958
addS 533 315
law 6960
subst 6872 6874 542 6959 6961
refl 6870
law 6963
subst 6871 6869 542 6962 6964
addS 533 316
law 6966
subst 6868 6870 543 6965 6967
refl 6866
law 6969
subst 6867 6865 543 6968 6970
addS 533 317
law 6972
subst 6864 6866 544 6971 6973
refl 6862
law 6975
subst 6863 6861 544 6974 6976
addS 533 318
law 6978
subst 6860 6862 545 6977 6979
refl 6858
law 6981
subst 6859 6857 545 6980 6982
addS 533 319
law 6984
subst 6856 6858 546 6983 6985
refl 6854
law 6987
subst 6855 6853 546 6986 6988
addS 533 320
law 6990
subst 6852 6854 547 6989 6991
refl 6850
law 6993
subst 6851 6849 547 6992 6994
addS 533 321
law 6996
subst 6848 6850 548 6995 6997
refl 6846
law 6999
subst 6847 6845 548 6998 7000
addS 533 322
law 7002
subst 6844 6846 549 7001 7003
refl 6842
law 7005
subst 6843 6841 549 7004 7006
addS 533 323
law 7008
subst 6840 6842 550 7007 7009
refl 6838
law 7011
subst 6839 6837 550 7010 7012
addS 533 330
law 7014
subst 6836 6838 551 7013 7015
refl 6834
law 7017
subst 6835 6833 551 7016 7018
addS 533 331
law 7020
subst 6832 6834 552 7019 7021
refl 6830
law 7023
subst 6831 6829 552 7022 7024
addS 533 332
law 7026
subst 6828 6830 553 7025 7027
refl 6826
law 7029
subst 6827 6825 553 7028 7030
addS 533 333
law 7032
subst 6824 6826 556 7031 7033
refl 6822
law 7035
subst 6823 6821 556 7034 7036
addS 533 334
law 7038
subst 6820 6822 557 7037 7039
refl 6818
law 7041
subst 6819 6817 557 7040 7042
addS 533 337
law 7044
subst 6816 6818 558 7043 7045
refl 6814
law 7047
subst 6815 6813 558 7046 7048
addS 533 338
law 7050
subst 6812 6814 559 7049 7051
refl 6810
law 7053
subst 6811 6809 559 7052 7054
addS 533 339
law 7056
subst 6808 6810 560 7055 7057
refl 6806
law 7059
subst 6807 6805 560 7058 7060
addS 533 340
law 7062
subst 6804 6806 561 7061 7063
refl 6802
law 7065
subst 6803 6801 561 7064 7066
addS 533 341
law 7068
subst 6800 6802 562 7067 7069
refl 6798
law 7071
subst 6799 6797 562 7070 7072
addS 533 342
law 7074
subst 6796 6798 563 7073 7075
refl 6794
law 7077
subst 6795 6793 563 7076 7078
addS 533 343
law 7080
subst 6792 6794 564 7079 7081
refl 6790
law 7083
subst 6791 6789 564 7082 7084
addS 533 344
law 7086
subst 6788 6790 565 7085 7087
refl 6786
law 7089
subst 6787 6785 565 7088 7090
addS 533 345
law 7092
subst 6784 6786 566 7091 7093
refl 6782
law 7095
subst 6783 6781 566 7094 7096
addS 533 346
law 7098
subst 6780 6782 567 7097 7099
refl 6778
law 7101
subst 6779 6777 567 7100 7102
addS 533 347
law 7104
subst 6776 6778 568 7103 7105
refl 6774
law 7107
subst 6775 6773 568 7106 7108
addS 533 461
law 7110
subst 6772 6774 569 7109 7111
refl 6770
law 7113
subst 6771 6769 569 7112 7114
addS 533 462
law 7116
subst 6768 6770 570 7115 7117
refl 6766
law 7119
subst 6767 6765 570 7118 7120
addS 533 463
law 7122
subst 6764 6766 571 7121 7123
refl 6762
law 7125
subst 6763 6761 571 7124 7126
addS 533 464
law 7128
subst 6760 6762 572 7127 7129
refl 6758
law 7131
subst 6759 6757 572 7130 7132
addS 533 465
law 7134
subst 6756 6758 573 7133 7135
refl 6754
law 7137
subst 6755 6753 573 7136 7138
addS 533 466
law 7140
subst 6752 6754 574 7139 7141
refl 6750
law 7143
subst 6751 6749 574 7142 7144
addS 533 467
law 7146
subst 6748 6750 575 7145 7147
refl 6746
law 7149
subst 6747 6745 575 7148 7150
addS 533 468
law 7152
subst 6744 6746 576 7151 7153
refl 6742
law 7155
subst 6743 6741 576 7154 7156
addS 533 469
law 7158
subst 6740 6742 577 7157 7159
refl 6738
law 7161
subst 6739 6737 577 7160 7162
addS 533 470
law 7164
subst 6736 6738 578 7163 7165
refl 6734
law 7167
subst 6735 6733 578 7166 7168
addS 533 471
law 7170
subst 6732 6734 579 7169 7171
refl 6730
law 7173
subst 6731 6729 579 7172 7174
addS 533 472
law 7176
subst 6728 6730 580 7175 7177
refl 6726
law 7179
subst 6727 6725 580 7178 7180
addS 533 473
law 7182
subst 6724 6726 581 7181 7183
refl 6722
law 7185
subst 6723 6721 581 7184 7186
addS 533 474
law 7188
subst 6720 6722 582 7187 7189
refl 6718
law 7191
subst 6719 6717 582 7190 7192
addS 533 475
law 7194
subst 6716 6718 583 7193 7195
refl 6714
law 7197
subst 6715 6713 583 7196 7198
addS 533 476
law 7200
subst 6712 6714 584 7199 7201
refl 6710
law 7203
subst 6711 6709 584 7202 7204
addS 533 477
law 7206
subst 6708 6710 585 7205 7207
refl 6706
law 7209
subst 6707 6705 585 7208 7210
addS 533 478
law 7212
subst 6704 6706 586 7211 7213
refl 6702
law 7215
subst 6703 6701 586 7214 7216
addS 533 479
law 7218
subst 6700 6702 587 7217 7219
mp 6644 6699 7220
mp 6130 6642 7221
mp 6085 6128 7222
mp 6012 6083 7223
= 482 6009
= 457 6005
+ 1313 6016
= 350 7227
= 487 0
+ 7227 0
= 488 7230
imp 7229 7231
imp 7228 7232
= 396 8
+ 480 6032
= 7235 0
+ 396 7235
= 7237 11
imp 7236 7238
imp 7234 7239
all 7240
= 433 8
+ 433 20
= 7243 11
imp 213 7244
imp 7242 7245
all 7246
all 7247
spec 220 457 308
spec 7248 482 7249
spec 7241 6005 7250
spec 7233 6009 7251
= 350 0
+ 57 365
+ 57 349
= 7255 0
+ 555 532
+ 6001 7257
+ 491 7258
+ 490 7259
+ 2864 7260
+ 2863 7259
= 7262 6004
+ 1 347
= 7264 347
+ 617 532
+ 6013 7266
+ 611 7267
+ 2871 7268
= 7269 6016
+ 490 7268
+ 2875 7271
= 7272 6022
imp 7270 7273
imp 7265 7274
+ 640 532
+ 6028 7276
+ 634 7277
+ 2883 7278
= 7279 8
+ 490 7278
+ 2887 7281
= 7282 649
imp 7280 7283
imp 7265 7284
all 7285
= 7264 20
+ 661 532
+ 6045 7288
+ 655 7289
+ 2896 7290
= 7291 8
+ 490 7290
+ 2900 7293
= 7294 248
imp 7292 7295
imp 7287 7296
all 7297
all 7298
+ 490 113
+ 5211 7300
= 7301 248
imp 5210 7302
imp 7287 7303
all 7304
all 7305
all 7306
+ 1093 7300
= 7308 248
imp 262 7309
imp 7287 7310
all 7311
all 7312
all 7313
all 7314
spec 1112 347 1113
spec 7315 2863 7316
spec 7307 7259 7317
spec 7299 347 7318
spec 7286 6004 7319
spec 7275 0 7320
spec 6 347 308
mp 7265 7321 7322
+ 2862 7258
= 7324 6003
+ 1 467
= 7326 467
+ 2870 7267
= 7328 6015
+ 728 7267
+ 2931 7330
= 7331 6088
imp 7329 7332
imp 7327 7333
+ 2882 7277
= 7335 8
+ 728 7277
+ 2939 7337
= 7338 741
imp 7336 7339
imp 7327 7340
all 7341
= 7326 20
+ 2895 7289
= 7344 8
+ 728 7289
+ 2948 7346
= 7347 248
imp 7345 7348
imp 7343 7349
all 7350
all 7351
+ 728 113
+ 5253 7353
= 7354 248
imp 5252 7355
imp 7343 7356
all 7357
all 7358
all 7359
+ 1093 7353
= 7361 248
imp 262 7362
imp 7343 7363
all 7364
all 7365
all 7366
all 7367
spec 1112 467 1113
spec 7368 2862 7369
spec 7360 7258 7370
spec 7352 467 7371
spec 7342 6003 7372
spec 7334 8 7373
spec 6 467 308
mp 7327 7374 7375
+ 2436 7257
= 7377 6002
+ 1 509
= 7379 509
+ 2446 7266
= 7381 6014
+ 6135 7266
+ 2976 7383
= 7384 6136
imp 7382 7385
imp 7380 7386
+ 2457 7276
= 7388 8
+ 6135 7276
+ 2984 7390
+ 6135 8
= 7391 7392
imp 7389 7393
imp 7380 7394
all 7395
= 7379 20
+ 2471 7288
= 7398 8
+ 6135 7288
+ 2993 7400
= 7401 248
imp 7399 7402
imp 7397 7403
all 7404
all 7405
+ 6135 113
+ 5296 7407
= 7408 248
imp 2786 7409
imp 7397 7410
all 7411
all 7412
all 7413
+ 1093 7407
= 7415 248
imp 262 7416
imp 7397 7417
all 7418
all 7419
all 7420
all 7421
spec 1112 509 1113
spec 7422 2436 7423
spec 7414 7257 7424
spec 7406 509 7425
spec 7396 6002 7426
spec 7387 20 7427
spec 6 509 308
mp 7380 7428 7429
+ 57 532
= 7431 533
+ 804 532
+ 2573 7433
= 7434 6646
imp 7432 7435
imp 1064 7436
= 7431 8
= 7434 1073
imp 7438 7439
imp 1064 7440
all 7441
= 7434 248
imp 7438 7443
imp 1078 7444
all 7445
all 7446
+ 2573 836
= 7448 248
imp 2816 7449
imp 1078 7450
all 7451
all 7452
all 7453
spec 1101 57 1114
spec 7454 532 7455
spec 7447 535 7456
spec 7442 533 7457
spec 7437 113 7458
mp 1064 7459 1120
= 7431 0
+ 532 57
= 7462 0
+ 532 1
s 7464
= 7465 177
spec 3 532 308
refl 7465
law 7468
subst 7466 7464 532 7467 7469
addS 532 1
law 7471
subst 7463 7465 533 7470 7472
spec 5364 532 5365
subst 7461 7462 533 7473 7474
mp 7432 7460 7475
mp 7378 7430 7476
mp 7325 7376 7477
mp 7263 7323 7478
= 365 7260
= 349 0
= 7255 5376
imp 7481 7482
imp 5374 7483
= 395 0
+ 57 395
= 7486 11
imp 7485 7487
imp 5380 7488
all 7489
spec 5392 365 5393
spec 7490 2864 7491
spec 7484 7260 7492
mp 3049 7493 3408
* 314 8
+ 555 500
+ 6001 7496
+ 7495 7497
+ 54 7498
+ 595 347
+ 225 7500
+ 1313 7501
+ 490 7502
+ 7499 7503
+ 7498 7502
= 7505 7259
+ 617 500
+ 6013 7507
+ 3731 7508
+ 613 347
+ 595 7510
+ 5153 7511
+ 7509 7512
= 7513 7268
+ 54 7509
+ 490 7512
+ 7515 7516
= 7517 7271
imp 7514 7518
imp 7265 7519
+ 640 500
+ 6028 7521
+ 3493 7522
+ 636 347
+ 613 7524
+ 4140 7525
+ 7523 7526
= 7527 8
+ 54 7523
+ 490 7526
+ 7529 7530
= 7531 649
imp 7528 7532
imp 7265 7533
all 7534
+ 661 500
+ 6045 7536
+ 3503 7537
+ 657 347
+ 636 7539
+ 4149 7540
+ 7538 7541
= 7542 8
+ 54 7538
+ 490 7541
+ 7544 7545
= 7546 248
imp 7543 7547
imp 7287 7548
all 7549
all 7550
* 314 240
+ 6064 500
+ 6063 7553
+ 7552 7554
+ 7555 113
= 7556 8
+ 54 7555
+ 7558 7300
= 7559 248
imp 7557 7560
imp 7287 7561
all 7562
all 7563
all 7564
spec 7315 7498 7316
spec 7565 7502 7566
spec 7551 347 7567
spec 7535 7259 7568
spec 7520 0 7569
mp 7265 7570 7322
+ 7497 7501
= 7572 7258
+ 314 347
= 7574 467
+ 7508 7511
= 7576 7267
+ 3720 7508
+ 490 7511
+ 7578 7579
= 7580 7330
imp 7577 7581
imp 7575 7582
+ 7522 7525
= 7584 8
+ 3720 7522
+ 490 7525
+ 7586 7587
= 7588 741
imp 7585 7589
imp 7575 7590
all 7591
= 7574 20
+ 7537 7540
= 7594 8
+ 3720 7537
+ 490 7540
+ 7596 7597
= 7598 248
imp 7595 7599
imp 7593 7600
all 7601
all 7602
+ 7554 113
= 7604 8
+ 3720 7554
+ 7606 7300
= 7607 248
imp 7605 7608
imp 7593 7609
all 7610
all 7611
all 7612
+ 3720 128
+ 7614 7300
= 7615 248
imp 262 7616
imp 7593 7617
all 7618
all 7619
all 7620
all 7621
+ 314 240
= 7623 20
+ 7614 266
= 7625 248
imp 262 7626
imp 7624 7627
all 7628
all 7629
all 7630
all 7631
all 7632
spec 276 314 308
spec 7633 347 7634
spec 7622 7497 7635
spec 7613 7501 7636
spec 7603 467 7637
spec 7592 7258 7638
spec 7583 8 7639
= 7574 0
+ 0 314
= 3598 7642
spec 18 314 308
spec 7643 347 7644
subst 7641 4689 467 4760 7645
mp 7575 7640 7646
+ 7496 7500
= 7648 7257
= 6374 509
+ 7507 7510
= 7651 7266
+ 6135 7507
+ 54 7510
+ 7653 7654
= 7655 7383
imp 7652 7656
imp 7650 7657
+ 7521 7524
= 7659 8
+ 6135 7521
+ 54 7524
+ 7661 7662
= 7663 7392
imp 7660 7664
imp 7650 7665
all 7666
= 6374 20
+ 7536 7539
= 7669 8
+ 6135 7536
+ 54 7539
+ 7671 7672
= 7673 248
imp 7670 7674
imp 7668 7675
all 7676
all 7677
+ 7553 113
= 7679 8
+ 6135 7553
+ 7681 685
= 7682 248
imp 7680 7683
imp 7668 7684
all 7685
all 7686
all 7687
+ 6174 685
= 7689 248
imp 262 7690
imp 7668 7691
all 7692
all 7693
all 7694
all 7695
spec 6193 1 6194
spec 7696 7496 7697
spec 7688 7500 7698
spec 7678 509 7699
spec 7667 7257 7700
spec 7658 20 7701
mp 7650 7702 6377
+ 500 347
= 7704 532
+ 804 500
+ 54 347
+ 7706 7707
= 7708 7433
imp 7705 7709
imp 6645 7710
= 7704 8
= 7708 1073
imp 7712 7713
imp 6645 7714
all 7715
= 7708 248
imp 7712 7717
imp 6657 7718
all 7719
all 7720
+ 500 113
= 7722 8
+ 7706 685
= 7724 248
imp 7723 7725
imp 6657 7726
all 7727
all 7728
all 7729
spec 6680 500 6693
spec 7730 347 7731
spec 7721 535 7732
spec 7716 532 7733
spec 7711 113 7734
mp 6645 7735 945
= 7704 0
+ 500 346
s 7738
= 7739 177
= 7738 0
+ 500 345
s 7742
= 7743 177
= 7742 0
+ 500 344
s 7746
= 7747 177
= 7746 0
+ 500 343
s 7750
= 7751 177
= 7750 0
+ 500 342
s 7754
= 7755 177
= 7754 0
+ 500 341
s 7758
= 7759 177
= 7758 0
+ 500 340
s 7762
= 7763 177
= 7762 0
+ 500 339
s 7766
= 7767 177
= 7766 0
+ 500 338
s 7770
= 7771 177
= 7770 0
+ 500 337
s 7774
= 7775 177
= 7774 0
+ 500 334
s 7778
= 7779 177
= 7778 0
+ 500 333
s 7782
= 7783 177
= 7782 0
+ 500 332
s 7786
= 7787 177
= 7786 0
+ 500 331
s 7790
= 7791 177
= 7790 0
+ 500 330
s 7794
= 7795 177
= 7794 0
+ 500 323
s 7798
= 7799 177
= 7798 0
+ 500 322
s 7802
= 7803 177
= 7802 0
+ 500 321
s 7806
= 7807 177
= 7806 0
+ 500 320
s 7810
= 7811 177
= 7810 0
+ 500 319
s 7814
= 7815 177
= 7814 0
+ 500 318
s 7818
= 7819 177
= 7818 0
+ 500 317
s 7822
= 7823 177
= 7822 0
+ 500 316
s 7826
= 7827 177
= 7826 0
+ 500 315
s 7830
= 7831 177
= 7830 0
+ 500 314
s 7834
= 7835 177
= 7834 0
+ 500 313
s 7838
= 7839 177
= 7838 0
+ 500 312
s 7842
= 7843 177
= 7842 0
+ 500 311
s 7846
= 7847 177
= 7846 0
+ 500 279
s 7850
= 7851 177
= 7850 0
+ 500 278
s 7854
= 7855 177
= 7854 0
+ 500 57
s 7858
= 7859 177
= 7858 0
+ 500 1
s 7862
= 7863 177
spec 3 500 308
refl 7863
law 7866
subst 7864 7862 500 7865 7867
addS 500 1
law 7869
subst 7861 7863 501 7868 7870
refl 7859
law 7872
subst 7860 7858 501 7871 7873
addS 500 57
law 7875
subst 7857 7859 502 7874 7876
refl 7855
law 7878
subst 7856 7854 502 7877 7879
addS 500 278
law 7881
subst 7853 7855 503 7880 7882
refl 7851
law 7884
subst 7852 7850 503 7883 7885
addS 500 279
law 7887
subst 7849 7851 504 7886 7888
refl 7847
law 7890
subst 7848 7846 504 7889 7891
addS 500 311
law 7893
subst 7845 7847 505 7892 7894
refl 7843
law 7896
subst 7844 7842 505 7895 7897
addS 500 312
law 7899
subst 7841 7843 506 7898 7900
refl 7839
law 7902
subst 7840 7838 506 7901 7903
addS 500 313
law 7905
subst 7837 7839 507 7904 7906
refl 7835
law 7908
subst 7836 7834 507 7907 7909
addS 500 314
law 7911
subst 7833 7835 508 7910 7912
refl 7831
law 7914
subst 7832 7830 508 7913 7915
addS 500 315
law 7917
subst 7829 7831 509 7916 7918
refl 7827
law 7920
subst 7828 7826 509 7919 7921
addS 500 316
law 7923
subst 7825 7827 510 7922 7924
refl 7823
law 7926
subst 7824 7822 510 7925 7927
addS 500 317
law 7929
subst 7821 7823 511 7928 7930
refl 7819
law 7932
subst 7820 7818 511 7931 7933
addS 500 318
law 7935
subst 7817 7819 512 7934 7936
refl 7815
law 7938
subst 7816 7814 512 7937 7939
addS 500 319
law 7941
subst 7813 7815 513 7940 7942
refl 7811
law 7944
subst 7812 7810 513 7943 7945
addS 500 320
law 7947
subst 7809 7811 514 7946 7948
refl 7807
law 7950
subst 7808 7806 514 7949 7951
addS 500 321
law 7953
subst 7805 7807 515 7952 7954
refl 7803
law 7956
subst 7804 7802 515 7955 7957
addS 500 322
law 7959
subst 7801 7803 516 7958 7960
refl 7799
law 7962
subst 7800 7798 516 7961 7963
addS 500 323
law 7965
subst 7797 7799 517 7964 7966
refl 7795
law 7968
subst 7796 7794 517 7967 7969
addS 500 330
law 7971
subst 7793 7795 518 7970 7972
refl 7791
law 7974
subst 7792 7790 518 7973 7975
addS 500 331
law 7977
subst 7789 7791 519 7976 7978
refl 7787
law 7980
subst 7788 7786 519 7979 7981
addS 500 332
law 7983
subst 7785 7787 520 7982 7984
refl 7783
law 7986
subst 7784 7782 520 7985 7987
addS 500 333
law 7989
subst 7781 7783 521 7988 7990
refl 7779
law 7992
subst 7780 7778 521 7991 7993
addS 500 334
law 7995
subst 7777 7779 522 7994 7996
refl 7775
law 7998
subst 7776 7774 522 7997 7999
addS 500 337
law 8001
subst 7773 7775 523 8000 8002
refl 7771
law 8004
subst 7772 7770 523 8003 8005
addS 500 338
law 8007
subst 7769 7771 524 8006 8008
refl 7767
law 8010
subst 7768 7766 524 8009 8011
addS 500 339
law 8013
subst 7765 7767 525 8012 8014
refl 7763
law 8016
subst 7764 7762 525 8015 8017
addS 500 340
law 8019
subst 7761 7763 526 8018 8020
refl 7759
law 8022
subst 7760 7758 526 8021 8023
addS 500 341
law 8025
subst 7757 7759 527 8024 8026
refl 7755
law 8028
subst 7756 7754 527 8027 8029
addS 500 342
law 8031
subst 7753 7755 528 8030 8032
refl 7751
law 8034
subst 7752 7750 528 8033 8035
addS 500 343
law 8037
subst 7749 7751 529 8036 8038
refl 7747
law 8040
subst 7748 7746 529 8039 8041
addS 500 344
law 8043
subst 7745 7747 530 8042 8044
refl 7743
law 8046
subst 7744 7742 530 8045 8047
addS 500 345
law 8049
subst 7741 7743 531 8048 8050
refl 7739
law 8052
subst 7740 7738 531 8051 8053
addS 500 346
law 8055
subst 7737 7739 532 8054 8056
mp 7705 7736 8057
mp 7649 7703 8058
mp 7573 7647 8059
mp 7506 7571 8060
= 364 7503
= 363 7499
+ 600 7509
= 336 8064
= 348 0
+ 8064 0
= 349 8067
imp 8066 8068
imp 8065 8069
= 393 8
= 394 0
= 395 11
imp 8072 8073
imp 8071 8074
all 8075
= 430 8
+ 430 20
= 8078 11
imp 213 8079
imp 8077 8080
all 8081
all 8082
spec 220 363 308
spec 8083 364 8084
spec 8076 7499 8085
spec 8070 7503 8086
= 336 0
+ 3731 7496
+ 7495 8089
+ 54 8090
* 502 20
+ 8092 1351
+ 600 8093
+ 54 8094
+ 8091 8095
+ 8090 8094
= 8097 7498
+ 3493 7507
+ 3731 8099
* 502 113
+ 8101 1360
+ 225 8102
+ 8100 8103
= 8104 7509
+ 54 8100
+ 54 8103
+ 8106 8107
= 8108 7515
imp 8105 8109
imp 1713 8110
+ 3503 7521
+ 3493 8112
* 502 128
+ 8114 1373
+ 595 8115
+ 8113 8116
= 8117 8
+ 54 8113
+ 54 8116
+ 8119 8120
= 8121 1720
imp 8118 8122
imp 1713 8123
all 8124
+ 7552 7536
+ 3503 8126
* 502 240
+ 8128 1387
+ 613 8129
+ 8127 8130
= 8131 8
+ 54 8127
+ 54 8130
+ 8133 8134
= 8135 248
imp 8132 8136
imp 1725 8137
all 8138
all 8139
* 314 258
+ 8141 7553
+ 7552 8142
+ 8143 113
= 8144 8
+ 54 8143
+ 8146 685
= 8147 248
imp 8145 8148
imp 1725 8149
all 8150
all 8151
all 8152
spec 1745 8090 1746
spec 8153 8094 8154
spec 8140 1 8155
spec 8125 7498 8156
spec 8111 0 8157
mp 1713 8158 1752
+ 8089 8093
= 8160 7497
= 3549 314
+ 8099 8102
= 8163 7508
+ 3720 8099
+ 54 8102
+ 8165 8166
= 8167 7578
imp 8164 8168
imp 8162 8169
+ 8112 8115
= 8171 8
+ 3720 8112
+ 54 8115
+ 8173 8174
+ 3720 8
= 8175 8176
imp 8172 8177
imp 8162 8178
all 8179
= 3549 20
+ 8126 8129
= 8182 8
+ 3720 8126
+ 54 8129
+ 8184 8185
= 8186 248
imp 8183 8187
imp 8181 8188
all 8189
all 8190
+ 8142 113
= 8192 8
+ 3720 8142
+ 8194 685
= 8195 248
imp 8193 8196
imp 8181 8197
all 8198
all 8199
all 8200
+ 7614 685
= 8202 248
imp 262 8203
imp 8181 8204
all 8205
all 8206
all 8207
all 8208
spec 7633 1 7634
spec 8209 8089 8210
spec 8201 8093 8211
spec 8191 314 8212
spec 8180 7497 8213
spec 8170 8 8214
mp 8162 8215 3552
+ 7496 1351
= 8217 7496
+ 314 502
= 8219 509
+ 7507 1360
= 8221 7507
+ 3720 7507
* 502 0
+ 8224 1360
+ 8223 8225
= 8226 7653
imp 8222 8227
imp 8220 8228
+ 7521 1373
= 8230 8
+ 3720 7521
+ 8224 1373
+ 8232 8233
= 8234 7392
imp 8231 8235
imp 8220 8236
all 8237
= 8219 20
+ 7536 1387
= 8240 8
+ 3720 7536
+ 8224 1387
+ 8242 8243
= 8244 248
imp 8241 8245
imp 8239 8246
all 8247
all 8248
+ 3720 7553
+ 8224 113
+ 8250 8251
= 8252 248
imp 7680 8253
imp 8239 8254
all 8255
all 8256
all 8257
+ 7614 8251
= 8259 248
imp 262 8260
imp 8239 8261
all 8262
all 8263
all 8264
all 8265
spec 7633 502 7634
spec 8266 7496 8267
spec 8258 1351 8268
spec 8249 509 8269
spec 8238 7496 8270
spec 8229 20 8271
= 8219 0
+ 502 314
= 8274 0
+ 502 313
s 8276
= 8277 177
= 8276 0
+ 502 312
s 8280
= 8281 177
= 8280 0
+ 502 311
s 8284
= 8285 177
= 8284 0
+ 502 279
s 8288
= 8289 177
= 8288 0
+ 502 278
s 8292
= 8293 177
= 8292 0
+ 502 57
s 8296
= 8297 177
= 8296 0
+ 502 1
s 8300
= 8301 177
spec 3 502 308
refl 8301
law 8304
subst 8302 8300 502 8303 8305
addS 502 1
law 8307
subst 8299 8301 503 8306 8308
refl 8297
law 8310
subst 8298 8296 503 8309 8311
addS 502 57
law 8313
subst 8295 8297 504 8312 8314
refl 8293
law 8316
subst 8294 8292 504 8315 8317
addS 502 278
law 8319
subst 8291 8293 505 8318 8320
refl 8289
law 8322
subst 8290 8288 505 8321 8323
addS 502 279
law 8325
subst 8287 8289 506 8324 8326
refl 8285
law 8328
subst 8286 8284 506 8327 8329
addS 502 311
law 8331
subst 8283 8285 507 8330 8332
refl 8281
law 8334
subst 8282 8280 507 8333 8335
addS 502 312
law 8337
subst 8279 8281 508 8336 8338
refl 8277
law 8340
subst 8278 8276 508 8339 8341
addS 502 313
law 8343
subst 8275 8277 509 8342 8344
spec 7643 502 7644
subst 8273 8274 509 8345 8346
mp 8220 8272 8347
= 7862 500
+ 7706 1714
= 8350 7706
imp 8349 8351
imp 6645 8352
= 7862 8
= 8350 1073
imp 8354 8355
imp 6645 8356
all 8357
= 8350 248
imp 8354 8359
imp 6657 8360
all 8361
all 8362
spec 7730 1 7731
spec 8363 535 8364
spec 8358 500 8365
spec 8353 113 8366
mp 6645 8367 945
mp 8349 8368 7865
mp 8218 8348 8369
mp 8161 8216 8370
mp 8098 8159 8371
= 362 8095
= 360 8091
+ 600 8100
= 328 8375
= 335 0
+ 8375 0
= 336 8378
imp 8377 8379
imp 8376 8380
= 390 8
= 392 0
= 393 11
imp 8383 8384
imp 8382 8385
all 8386
= 427 8
+ 427 20
= 8389 11
imp 213 8390
imp 8388 8391
all 8392
all 8393
spec 220 360 308
spec 8394 362 8395
spec 8387 8091 8396
spec 8381 8095 8397
= 328 0
+ 555 493
+ 225 8400
+ 600 8401
+ 54 8402
+ 595 314
+ 3731 8404
+ 7495 8405
+ 54 8406
+ 8403 8407
+ 8402 8406
= 8409 8090
+ 617 493
+ 595 8411
+ 225 8412
+ 613 314
+ 3493 8414
+ 3731 8415
+ 8413 8416
= 8417 8100
+ 54 8413
+ 54 8416
+ 8419 8420
= 8421 8106
imp 8418 8422
imp 1713 8423
+ 640 493
+ 613 8425
+ 595 8426
+ 636 314
+ 3503 8428
+ 3493 8429
+ 8427 8430
= 8431 8
+ 54 8427
+ 54 8430
+ 8433 8434
= 8435 1720
imp 8432 8436
imp 1713 8437
all 8438
+ 661 493
+ 636 8440
+ 613 8441
+ 657 314
+ 7552 8443
+ 3503 8444
+ 8442 8445
= 8446 8
+ 54 8442
+ 54 8445
+ 8448 8449
= 8450 248
imp 8447 8451
imp 1725 8452
all 8453
all 8454
+ 6064 493
+ 657 8456
+ 636 8457
+ 8458 113
= 8459 8
+ 54 8458
+ 8461 685
= 8462 248
imp 8460 8463
imp 1725 8464
all 8465
all 8466
all 8467
spec 1745 8402 1746
spec 8468 8406 8469
spec 8455 1 8470
spec 8439 8090 8471
spec 8424 0 8472
mp 1713 8473 1752
+ 8401 8405
= 8475 8089
+ 1 314
= 8477 314
+ 8412 8415
= 8479 8099
+ 54 8412
+ 3720 8415
+ 8481 8482
= 8483 8165
imp 8480 8484
imp 8478 8485
+ 8426 8429
= 8487 8
+ 54 8426
+ 3720 8429
+ 8489 8490
= 8491 8176
imp 8488 8492
imp 8478 8493
all 8494
= 8477 20
+ 8441 8444
= 8497 8
+ 54 8441
+ 3720 8444
+ 8499 8500
= 8501 248
imp 8498 8502
imp 8496 8503
all 8504
all 8505
+ 8457 113
= 8507 8
+ 54 8457
+ 3720 113
+ 8509 8510
= 8511 248
imp 8508 8512
imp 8496 8513
all 8514
all 8515
all 8516
+ 1093 8510
= 8518 248
imp 262 8519
imp 8496 8520
all 8521
all 8522
all 8523
all 8524
spec 1112 314 1113
spec 8525 8401 8526
spec 8517 8405 8527
spec 8506 314 8528
spec 8495 8089 8529
spec 8486 8 8530
spec 6 314 308
mp 8478 8531 8532
+ 8400 8404
= 8534 7496
+ 8411 8414
= 8536 7507
+ 54 8411
+ 3720 8414
+ 8538 8539
= 8540 8223
imp 8537 8541
imp 8478 8542
+ 8425 8428
= 8544 8
+ 54 8425
+ 3720 8428
+ 8546 8547
= 8548 8176
imp 8545 8549
imp 8478 8550
all 8551
+ 8440 8443
= 8553 8
+ 54 8440
+ 3720 8443
+ 8555 8556
= 8557 248
imp 8554 8558
imp 8496 8559
all 8560
all 8561
+ 8456 113
= 8563 8
+ 54 8456
+ 8565 8510
= 8566 248
imp 8564 8567
imp 8496 8568
all 8569
all 8570
all 8571
spec 8525 8400 8526
spec 8572 8404 8573
spec 8562 314 8574
spec 8552 7496 8575
spec 8543 20 8576
mp 8478 8577 8532
+ 493 314
= 8579 500
+ 804 493
+ 54 314
+ 8581 8582
= 8583 7706
imp 8580 8584
imp 6645 8585
= 8579 8
= 8583 1073
imp 8587 8588
imp 6645 8589
all 8590
= 8583 248
imp 8587 8592
imp 6657 8593
all 8594
all 8595
+ 493 113
= 8597 8
+ 8581 685
= 8599 248
imp 8598 8600
imp 6657 8601
all 8602
all 8603
all 8604
spec 6680 493 6693
spec 8605 314 8606
spec 8596 535 8607
spec 8591 500 8608
spec 8586 113 8609
mp 6645 8610 945
= 8579 0
+ 493 313
s 8613
= 8614 177
= 8613 0
+ 493 312
s 8617
= 8618 177
= 8617 0
+ 493 311
s 8621
= 8622 177
= 8621 0
+ 493 279
s 8625
= 8626 177
= 8625 0
+ 493 278
s 8629
= 8630 177
= 8629 0
+ 493 57
s 8633
= 8634 177
= 8633 0
+ 493 1
s 8637
= 8638 177
spec 3 493 308
refl 8638
law 8641
subst 8639 8637 493 8640 8642
addS 493 1
law 8644
subst 8636 8638 494 8643 8645
refl 8634
law 8647
subst 8635 8633 494 8646 8648
addS 493 57
law 8650
subst 8632 8634 495 8649 8651
refl 8630
law 8653
subst 8631 8629 495 8652 8654
addS 493 278
law 8656
subst 8628 8630 496 8655 8657
refl 8626
law 8659
subst 8627 8625 496 8658 8660
addS 493 279
law 8662
subst 8624 8626 497 8661 8663
refl 8622
law 8665
subst 8623 8621 497 8664 8666
addS 493 311
law 8668
subst 8620 8622 498 8667 8669
refl 8618
law 8671
subst 8619 8617 498 8670 8672
addS 493 312
law 8674
subst 8616 8618 499 8673 8675
refl 8614
law 8677
subst 8615 8613 499 8676 8678
addS 493 313
law 8680
subst 8612 8614 500 8679 8681
mp 8580 8611 8682
mp 8535 8578 8683
mp 8476 8533 8684
mp 8410 8474 8685
= 359 8407
= 358 8403
+ 600 8413
= 326 8689
= 327 0
+ 8689 0
= 328 8692
imp 8691 8693
imp 8690 8694
= 388 8
= 389 0
= 390 11
imp 8697 8698
imp 8696 8699
all 8700
= 425 8
+ 425 20
= 8703 11
imp 213 8704
imp 8702 8705
all 8706
all 8707
spec 220 358 308
spec 8708 359 8709
spec 8701 8403 8710
spec 8695 8407 8711
= 326 0
* 313 357
* 313 325
= 8715 0
+ 225 357
+ 600 8717
+ 54 8718
* 313 8719
* 313 8718
= 8721 8402
+ 595 325
+ 225 8723
* 313 8724
= 8725 8413
+ 54 8724
* 313 8727
= 8728 8419
imp 8726 8729
imp 2375 8730
+ 613 387
+ 595 8732
* 313 8733
= 8734 8
+ 54 8733
* 313 8736
= 8737 1720
imp 8735 8738
imp 2375 8739
all 8740
+ 636 424
+ 613 8742
* 313 8743
= 8744 8
+ 54 8743
* 313 8746
= 8747 248
imp 8745 8748
imp 2386 8749
all 8750
all 8751
spec 2398 8718 2399
spec 8752 1 8753
spec 8741 8402 8754
spec 8731 0 8755
mp 2375 8756 2404
* 313 8717
= 8758 8401
* 313 8723
= 8760 8412
+ 54 8723
* 313 8762
= 8763 8481
imp 8761 8764
imp 2375 8765
* 313 8732
= 8767 8
+ 54 8732
* 313 8769
= 8770 1720
imp 8768 8771
imp 2375 8772
all 8773
* 313 8742
= 8775 8
+ 54 8742
* 313 8777
= 8778 248
imp 8776 8779
imp 2386 8780
all 8781
all 8782
spec 2398 8717 2399
spec 8783 1 8784
spec 8774 8401 8785
spec 8766 8 8786
mp 2375 8787 2404
= 8714 8400
= 8715 8411
+ 54 325
* 313 8791
= 8792 8538
imp 8790 8793
imp 2375 8794
* 313 387
= 8796 8
+ 54 387
* 313 8798
= 8799 1720
imp 8797 8800
imp 2375 8801
all 8802
* 313 424
= 8804 8
+ 54 424
* 313 8806
= 8807 248
imp 8805 8808
imp 2386 8809
all 8810
all 8811
spec 2398 357 2399
spec 8812 1 8813
spec 8803 8400 8814
spec 8795 20 8815
mp 2375 8816 2404
* 313 316
= 8818 493
* 313 323
= 8820 535
* 323 0
+ 8822 316
* 313 8823
= 8824 8581
imp 8819 8825
imp 8821 8826
= 8818 8
= 8824 1073
imp 8828 8829
imp 8821 8830
all 8831
= 8820 20
= 8824 248
imp 8828 8834
imp 8833 8835
all 8836
all 8837
+ 8822 113
* 313 8839
= 8840 248
imp 2097 8841
imp 8833 8842
all 8843
all 8844
all 8845
spec 2115 323 2116
spec 8846 316 8847
spec 8838 535 8848
spec 8832 493 8849
spec 8827 113 8850
= 8820 0
* 323 313
= 8853 0
* 323 312
+ 8855 323
= 8856 0
+ 519 323
= 8858 0
+ 519 322
s 8860
= 8861 177
= 8860 0
+ 519 321
s 8864
= 8865 177
= 8864 0
+ 519 320
s 8868
= 8869 177
= 8868 0
+ 519 319
s 8872
= 8873 177
= 8872 0
+ 519 318
s 8876
= 8877 177
= 8876 0
+ 519 317
s 8880
= 8881 177
= 8880 0
+ 519 316
s 8884
= 8885 177
= 8884 0
+ 519 315
s 8888
= 8889 177
= 8888 0
+ 519 314
s 8892
= 8893 177
= 8892 0
+ 519 313
s 8896
= 8897 177
= 8896 0
+ 519 312
s 8900
= 8901 177
= 8900 0
+ 519 311
s 8904
= 8905 177
= 8904 0
+ 519 279
s 8908
= 8909 177
= 8908 0
+ 519 278
s 8912
= 8913 177
= 8912 0
+ 519 57
s 8916
= 8917 177
= 8916 0
+ 519 1
s 8920
= 8921 177
spec 3 519 308
refl 8921
law 8924
subst 8922 8920 519 8923 8925
addS 519 1
law 8927
subst 8919 8921 520 8926 8928
refl 8917
law 8930
subst 8918 8916 520 8929 8931
addS 519 57
law 8933
subst 8915 8917 521 8932 8934
refl 8913
law 8936
subst 8914 8912 521 8935 8937
addS 519 278
law 8939
subst 8911 8913 522 8938 8940
refl 8909
law 8942
subst 8910 8908 522 8941 8943
addS 519 279
law 8945
subst 8907 8909 523 8944 8946
refl 8905
law 8948
subst 8906 8904 523 8947 8949
addS 519 311
law 8951
subst 8903 8905 524 8950 8952
refl 8901
law 8954
subst 8902 8900 524 8953 8955
addS 519 312
law 8957
subst 8899 8901 525 8956 8958
refl 8897
law 8960
subst 8898 8896 525 8959 8961
addS 519 313
law 8963
subst 8895 8897 526 8962 8964
refl 8893
law 8966
subst 8894 8892 526 8965 8967
addS 519 314
law 8969
subst 8891 8893 527 8968 8970
refl 8889
law 8972
subst 8890 8888 527 8971 8973
addS 519 315
law 8975
subst 8887 8889 528 8974 8976
refl 8885
law 8978
subst 8886 8884 528 8977 8979
addS 519 316
law 8981
subst 8883 8885 529 8980 8982
refl 8881
law 8984
subst 8882 8880 529 8983 8985
addS 519 317
law 8987
subst 8879 8881 530 8986 8988
refl 8877
law 8990
subst 8878 8876 530 8989 8991
addS 519 318
law 8993
subst 8875 8877 531 8992 8994
refl 8873
law 8996
subst 8874 8872 531 8995 8997
addS 519 319
law 8999
subst 8871 8873 532 8998 9000
refl 8869
law 9002
subst 8870 8868 532 9001 9003
addS 519 320
law 9005
subst 8867 8869 533 9004 9006
refl 8865
law 9008
subst 8866 8864 533 9007 9009
addS 519 321
law 9011
subst 8863 8865 534 9010 9012
refl 8861
law 9014
subst 8862 8860 534 9013 9015
addS 519 322
law 9017
subst 8859 8861 535 9016 9018
= 323 323
= 8855 519
= 323 0
+ 519 0
= 8856 9023
imp 9022 9024
imp 9021 9025
= 8855 8
= 8856 11
imp 9022 9028
imp 9027 9029
all 9030
+ 8855 20
= 9032 11
imp 213 9033
imp 9027 9034
all 9035
all 9036
spec 220 8855 308
spec 9037 323 9038
spec 9031 519 9039
spec 9026 323 9040
= 8855 0
* 323 311
+ 9043 323
= 9044 0
= 9043 503
= 9044 4568
imp 9022 9047
imp 9046 9048
= 9043 8
= 9044 11
imp 9022 9051
imp 9050 9052
all 9053
+ 9043 20
= 9055 11
imp 213 9056
imp 9050 9057
all 9058
all 9059
spec 220 9043 308
spec 9060 323 9061
spec 9054 503 9062
spec 9049 323 9063
= 9043 0
* 323 279
+ 9066 323
= 9067 0
+ 476 323
= 9069 0
+ 476 322
s 9071
= 9072 177
= 9071 0
+ 476 321
s 9075
= 9076 177
= 9075 0
+ 476 320
s 9079
= 9080 177
= 9079 0
+ 476 319
s 9083
= 9084 177
= 9083 0
+ 476 318
s 9087
= 9088 177
= 9087 0
+ 476 317
s 9091
= 9092 177
= 9091 0
+ 476 316
s 9095
= 9096 177
= 9095 0
+ 476 315
s 9099
= 9100 177
= 9099 0
+ 476 314
s 9103
= 9104 177
= 9103 0
+ 476 313
s 9107
= 9108 177
= 9107 0
+ 476 312
s 9111
= 9112 177
= 9111 0
+ 476 311
s 9115
= 9116 177
= 9115 0
+ 476 279
s 9119
= 9120 177
= 9119 0
+ 476 278
s 9123
= 9124 177
= 9123 0
+ 476 57
s 9127
= 9128 177
= 9127 0
+ 476 1
s 9131
= 9132 177
spec 3 476 308
refl 9132
law 9135
subst 9133 9131 476 9134 9136
addS 476 1
law 9138
subst 9130 9132 477 9137 9139
refl 9128
law 9141
subst 9129 9127 477 9140 9142
addS 476 57
law 9144
subst 9126 9128 478 9143 9145
refl 9124
law 9147
subst 9125 9123 478 9146 9148
addS 476 278
law 9150
subst 9122 9124 479 9149 9151
refl 9120
law 9153
subst 9121 9119 479 9152 9154
addS 476 279
law 9156
subst 9118 9120 480 9155 9157
refl 9116
law 9159
subst 9117 9115 480 9158 9160
addS 476 311
law 9162
subst 9114 9116 492 9161 9163
refl 9112
law 9165
subst 9113 9111 492 9164 9166
addS 476 312
law 9168
subst 9110 9112 493 9167 9169
refl 9108
law 9171
subst 9109 9107 493 9170 9172
addS 476 313
law 9174
subst 9106 9108 494 9173 9175
refl 9104
law 9177
subst 9105 9103 494 9176 9178
addS 476 314
law 9180
subst 9102 9104 495 9179 9181
refl 9100
law 9183
subst 9101 9099 495 9182 9184
addS 476 315
law 9186
subst 9098 9100 496 9185 9187
refl 9096
law 9189
subst 9097 9095 496 9188 9190
addS 476 316
law 9192
subst 9094 9096 497 9191 9193
refl 9092
law 9195
subst 9093 9091 497 9194 9196
addS 476 317
law 9198
subst 9090 9092 498 9197 9199
refl 9088
law 9201
subst 9089 9087 498 9200 9202
addS 476 318
law 9204
subst 9086 9088 499 9203 9205
refl 9084
law 9207
subst 9085 9083 499 9206 9208
addS 476 319
law 9210
subst 9082 9084 500 9209 9211
refl 9080
law 9213
subst 9081 9079 500 9212 9214
addS 476 320
law 9216
subst 9078 9080 501 9215 9217
refl 9076
law 9219
subst 9077 9075 501 9218 9220
addS 476 321
law 9222
subst 9074 9076 502 9221 9223
refl 9072
law 9225
subst 9073 9071 502 9224 9226
addS 476 322
law 9228
subst 9070 9072 503 9227 9229
= 9066 476
+ 476 0
= 9067 9232
imp 9022 9233
imp 9231 9234
= 9066 8
= 9067 11
imp 9022 9237
imp 9236 9238
all 9239
+ 9066 20
= 9241 11
imp 213 9242
imp 9236 9243
all 9244
all 9245
spec 220 9066 308
spec 9246 323 9247
spec 9240 476 9248
spec 9235 323 9249
= 9066 0
* 323 278
+ 9252 323
= 9253 0
= 9252 347
= 9253 4912
imp 9022 9256
imp 9255 9257
= 9252 8
= 9253 11
imp 9022 9260
imp 9259 9261
all 9262
+ 9252 20
= 9264 11
imp 213 9265
imp 9259 9266
all 9267
all 9268
spec 220 9252 308
spec 9269 323 9270
spec 9263 347 9271
spec 9258 323 9272
= 9252 0
* 323 57
+ 9275 323
= 9276 0
+ 323 323
= 9278 0
+ 323 322
s 9280
= 9281 177
= 9280 0
+ 323 321
s 9284
= 9285 177
= 9284 0
+ 323 320
s 9288
= 9289 177
= 9288 0
+ 323 319
s 9292
= 9293 177
= 9292 0
+ 323 318
s 9296
= 9297 177
= 9296 0
+ 323 317
s 9300
= 9301 177
= 9300 0
+ 323 316
s 9304
= 9305 177
= 9304 0
+ 323 315
s 9308
= 9309 177
= 9308 0
+ 323 314
s 9312
= 9313 177
= 9312 0
+ 323 313
s 9316
= 9317 177
= 9316 0
+ 323 312
s 9320
= 9321 177
= 9320 0
+ 323 311
s 9324
= 9325 177
= 9324 0
+ 323 279
s 9328
= 9329 177
= 9328 0
+ 323 278
s 9332
= 9333 177
= 9332 0
+ 323 57
s 9336
= 9337 177
= 9336 0
+ 323 1
s 9340
= 9341 177
spec 3 323 308
refl 9341
law 9344
subst 9342 9340 323 9343 9345
addS 323 1
law 9347
subst 9339 9341 330 9346 9348
refl 9337
law 9350
subst 9338 9336 330 9349 9351
addS 323 57
law 9353
subst 9335 9337 331 9352 9354
refl 9333
law 9356
subst 9334 9332 331 9355 9357
addS 323 278
law 9359
subst 9331 9333 332 9358 9360
refl 9329
law 9362
subst 9330 9328 332 9361 9363
addS 323 279
law 9365
subst 9327 9329 333 9364 9366
refl 9325
law 9368
subst 9326 9324 333 9367 9369
addS 323 311
law 9371
subst 9323 9325 334 9370 9372
refl 9321
law 9374
subst 9322 9320 334 9373 9375
addS 323 312
law 9377
subst 9319 9321 337 9376 9378
refl 9317
law 9380
subst 9318 9316 337 9379 9381
addS 323 313
law 9383
subst 9315 9317 338 9382 9384
refl 9313
law 9386
subst 9314 9312 338 9385 9387
addS 323 314
law 9389
subst 9311 9313 339 9388 9390
refl 9309
law 9392
subst 9310 9308 339 9391 9393
addS 323 315
law 9395
subst 9307 9309 340 9394 9396
refl 9305
law 9398
subst 9306 9304 340 9397 9399
addS 323 316
law 9401
subst 9303 9305 341 9400 9402
refl 9301
law 9404
subst 9302 9300 341 9403 9405
addS 323 317
law 9407
subst 9299 9301 342 9406 9408
refl 9297
law 9410
subst 9298 9296 342 9409 9411
addS 323 318
law 9413
subst 9295 9297 343 9412 9414
refl 9293
law 9416
subst 9294 9292 343 9415 9417
addS 323 319
law 9419
subst 9291 9293 344 9418 9420
refl 9289
law 9422
subst 9290 9288 344 9421 9423
addS 323 320
law 9425
subst 9287 9289 345 9424 9426
refl 9285
law 9428
subst 9286 9284 345 9427 9429
addS 323 321
law 9431
subst 9283 9285 346 9430 9432
refl 9281
law 9434
subst 9282 9280 346 9433 9435
addS 323 322
law 9437
subst 9279 9281 347 9436 9438
= 9275 323
+ 323 0
= 9276 9441
imp 9022 9442
imp 9440 9443
= 9275 8
= 9276 11
imp 9022 9446
imp 9445 9447
all 9448
+ 9275 20
= 9450 11
imp 213 9451
imp 9445 9452
all 9453
all 9454
spec 220 9275 308
spec 9455 323 9456
spec 9449 323 9457
spec 9444 323 9458
spec 59 323 308
mp 9440 9459 9460
refl 323
law 9462
mp 9020 9461 9463
subst 9277 9278 347 9439 9464
mulS 323 57
law 9466
subst 9274 9276 347 9465 9467
mp 9255 9273 9468
mp 9020 9469 9463
subst 9254 4653 476 4814 9470
mulS 323 278
law 9472
subst 9251 9253 476 9471 9473
mp 9231 9250 9474
mp 9020 9475 9463
subst 9068 9069 503 9230 9476
mulS 323 279
law 9478
subst 9065 9067 503 9477 9479
mp 9046 9064 9480
mp 9020 9481 9463
subst 9045 4305 519 4468 9482
mulS 323 311
law 9484
subst 9042 9044 519 9483 9485
mp 9021 9041 9486
mp 9020 9487 9463
subst 8857 8858 535 9019 9488
mulS 323 312
law 9490
subst 8854 8856 535 9489 9491
* 0 313
= 2412 9493
spec 72 313 308
spec 9494 323 9495
subst 8852 8853 535 9492 9496
mp 8821 8851 9497
= 8818 0
* 316 313
= 9500 0
* 316 312
+ 9502 316
= 9503 0
+ 473 316
= 9505 0
+ 473 315
s 9507
= 9508 177
= 9507 0
+ 473 314
s 9511
= 9512 177
= 9511 0
+ 473 313
s 9515
= 9516 177
= 9515 0
+ 473 312
s 9519
= 9520 177
= 9519 0
+ 473 311
s 9523
= 9524 177
= 9523 0
+ 473 279
s 9527
= 9528 177
= 9527 0
+ 473 278
s 9531
= 9532 177
= 9531 0
+ 473 57
s 9535
= 9536 177
= 9535 0
+ 473 1
s 9539
= 9540 177
spec 3 473 308
refl 9540
law 9543
subst 9541 9539 473 9542 9544
addS 473 1
law 9546
subst 9538 9540 474 9545 9547
refl 9536
law 9549
subst 9537 9535 474 9548 9550
addS 473 57
law 9552
subst 9534 9536 475 9551 9553
refl 9532
law 9555
subst 9533 9531 475 9554 9556
addS 473 278
law 9558
subst 9530 9532 476 9557 9559
refl 9528
law 9561
subst 9529 9527 476 9560 9562
addS 473 279
law 9564
subst 9526 9528 477 9563 9565
refl 9524
law 9567
subst 9525 9523 477 9566 9568
addS 473 311
law 9570
subst 9522 9524 478 9569 9571
refl 9520
law 9573
subst 9521 9519 478 9572 9574
addS 473 312
law 9576
subst 9518 9520 479 9575 9577
refl 9516
law 9579
subst 9517 9515 479 9578 9580
addS 473 313
law 9582
subst 9514 9516 480 9581 9583
refl 9512
law 9585
subst 9513 9511 480 9584 9586
addS 473 314
law 9588
subst 9510 9512 492 9587 9589
refl 9508
law 9591
subst 9509 9507 492 9590 9592
addS 473 315
law 9594
subst 9506 9508 493 9593 9595
= 316 316
= 9502 473
= 316 0
+ 473 0
= 9503 9600
imp 9599 9601
imp 9598 9602
= 9502 8
= 9503 11
imp 9599 9605
imp 9604 9606
all 9607
+ 9502 20
= 9609 11
imp 213 9610
imp 9604 9611
all 9612
all 9613
spec 220 9502 308
spec 9614 316 9615
spec 9608 473 9616
spec 9603 316 9617
= 9502 0
* 316 311
+ 9620 316
= 9621 0
+ 464 316
= 9623 0
+ 464 315
s 9625
= 9626 177
= 9625 0
+ 464 314
s 9629
= 9630 177
= 9629 0
+ 464 313
s 9633
= 9634 177
= 9633 0
+ 464 312
s 9637
= 9638 177
= 9637 0
+ 464 311
s 9641
= 9642 177
= 9641 0
+ 464 279
s 9645
= 9646 177
= 9645 0
+ 464 278
s 9649
= 9650 177
= 9649 0
+ 464 57
s 9653
= 9654 177
= 9653 0
+ 464 1
s 9657
= 9658 177
spec 3 464 308
refl 9658
law 9661
subst 9659 9657 464 9660 9662
addS 464 1
law 9664
subst 9656 9658 465 9663 9665
refl 9654
law 9667
subst 9655 9653 465 9666 9668
addS 464 57
law 9670
subst 9652 9654 466 9669 9671
refl 9650
law 9673
subst 9651 9649 466 9672 9674
addS 464 278
law 9676
subst 9648 9650 467 9675 9677
refl 9646
law 9679
subst 9647 9645 467 9678 9680
addS 464 279
law 9682
subst 9644 9646 468 9681 9683
refl 9642
law 9685
subst 9643 9641 468 9684 9686
addS 464 311
law 9688
subst 9640 9642 469 9687 9689
refl 9638
law 9691
subst 9639 9637 469 9690 9692
addS 464 312
law 9694
subst 9636 9638 470 9693 9695
refl 9634
law 9697
subst 9635 9633 470 9696 9698
addS 464 313
law 9700
subst 9632 9634 471 9699 9701
refl 9630
law 9703
subst 9631 9629 471 9702 9704
addS 464 314
law 9706
subst 9628 9630 472 9705 9707
refl 9626
law 9709
subst 9627 9625 472 9708 9710
addS 464 315
law 9712
subst 9624 9626 473 9711 9713
= 9620 464
+ 464 0
= 9621 9716
imp 9599 9717
imp 9715 9718
= 9620 8
= 9621 11
imp 9599 9721
imp 9720 9722
all 9723
+ 9620 20
= 9725 11
imp 213 9726
imp 9720 9727
all 9728
all 9729
spec 220 9620 308
spec 9730 316 9731
spec 9724 464 9732
spec 9719 316 9733
= 9620 0
* 316 279
+ 9736 316
= 9737 0
+ 342 316
= 9739 0
+ 342 315
s 9741
= 9742 177
= 9741 0
+ 342 314
s 9745
= 9746 177
= 9745 0
+ 342 313
s 9749
= 9750 177
= 9749 0
+ 342 312
s 9753
= 9754 177
= 9753 0
+ 342 311
s 9757
= 9758 177
= 9757 0
+ 342 279
s 9761
= 9762 177
= 9761 0
+ 342 278
s 9765
= 9766 177
= 9765 0
+ 342 57
s 9769
= 9770 177
= 9769 0
+ 342 1
s 9773
= 9774 177
spec 3 342 308
refl 9774
law 9777
subst 9775 9773 342 9776 9778
addS 342 1
law 9780
subst 9772 9774 343 9779 9781
refl 9770
law 9783
subst 9771 9769 343 9782 9784
addS 342 57
law 9786
subst 9768 9770 344 9785 9787
refl 9766
law 9789
subst 9767 9765 344 9788 9790
addS 342 278
law 9792
subst 9764 9766 345 9791 9793
refl 9762
law 9795
subst 9763 9761 345 9794 9796
addS 342 279
law 9798
subst 9760 9762 346 9797 9799
refl 9758
law 9801
subst 9759 9757 346 9800 9802
addS 342 311
law 9804
subst 9756 9758 347 9803 9805
refl 9754
law 9807
subst 9755 9753 347 9806 9808
addS 342 312
law 9810
subst 9752 9754 461 9809 9811
refl 9750
law 9813
subst 9751 9749 461 9812 9814
addS 342 313
law 9816
subst 9748 9750 462 9815 9817
refl 9746
law 9819
subst 9747 9745 462 9818 9820
addS 342 314
law 9822
subst 9744 9746 463 9821 9823
refl 9742
law 9825
subst 9743 9741 463 9824 9826
addS 342 315
law 9828
subst 9740 9742 464 9827 9829
= 9736 342
+ 342 0
= 9737 9832
imp 9599 9833
imp 9831 9834
= 9736 8
= 9737 11
imp 9599 9837
imp 9836 9838
all 9839
+ 9736 20
= 9841 11
imp 213 9842
imp 9836 9843
all 9844
all 9845
spec 220 9736 308
spec 9846 316 9847
spec 9840 342 9848
spec 9835 316 9849
= 9736 0
* 316 278
+ 9852 316
= 9853 0
= 9852 331
= 9853 1054
imp 9599 9856
imp 9855 9857
= 9852 8
= 9853 11
imp 9599 9860
imp 9859 9861
all 9862
+ 9852 20
= 9864 11
imp 213 9865
imp 9859 9866
all 9867
all 9868
spec 220 9852 308
spec 9869 316 9870
spec 9863 331 9871
spec 9858 316 9872
= 9852 0
* 316 57
+ 9875 316
= 9876 0
+ 316 316
= 9878 0
+ 316 315
s 9880
= 9881 177
= 9880 0
+ 316 314
s 9884
= 9885 177
= 9884 0
+ 316 313
s 9888
= 9889 177
= 9888 0
+ 316 312
s 9892
= 9893 177
= 9892 0
+ 316 311
s 9896
= 9897 177
= 9896 0
+ 316 279
s 9900
= 9901 177
= 9900 0
+ 316 278
s 9904
= 9905 177
= 9904 0
+ 316 57
s 9908
= 9909 177
= 9908 0
+ 316 1
s 9912
= 9913 177
spec 3 316 308
refl 9913
law 9916
subst 9914 9912 316 9915 9917
addS 316 1
law 9919
subst 9911 9913 317 9918 9920
refl 9909
law 9922
subst 9910 9908 317 9921 9923
addS 316 57
law 9925
subst 9907 9909 318 9924 9926
refl 9905
law 9928
subst 9906 9904 318 9927 9929
addS 316 278
law 9931
subst 9903 9905 319 9930 9932
refl 9901
law 9934
subst 9902 9900 319 9933 9935
addS 316 279
law 9937
subst 9899 9901 320 9936 9938
refl 9897
law 9940
subst 9898 9896 320 9939 9941
addS 316 311
law 9943
subst 9895 9897 321 9942 9944
refl 9893
law 9946
subst 9894 9892 321 9945 9947
addS 316 312
law 9949
subst 9891 9893 322 9948 9950
refl 9889
law 9952
subst 9890 9888 322 9951 9953
addS 316 313
law 9955
subst 9887 9889 323 9954 9956
refl 9885
law 9958
subst 9886 9884 323 9957 9959
addS 316 314
law 9961
subst 9883 9885 330 9960 9962
refl 9881
law 9964
subst 9882 9880 330 9963 9965
addS 316 315
law 9967
subst 9879 9881 331 9966 9968
= 9875 316
+ 316 0
= 9876 9971
imp 9599 9972
imp 9970 9973
= 9875 8
= 9876 11
imp 9599 9976
imp 9975 9977
all 9978
+ 9875 20
= 9980 11
imp 213 9981
imp 9975 9982
all 9983
all 9984
spec 220 9875 308
spec 9985 316 9986
spec 9979 316 9987
spec 9974 316 9988
spec 59 316 308
mp 9970 9989 9990
refl 316
law 9992
mp 9597 9991 9993
subst 9877 9878 331 9969 9994
mulS 316 57
law 9996
subst 9874 9876 331 9995 9997
mp 9855 9873 9998
mp 9597 9999 9993
subst 9854 1865 342 1956 10000
mulS 316 278
law 10002
subst 9851 9853 342 10001 10003
mp 9831 9850 10004
mp 9597 10005 9993
subst 9738 9739 464 9830 10006
mulS 316 279
law 10008
subst 9735 9737 464 10007 10009
mp 9715 9734 10010
mp 9597 10011 9993
subst 9622 9623 473 9714 10012
mulS 316 311
law 10014
subst 9619 9621 473 10013 10015
mp 9598 9618 10016
mp 9597 10017 9993
subst 9504 9505 493 9596 10018
mulS 316 312
law 10020
subst 9501 9503 493 10019 10021
spec 9494 316 9495
subst 9499 9500 493 10022 10023
mp 8819 9498 10024
mp 8789 8817 10025
mp 8759 8788 10026
mp 8722 8757 10027
= 357 8719
= 325 0
= 8715 2412
imp 10030 10031
imp 2188 10032
= 387 0
= 8796 65
imp 10034 10035
imp 2416 10036
all 10037
spec 2428 357 2429
spec 10038 313 10039
spec 10033 8719 10040
mp 2188 10041 2299
+ 356 1
+ 225 10043
+ 600 10044
+ 54 10045
+ 595 316
+ 225 10047
+ 600 10048
+ 54 10049
+ 10046 10050
+ 10045 10049
= 10052 8718
+ 324 1
+ 595 10054
+ 225 10055
+ 613 316
+ 595 10057
+ 225 10058
+ 10056 10059
= 10060 8724
+ 54 10056
+ 54 10059
+ 10062 10063
= 10064 8727
imp 10061 10065
imp 1713 10066
+ 386 1
+ 613 10068
+ 595 10069
+ 636 316
+ 613 10071
+ 595 10072
+ 10070 10073
= 10074 8
+ 54 10070
+ 54 10073
+ 10076 10077
= 10078 1720
imp 10075 10079
imp 1713 10080
all 10081
+ 423 1
+ 636 10083
+ 613 10084
+ 657 316
+ 636 10086
+ 613 10087
+ 10085 10088
= 10089 8
+ 54 10085
+ 54 10088
+ 10091 10092
= 10093 248
imp 10090 10094
imp 1725 10095
all 10096
all 10097
* 323 677
+ 10099 1
+ 657 10100
+ 636 10101
+ 10102 113
= 10103 8
+ 54 10102
+ 10105 685
= 10106 248
imp 10104 10107
imp 1725 10108
all 10109
all 10110
all 10111
spec 1745 10045 1746
spec 10112 10049 10113
spec 10098 1 10114
spec 10082 8718 10115
spec 10067 0 10116
mp 1713 10117 1752
+ 10044 10048
= 10119 8717
+ 10055 10058
= 10121 8723
+ 54 10055
+ 54 10058
+ 10123 10124
= 10125 8762
imp 10122 10126
imp 1713 10127
+ 10069 10072
= 10129 8
+ 54 10069
+ 54 10072
+ 10131 10132
= 10133 1720
imp 10130 10134
imp 1713 10135
all 10136
+ 10084 10087
= 10138 8
+ 54 10084
+ 54 10087
+ 10140 10141
= 10142 248
imp 10139 10143
imp 1725 10144
all 10145
all 10146
+ 10101 113
= 10148 8
+ 54 10101
+ 10150 685
= 10151 248
imp 10149 10152
imp 1725 10153
all 10154
all 10155
all 10156
spec 1745 10044 1746
spec 10157 10048 10158
spec 10147 1 10159
spec 10137 8717 10160
spec 10128 8 10161
mp 1713 10162 1752
+ 10043 10047
= 10164 357
+ 10054 10057
= 10166 325
+ 54 10054
+ 54 10057
+ 10168 10169
= 10170 8791
imp 10167 10171
imp 1713 10172
+ 10068 10071
= 10174 8
+ 54 10068
+ 54 10071
+ 10176 10177
= 10178 1720
imp 10175 10179
imp 1713 10180
all 10181
+ 10083 10086
= 10183 8
+ 54 10083
+ 54 10086
+ 10185 10186
= 10187 248
imp 10184 10188
imp 1725 10189
all 10190
all 10191
+ 10100 113
= 10193 8
+ 54 10100
+ 10195 685
= 10196 248
imp 10194 10197
imp 1725 10198
all 10199
all 10200
all 10201
spec 1745 10043 1746
spec 10202 10047 10203
spec 10192 1 10204
spec 10182 357 10205
spec 10173 20 10206
mp 1713 10207 1752
+ 1 316
= 10209 316
= 9340 323
+ 8822 1
+ 54 316
+ 10212 10213
= 10214 8823
imp 10210 10215
imp 10211 10216
= 10209 8
+ 8822 8
= 10214 10219
imp 10218 10220
imp 10211 10221
all 10222
= 9340 20
= 10214 248
imp 10218 10225
imp 10224 10226
all 10227
all 10228
+ 10212 685
= 10230 248
imp 3031 10231
imp 10224 10232
all 10233
all 10234
all 10235
+ 8822 128
+ 10237 685
= 10238 248
imp 262 10239
imp 10224 10240
all 10241
all 10242
all 10243
all 10244
+ 323 240
= 10246 20
+ 10237 266
= 10248 248
imp 262 10249
imp 10247 10250
all 10251
all 10252
all 10253
all 10254
all 10255
spec 276 323 308
spec 10256 1 10257
spec 10245 1 10258
spec 10236 316 10259
spec 10229 323 10260
spec 10223 316 10261
spec 10217 113 10262
mp 10211 10263 9343
spec 6 316 308
mp 10210 10264 10265
mp 10165 10208 10266
mp 10120 10163 10267
mp 10053 10118 10268
= 316 10050
= 356 10046
+ 600 10056
= 324 10272
+ 10272 0
= 325 10274
imp 9599 10275
imp 10273 10276
= 386 8
= 387 11
imp 9599 10279
imp 10278 10280
all 10281
= 423 8
+ 423 20
= 10284 11
imp 213 10285
imp 10283 10286
all 10287
all 10288
spec 220 356 308
spec 10289 316 10290
spec 10282 10046 10291
spec 10277 10050 10292
= 324 0
* 323 5742
* 323 5741
= 10296 10045
* 323 1
= 10298 1
* 323 5747
= 10300 10056
* 323 5750
= 10302 10062
imp 10301 10303
imp 10299 10304
* 323 5756
= 10306 8
* 323 5759
= 10308 1720
imp 10307 10309
imp 10299 10310
all 10311
= 10298 20
* 323 5766
= 10314 8
* 323 5769
= 10316 248
imp 10315 10317
imp 10313 10318
all 10319
all 10320
= 356 8
* 323 685
= 10323 248
imp 10322 10324
imp 10313 10325
all 10326
all 10327
all 10328
= 324 20
* 323 246
= 10331 248
imp 10322 10332
imp 10330 10333
all 10334
all 10335
all 10336
all 10337
spec 256 323 308
spec 10338 1 10339
spec 10329 5741 10340
spec 10321 1 10341
spec 10312 10045 10342
spec 10305 0 10343
spec 52 323 308
mp 10299 10344 10345
* 323 5740
= 10347 10044
* 323 5746
= 10349 10055
* 323 5798
= 10351 10123
imp 10350 10352
imp 10299 10353
* 323 5755
= 10355 8
* 323 5805
= 10357 1720
imp 10356 10358
imp 10299 10359
all 10360
* 323 5765
= 10362 8
* 323 5813
= 10364 248
imp 10363 10365
imp 10313 10366
all 10367
all 10368
spec 10329 5740 10340
spec 10369 1 10370
spec 10361 10044 10371
spec 10354 8 10372
mp 10299 10373 10345
* 323 5542
= 10375 10043
* 323 5549
= 10377 10054
* 323 5840
= 10379 10168
imp 10378 10380
imp 10299 10381
* 323 5559
= 10383 8
* 323 5847
= 10385 1720
imp 10384 10386
imp 10299 10387
all 10388
* 323 5570
= 10390 8
* 323 5855
= 10392 248
imp 10391 10393
imp 10313 10394
all 10395
all 10396
spec 10329 5542 10340
spec 10397 1 10398
spec 10389 10043 10399
spec 10382 20 10400
mp 10299 10401 10345
* 323 5686
= 10403 10212
imp 10299 10404
imp 9440 10405
= 10298 8
= 10403 10219
imp 10407 10408
imp 9440 10409
all 10410
= 9275 20
= 10403 248
imp 10407 10413
imp 10412 10414
all 10415
all 10416
* 323 2484
= 10418 248
imp 10322 10419
imp 10412 10420
all 10421
all 10422
all 10423
spec 10338 57 10339
spec 10424 1 10425
spec 10417 323 10426
spec 10411 1 10427
spec 10406 113 10428
mp 9440 10429 9460
mp 10299 10430 10345
mp 10376 10402 10431
mp 10348 10374 10432
mp 10297 10346 10433
= 324 8822
imp 5905 10435
imp 9020 10436
= 323 8
= 240 0
= 386 65
imp 10439 10440
imp 10438 10441
all 10442
* 323 20
= 10444 65
imp 213 10445
imp 10438 10446
all 10447
all 10448
spec 238 323 308
spec 10449 113 10450
spec 10443 323 10451
spec 10437 5742 10452
mp 9020 10453 9463
mp 5898 10454 5975
subst 10294 10295 10046 10434 10455
mp 10271 10293 10456
= 316 10049
= 316 3367
imp 9599 10459
spec 229 316 3370
spec 10460 10049 10461
= 316 10048
= 316 226
imp 9599 10464
spec 3379 316 3380
spec 10465 10048 10466
= 316 10047
= 316 3376
imp 9599 10469
spec 3389 316 3390
spec 10470 10047 10471
= 316 3386
imp 9599 10473
spec 3399 316 3400
spec 10474 316 10475
mp 9597 10476 9993
mp 10468 10472 10477
mp 10463 10467 10478
mp 10458 10462 10479
mp 10270 10457 10480
subst 10030 10051 8719 10269 10481
mp 10029 10042 10482
subst 8716 8720 8403 10028 10483
* 325 0
* 0 325
= 10485 10486
spec 72 357 308
spec 10487 313 10488
subst 8713 8714 8403 10484 10489
mp 8688 8712 10490
* 314 284
* 314 306
= 10493 0
* 314 2631
* 314 2438
= 10496 8406
* 314 2448
= 10498 8416
* 314 2640
= 10500 8420
imp 10499 10501
imp 3630 10502
* 314 2459
= 10504 8
* 314 2648
= 10506 1720
imp 10505 10507
imp 3630 10508
all 10509
* 314 2473
= 10511 8
* 314 2659
= 10513 248
imp 10512 10514
imp 3644 10515
all 10516
all 10517
spec 3659 2438 3660
spec 10518 1 10519
spec 10510 8406 10520
spec 10503 0 10521
mp 3630 10522 3665
* 314 2437
= 10524 8405
* 314 2447
= 10526 8415
* 314 2513
= 10528 8482
imp 10527 10529
imp 3596 10530
* 314 2458
= 10532 8
* 314 2520
= 10534 8176
imp 10533 10535
imp 3596 10536
all 10537
= 3520 20
* 314 2472
= 10540 8
* 314 2528
= 10542 248
imp 10541 10543
imp 10539 10544
all 10545
all 10546
* 314 2484
= 10548 248
imp 3494 10549
imp 10539 10550
all 10551
all 10552
all 10553
spec 3512 57 3513
spec 10554 2437 10555
spec 10547 314 10556
spec 10538 8405 10557
spec 10531 8 10558
mp 3596 10559 3617
* 314 2436
= 10561 8404
* 314 2446
= 10563 8414
* 314 2544
= 10565 8539
imp 10564 10566
imp 3596 10567
* 314 2457
= 10569 8
* 314 2551
= 10571 8176
imp 10570 10572
imp 3596 10573
all 10574
* 314 2471
= 10576 8
* 314 2559
= 10578 248
imp 10577 10579
imp 10539 10580
all 10581
all 10582
spec 10554 2436 10555
spec 10583 314 10584
spec 10575 8404 10585
spec 10568 20 10586
mp 3596 10587 3617
* 314 2573
= 10589 8582
imp 3596 10590
imp 3630 10591
= 10589 1720
imp 3602 10593
imp 3630 10594
all 10595
= 10589 248
imp 3602 10597
imp 3644 10598
all 10599
all 10600
spec 3659 57 3660
spec 10601 1 10602
spec 10596 314 10603
spec 10592 113 10604
mp 3630 10605 3665
mp 3596 10606 3617
mp 10562 10588 10607
mp 10525 10560 10608
mp 10497 10523 10609
= 10493 3720
imp 2858 10611
imp 3595 10612
* 314 280
= 10614 65
imp 5529 10615
imp 3724 10616
all 10617
spec 3736 284 3737
spec 10618 314 10619
spec 10613 2631 10620
mp 3595 10621 3620
mp 2835 10622 3410
subst 10494 10495 8407 10610 10623
* 306 0
* 0 306
= 10625 10626
spec 72 284 308
spec 10627 314 10628
subst 8691 10492 8407 10624 10629
mp 8687 10491 10630
subst 8399 8408 8091 8686 10631
mp 8374 8398 10632
* 334 361
* 334 329
= 10635 0
+ 361 1351
+ 600 10637
+ 54 10638
* 334 10639
* 334 10638
= 10641 8094
+ 329 1360
+ 225 10643
* 334 10644
= 10645 8103
+ 54 10644
* 334 10647
= 10648 8107
imp 10646 10649
imp 3922 10650
+ 391 1373
+ 595 10652
* 334 10653
= 10654 8
+ 54 10653
* 334 10656
= 10657 1720
imp 10655 10658
imp 3922 10659
all 10660
+ 428 1387
+ 613 10662
* 334 10663
= 10664 8
+ 54 10663
* 334 10666
= 10667 248
imp 10665 10668
imp 3936 10669
all 10670
all 10671
spec 3952 10638 3963
spec 10672 1 10673
spec 10661 8094 10674
spec 10651 0 10675
mp 3922 10676 3968
* 334 10637
= 10678 8093
* 334 10643
= 10680 8102
+ 54 10643
* 334 10682
= 10683 8166
imp 10681 10684
imp 3922 10685
* 334 10652
= 10687 8
+ 54 10652
* 334 10689
= 10690 1720
imp 10688 10691
imp 3922 10692
all 10693
* 334 10662
= 10695 8
+ 54 10662
* 334 10697
= 10698 248
imp 10696 10699
imp 3936 10700
all 10701
all 10702
spec 3952 10637 3963
spec 10703 1 10704
spec 10694 8093 10705
spec 10686 8 10706
mp 3922 10707 3968
* 334 279
= 10709 502
+ 2051 1360
* 334 10711
= 10712 8225
imp 4014 10713
imp 10710 10714
+ 2051 1373
* 334 10716
+ 8224 8
= 10717 10718
imp 4020 10719
imp 10710 10720
all 10721
= 10709 20
+ 2051 1387
* 334 10724
= 10725 248
imp 4027 10726
imp 10723 10727
all 10728
all 10729
* 334 2098
= 10731 248
imp 3945 10732
imp 10723 10733
all 10734
all 10735
all 10736
spec 3961 279 3962
spec 10737 1351 10738
spec 10730 502 10739
spec 10722 1351 10740
spec 10715 20 10741
= 10709 0
* 334 278
+ 10744 334
= 10745 0
+ 470 334
= 10747 0
+ 470 333
s 10749
= 10750 177
= 10749 0
+ 470 332
s 10753
= 10754 177
= 10753 0
+ 470 331
s 10757
= 10758 177
= 10757 0
+ 470 330
s 10761
= 10762 177
= 10761 0
+ 470 323
s 10765
= 10766 177
= 10765 0
+ 470 322
s 10769
= 10770 177
= 10769 0
+ 470 321
s 10773
= 10774 177
= 10773 0
+ 470 320
s 10777
= 10778 177
= 10777 0
+ 470 319
s 10781
= 10782 177
= 10781 0
+ 470 318
s 10785
= 10786 177
= 10785 0
+ 470 317
s 10789
= 10790 177
= 10789 0
+ 470 316
s 10793
= 10794 177
= 10793 0
+ 470 315
s 10797
= 10798 177
= 10797 0
+ 470 314
s 10801
= 10802 177
= 10801 0
+ 470 313
s 10805
= 10806 177
= 10805 0
+ 470 312
s 10809
= 10810 177
= 10809 0
+ 470 311
s 10813
= 10814 177
= 10813 0
+ 470 279
s 10817
= 10818 177
= 10817 0
+ 470 278
s 10821
= 10822 177
= 10821 0
+ 470 57
s 10825
= 10826 177
= 10825 0
+ 470 1
s 10829
= 10830 177
spec 3 470 308
refl 10830
law 10833
subst 10831 10829 470 10832 10834
addS 470 1
law 10836
subst 10828 10830 471 10835 10837
refl 10826
law 10839
subst 10827 10825 471 10838 10840
addS 470 57
law 10842
subst 10824 10826 472 10841 10843
refl 10822
law 10845
subst 10823 10821 472 10844 10846
addS 470 278
law 10848
subst 10820 10822 473 10847 10849
refl 10818
law 10851
subst 10819 10817 473 10850 10852
addS 470 279
law 10854
subst 10816 10818 474 10853 10855
refl 10814
law 10857
subst 10815 10813 474 10856 10858
addS 470 311
law 10860
subst 10812 10814 475 10859 10861
refl 10810
law 10863
subst 10811 10809 475 10862 10864
addS 470 312
law 10866
subst 10808 10810 476 10865 10867
refl 10806
law 10869
subst 10807 10805 476 10868 10870
addS 470 313
law 10872
subst 10804 10806 477 10871 10873
refl 10802
law 10875
subst 10803 10801 477 10874 10876
addS 470 314
law 10878
subst 10800 10802 478 10877 10879
refl 10798
law 10881
subst 10799 10797 478 10880 10882
addS 470 315
law 10884
subst 10796 10798 479 10883 10885
refl 10794
law 10887
subst 10795 10793 479 10886 10888
addS 470 316
law 10890
subst 10792 10794 480 10889 10891
refl 10790
law 10893
subst 10791 10789 480 10892 10894
addS 470 317
law 10896
subst 10788 10790 492 10895 10897
refl 10786
law 10899
subst 10787 10785 492 10898 10900
addS 470 318
law 10902
subst 10784 10786 493 10901 10903
refl 10782
law 10905
subst 10783 10781 493 10904 10906
addS 470 319
law 10908
subst 10780 10782 494 10907 10909
refl 10778
law 10911
subst 10779 10777 494 10910 10912
addS 470 320
law 10914
subst 10776 10778 495 10913 10915
refl 10774
law 10917
subst 10775 10773 495 10916 10918
addS 470 321
law 10920
subst 10772 10774 496 10919 10921
refl 10770
law 10923
subst 10771 10769 496 10922 10924
addS 470 322
law 10926
subst 10768 10770 497 10925 10927
refl 10766
law 10929
subst 10767 10765 497 10928 10930
addS 470 323
law 10932
subst 10764 10766 498 10931 10933
refl 10762
law 10935
subst 10763 10761 498 10934 10936
addS 470 330
law 10938
subst 10760 10762 499 10937 10939
refl 10758
law 10941
subst 10759 10757 499 10940 10942
addS 470 331
law 10944
subst 10756 10758 500 10943 10945
refl 10754
law 10947
subst 10755 10753 500 10946 10948
addS 470 332
law 10950
subst 10752 10754 501 10949 10951
refl 10750
law 10953
subst 10751 10749 501 10952 10954
addS 470 333
law 10956
subst 10748 10750 502 10955 10957
= 10744 470
= 334 0
+ 470 0
= 10745 10961
imp 10960 10962
imp 10959 10963
= 10744 8
= 10745 11
imp 10960 10966
imp 10965 10967
all 10968
+ 10744 20
= 10970 11
imp 213 10971
imp 10965 10972
all 10973
all 10974
spec 220 10744 308
spec 10975 334 10976
spec 10969 470 10977
spec 10964 334 10978
= 10744 0
+ 3972 334
= 10981 0
+ 334 334
= 10983 0
+ 334 333
s 10985
= 10986 177
= 10985 0
+ 334 332
s 10989
= 10990 177
= 10989 0
s 1474
= 10993 177
refl 10993
law 10995
subst 10994 1474 467 1655 10996
addS 334 331
law 10998
subst 10992 10993 468 10997 10999
refl 10990
law 11001
subst 10991 10989 468 11000 11002
addS 334 332
law 11004
subst 10988 10990 469 11003 11005
refl 10986
law 11007
subst 10987 10985 469 11006 11008
addS 334 333
law 11010
subst 10984 10986 470 11009 11011
+ 334 0
= 10981 11013
imp 10960 11014
imp 3973 11015
= 3972 8
= 10981 11
imp 10960 11018
imp 11017 11019
all 11020
+ 3972 20
= 11022 11
imp 213 11023
imp 11017 11024
all 11025
all 11026
spec 220 3972 308
spec 11027 334 11028
spec 11021 334 11029
spec 11016 334 11030
mp 3973 11031 4009
mp 4062 11032 4081
subst 10982 10983 470 11012 11033
mulS 334 57
law 11035
subst 10980 10981 470 11034 11036
mp 10959 10979 11037
mp 4062 11038 4081
subst 10746 10747 502 10958 11039
mulS 334 278
law 11041
subst 10743 10745 502 11040 11042
mp 10710 10742 11043
mp 4012 11044 4058
mp 10679 10708 11045
mp 10642 10677 11046
= 361 10639
= 329 0
= 10635 1424
imp 11049 11050
imp 4062 11051
= 391 0
* 334 391
= 11054 65
imp 11053 11055
imp 4066 11056
all 11057
spec 4075 361 4076
spec 11058 334 11059
spec 11052 10639 11060
mp 4062 11061 4081
* 279 3075
* 279 3074
= 11064 10638
* 279 3081
= 11066 10644
* 279 3085
= 11068 10647
imp 11067 11069
imp 2572 11070
* 279 3091
= 11072 8
* 279 3095
= 11074 1720
imp 11073 11075
imp 2572 11076
all 11077
* 279 3102
= 11079 8
* 279 3106
= 11081 248
imp 11080 11082
imp 2583 11083
all 11084
all 11085
spec 2595 3074 2596
spec 11086 1 11087
spec 11078 10638 11088
spec 11071 0 11089
mp 2572 11090 2601
* 279 2859
= 11092 10637
* 279 2868
= 11094 10643
* 279 3135
= 11096 10682
imp 11095 11097
imp 2572 11098
* 279 2880
= 11100 8
* 279 3143
= 11102 1720
imp 11101 11103
imp 2572 11104
all 11105
* 279 2893
= 11107 8
* 279 3152
= 11109 248
imp 11108 11110
imp 2583 11111
all 11112
all 11113
spec 2595 2859 2596
spec 11114 1 11115
spec 11106 10637 11116
spec 11099 8 11117
mp 2572 11118 2601
* 279 1351
= 11120 1351
* 279 1360
= 11122 1360
* 279 2975
= 11124 10711
imp 11123 11125
imp 2444 11126
* 279 1373
= 11128 8
* 279 2983
= 11130 2464
imp 11129 11131
imp 2444 11132
all 11133
* 279 1387
= 11135 8
* 279 2992
= 11137 248
imp 11136 11138
imp 2469 11139
all 11140
all 11141
spec 2491 1351 2502
spec 11142 279 11143
spec 11134 1351 11144
spec 11127 20 11145
mp 2444 11146 2507
* 279 1714
= 11148 1714
imp 2572 11149
imp 2572 11150
= 2571 8
= 11148 1720
imp 11152 11153
imp 2572 11154
all 11155
= 11148 248
imp 11152 11157
imp 2583 11158
all 11159
all 11160
spec 2595 1 2596
spec 11161 1 11162
spec 11156 1 11163
spec 11151 113 11164
mp 2572 11165 2601
mp 2572 11166 2601
mp 11121 11147 11167
mp 11093 11119 11168
mp 11065 11091 11169
= 329 2051
imp 3234 11171
imp 2608 11172
= 391 65
imp 5905 11174
imp 2613 11175
all 11176
spec 2623 20 2624
spec 11177 279 11178
spec 11173 3075 11179
mp 2608 11180 2629
mp 3226 11181 3310
subst 11049 11063 10639 11170 11182
mp 11048 11062 11183
subst 10636 10640 8095 11047 11184
* 329 0
* 0 329
= 11186 11187
spec 72 361 308
spec 11188 334 11189
subst 8377 10634 8095 11185 11190
mp 8373 10633 11191
subst 8088 8096 7499 8372 11192
mp 8063 8087 11193
* 347 305
* 347 284
= 11196 0
+ 2434 2862
+ 61 11198
* 347 11199
* 347 11198
= 11201 7502
+ 2435 2870
* 347 11203
= 11204 7512
+ 61 11203
* 347 11206
= 11207 7516
imp 11205 11208
imp 4911 11209
+ 2445 2882
* 347 11211
= 11212 8
+ 61 11211
* 347 11214
= 11215 649
imp 11213 11216
imp 4911 11217
all 11218
= 4588 20
+ 2456 2895
* 347 11221
= 11222 8
+ 61 11221
* 347 11224
= 11225 248
imp 11223 11226
imp 11220 11227
all 11228
all 11229
* 347 2484
= 11231 248
imp 4141 11232
imp 11220 11233
all 11234
all 11235
all 11236
spec 4158 57 4159
spec 11237 11198 11238
spec 11230 347 11239
spec 11219 7502 11240
spec 11210 0 11241
mp 4911 11242 4931
* 347 2862
= 11244 7501
* 347 2870
= 11246 7511
+ 61 2870
* 347 11248
= 11249 7579
imp 11247 11250
imp 4911 11251
* 347 2882
= 11253 8
+ 61 2882
* 347 11255
= 11256 649
imp 11254 11257
imp 4911 11258
all 11259
* 347 2895
= 11261 8
+ 61 2895
* 347 11263
= 11264 248
imp 11262 11265
imp 11220 11266
all 11267
all 11268
spec 11237 2862 11238
spec 11269 347 11270
spec 11260 7501 11271
spec 11252 8 11272
mp 4911 11273 4931
* 347 2436
= 11275 7500
* 347 2446
= 11277 7510
* 347 2976
= 11279 7654
imp 11278 11280
imp 4104 11281
* 347 2457
= 11283 8
* 347 2984
= 11285 1720
imp 11284 11286
imp 4104 11287
all 11288
* 347 2471
= 11290 8
* 347 2993
= 11292 248
imp 11291 11293
imp 4126 11294
all 11295
all 11296
spec 4148 2436 4160
spec 11297 1 11298
spec 11289 7500 11299
spec 11282 20 11300
mp 4104 11301 4165
* 347 2573
= 11303 7707
imp 4911 11304
imp 4104 11305
= 11303 1720
imp 4916 11307
imp 4104 11308
all 11309
= 11303 248
imp 4916 11311
imp 4126 11312
all 11313
all 11314
spec 4148 57 4160
spec 11315 1 11316
spec 11310 347 11317
spec 11306 113 11318
mp 4104 11319 4165
mp 4911 11320 4931
mp 11276 11302 11321
mp 11245 11274 11322
mp 11202 11243 11323
= 305 11199
= 284 0
= 11196 490
imp 11326 11327
imp 4565 11328
* 347 306
= 11330 65
imp 2858 11331
imp 5146 11332
all 11333
spec 5158 305 5159
spec 11334 347 11335
spec 11329 11199 11336
mp 4565 11337 4934
+ 61 3076
+ 11339 2864
+ 3076 2863
= 11341 11198
+ 3082 2871
= 11343 11203
+ 61 3082
+ 11345 2875
= 11346 11206
imp 11344 11347
imp 2700 11348
+ 3092 2883
= 11350 8
+ 61 3092
+ 11352 2887
= 11353 2651
imp 11351 11354
imp 2700 11355
all 11356
+ 3103 2896
= 11358 8
+ 61 3103
+ 11360 2900
= 11361 248
imp 11359 11362
imp 2714 11363
all 11364
all 11365
+ 657 2907
+ 2470 11367
+ 11368 113
= 11369 8
+ 61 11368
+ 11371 685
= 11372 248
imp 11370 11373
imp 2714 11374
all 11375
all 11376
all 11377
spec 2741 3076 2754
spec 11378 2863 11379
spec 11366 57 11380
spec 11357 11198 11381
spec 11349 0 11382
mp 2700 11383 2760
+ 1352 2862
= 11385 2862
+ 1361 2870
= 11387 2870
+ 3136 2931
= 11389 11248
imp 11388 11390
imp 2700 11391
+ 1374 2882
= 11393 8
+ 3144 2939
= 11395 2651
imp 11394 11396
imp 2700 11397
all 11398
+ 1388 2895
= 11400 8
+ 3153 2948
= 11402 248
imp 11401 11403
imp 2714 11404
all 11405
all 11406
+ 11367 113
= 11408 8
+ 61 11367
+ 11410 685
= 11411 248
imp 11409 11412
imp 2714 11413
all 11414
all 11415
all 11416
spec 2741 1352 2754
spec 11417 2862 11418
spec 11407 57 11419
spec 11399 2862 11420
spec 11392 8 11421
mp 2700 11422 2760
+ 1665 2976
= 11424 2976
imp 2974 11425
imp 1713 11426
+ 1672 2984
= 11428 1720
imp 2982 11429
imp 1713 11430
all 11431
+ 1682 2993
= 11433 248
imp 2991 11434
imp 1725 11435
all 11436
all 11437
+ 54 2907
+ 11439 685
= 11440 248
imp 3001 11441
imp 1725 11442
all 11443
all 11444
all 11445
spec 1745 1351 1746
spec 11446 2436 11447
spec 11438 1 11448
spec 11432 2436 11449
spec 11427 20 11450
mp 1713 11451 1752
mp 2972 11452 3045
mp 11386 11423 11453
mp 11342 11384 11454
= 11 11339
+ 2434 3082
= 21 11457
+ 11457 0
= 284 11459
imp 3053 11460
imp 11458 11461
= 214 8
= 306 11
imp 3053 11464
imp 11463 11465
all 11466
+ 261 20
= 11468 11
imp 213 11469
imp 262 11470
all 11471
all 11472
spec 220 11 308
spec 11473 57 11474
spec 11467 11339 11475
spec 11462 2864 11476
= 21 0
+ 3077 2632
+ 3076 1787
= 11480 3076
+ 3082 1794
= 11482 3082
+ 3086 2641
= 11484 11345
imp 11483 11485
imp 2637 11486
+ 3092 1803
= 11488 8
+ 3096 2649
= 11490 2651
imp 11489 11491
imp 2637 11492
all 11493
+ 3103 1814
= 11495 8
+ 3107 2660
= 11497 248
imp 11496 11498
imp 2656 11499
all 11500
all 11501
+ 54 11368
+ 11503 2484
= 11504 248
imp 11370 11505
imp 2656 11506
all 11507
all 11508
all 11509
spec 2688 3076 2689
spec 11510 1787 11511
spec 11502 57 11512
spec 11494 3076 11513
spec 11487 0 11514
mp 2637 11515 2695
+ 1352 1352
= 11517 1352
+ 1361 1361
= 11519 1361
+ 3136 1988
= 11521 3136
imp 11520 11522
imp 2700 11523
+ 1374 1374
= 11525 8
+ 3144 1993
= 11527 2651
imp 11526 11528
imp 2700 11529
all 11530
+ 1388 1388
= 11532 8
+ 3153 1999
= 11534 248
imp 11533 11535
imp 2714 11536
all 11537
all 11538
spec 11417 1352 11418
spec 11539 57 11540
spec 11531 1352 11541
spec 11524 8 11542
mp 2700 11543 2760
+ 1665 1665
= 11545 1665
imp 3177 11546
imp 1713 11547
+ 1672 1672
= 11549 1720
imp 3183 11550
imp 1713 11551
all 11552
+ 1682 1682
= 11554 248
imp 3190 11555
imp 1725 11556
all 11557
all 11558
spec 11446 1351 11447
spec 11559 1 11560
spec 11553 1351 11561
spec 11548 20 11562
mp 1713 11563 1752
mp 3175 11564 3221
mp 11518 11544 11565
mp 11481 11516 11566
= 20 3312
+ 3312 0
= 21 11569
imp 105 11570
imp 11568 11571
= 134 11
imp 213 11573
imp 3233 11574
all 11575
all 11576
spec 220 8 308
spec 11577 0 11578
spec 218 3077 11579
spec 11572 2632 11580
mp 3225 11581 3362
mp 2834 11582 3444
subst 11478 11479 11339 11567 11583
mp 11456 11477 11584
mp 3049 11585 3408
subst 11326 11340 11199 11455 11586
mp 11325 11338 11587
subst 11197 11200 7503 11324 11588
* 284 0
* 0 284
= 11590 11591
spec 72 305 308
spec 11592 347 11593
subst 8066 11195 7503 11589 11594
mp 8062 11194 11595
subst 7481 7504 7260 8061 11596
mp 7480 7494 11597
subst 7256 7261 6005 7479 11598
spec 223 365 308
subst 7253 7254 6005 11599 11600
mp 7226 7252 11601
+ 225 6006
+ 600 11603
+ 54 11604
+ 481 1351
+ 600 11606
+ 54 11607
+ 11605 11608
+ 11604 11607
= 11610 6008
+ 595 6017
+ 225 11612
+ 486 1360
+ 225 11614
+ 11613 11615
= 11616 6019
+ 54 11613
+ 54 11615
+ 11618 11619
= 11620 6023
imp 11617 11621
imp 1713 11622
+ 613 6033
+ 595 11624
+ 6032 1373
+ 595 11626
+ 11625 11627
= 11628 8
+ 54 11625
+ 54 11627
+ 11630 11631
= 11632 1720
imp 11629 11633
imp 1713 11634
all 11635
+ 636 6050
+ 613 11637
+ 6049 1387
+ 613 11639
+ 11638 11640
= 11641 8
+ 54 11638
+ 54 11640
+ 11643 11644
= 11645 248
imp 11642 11646
imp 1725 11647
all 11648
all 11649
+ 678 480
+ 657 11651
+ 636 11652
+ 11653 113
= 11654 8
+ 54 11653
+ 11656 685
= 11657 248
imp 11655 11658
imp 1725 11659
all 11660
all 11661
all 11662
spec 1745 11604 1746
spec 11663 11607 11664
spec 11650 1 11665
spec 11636 6008 11666
spec 11623 0 11667
mp 1713 11668 1752
+ 11603 11606
= 11670 6007
+ 11612 11614
= 11672 6018
+ 54 11612
+ 54 11614
+ 11674 11675
= 11676 6089
imp 11673 11677
imp 1713 11678
+ 11624 11626
= 11680 8
+ 54 11624
+ 54 11626
+ 11682 11683
= 11684 1720
imp 11681 11685
imp 1713 11686
all 11687
+ 11637 11639
= 11689 8
+ 54 11637
+ 54 11639
+ 11691 11692
= 11693 248
imp 11690 11694
imp 1725 11695
all 11696
all 11697
+ 11652 113
= 11699 8
+ 54 11652
+ 11701 685
= 11702 248
imp 11700 11703
imp 1725 11704
all 11705
all 11706
all 11707
spec 1745 11603 1746
spec 11708 11606 11709
spec 11698 1 11710
spec 11688 6007 11711
spec 11679 8 11712
mp 1713 11713 1752
+ 6006 1351
= 11715 6006
+ 1 472
= 11717 472
+ 6017 1360
= 11719 6017
+ 54 6017
+ 6137 1360
+ 11721 11722
= 11723 6138
imp 11720 11724
imp 11718 11725
+ 6033 1373
= 11727 8
+ 54 6033
+ 6137 1373
+ 11729 11730
+ 6137 8
= 11731 11732
imp 11728 11733
imp 11718 11734
all 11735
= 11717 20
+ 6050 1387
= 11738 8
+ 54 6050
+ 6137 1387
+ 11740 11741
= 11742 248
imp 11739 11743
imp 11737 11744
all 11745
all 11746
+ 11651 113
= 11748 8
+ 54 11651
+ 11750 6166
= 11751 248
imp 11749 11752
imp 11737 11753
all 11754
all 11755
all 11756
+ 1093 6166
= 11758 248
imp 262 11759
imp 11737 11760
all 11761
all 11762
all 11763
all 11764
spec 1112 472 1113
spec 11765 6006 11766
spec 11757 1351 11767
spec 11747 472 11768
spec 11736 6006 11769
spec 11726 20 11770
spec 6 472 308
mp 11718 11771 11772
+ 480 1
= 11774 480
+ 6647 1714
= 11776 6647
imp 11775 11777
imp 1713 11778
= 11774 8
= 11776 1720
imp 11780 11781
imp 1713 11782
all 11783
= 11776 248
imp 11780 11785
imp 1725 11786
all 11787
all 11788
+ 480 113
= 11790 8
+ 6647 685
= 11792 248
imp 11791 11793
imp 1725 11794
all 11795
all 11796
all 11797
spec 1745 480 1746
spec 11798 1 11799
spec 11789 1 11800
spec 11784 480 11801
spec 11779 113 11802
mp 1713 11803 1752
spec 3 480 308
mp 11775 11804 11805
mp 11716 11773 11806
mp 11671 11714 11807
mp 11611 11669 11808
= 481 11608
= 480 11605
+ 600 11613
= 480 11812
= 486 0
+ 11812 0
= 487 11815
imp 11814 11816
imp 11813 11817
= 480 8
= 6032 0
= 7235 11
imp 11820 11821
imp 11819 11822
all 11823
+ 480 20
= 11825 11
imp 213 11826
imp 11819 11827
all 11828
all 11829
spec 220 480 308
spec 11830 481 11831
spec 11824 11605 11832
spec 11818 11608 11833
= 480 11604
= 480 0
= 480 3367
imp 11836 11837
spec 229 480 3370
spec 11838 11604 11839
= 480 11603
= 480 226
imp 11836 11842
spec 3379 480 3380
spec 11843 11603 11844
= 480 6006
= 480 3376
imp 11836 11847
spec 3389 480 3390
spec 11848 6006 11849
= 480 480
= 480 3386
imp 11836 11852
spec 3399 480 3400
spec 11853 480 11854
refl 480
law 11856
mp 11851 11855 11857
mp 11846 11850 11858
mp 11841 11845 11859
mp 11835 11840 11860
mp 11811 11834 11861
* 472 3075
* 472 3074
= 11864 11607
* 472 1
= 11866 1
* 472 3081
= 11868 11615
* 472 3085
= 11870 11619
imp 11869 11871
imp 11867 11872
* 472 3091
= 11874 8
* 472 3095
= 11876 1720
imp 11875 11877
imp 11867 11878
all 11879
= 11866 20
* 472 3102
= 11882 8
* 472 3106
= 11884 248
imp 11883 11885
imp 11881 11886
all 11887
all 11888
= 486 8
* 472 685
= 11891 248
imp 11890 11892
imp 11881 11893
all 11894
all 11895
all 11896
= 6032 20
* 472 246
= 11899 248
imp 11890 11900
imp 11898 11901
all 11902
all 11903
all 11904
all 11905
spec 256 472 308
spec 11906 1 11907
spec 11897 3074 11908
spec 11889 1 11909
spec 11880 11607 11910
spec 11873 0 11911
spec 52 472 308
mp 11867 11912 11913
* 472 2859
= 11915 11606
* 472 2868
= 11917 11614
* 472 3135
= 11919 11675
imp 11918 11920
imp 11867 11921
* 472 2880
= 11923 8
* 472 3143
= 11925 1720
imp 11924 11926
imp 11867 11927
all 11928
* 472 2893
= 11930 8
* 472 3152
= 11932 248
imp 11931 11933
imp 11881 11934
all 11935
all 11936
spec 11897 2859 11908
spec 11937 1 11938
spec 11929 11606 11939
spec 11922 8 11940
mp 11867 11941 11913
* 472 1351
= 11943 1351
* 472 57
= 11945 472
* 472 1360
= 11947 1360
* 472 2975
= 11949 11722
imp 11948 11950
imp 11946 11951
* 472 1373
= 11953 8
* 472 2983
= 11955 11732
imp 11954 11956
imp 11946 11957
all 11958
= 11945 20
* 472 1387
= 11961 8
* 472 2992
= 11963 248
imp 11962 11964
imp 11960 11965
all 11966
all 11967
* 472 2484
= 11969 248
imp 11890 11970
imp 11960 11971
all 11972
all 11973
all 11974
spec 11906 57 11907
spec 11975 1351 11976
spec 11968 472 11977
spec 11959 1351 11978
spec 11952 20 11979
spec 59 472 308
mp 11946 11980 11981
* 472 1714
= 11983 1714
imp 11867 11984
imp 11867 11985
= 11866 8
= 11983 1720
imp 11987 11988
imp 11867 11989
all 11990
= 11983 248
imp 11987 11992
imp 11881 11993
all 11994
all 11995
spec 11897 1 11908
spec 11996 1 11997
spec 11991 1 11998
spec 11986 113 11999
mp 11867 12000 11913
mp 11867 12001 11913
mp 11944 11982 12002
mp 11916 11942 12003
mp 11865 11914 12004
= 472 472
= 486 6137
imp 3234 12007
imp 12006 12008
= 472 8
= 6032 65
imp 5905 12011
imp 12010 12012
all 12013
= 481 65
imp 213 12015
imp 12010 12016
all 12017
all 12018
spec 238 472 308
spec 12019 20 12020
spec 12014 472 12021
spec 12009 3075 12022
refl 472
law 12024
mp 12006 12023 12025
mp 3226 12026 3310
subst 11814 11863 11608 12005 12027
mp 11810 11862 12028
subst 7229 11609 6009 11809 12029
mp 7225 11602 12030
subst 489 6010 591 7224 12031
subst 489 591 456 6000 12032
mp 484 485 12033
intro 12034
mp 385 460 12035
+ 375 0
= 12037 348
imp 12038 95
all 12039
imp 12040 95
+ 374 0
= 12042 336
imp 12043 95
all 12044
imp 12045 95
+ 405 0
= 12047 393
imp 12048 95
all 12049
imp 12050 95
+ 406 0
= 12052 8
imp 12053 95
all 12054
imp 12055 95
+ 393 8
= 412 12057
imp 12058 95
all 12059
imp 12060 95
imp 12056 12061
imp 12051 12062
+ 1334 0
= 12064 430
imp 12065 95
all 12066
imp 12067 95
+ 1336 0
+ 430 8
= 12069 12070
imp 12071 95
all 12072
imp 12073 95
imp 109 12074
imp 12068 12075
all 12076
+ 259 57
+ 12078 128
* 279 12079
* 12080 313
* 3778 314
+ 12081 12082
* 240 334
+ 12083 12084
+ 12085 0
= 12086 113
imp 12087 95
all 12088
imp 12089 95
+ 12085 20
+ 12091 0
= 12092 136
imp 12093 95
all 12094
imp 12095 95
imp 109 12096
imp 12090 12097
all 12098
all 12099
spec 145 453 308
spec 12100 363 12101
spec 12077 455 12102
spec 12063 364 12103
+ 373 0
= 12105 335
imp 12106 95
all 12107
imp 12108 95
+ 372 0
= 12110 328
imp 12111 95
all 12112
imp 12113 95
+ 403 0
= 12115 390
imp 12116 95
all 12117
imp 12118 95
+ 404 0
= 12120 8
imp 12121 95
all 12122
imp 12123 95
+ 390 8
= 12047 12125
imp 12126 95
all 12127
imp 12128 95
imp 12124 12129
imp 12119 12130
+ 1332 0
= 12132 427
imp 12133 95
all 12134
imp 12135 95
+ 1774 0
+ 427 8
= 12137 12138
imp 12139 95
all 12140
imp 12141 95
imp 109 12142
imp 12136 12143
all 12144
+ 12083 0
= 12146 113
imp 12147 95
all 12148
imp 12149 95
+ 12083 20
+ 12151 0
= 12152 136
imp 12153 95
all 12154
imp 12155 95
imp 109 12156
imp 12150 12157
all 12158
all 12159
spec 145 451 308
spec 12160 360 12161
spec 12145 452 12162
spec 12131 362 12163
+ 371 0
= 12165 327
imp 12166 95
all 12167
imp 12168 95
+ 369 0
= 12170 326
imp 12171 95
all 12172
imp 12173 95
+ 400 0
= 12175 388
imp 12176 95
all 12177
imp 12178 95
+ 402 0
= 12180 8
imp 12181 95
all 12182
imp 12183 95
+ 388 8
= 12115 12185
imp 12186 95
all 12187
imp 12188 95
imp 12184 12189
imp 12179 12190
+ 1329 0
= 12192 425
imp 12193 95
all 12194
imp 12195 95
+ 2037 0
+ 425 8
= 12197 12198
imp 12199 95
all 12200
imp 12201 95
imp 109 12202
imp 12196 12203
all 12204
+ 12081 0
= 12206 113
imp 12207 95
all 12208
imp 12209 95
+ 12081 20
+ 12211 0
= 12212 136
imp 12213 95
all 12214
imp 12215 95
imp 109 12216
imp 12210 12217
all 12218
all 12219
spec 145 448 308
spec 12220 358 12221
spec 12205 450 12222
spec 12191 359 12223
= 2277 313
imp 12225 95
all 12226
imp 12227 95
+ 368 0
= 12229 325
imp 12230 95
all 12231
imp 12232 95
+ 399 0
= 12234 387
imp 12235 95
all 12236
imp 12237 95
= 2277 8
imp 12239 95
all 12240
imp 12241 95
* 387 8
= 12175 12243
imp 12244 95
all 12245
imp 12246 95
imp 12242 12247
imp 12238 12248
+ 1328 0
= 12250 424
imp 12251 95
all 12252
imp 12253 95
* 1328 20
+ 12255 0
* 424 8
= 12256 12257
imp 12258 95
all 12259
imp 12260 95
imp 109 12261
imp 12254 12262
all 12263
+ 12080 0
= 12265 113
imp 12266 95
all 12267
imp 12268 95
* 12080 20
+ 12270 0
= 12271 149
imp 12272 95
all 12273
imp 12274 95
imp 109 12275
imp 12269 12276
all 12277
all 12278
spec 158 447 308
spec 12279 357 12280
spec 12264 313 12281
spec 12249 313 12282
mp 12233 12283 308
spec 98 313 308
mp 12228 12284 12285
mp 12174 12224 12286
= 3598 314
imp 12288 95
all 12289
imp 12290 95
+ 370 0
= 12292 306
imp 12293 95
all 12294
imp 12295 95
+ 401 0
= 12297 280
imp 12298 95
all 12299
imp 12300 95
= 3598 8
imp 12302 95
all 12303
imp 12304 95
* 280 8
= 12180 12306
imp 12307 95
all 12308
imp 12309 95
imp 12305 12310
imp 12301 12311
+ 1330 0
= 12313 291
imp 12314 95
all 12315
imp 12316 95
* 1330 20
+ 12318 0
* 291 8
= 12319 12320
imp 12321 95
all 12322
imp 12323 95
imp 109 12324
imp 12317 12325
all 12326
+ 3778 0
= 12328 113
imp 12329 95
all 12330
imp 12331 95
* 3778 20
+ 12333 0
= 12334 149
imp 12335 95
all 12336
imp 12337 95
imp 109 12338
imp 12332 12339
all 12340
all 12341
spec 158 449 308
spec 12342 284 12343
spec 12327 314 12344
spec 12312 314 12345
mp 12296 12346 308
spec 98 314 308
mp 12291 12347 12348
mp 12169 12287 12349
mp 12114 12164 12350
= 11013 334
imp 12352 95
all 12353
imp 12354 95
= 28 329
imp 12356 95
all 12357
imp 12358 95
= 114 391
imp 12360 95
all 12361
imp 12362 95
= 11013 8
imp 12364 95
all 12365
imp 12366 95
* 391 8
= 12120 12368
imp 12369 95
all 12370
imp 12371 95
imp 12367 12372
imp 12363 12373
= 129 428
imp 12375 95
all 12376
imp 12377 95
* 428 8
= 148 12379
imp 12380 95
all 12381
imp 12382 95
imp 109 12383
imp 12378 12384
all 12385
+ 240 0
= 12387 113
imp 12388 95
all 12389
imp 12390 95
* 240 20
+ 12392 0
= 12393 149
imp 12394 95
all 12395
imp 12396 95
imp 109 12397
imp 12391 12398
all 12399
all 12400
spec 158 8 308
spec 12401 361 12402
spec 12386 334 12403
spec 12374 334 12404
mp 12359 12405 308
spec 98 334 308
mp 12355 12406 12407
mp 12109 12351 12408
mp 12046 12104 12409
= 4912 347
imp 12411 95
all 12412
imp 12413 95
= 294 306
imp 12415 95
all 12416
imp 12417 95
= 4912 8
imp 12419 95
all 12420
imp 12421 95
* 306 8
= 12052 12423
imp 12424 95
all 12425
imp 12426 95
imp 12422 12427
imp 12418 12428
* 279 12078
s 12430
+ 12431 0
= 12432 280
imp 12433 95
all 12434
imp 12435 95
* 12431 20
+ 12437 0
= 12438 12306
imp 12439 95
all 12440
imp 12441 95
imp 109 12442
imp 12436 12443
all 12444
+ 677 258
+ 12446 57
* 279 12447
s 12448
+ 12449 0
= 12450 113
imp 12451 95
all 12452
imp 12453 95
* 12449 20
+ 12455 0
= 12456 149
imp 12457 95
all 12458
imp 12459 95
imp 109 12460
imp 12454 12461
all 12462
all 12463
spec 158 454 308
spec 12464 305 12465
spec 12445 347 12466
spec 12429 347 12467
mp 288 12468 308
spec 98 347 308
mp 12414 12469 12470
mp 12041 12410 12471
mp 381 12036 12472
mp 355 366 12473
intro 12474
mp 289 310 12475
intro 12476
intro 12477
intro 12478
gen 12479
gen 12480
gen 12481
gen 12482
intro 12483
* 677 8
+ 12485 240
* 258 8
+ 12487 128
+ 12486 12488
= 12489 0
* 259 0
+ 12491 261
* 12446 8
+ 12493 290
= 12494 0
+ 76 261
+ 149 290
+ 149 0
= 12497 12498
refl 12496
law 12500
subst 12499 261 8 308 12501
+ 70 290
= 12494 12503
refl 12492
law 12505
subst 12504 259 20 308 12506
subst 12495 12496 248 12502 12507
* 0 240
* 0 258
+ 113 128
+ 12510 12511
+ 12509 12512
= 0 12494
+ 12509 12510
+ 12515 12511
* 8 258
* 8 677
+ 12517 12518
+ 12519 0
+ 12518 0
+ 12517 12521
= 12520 12522
* 20 677
+ 12524 8
+ 12525 0
+ 12524 11
= 12526 12527
all 12528
spec 26 12509 308
spec 12529 12510 12530
spec 12523 12511 12531
+ 12515 261
+ 12519 290
= 12534 12520
+ 0 240
= 12387 12536
spec 18 128 308
spec 12537 113 12538
refl 12533
law 12540
subst 12535 261 12511 12539 12541
+ 0 290
= 12494 12543
= 12493 0
+ 240 258
* 12546 0
+ 258 677
* 12548 8
= 12549 0
+ 265 263
+ 12487 12485
= 12552 0
+ 12509 263
+ 12517 12485
+ 12517 0
= 12555 12556
* 677 0
* 0 677
= 12558 12559
spec 72 258 308
spec 12560 0 12561
refl 12554
law 12563
subst 12557 263 12510 12562 12564
+ 0 12485
= 12552 12566
= 263 12510
spec 72 240 308
spec 12568 0 12569
refl 12551
law 12571
subst 12567 265 12509 12570 12572
subst 12553 12554 12515 12565 12573
* 12548 0
+ 263 12558
= 12575 12576
+ 677 8
* 12578 0
+ 12558 65
= 12579 12580
all 12581
spec 86 240 308
spec 12582 258 12583
spec 12577 0 12584
subst 12550 12551 12515 12574 12585
= 12493 70
+ 677 0
+ 0 677
= 12588 12589
spec 18 258 308
spec 12590 240 12591
refl 12491
law 12593
subst 12587 259 12546 12592 12594
subst 12545 12547 12515 12586 12595
subst 12544 12491 12515 12596 12506
subst 12495 12533 12516 12542 12597
subst 12495 12516 12513 12532 12598
subst 12514 12492 12513 12599 12506
+ 12510 128
+ 12509 113
+ 12601 12602
+ 12518 240
+ 12517 128
+ 12604 12605
= 12606 0
+ 12509 12511
+ 12510 12608
+ 12518 12556
= 12610 12522
v n8
* 20 12612
+ 12613 11
+ 12613 0
+ 8 12615
= 12614 12616
all 12617
spec 37 12510 308
spec 12618 12509 12619
spec 12611 12511 12620
+ 128 12602
+ 12510 12622
+ 240 12605
+ 12518 12624
= 12625 12521
= 12624 0
+ 12509 261
+ 12517 290
= 12629 12556
refl 12628
law 12631
subst 12630 261 12511 12539 12632
+ 240 12556
+ 12517 12387
= 12634 12635
+ 258 11
+ 258 0
+ 8 12638
= 12637 12639
all 12640
spec 37 128 308
spec 12641 12509 12642
spec 12636 113 12643
subst 12627 12628 12608 12633 12644
refl 12623
law 12646
subst 12626 12622 12608 12645 12647
+ 12604 0
+ 12518 12387
= 12649 12650
+ 12613 8
+ 12652 0
= 12653 12614
all 12654
spec 26 12510 308
spec 12655 128 12656
spec 12651 12602 12657
subst 12607 12623 12609 12648 12658
subst 12607 12609 12513 12621 12659
+ 12601 266
+ 12604 12488
= 12662 12649
+ 0 128
= 12488 12664
refl 266
law 12666
subst 12665 265 12509 12570 12667
refl 12661
law 12669
subst 12663 266 12602 12668 12670
+ 0 12488
= 12489 12672
= 12486 12536
refl 264
law 12675
subst 12674 263 12510 12562 12676
refl 267
law 12678
subst 12673 264 12601 12677 12679
subst 12490 12661 12603 12671 12680
subst 12490 12603 12513 12660 12681
subst 12490 12513 12492 12600 12682
subst 12490 12492 248 12508 12683
intro 12684
intro 12685
gen 12686
gen 12687
gen 12688
gen 12689
gen 12690
gen 12691
gen 12692
mp 277 12484 12693
intro 12694
* 240 8
+ 12696 128
* 258 12697
= 12698 0
* 241 0
+ 12700 243
* 258 240
* 12702 8
* 258 128
+ 12703 12704
= 12705 0
+ 76 243
+ 149 12704
= 12708 12498
refl 12707
law 12710
subst 12709 243 8 308 12711
+ 70 12704
= 12705 12713
refl 12701
law 12715
subst 12714 241 20 308 12716
subst 12706 12707 248 12712 12717
* 128 240
* 0 12719
* 113 240
+ 12720 12721
= 0 12705
+ 12720 243
* 240 258
* 8 12725
+ 12726 12704
+ 12726 0
= 12727 12728
spec 12568 113 12569
refl 12724
law 12731
subst 12729 243 12721 12730 12732
+ 0 12704
= 12705 12734
= 12703 0
* 12719 0
* 12725 8
= 12738 0
* 128 12509
* 240 12517
= 12741 0
* 0 128
* 12743 240
* 8 240
* 12745 0
* 8 265
= 12746 12747
spec 92 0 308
spec 91 128 12749
spec 12748 240 12750
* 245 240
* 12696 258
= 12753 12510
= 265 12509
spec 72 128 308
spec 12755 0 12756
refl 12752
law 12758
subst 12754 245 12743 12757 12759
= 0 12753
* 12696 0
* 240 65
= 12762 12763
* 12487 0
* 258 65
= 12765 12766
all 12767
spec 92 128 308
spec 12768 0 12769
spec 12764 240 12770
subst 12761 12752 12740 12771 12759
subst 12742 12752 12744 12760 12772
subst 12742 12744 12720 12751 12773
* 128 265
* 240 12487
= 12776 265
refl 12775
law 12778
subst 12777 265 12509 12570 12779
* 12725 0
* 240 263
= 12781 12782
spec 12768 240 12769
spec 12783 0 12784
subst 12739 12775 12740 12780 12785
subst 12739 12740 12720 12774 12786
= 12703 70
spec 12568 128 12569
refl 12700
law 12790
subst 12788 241 12719 12789 12791
subst 12736 12737 12720 12787 12792
subst 12735 12700 12720 12793 12716
subst 12706 12724 12722 12733 12794
subst 12723 12701 12722 12795 12716
+ 12743 113
* 240 12797
+ 12745 128
* 258 12799
= 12800 0
* 240 12743
+ 12802 243
* 258 12745
+ 12804 12704
= 12805 0
= 12805 12734
= 12804 0
* 0 241
* 8 12702
= 12810 65
refl 12809
law 12812
subst 12811 241 12719 12789 12813
* 12509 128
* 12517 0
* 8 263
= 12816 12817
spec 91 240 12749
spec 12818 128 12819
* 265 128
* 12487 240
= 12822 12509
refl 12821
law 12824
subst 12823 265 12509 12570 12825
= 0 12822
* 12485 0
* 677 65
= 12828 12829
all 12830
spec 92 240 308
spec 12831 0 12832
spec 12767 128 12833
subst 12827 12821 12802 12834 12825
subst 12808 12821 12815 12826 12835
subst 12808 12815 12809 12820 12836
subst 12808 12809 12720 12814 12837
refl 12803
law 12839
subst 12807 12802 12720 12838 12840
subst 12806 12724 12722 12733 12841
+ 12745 0
* 258 12843
+ 12804 263
= 12844 12845
* 677 11
+ 12485 12558
= 12847 12848
all 12849
spec 80 240 308
spec 12850 12743 12851
spec 12846 113 12852
subst 12801 12803 12722 12842 12853
= 12698 263
= 12697 12664
refl 246
law 12857
subst 12856 245 12743 12757 12858
refl 247
law 12860
subst 12855 246 12797 12859 12861
subst 12699 12798 12722 12854 12862
subst 12699 12722 12701 12796 12863
subst 12699 12701 248 12718 12864
intro 12865
intro 12866
gen 12867
gen 12868
gen 12869
gen 12870
gen 12871
gen 12872
mp 257 12695 12873
intro 12874
* 128 113
= 12876 0
* 8 20
* 20 113
= 12879 76
refl 12878
law 12881
subst 12880 20 0 308 12882
* 0 113
= 12876 12884
refl 232
law 12886
subst 12885 113 8 308 12887
subst 12877 12878 65 12883 12888
intro 12889
intro 12890
gen 12891
gen 12892
gen 12893
gen 12894
mp 239 12875 12895
intro 12896
+ 595 8
= 0 12898
= 12898 0
spec 6 0 308
= 12898 16
refl 226
law 12903
subst 12902 225 1 3335 12904
subst 12900 5 0 12901 12905
subst 12899 226 0 12906 12904
subst 213 0 226 12907 308
intro 12908
gen 12909
gen 12910
gen 12911
mp 231 12897 12912
intro 12913
= 9 0
spec 18 0 308
spec 17 57 12916
+ 8 57
= 0 12918
= 12918 0
s 2
s 3321
= 12922 177
refl 12921
law 12924
subst 12923 2 0 3416 12925
addS 0 1
law 12927
subst 12920 12921 177 12926 12928
refl 5363
law 12930
subst 12919 5363 177 12929 12931
subst 12915 5363 222 12917 12932
gen 12933
mp 224 12914 12934
intro 12935
+ 8 20
+ 20 113
= 12938 28
refl 12937
law 12940
subst 12939 20 0 308 12941
+ 0 113
= 261 12943
refl 214
law 12945
subst 12944 113 8 308 12946
subst 5739 12937 11 12942 12947
intro 12948
intro 12949
gen 12950
gen 12951
gen 12952
gen 12953
mp 221 12936 12954
intro 12955
imp 188 95
spec 206 0 308
spec 205 8 12958
mp 12957 12959 308
mp 196 308 12960
intro 12961
dne 12962
intro 12963
gen 12964
gen 12965
mp 211 12956 12966
intro 12967
= 0 8
imp 12969 95
spec 199 0 308
spec 198 8 12971
imp 122 95
= 11 113
imp 12974 95
all 12975
imp 12976 95
imp 12973 12977
spec 190 8 308
spec 12978 0 12979
mp 184 12980 308
mp 188 12972 12981
imp 213 122
spec 111 8 308
spec 12983 0 12984
refl 0
law 12986
subst 12969 0 8 308 12987
mp 105 12985 12988
mp 109 308 12989
intro 12990
mp 12970 12982 12991
intro 12992
gen 12993
gen 12994
mp 207 12968 12995
intro 12996
s 113
+ 12998 0
= 12999 20
imp 13000 95
all 13001
imp 13002 95
spec 182 0 308
mp 176 13004 308
s 128
+ 13006 0
= 13007 113
imp 13008 95
all 13009
imp 13010 95
spec 13009 0 308
+ 13006 8
= 13013 0
= 0 113
= 0 134
refl 136
law 13017
subst 13016 136 20 308 13018
refl 20
law 13020
subst 13015 20 136 13019 13021
= 13013 129
= 0 20
refl 8
law 13025
subst 13024 8 177 308 13026
+ 57 12943
+ 113 177
+ 128 9
= 0 13030
= 13030 0
+ 113 222
+ 57 8
+ 128 13034
= 13035 0
+ 57 114
+ 128 8
+ 57 13038
= 13039 222
= 129 12664
spec 18 113 308
spec 13041 0 13042
refl 13037
law 13044
subst 13040 114 12943 13043 13045
+ 128 222
+ 57 129
= 13047 13048
+ 240 11
+ 8 12387
= 13050 13051
all 13052
spec 37 113 308
spec 13053 57 13054
spec 13049 0 13055
subst 13036 13037 13028 13046 13056
= 13030 129
refl 13029
law 13059
subst 13058 177 222 12933 13060
subst 13032 13033 13028 13057 13061
subst 13031 13029 13028 13062 13060
+ 2815 0
+ 57 128
+ 13065 8
= 13066 0
+ 13065 0
= 13068 13048
+ 13034 0
+ 57 11
= 13070 13071
all 13072
spec 26 57 308
spec 13073 113 13074
spec 13069 0 13075
subst 13067 13037 13028 13046 13076
= 13013 16
= 13006 0
+ 113 57
spec 13041 57 13042
+ 128 57
= 0 13082
= 13082 0
s 5936
+ 128 1
s 13086
= 13087 177
refl 13085
law 13089
subst 13088 5936 113 5938 13090
addS 113 1
law 13092
subst 13084 13085 12998 13091 13093
refl 13080
law 13095
subst 13083 13080 12998 13094 13096
subst 13079 13080 2815 13081 13097
refl 12999
law 13099
subst 13078 12998 2815 13098 13100
subst 13014 13064 13028 13077 13101
subst 13014 13028 13029 13063 13102
subst 13023 177 8 13027 13103
subst 13014 136 20 13022 13104
mp 13000 13012 13105
intro 13106
mp 13011 308 13107
intro 13108
gen 13109
mp 180 13005 13110
intro 13111
dne 13112
mp 13003 308 13113
intro 13114
= 113 114
subst 12969 0 1 308 12987
= 0 5936
refl 3262
law 13119
subst 13118 3262 20 3264 13120
subst 13116 1 0 13117 13121
subst 3234 28 8 308 13122
mp 40 308 13123
intro 13124
dne 13125
mp 13003 308 13126
intro 13127
mp 176 13115 13128
intro 13129
dne 13130
mp 13003 308 13131
intro 13132
gen 13133
mp 108 308 13134
intro 13135
dne 13136
intro 13137
intro 13138
gen 13139
gen 13140
mp 200 12997 13141
intro 13142
= 11 160
imp 13144 95
all 13145
imp 13146 95
imp 208 13147
all 13148
imp 190 13149
all 13150
imp 103 95
= 11 1
imp 13153 95
all 13154
imp 13155 95
imp 13152 13156
all 13157
ind 190
spec 103 0 308
mp 103 308 13160
intro 13161
dne 13162
intro 13163
gen 13164
mp 13158 13159 13165
= 28 12998
imp 13167 95
all 13168
imp 13169 95
= 11 13006
imp 13171 95
all 13172
imp 13173 95
spec 167 0 308
spec 166 20 13175
= 129 8
imp 13177 95
all 13178
imp 13179 95
imp 13180 95
= 11 128
imp 13182 95
all 13183
imp 13184 95
imp 13181 13185
spec 13186 0 308
= 13007 8
imp 13188 95
all 13189
imp 13190 95
= 13007 9
imp 13192 95
all 13193
imp 13194 95
imp 13180 13195
spec 167 20 308
spec 13196 0 13197
mp 122 13198 308
subst 13191 177 8 13027 13199
mp 13003 308 13200
intro 13201
mp 12973 13187 13202
mp 12977 13176 13203
subst 13174 177 8 13027 13204
mp 13170 308 13205
intro 13206
gen 13207
mp 180 13005 13208
intro 13209
dne 13210
mp 13147 308 13211
intro 13212
= 11 12998
imp 13214 95
all 13215
imp 13216 95
spec 103 9 308
subst 13217 1 0 13117 13218
mp 13147 308 13219
intro 13220
mp 176 13213 13221
intro 13222
dne 13223
intro 13224
gen 13225
intro 13226
gen 13227
mp 13151 13166 13228
mp 191 13143 13229
intro 13230
= 177 1
imp 13232 95
= 9 177
imp 13234 95
all 13235
imp 13236 95
imp 13233 13237
imp 182 13238
all 13239
= 1 1
imp 13241 95
= 1 177
imp 13243 95
all 13244
imp 13245 95
imp 13242 13246
ind 182
refl 1
law 13249
mp 13241 308 13250
intro 13251
dne 13252
intro 13253
mp 13247 13248 13254
= 177 177
spec 13235 0 308
refl 177
law 13258
mp 13256 13257 13259
intro 13260
intro 13261
intro 13262
gen 13263
mp 13240 13255 13264
mp 183 13231 13265
intro 13266
nz 0
law 13268
+ 8 177
= 13270 3321
+ 0 9
= 13272 2
= 9 1
imp 13273 13274
+ 0 160
= 13276 16
= 160 8
imp 13277 13278
all 13279
spec 49 177 308
spec 13280 1 13281
spec 13275 8 13282
+ 20 9
= 13284 0
+ 160 8
= 13286 0
= 0 3262
refl 3321
law 13289
subst 13288 3321 8 3323 13290
subst 13287 8 3321 13291 308
+ 57 16
= 0 13286
+ 5387 8
= 13295 0
+ 57 21
= 13297 222
= 28 45
spec 18 8 308
spec 13299 0 13300
refl 13071
law 13302
subst 13298 11 16 13301 13303
+ 5387 0
+ 57 28
= 13305 13306
spec 13073 8 13074
spec 13307 0 13308
subst 13296 13071 13293 13304 13309
= 13286 16
= 160 0
spec 13299 57 13300
+ 20 57
= 0 13314
= 13314 0
s 3262
= 13317 177
refl 12922
law 13319
subst 13318 3321 8 3323 13320
addS 8 1
law 13322
subst 13316 12922 9 13321 13323
refl 12918
law 13325
subst 13315 12918 9 13324 13326
subst 13312 12918 13034 13313 13327
refl 10
law 13329
subst 13311 9 13034 13328 13330
subst 13287 13070 13293 13310 13331
subst 13294 10 13293 13332 13330
+ 8 222
+ 20 13034
= 13335 0
+ 20 222
= 13337 13306
+ 113 11
+ 8 114
= 13339 13340
all 13341
spec 37 8 308
spec 13342 57 13343
spec 13338 0 13344
subst 13336 13071 13293 13304 13345
= 13284 28
refl 13270
law 13348
subst 13347 177 222 12933 13349
subst 13285 13334 13293 13346 13350
subst 13285 13293 10 13333 13351
subst 13285 10 3321 13292 13352
mp 13271 13283 13353
mp 13232 13269 13354
mp 95 308 13355
intro 13356
gen 13357
mp 171 308 13358
intro 13359
dne 13360
intro 13361
gen 13362
mp 174 13267 13363
intro 13364
= 12999 160
imp 13366 95
all 13367
imp 13368 95
spec 13367 0 308
+ 12998 8
= 13371 177
= 0 136
refl 28
law 13374
subst 13373 28 8 308 13375
subst 13024 8 28 13376 13026
= 13371 0
+ 57 45
s 28
s 136
= 0 13381
= 13381 0
+ 45 57
+ 8 113
+ 13385 57
= 13386 0
+ 0 5387
= 13334 13071
spec 37 0 308
spec 36 57 13390
spec 13389 20 13391
+ 0 13314
+ 8 13080
= 13394 11
= 114 12943
spec 18 20 308
spec 13396 57 13397
refl 13393
law 13399
subst 13395 13314 5387 13398 13400
+ 13385 0
= 13402 13340
spec 26 0 308
spec 25 20 13404
spec 13403 57 13405
subst 13387 13393 13388 13401 13406
subst 13387 13388 13379 13392 13407
s 45
= 0 13386
+ 45 1
s 13411
+ 13385 1
s 13413
= 13414 177
add0 45
law 13416
refl 13412
law 13418
subst 13415 13411 45 13417 13419
addS 45 1
law 13421
subst 13387 13412 13409 13420 13422
refl 13384
law 13424
subst 13410 13384 13409 13423 13425
= 13381 177
spec 13396 0 13397
refl 13380
law 13429
subst 13427 28 45 13428 13430
subst 13383 13409 13384 13426 13431
subst 13383 13384 13379 13408 13432
subst 13382 13380 13379 13433 13430
+ 2815 8
= 13435 0
+ 57 136
= 13437 222
refl 13306
law 13439
subst 13438 28 45 13428 13440
= 13064 13037
spec 13073 20 13074
spec 13442 0 13443
subst 13436 13306 13379 13441 13444
= 13371 16
= 12998 0
= 0 13080
= 13080 0
= 13085 177
refl 13317
law 13451
subst 13450 3262 20 3264 13452
addS 20 1
law 13454
subst 13449 13317 160 13453 13455
refl 13314
law 13457
subst 13448 13314 160 13456 13458
subst 13447 13314 5387 13398 13459
refl 161
law 13461
subst 13446 160 5387 13460 13462
subst 13378 13305 13379 13445 13463
subst 13378 13379 13380 13434 13464
subst 13372 28 8 13377 13465
mp 162 13370 13466
intro 13467
mp 13369 308 13468
intro 13469
gen 13470
mp 108 308 13471
intro 13472
dne 13473
intro 13474
gen 13475
gen 13476
mp 168 13365 13477
intro 13478
+ 243 0
= 13480 147
imp 13481 95
all 13482
imp 13483 95
+ 12704 0
= 13485 243
imp 13486 95
all 13487
imp 13488 95
* 8 113
+ 13490 245
+ 243 13491
= 13492 147
spec 13487 13491 308
* 20 128
+ 13495 70
+ 12704 13496
= 13497 12884
+ 240 8
= 0 240
= 0 5911
refl 13499
law 13502
subst 13501 13499 128 308 13503
refl 128
law 13505
subst 13500 128 13499 13504 13506
* 5911 8
+ 13495 13508
+ 12704 13509
* 5911 0
= 13510 13511
= 0 13038
refl 114
law 13514
subst 13513 114 20 308 13515
subst 13015 20 114 13516 13021
= 13510 0
+ 13490 12721
+ 12509 13519
+ 70 13520
* 13499 114
* 5911 13038
= 0 13523
= 13523 0
+ 8 240
* 13526 12943
+ 20 258
+ 8 128
* 13528 13529
= 13530 0
+ 70 13490
+ 12509 12721
+ 13532 13533
+ 12878 13495
* 128 258
+ 12517 13536
+ 13535 13537
= 13538 0
+ 13490 13533
+ 70 13540
+ 13495 13537
+ 12878 13542
+ 12878 0
= 13543 13544
+ 13495 12556
+ 13495 0
+ 12517 13547
= 13546 13548
+ 12721 11
+ 12721 0
+ 8 13551
= 13550 13552
all 13553
spec 37 13490 308
spec 13554 12509 13555
spec 13549 12721 13556
refl 13541
law 13558
subst 13545 13540 13520 13557 13559
+ 13535 0
+ 12878 13547
= 13561 13562
+ 12879 8
+ 13564 0
+ 12879 11
= 13565 13566
all 13567
spec 26 70 308
spec 13568 13490 13569
spec 13563 13533 13570
subst 13539 13541 13521 13560 13571
* 8 12943
* 240 12943
+ 13573 13574
* 20 13529
* 258 13529
+ 13576 13577
= 13578 0
+ 13532 13574
+ 13535 13577
= 13581 13561
= 13577 0
+ 265 243
+ 12487 12704
= 13585 0
+ 12509 243
+ 12517 12704
= 13588 12556
refl 13587
law 13590
subst 13589 243 12721 12730 13591
= 13585 12734
refl 13584
law 13594
subst 13593 265 12509 12570 13595
subst 13586 13587 13533 13592 13596
* 258 11
+ 12487 263
= 13598 13599
spec 12850 0 12851
spec 13600 113 13601
subst 13583 13584 13533 13597 13602
refl 13580
law 13604
subst 13582 13574 13533 13603 13605
+ 0 13577
= 13578 13607
= 13576 0
+ 65 13490
+ 75 13495
+ 0 13495
= 13611 13612
spec 4086 0 4087
refl 13610
law 13615
subst 13613 65 70 13614 13616
* 113 11
* 113 0
+ 149 13619
= 13618 13620
all 13621
spec 80 8 308
spec 13622 0 13623
spec 78 113 13624
subst 13609 13610 13532 13617 13625
refl 13575
law 13627
subst 13608 13573 13532 13626 13628
subst 13579 13580 13534 13606 13629
* 13528 0
+ 76 263
= 13631 13632
* 136 0
+ 13619 65
= 13634 13635
all 13636
spec 86 8 308
spec 13637 240 13638
spec 13633 12943 13639
subst 13531 13575 13534 13630 13640
subst 13531 13534 13521 13572 13641
* 13526 114
* 13528 13038
= 13644 13631
refl 13643
law 13646
subst 13645 114 12943 13043 13647
* 0 13038
= 13523 13649
+ 0 258
= 12638 13651
spec 18 240 308
spec 13652 8 13653
refl 13522
law 13655
subst 13650 13499 13526 13654 13656
subst 13525 13643 13527 13648 13657
subst 13525 13527 13521 13642 13658
subst 13524 13522 13521 13659 13656
+ 12509 13490
+ 70 13661
+ 12721 13662
+ 12517 13495
+ 12878 13664
+ 13536 13665
= 13666 0
+ 12721 13661
+ 70 13668
+ 13536 13664
+ 12878 13670
= 13671 13544
= 13670 0
+ 12721 13490
+ 12509 13674
+ 13536 13495
+ 12517 13676
= 13677 12556
+ 13536 0
+ 0 13536
= 13679 13680
spec 18 12721 308
spec 13681 13490 13682
refl 13675
law 13684
subst 13678 13674 13519 13683 13685
+ 13536 12556
+ 12517 13679
= 13687 13688
* 240 677
+ 13690 11
+ 13690 0
+ 8 13692
= 13691 13693
all 13694
spec 37 12721 308
spec 13695 12509 13696
spec 13689 13490 13697
subst 13673 13675 13520 13686 13698
refl 13669
law 13700
subst 13672 13668 13520 13699 13701
+ 13536 13544
+ 12878 13679
= 13703 13704
spec 13695 70 13696
spec 13705 13661 13706
subst 13667 13669 13521 13702 13707
* 13499 0
+ 13490 13709
+ 12721 13710
+ 13536 13509
= 13712 13679
= 13509 0
+ 70 12509
+ 13490 13715
+ 12878 12517
+ 13495 13717
= 13718 0
+ 13490 12509
+ 70 13720
+ 13495 12517
+ 12878 13722
= 13723 13544
= 13547 13612
spec 18 13490 308
spec 13725 12509 13726
refl 13721
law 13728
subst 13724 13720 13661 13727 13729
+ 13495 13544
= 13731 13562
spec 13554 70 13555
spec 13732 12509 13733
subst 13719 13721 13662 13730 13734
= 13509 13547
= 13508 0
* 13526 0
* 13528 8
= 13739 0
+ 65 265
+ 75 12487
= 13742 0
+ 70 265
+ 12878 12487
= 13745 13544
refl 13744
law 13747
subst 13746 265 12509 12570 13748
+ 0 12487
= 13742 13750
refl 13741
law 13752
subst 13751 65 70 13614 13753
subst 13743 13744 13715 13749 13754
spec 13633 0 13639
subst 13740 13741 13715 13755 13756
= 13508 70
refl 13709
law 13759
subst 13758 13499 13526 13654 13760
subst 13737 13738 13715 13757 13761
refl 13710
law 13763
subst 13736 13709 13715 13762 13764
subst 13714 13716 13662 13735 13765
refl 13711
law 13767
subst 13713 13710 13662 13766 13768
+ 0 13509
= 13510 13770
+ 243 13710
refl 13772
law 13773
subst 13771 243 12721 12730 13774
subst 13518 13711 13663 13769 13775
subst 13518 13663 13521 13708 13776
subst 13518 13521 13522 13660 13777
subst 13512 114 20 13517 13778
subst 13498 13499 128 13507 13779
mp 13493 13494 13780
intro 13781
mp 13489 308 13782
intro 13783
gen 13784
mp 117 308 13785
intro 13786
dne 13787
mp 13484 308 13788
intro 13789
gen 13790
mp 132 308 13791
intro 13792
dne 13793
intro 13794
intro 13795
gen 13796
gen 13797
gen 13798
gen 13799
mp 159 13479 13800
intro 13801
+ 240 113
+ 13803 0
= 13804 134
imp 13805 95
all 13806
imp 13807 95
+ 258 128
+ 13809 0
= 13810 13803
imp 13811 95
all 13812
imp 13813 95
+ 13803 11
= 13815 134
spec 13812 11 308
+ 13809 21
= 13818 12943
+ 5911 0
= 13818 13820
= 13818 0
+ 113 240
+ 8 13823
+ 0 13824
+ 13499 114
+ 5911 13038
= 0 13827
= 13827 0
+ 13526 12943
+ 13528 13529
= 13831 0
+ 0 13823
+ 8 13833
spec 13342 0 13343
spec 35 13823 13835
+ 240 12943
+ 8 13837
+ 258 13529
+ 20 13839
= 13840 28
= 13839 0
+ 0 13803
+ 8 13809
= 13844 11
spec 13652 113 13653
refl 13843
law 13847
subst 13845 13803 13823 13846 13848
+ 677 11
+ 8 12588
= 13850 13851
all 13852
spec 37 240 308
spec 13853 0 13854
spec 12640 113 13855
subst 13842 13843 13833 13849 13856
refl 13838
law 13858
subst 13841 13837 13833 13857 13859
+ 13528 0
+ 20 12638
= 13861 13862
+ 136 0
= 13864 13339
all 13865
spec 26 8 308
spec 13866 240 13867
spec 13863 12943 13868
subst 13832 13838 13834 13860 13869
subst 13832 13834 13825 13836 13870
+ 13526 114
+ 13528 13038
= 13873 13861
refl 13872
law 13875
subst 13874 114 12943 13043 13876
+ 0 13038
= 13827 13878
refl 13826
law 13880
subst 13879 13499 13526 13654 13881
subst 13829 13872 13830 13877 13882
subst 13829 13830 13825 13871 13883
subst 13828 13826 13825 13884 13881
+ 13823 16
+ 128 258
+ 13887 12937
= 13888 0
+ 0 13526
+ 113 13890
+ 8 13528
+ 128 13892
= 13893 0
+ 113 13526
+ 0 13895
+ 128 13528
+ 8 13897
= 13898 11
+ 128 28
+ 20 129
= 13900 13901
spec 13053 8 13054
spec 13902 240 13903
refl 13896
law 13905
subst 13899 13895 13824 13904 13906
+ 128 11
+ 8 129
= 13908 13909
spec 13053 0 13054
spec 13910 13526 13911
subst 13894 13896 13825 13907 13912
+ 240 16
+ 113 13914
+ 258 12937
+ 128 13916
= 13917 129
= 13916 0
+ 0 13499
+ 8 5911
= 13921 11
refl 13920
law 13923
subst 13922 13499 13526 13654 13924
spec 12640 8 13855
subst 13919 13920 13890 13925 13926
refl 13915
law 13928
subst 13918 13914 13890 13927 13929
+ 13887 0
+ 128 12638
= 13931 13932
+ 13499 0
= 13934 13050
all 13935
spec 26 113 308
spec 13936 240 13937
spec 13933 16 13938
subst 13889 13915 13891 13930 13939
subst 13889 13891 13825 13913 13940
+ 13823 11
+ 13887 21
= 13943 13931
refl 13942
law 13945
subst 13944 11 16 13301 13946
+ 0 21
= 13818 13948
refl 13815
law 13950
subst 13949 13803 13823 13846 13951
subst 13822 13942 13886 13947 13952
subst 13822 13886 13825 13941 13953
subst 13822 13825 13826 13885 13954
subst 13821 114 20 13517 13955
subst 13819 13499 128 13507 13956
mp 13816 13817 13957
intro 13958
mp 13814 308 13959
intro 13960
gen 13961
mp 117 308 13962
intro 13963
dne 13964
mp 13808 308 13965
intro 13966
gen 13967
mp 132 308 13968
intro 13969
dne 13970
intro 13971
intro 13972
gen 13973
gen 13974
gen 13975
gen 13976
mp 146 13802 13977
intro 13978
= 129 20
imp 13980 95
all 13981
imp 13982 95
= 13908 20
spec 12389 11 308
+ 240 21
= 13986 0
= 13986 16
= 0 128
= 0 3240
refl 13038
law 13991
subst 13990 13038 113 308 13992
refl 113
law 13994
subst 13989 113 13038 13993 13995
+ 0 13529
+ 13038 0
+ 3240 8
= 0 13999
= 13999 0
+ 13529 0
+ 20 240
+ 14003 8
= 14004 0
+ 8 12664
spec 35 128 13835
+ 20 13499
= 14008 28
spec 12537 0 12538
refl 13909
law 14011
subst 14009 129 12664 14010 14012
+ 14003 0
+ 20 12387
= 14014 14015
spec 13866 128 13867
spec 14016 0 14017
subst 14005 13909 14006 14013 14018
subst 14005 14006 13997 14007 14019
= 13999 16
spec 12537 8 12538
refl 13998
law 14023
subst 14021 13038 13529 14022 14024
subst 14001 14002 13997 14020 14025
subst 14000 13998 13997 14026 14024
+ 128 16
+ 240 12937
= 14029 0
+ 8 3240
= 14031 11
refl 13878
law 14033
subst 14032 13038 13529 14022 14034
spec 12641 0 12642
spec 13052 8 14036
subst 14030 13878 13997 14035 14037
= 13986 12387
refl 13908
law 14040
subst 14039 11 16 13301 14041
subst 13987 14028 13997 14038 14042
subst 13987 13997 13998 14027 14043
subst 13988 13038 113 13996 14044
subst 13987 114 20 13517 14045
mp 13984 13985 14046
intro 14047
mp 12391 308 14048
intro 14049
gen 14050
mp 117 308 14051
intro 14052
dne 14053
mp 13983 308 14054
intro 14055
gen 14056
mp 117 308 14057
intro 14058
dne 14059
intro 14060
intro 14061
gen 14062
gen 14063
gen 14064
mp 127 13979 14065
intro 14066
= 3321 0
spec 107 1 308
= 3262 0
subst 14070 8 0 308 3323
mp 14068 14069 14071
intro 14072
intro 14073
gen 14074
gen 14075
mp 112 14067 14076
intro 14077
spec 101 0 308
mp 6 14079 12901
intro 14080
gen 14081
mp 104 14078 14082
intro 14083
spec 96 1 308
mp 3 14085 3416
intro 14086
gen 14087
mp 99 14084 14088
intro 14089
* 75 177
* 8 177
* 20 14092
= 14091 14093
imp 90 14094
all 14095
* 65 1
* 8 51
= 14097 14098
ind 90
* 75 1
= 14101 0
= 1 0
* 8 1
* 20 1
= 14105 76
= 0 14104
mul0 0
law 14108
refl 51
law 14110
subst 14107 51 1 14109 14111
refl 14104
law 14113
subst 14106 1 51 14112 14114
= 0 14105
mul0 8
law 14117
subst 14116 14104 1 14118 14114
subst 14103 14104 14098 14115 14119
mul0 65
law 14121
subst 14102 1 14098 14120 14122
mp 14099 14100 14123
* 232 9
= 14125 0
+ 88 75
* 232 8
+ 14128 232
= 14129 0
+ 89 75
* 113 75
+ 14132 232
= 14133 0
+ 65 8
* 20 14135
+ 75 20
* 113 14137
= 14138 13619
* 20 9
= 0 14140
mulS 8 0
law 14142
refl 14092
law 14144
subst 14141 14092 14135 14143 14145
refl 14136
law 14147
subst 14139 14135 14092 14146 14148
= 0 14138
+ 75 0
* 113 14151
+ 14132 13619
= 14152 14153
* 128 11
* 128 8
+ 14156 245
= 14155 14157
all 14158
spec 80 20 308
spec 14159 65 14160
spec 14154 8 14161
subst 14150 14136 14131 14162 14148
subst 14134 14136 14093 14149 14163
+ 0 232
= 14129 14165
refl 14127
law 14167
subst 14166 88 89 308 14168
subst 14130 14131 14093 14164 14169
mulS 75 0
law 14171
subst 14126 14127 14093 14170 14172
intro 14173
gen 14174
mp 14096 14124 14175
gen 14176
gen 14177
mp 93 14090 14178
intro 14179
* 214 8
= 14181 0
* 0 21
* 8 214
= 14184 0
+ 4085 70
+ 13490 12878
= 14187 0
+ 76 70
+ 149 12878
= 14190 12498
spec 72 0 308
spec 71 8 14192
refl 14189
law 14194
subst 14191 70 65 14193 14195
+ 0 12878
= 14187 14197
spec 71 20 14192
refl 14186
law 14200
subst 14198 4085 76 14199 14201
subst 14188 14189 83 14196 14202
* 8 114
+ 13490 65
= 14204 14205
spec 80 0 308
spec 79 20 14207
spec 14206 8 14208
subst 14185 14186 83 14203 14209
* 214 0
* 0 214
= 14211 14212
spec 72 21 308
spec 14213 0 14214
subst 14182 14183 83 14210 14215
gen 14216
gen 14217
gen 14218
mp 87 14180 14219
intro 14220
* 20 13270
* 20 177
+ 75 14223
= 14222 14224
imp 78 14225
all 14226
* 8 2
+ 65 14104
= 14228 14229
ind 78
* 20 3321
= 14232 0
= 75 0
+ 65 1
+ 75 1
= 14236 14151
refl 14235
law 14238
subst 14237 1 14104 14119 14239
= 0 14236
add0 65
law 14242
subst 14241 14235 65 14243 14239
subst 14234 14235 14229 14240 14244
= 14232 76
refl 14228
law 14247
subst 14246 2 0 3416 14248
subst 14233 65 14229 14245 14249
mp 14230 14231 14250
* 113 13284
= 14252 0
* 20 12
s 21
* 113 14255
= 14256 0
+ 74 20
* 113 21
+ 14259 113
= 14260 0
+ 77 20
+ 232 149
+ 14263 113
= 14264 0
+ 76 20
+ 75 14266
+ 149 113
+ 232 14268
+ 232 0
= 14269 14270
* 113 9
= 0 14272
mulS 20 0
law 14274
refl 14223
law 14276
subst 14273 14223 14266 14275 14277
refl 14267
law 14279
subst 14271 14266 14223 14278 14280
+ 14263 0
+ 232 12498
= 14282 14283
+ 12876 8
+ 14285 0
+ 12876 11
= 14286 14287
all 14288
spec 26 75 308
spec 14289 76 14290
spec 14284 20 14291
subst 14265 14267 14224 14281 14292
= 14260 12943
refl 14258
law 14295
subst 14294 74 77 308 14296
subst 14261 14262 14224 14293 14297
mulS 20 11
law 14299
subst 14257 14258 14224 14298 14300
= 14252 13619
addS 8 0
law 14303
refl 14222
law 14305
subst 14302 13270 12 14304 14306
subst 14253 14254 14224 14301 14307
intro 14308
gen 14309
mp 14227 14251 14310
gen 14311
gen 14312
mp 81 14221 14313
intro 14314
* 177 8
= 14092 14316
imp 71 14317
all 14318
= 51 54
ind 71
= 14104 0
= 0 600
refl 54
law 14324
subst 14323 54 1 3304 14325
subst 14322 1 54 14326 14109
mp 14320 14321 14327
= 14140 0
= 14137 0
+ 70 8
* 9 20
= 0 14332
spec 68 0 308
spec 67 8 14334
refl 14316
law 14336
subst 14333 14316 14331 14335 14337
= 14137 45
refl 14135
law 14340
subst 14339 65 70 308 14341
subst 14330 14331 14316 14338 14342
subst 14329 14135 14316 14343 14143
intro 14344
gen 14345
mp 14319 14328 14346
gen 14347
mp 73 14315 14348
intro 14349
* 9 177
+ 14092 177
= 14351 14352
imp 67 14353
all 14354
* 177 1
+ 51 1
= 14356 14357
ind 67
* 9 1
= 14360 0
+ 14104 1
= 0 14362
add0 51
law 14364
refl 14357
law 14366
subst 14363 14357 51 14365 14367
subst 14103 51 14357 14368 14112
mul0 177
law 14370
subst 14361 1 14357 14369 14371
mp 14358 14359 14372
* 160 9
= 14374 0
+ 64 9
* 160 8
+ 14377 160
= 14378 0
+ 66 9
+ 75 8
+ 14381 160
= 14382 0
+ 66 8
s 14384
+ 14381 20
s 14386
= 14387 0
+ 14135 0
s 14389
+ 14137 8
s 14391
= 14392 0
+ 14135 177
+ 14137 9
= 14395 13272
refl 14394
law 14397
subst 14396 14135 14092 14146 14398
= 0 14395
addS 14135 0
law 14401
subst 14400 14394 14390 14402 14398
subst 14393 14394 14352 14399 14403
= 14387 177
+ 14381 0
+ 14151 8
= 14406 14407
+ 232 8
+ 14409 0
+ 14270 8
= 14410 14411
all 14412
spec 32 65 308
spec 14413 0 14414
spec 14408 8 14415
refl 14385
law 14417
subst 14405 14384 14389 14416 14418
subst 14388 14390 14352 14404 14419
addS 66 8
law 14421
subst 14383 14385 14352 14420 14422
= 14378 13276
refl 14376
law 14425
subst 14424 64 66 308 14426
subst 14379 14380 14352 14423 14427
mulS 9 0
law 14429
subst 14375 14376 14352 14428 14430
intro 14431
gen 14432
mp 14355 14373 14433
gen 14434
mp 69 14350 14435
intro 14436
* 57 177
= 14438 177
imp 62 14439
all 14440
* 57 1
= 14442 1
ind 62
mul0 57
law 14445
mp 14443 14444 14446
* 57 9
= 14448 0
+ 2434 57
= 14450 0
s 5686
+ 2434 1
s 14453
= 14454 0
s 61
s 2434
= 14457 177
refl 14456
law 14459
subst 14458 61 0 308 14460
= 14454 177
add0 61
law 14463
refl 14452
law 14465
subst 14462 5686 61 14464 14466
subst 14455 14456 177 14461 14467
addS 61 1
law 14469
subst 14451 14452 177 14468 14470
mulS 57 0
law 14472
subst 14449 5505 177 14471 14473
intro 14474
gen 14475
mp 14441 14447 14476
mp 63 14437 14477
intro 14478
* 8 57
= 14480 0
+ 51 0
+ 14104 8
= 14483 0
= 14483 16
refl 14482
law 14486
subst 14485 51 1 14109 14487
subst 14484 5 0 12901 14488
mulS 0 1
law 14490
subst 14481 14482 0 14489 14491
gen 14492
mp 60 14479 14493
intro 14494
* 1 177
= 14496 1
imp 55 14497
all 14498
* 1 1
= 14500 1
ind 55
mul0 1
law 14503
mp 14501 14502 14504
* 1 9
= 14506 0
+ 600 1
= 14508 0
add0 54
law 14510
subst 14509 54 1 308 14511
mulS 1 0
law 14513
subst 14507 1714 1 14512 14514
intro 14515
gen 14516
mp 14499 14505 14517
mp 56 14495 14518
intro 14519
gen 14109
mp 53 14520 14521
intro 14522
= 114 28
= 113 20
imp 14524 14525
= 129 11
imp 14527 3233
all 14528
spec 43 20 308
spec 14529 8 14530
spec 14526 0 14531
= 136 0
= 13385 0
spec 17 8 12916
subst 14534 16 11 14535 308
subst 14533 45 11 14536 13428
mp 39 14532 14537
intro 14538
gen 14539
gen 14540
gen 14541
mp 50 14523 14542
intro 14543
+ 20 177
= 14545 13270
imp 14546 40
imp 41 14547
all 14548
= 3321 2
imp 14550 105
ind 41
subst 14070 2 0 3416 308
subst 213 3321 0 14553 13291
intro 14554
mp 14551 14552 14555
= 13380 12
inj 28 11
law 14558
+ 113 9
= 14560 0
subst 14561 13270 12 14304 308
= 0 14560
addS 20 0
law 14564
refl 14545
law 14566
subst 14563 14545 13380 14565 14567
subst 13383 14545 12 14562 14568
mp 14557 14559 14569
mp 39 308 14570
intro 14571
intro 14572
gen 14573
mp 14549 14556 14574
gen 14575
gen 14576
mp 44 14544 14577
intro 14578
+ 113 21
= 14580 0
+ 214 8
= 14582 0
+ 12937 0
+ 12938 0
+ 20 114
= 14585 14586
spec 13866 20 13867
spec 14587 0 14588
= 14582 16
spec 13396 8 13397
refl 22
law 14592
subst 14590 21 12937 14591 14593
subst 14583 14584 34 14589 14594
= 0 14582
+ 214 0
+ 113 28
= 14597 14598
= 13998 13908
all 14600
spec 26 20 308
spec 14601 8 14602
spec 14599 0 14603
subst 14596 22 23 14604 14593
subst 14581 22 34 14595 14605
gen 14606
gen 14607
gen 14608
mp 38 14579 14609
intro 14610
+ 20 16
+ 136 20
= 0 14613
spec 14601 0 14602
spec 13865 8 14615
refl 29
law 14617
subst 14614 29 14612 14616 14618
= 14580 114
refl 23
law 14621
subst 14620 11 16 13301 14622
subst 14581 14612 29 14619 14623
subst 14583 23 29 14624 14604
gen 14625
gen 14626
gen 14627
mp 33 14611 14628
intro 14629
+ 21 177
+ 20 13270
= 14631 14632
imp 24 14633
all 14634
+ 11 1
+ 8 2
= 14636 14637
ind 24
+ 21 1
= 14640 0
= 21 28
= 0 3321
refl 2
law 14644
subst 14643 2 0 3416 14645
refl 11
law 14647
subst 14642 0 2 14646 14648
add0 11
law 14650
subst 14641 11 14637 14649 14651
mp 14638 14639 14652
+ 214 9
= 14654 0
s 22
s 14582
= 14657 0
s 23
s 14580
= 14660 0
+ 20 12
+ 113 14255
= 14663 114
= 0 13284
subst 14665 13270 12 14304 13349
refl 14662
law 14667
subst 14664 12 13270 14666 14668
= 0 14663
addS 20 11
law 14671
subst 14670 14662 14659 14672 14668
subst 14661 14662 14632 14669 14673
= 14657 177
refl 14656
law 14676
subst 14675 22 23 308 14677
subst 14658 14659 14632 14674 14678
addS 21 0
law 14680
subst 14655 14656 14632 14679 14681
intro 14682
gen 14683
mp 14635 14653 14684
gen 14685
gen 14686
mp 27 14630 14687
intro 14688
+ 177 8
= 13270 14690
imp 17 14691
all 14692
= 2 5
ind 17
= 0 3315
refl 5
law 14697
subst 14696 5 0 12901 14698
subst 14068 0 5 14699 3416
mp 14694 14695 14700
= 14255 0
s 16
+ 9 20
= 0 14704
spec 14 0 308
spec 13 8 14706
refl 14690
law 14708
subst 14705 14690 14703 14707 14709
= 14255 177
refl 12
law 14712
subst 14711 11 16 308 14713
subst 14702 14703 14690 14710 14714
subst 13285 12 14690 14715 14304
intro 14716
gen 14717
mp 14693 14701 14718
gen 14719
mp 19 14689 14720
intro 14721
+ 9 177
s 13270
= 14723 14724
imp 13 14725
all 14726
+ 177 1
= 14728 12921
ind 13
+ 9 1
= 14731 0
subst 13234 0 2 14646 13259
add0 177
law 14734
subst 14732 177 12921 14733 14735
mp 14729 14730 14736
+ 160 9
= 14738 0
s 10
s 13286
= 14741 0
s 12
s 14255
= 14744 177
refl 14743
law 14746
subst 14745 12 13270 14666 14747
= 14741 177
refl 14740
law 14750
subst 14749 10 12 308 14751
subst 14742 14743 14724 14748 14752
addS 9 0
law 14754
subst 14739 14740 14724 14753 14755
intro 14756
gen 14757
mp 14727 14737 14758
gen 14759
mp 15 14722 14760
intro 14761
+ 1 177
= 14763 177
imp 6 14764
all 14765
ind 6
mp 1713 14767 3270
+ 1 9
= 14769 0
s 5
s 3315
= 14772 177
refl 14771
law 14774
subst 14773 5 0 308 14775
addS 1 0
law 14777
subst 14770 14771 177 14776 14778
intro 14779
gen 14780
mp 14766 14768 14781
mp 7 14762 14782
intro 14783
gen 3416
mp 4 14784 14785"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * (((n1 + n2) + (Nat.succ 0)) + n3)) + n4) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n4) = ((n1 + n2) + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) → False)) → False) → ((∀ n4 : Nat, (((((n2 + n3) + (Nat.succ 0)) + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * ((n0 + n1) + (Nat.succ 0)))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * (((n1 + n2) + (Nat.succ 0)) + n3)) + n4) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) → ((∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n4) = ((n1 + n2) + (Nat.succ 0)))) → ((∃ n4 : Nat, ((n2 + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → (∃ n4 : Nat, ((((n2 + n3) + (Nat.succ 0)) + n4) = ((Nat.succ (Nat.succ (Nat.succ 0))) * ((n0 + n1) + (Nat.succ 0)))))))))))) :=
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
