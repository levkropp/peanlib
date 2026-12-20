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
* 3 4
v n0
+ 5 6
v n2
v n1
+ 8 9
= 7 10
bot
imp 11 12
all 13
imp 14 12
s 8
+ 16 6
* 2 9
= 17 18
imp 19 12
all 20
imp 21 12
+ 4 8
s 23
+ 24 6
* 3 9
= 25 26
imp 27 12
all 28
imp 29 12
imp 22 30
imp 15 31
all 32
all 33
all 34"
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
= 113 8
= 20 0
+ 113 20
= 210 11
imp 209 211
imp 208 212
all 213
all 214
all 215
all 216
+ 57 0
= 177 218
all 219
* 1 20
+ 221 0
= 8 222
imp 105 223
all 224
all 225
all 226
v n6
v n5
+ 228 229
= 230 20
+ 128 113
= 232 8
* 228 0
+ 234 128
* 229 0
+ 236 113
+ 235 237
+ 76 8
= 238 239
imp 233 240
imp 231 241
all 242
all 243
all 244
all 245
all 246
all 247
all 248
* 113 20
= 250 65
imp 209 251
imp 208 252
all 253
all 254
all 255
all 256
* 229 128
= 258 20
* 229 113
= 260 8
* 128 0
+ 262 113
* 229 263
= 264 239
imp 261 265
imp 259 266
all 267
all 268
all 269
all 270
all 271
all 272
s 57
s 274
* 275 8
+ 276 0
= 277 210
imp 278 95
all 279
imp 280 95
imp 281 95
* 275 20
+ 283 0
= 284 8
imp 285 95
all 286
imp 287 95
imp 288 95
= 10 283
imp 290 95
all 291
imp 292 95
imp 289 293
* 275 0
hyp
spec 206 295 296
spec 294 21 297
* 274 8
s 275
* 299 300
+ 21 301
* 210 275
+ 302 303
s 304
+ 305 0
= 306 304
imp 307 95
all 308
imp 309 95
* 274 0
* 311 300
+ 11 312
* 21 275
+ 313 314
spec 173 315 296
* 275 113
* 160 300
+ 317 318
* 276 275
+ 319 320
+ 321 0
= 322 304
imp 323 95
all 324
imp 325 95
= 306 321
imp 327 95
all 328
imp 329 95
* 274 20
* 331 300
+ 210 332
* 232 275
+ 333 334
s 335
+ 336 0
* 275 128
s 113
* 339 300
+ 338 340
* 283 275
+ 341 342
= 337 343
imp 344 95
all 345
imp 346 95
+ 343 0
= 348 8
imp 349 95
all 350
imp 351 95
= 337 8
imp 353 95
all 354
imp 355 95
imp 352 356
imp 347 357
* 274 113
* 359 300
+ 232 360
+ 229 128
* 362 275
+ 361 363
s 364
+ 365 0
= 366 20
imp 367 95
all 368
imp 369 95
= 366 8
imp 371 95
all 372
imp 373 95
imp 109 374
imp 370 375
all 376
* 9 300
+ 283 378
* 295 275
+ 379 380
s 315
spec 126 382 296
spec 377 381 383
spec 358 315 384
+ 382 275
= 386 381
spec 328 275 296
+ 305 275
= 389 0
s 300
s 391
s 392
s 393
s 394
* 395 0
* 300 8
+ 283 300
+ 397 398
+ 396 399
= 0 321
= 321 0
+ 54 399
* 1 8
+ 221 1
+ 404 405
+ 396 406
+ 403 407
+ 399 406
= 409 399
+ 1 395
= 411 395
* 300 20
+ 317 300
+ 413 414
* 1 113
+ 416 1
+ 221 417
+ 415 418
= 419 415
+ 54 415
+ 396 418
+ 421 422
+ 396 415
= 423 424
imp 420 425
imp 412 426
* 300 113
+ 338 300
+ 428 429
* 1 128
+ 431 1
+ 416 432
+ 430 433
= 434 8
+ 54 430
+ 396 433
+ 436 437
+ 396 8
= 438 439
imp 435 440
imp 412 441
all 442
= 411 20
* 300 128
* 275 229
+ 446 300
+ 445 447
* 1 229
+ 449 1
+ 431 450
+ 448 451
= 452 8
+ 54 448
+ 396 451
+ 454 455
= 456 239
imp 453 457
imp 444 458
all 459
all 460
* 300 229
* 275 228
+ 463 300
+ 462 464
+ 465 113
= 466 8
+ 54 465
+ 396 113
+ 468 469
= 470 239
imp 467 471
imp 444 472
all 473
all 474
all 475
+ 54 128
+ 477 469
= 478 239
imp 233 479
imp 444 480
all 481
all 482
all 483
all 484
+ 1 229
= 486 20
+ 477 237
= 488 239
imp 233 489
imp 487 490
all 491
all 492
all 493
all 494
all 495
spec 248 1 296
spec 496 395 497
spec 485 399 498
spec 476 406 499
spec 461 395 500
spec 443 399 501
spec 427 0 502
spec 6 395 296
mp 412 503 504
+ 398 405
= 506 398
+ 300 1
= 508 300
+ 414 417
= 510 414
* 300 0
+ 512 414
+ 54 417
+ 513 514
= 515 513
imp 511 516
imp 509 517
+ 429 432
= 519 8
+ 512 429
+ 54 432
+ 521 522
+ 512 8
= 523 524
imp 520 525
imp 509 526
all 527
= 508 20
+ 447 450
= 530 8
+ 512 447
+ 54 450
+ 532 533
= 534 239
imp 531 535
imp 529 536
all 537
all 538
+ 464 113
= 540 8
+ 512 464
+ 54 113
+ 542 543
= 544 239
imp 541 545
imp 529 546
all 547
all 548
all 549
+ 512 128
+ 551 543
= 552 239
imp 233 553
imp 529 554
all 555
all 556
all 557
all 558
+ 300 229
= 560 20
+ 551 237
= 562 239
imp 233 563
imp 561 564
all 565
all 566
all 567
all 568
all 569
spec 248 300 296
spec 570 1 571
spec 559 398 572
spec 550 405 573
spec 539 300 574
spec 528 398 575
spec 518 8 576
spec 3 300 296
mp 509 577 578
+ 275 1
= 580 275
+ 295 300
+ 54 1
+ 582 583
= 584 582
imp 509 585
imp 581 586
= 508 8
+ 295 8
= 584 589
imp 588 590
imp 581 591
all 592
= 580 20
= 584 239
imp 588 595
imp 594 596
all 597
all 598
+ 300 113
= 600 8
+ 582 543
= 602 239
imp 601 603
imp 594 604
all 605
all 606
all 607
+ 295 128
+ 609 543
= 610 239
imp 233 611
imp 594 612
all 613
all 614
all 615
all 616
+ 275 229
= 618 20
+ 609 237
= 620 239
imp 233 621
imp 619 622
all 623
all 624
all 625
all 626
all 627
spec 248 275 296
spec 628 1 629
spec 617 300 630
spec 608 1 631
spec 599 275 632
spec 593 300 633
spec 587 20 634
spec 3 275 296
mp 581 635 636
mp 509 637 578
mp 507 579 638
mp 410 505 639
= 380 407
= 379 403
+ 404 415
= 319 643
= 320 0
+ 643 0
= 321 646
imp 645 647
imp 644 648
= 341 8
= 342 0
= 343 11
imp 651 652
imp 650 653
all 654
s 128
* 656 300
+ 446 657
= 658 8
+ 658 20
= 660 11
imp 209 661
imp 659 662
all 663
all 664
spec 216 379 296
spec 665 380 666
spec 655 403 667
spec 649 407 668
= 319 0
+ 283 1
+ 404 671
+ 54 672
+ 221 300
+ 397 674
+ 54 675
+ 673 676
+ 672 675
= 678 399
+ 1 1
= 680 1
+ 317 1
+ 221 682
+ 416 300
+ 413 684
+ 683 685
= 686 415
+ 54 683
+ 54 685
+ 688 689
= 690 421
imp 687 691
imp 681 692
+ 338 1
+ 416 694
+ 431 300
+ 428 696
+ 695 697
= 698 8
+ 54 695
+ 54 697
+ 700 701
+ 54 8
= 702 703
imp 699 704
imp 681 705
all 706
= 680 20
+ 446 1
+ 431 709
+ 449 300
+ 445 711
+ 710 712
= 713 8
+ 54 710
+ 54 712
+ 715 716
= 717 239
imp 714 718
imp 708 719
all 720
all 721
+ 463 1
+ 449 723
+ 724 113
= 725 8
+ 54 724
+ 727 543
= 728 239
imp 726 729
imp 708 730
all 731
all 732
all 733
+ 477 543
= 735 239
imp 233 736
imp 708 737
all 738
all 739
all 740
all 741
spec 496 1 497
spec 742 672 743
spec 734 675 744
spec 722 1 745
spec 707 399 746
spec 693 0 747
spec 3 1 296
mp 681 748 749
+ 671 674
= 751 398
+ 1 300
= 753 300
+ 682 684
= 755 414
+ 54 682
+ 512 684
+ 757 758
= 759 513
imp 756 760
imp 754 761
+ 694 696
= 763 8
+ 54 694
+ 512 696
+ 765 766
= 767 524
imp 764 768
imp 754 769
all 770
= 753 20
+ 709 711
= 773 8
+ 54 709
+ 512 711
+ 775 776
= 777 239
imp 774 778
imp 772 779
all 780
all 781
+ 723 113
= 783 8
+ 54 723
+ 512 113
+ 785 786
= 787 239
imp 784 788
imp 772 789
all 790
all 791
all 792
+ 477 786
= 794 239
imp 233 795
imp 772 796
all 797
all 798
all 799
all 800
spec 496 300 497
spec 801 671 802
spec 793 674 803
spec 782 300 804
spec 771 398 805
spec 762 8 806
spec 6 300 296
mp 754 807 808
+ 295 1
+ 54 300
+ 810 811
= 812 582
imp 754 813
imp 581 814
= 753 8
= 812 589
imp 816 817
imp 581 818
all 819
= 812 239
imp 816 821
imp 594 822
all 823
all 824
+ 1 113
= 826 8
+ 810 543
= 828 239
imp 827 829
imp 594 830
all 831
all 832
all 833
spec 617 1 630
spec 834 300 835
spec 825 275 836
spec 820 300 837
spec 815 20 838
mp 581 839 636
mp 754 840 808
mp 752 809 841
mp 679 750 842
= 378 676
= 283 673
+ 404 683
= 317 846
= 318 0
+ 846 0
= 319 849
imp 848 850
imp 847 851
= 338 8
= 340 0
= 341 11
imp 854 855
imp 853 856
all 857
= 446 8
+ 446 20
= 860 11
imp 209 861
imp 859 862
all 863
all 864
spec 216 283 296
spec 865 378 866
spec 858 673 867
spec 852 676 868
= 317 0
* 57 20
+ 871 1
+ 404 872
+ 54 873
* 275 874
* 275 873
= 876 672
* 275 1
= 878 1
* 57 113
+ 880 1
+ 221 881
* 275 882
= 883 683
+ 54 882
* 275 885
= 886 688
imp 884 887
imp 879 888
* 57 128
+ 890 1
+ 416 891
* 275 892
= 893 8
+ 54 892
* 275 895
= 896 703
imp 894 897
imp 879 898
all 899
= 878 20
* 57 229
+ 902 1
+ 431 903
* 275 904
= 905 8
+ 54 904
* 275 907
= 908 239
imp 906 909
imp 901 910
all 911
all 912
= 317 8
* 275 543
= 915 239
imp 914 916
imp 901 917
all 918
all 919
all 920
= 338 20
* 275 263
= 923 239
imp 914 924
imp 922 925
all 926
all 927
all 928
all 929
spec 272 275 296
spec 930 1 931
spec 921 873 932
spec 913 1 933
spec 900 672 934
spec 889 0 935
spec 52 275 296
mp 879 936 937
* 275 872
= 939 671
* 275 881
= 941 682
+ 54 881
* 275 943
= 944 757
imp 942 945
imp 879 946
* 275 891
= 948 8
+ 54 891
* 275 950
= 951 703
imp 949 952
imp 879 953
all 954
* 275 903
= 956 8
+ 54 903
* 275 958
= 959 239
imp 957 960
imp 901 961
all 962
all 963
spec 921 872 932
spec 964 1 965
spec 955 671 966
spec 947 8 967
mp 879 968 937
* 275 57
= 970 275
+ 61 1
* 275 972
= 973 810
imp 879 974
imp 971 975
= 878 8
= 973 589
imp 977 978
imp 971 979
all 980
= 970 20
= 973 239
imp 977 983
imp 982 984
all 985
all 986
+ 61 113
* 275 988
= 989 239
imp 914 990
imp 982 991
all 992
all 993
all 994
spec 930 57 931
spec 995 1 996
spec 987 275 997
spec 981 1 998
spec 976 20 999
spec 59 275 296
mp 971 1000 1001
mp 879 1002 937
mp 940 969 1003
mp 877 938 1004
= 20 874
= 275 275
= 113 0
= 317 295
imp 1008 1009
imp 1007 1010
= 275 8
= 128 0
= 338 65
imp 1013 1014
imp 1012 1015
all 1016
= 283 65
imp 209 1018
imp 1012 1019
all 1020
all 1021
spec 256 275 296
spec 1022 20 1023
spec 1017 275 1024
spec 1011 874 1025
refl 275
law 1027
mp 1007 1026 1028
+ 404 882
= 0 1030
= 1030 0
+ 1 20
spec 6 20 296
+ 1 873
+ 1 882
= 1036 5
= 882 0
+ 1 872
+ 1 881
= 1040 5
= 881 0
+ 20 1
add0 20
law 1044
= 881 2
spec 62 20 296
refl 872
law 1048
subst 1046 871 20 1047 1049
subst 1042 1043 20 1045 1050
refl 1039
law 1052
subst 1041 872 20 1051 1053
+ 0 881
= 882 1055
spec 55 8 296
refl 873
law 1058
subst 1056 404 1 1057 1059
subst 1038 1039 1033 1054 1060
subst 1038 1033 20 1034 1061
refl 1035
law 1063
subst 1037 873 20 1062 1064
+ 0 882
= 1030 1066
spec 55 0 296
refl 874
law 1069
subst 1067 54 1 1068 1070
subst 1032 1035 1033 1065 1071
subst 1032 1033 20 1034 1072
subst 1031 874 20 1073 1070
mp 1006 1029 1074
subst 870 875 673 1005 1075
mp 845 869 1076
* 300 9
* 300 160
= 1079 0
* 57 8
+ 221 57
+ 1081 1082
+ 54 1083
* 300 1084
* 300 1083
= 1086 675
* 300 1
= 1088 1
+ 416 57
+ 871 1090
* 300 1091
= 1092 685
+ 54 1091
* 300 1094
= 1095 689
imp 1093 1096
imp 1089 1097
+ 431 57
+ 880 1099
* 300 1100
= 1101 8
+ 54 1100
* 300 1103
= 1104 703
imp 1102 1105
imp 1089 1106
all 1107
= 1088 20
+ 449 57
+ 890 1110
* 300 1111
= 1112 8
+ 54 1111
* 300 1114
= 1115 239
imp 1113 1116
imp 1109 1117
all 1118
all 1119
= 428 8
* 300 543
= 1122 239
imp 1121 1123
imp 1109 1124
all 1125
all 1126
all 1127
= 445 20
* 300 263
= 1130 239
imp 1121 1131
imp 1129 1132
all 1133
all 1134
all 1135
all 1136
spec 272 300 296
spec 1137 1 1138
spec 1128 1083 1139
spec 1120 1 1140
spec 1108 675 1141
spec 1098 0 1142
spec 52 300 296
mp 1089 1143 1144
* 300 1082
= 1146 674
* 300 57
= 1148 300
* 300 1090
= 1150 684
+ 61 1090
* 300 1152
= 1153 758
imp 1151 1154
imp 1149 1155
* 300 1099
= 1157 8
+ 61 1099
* 300 1159
= 1160 524
imp 1158 1161
imp 1149 1162
all 1163
= 1148 20
* 300 1110
= 1166 8
+ 61 1110
* 300 1168
= 1169 239
imp 1167 1170
imp 1165 1171
all 1172
all 1173
* 300 988
= 1175 239
imp 1121 1176
imp 1165 1177
all 1178
all 1179
all 1180
spec 1137 57 1138
spec 1181 1082 1182
spec 1174 300 1183
spec 1164 674 1184
spec 1156 8 1185
spec 59 300 296
mp 1149 1186 1187
+ 54 57
* 300 1189
= 1190 811
imp 1149 1191
imp 1089 1192
= 1148 8
= 1190 703
imp 1194 1195
imp 1089 1196
all 1197
= 1190 239
imp 1194 1199
imp 1109 1200
all 1201
all 1202
spec 1128 57 1139
spec 1203 1 1204
spec 1198 300 1205
spec 1193 20 1206
mp 1089 1207 1144
mp 1149 1208 1187
mp 1147 1188 1209
mp 1087 1145 1210
= 9 1084
= 300 300
= 160 0
= 1079 512
imp 1214 1215
imp 1213 1216
= 300 8
= 339 0
* 300 339
= 1220 65
imp 1219 1221
imp 1218 1222
all 1223
= 413 65
imp 209 1225
imp 1218 1226
all 1227
all 1228
spec 256 300 296
spec 1229 9 1230
spec 1224 300 1231
spec 1217 1084 1232
refl 300
law 1234
mp 1213 1233 1235
+ 57 8
+ 57 20
= 1238 0
+ 404 1082
+ 54 1240
+ 1081 405
+ 54 1242
+ 1241 1243
+ 1240 1242
= 1245 1083
+ 221 1090
+ 871 417
+ 1247 1248
= 1249 1091
+ 54 1247
+ 54 1248
+ 1251 1252
= 1253 1094
imp 1250 1254
imp 681 1255
+ 416 1099
+ 880 432
+ 1257 1258
= 1259 8
+ 54 1257
+ 54 1258
+ 1261 1262
= 1263 703
imp 1260 1264
imp 681 1265
all 1266
+ 431 1110
+ 890 450
+ 1268 1269
= 1270 8
+ 54 1268
+ 54 1269
+ 1272 1273
= 1274 239
imp 1271 1275
imp 708 1276
all 1277
all 1278
* 1 228
+ 1280 57
+ 449 1281
+ 1282 113
= 1283 8
+ 54 1282
+ 1285 543
= 1286 239
imp 1284 1287
imp 708 1288
all 1289
all 1290
all 1291
spec 742 1240 743
spec 1292 1242 1293
spec 1279 1 1294
spec 1267 1083 1295
spec 1256 0 1296
mp 681 1297 749
+ 1082 405
= 1299 1082
+ 1 57
= 1301 57
+ 1090 417
= 1303 1090
+ 54 1090
+ 61 417
+ 1305 1306
= 1307 1152
imp 1304 1308
imp 1302 1309
+ 1099 432
= 1311 8
+ 54 1099
+ 61 432
+ 1313 1314
+ 61 8
= 1315 1316
imp 1312 1317
imp 1302 1318
all 1319
= 1301 20
+ 1110 450
= 1322 8
+ 54 1110
+ 61 450
+ 1324 1325
= 1326 239
imp 1323 1327
imp 1321 1328
all 1329
all 1330
+ 1281 113
= 1332 8
+ 54 1281
+ 1334 988
= 1335 239
imp 1333 1336
imp 1321 1337
all 1338
all 1339
all 1340
+ 477 988
= 1342 239
imp 233 1343
imp 1321 1344
all 1345
all 1346
all 1347
all 1348
spec 496 57 497
spec 1349 1082 1350
spec 1341 405 1351
spec 1331 57 1352
spec 1320 1082 1353
spec 1310 8 1354
spec 6 57 296
mp 1302 1355 1356
+ 57 1
= 1358 57
+ 1189 583
= 1360 1189
imp 1359 1361
imp 681 1362
= 1358 8
= 1360 703
imp 1364 1365
imp 681 1366
all 1367
= 1360 239
imp 1364 1369
imp 708 1370
all 1371
all 1372
+ 57 113
= 1374 8
+ 1189 543
= 1376 239
imp 1375 1377
imp 708 1378
all 1379
all 1380
all 1381
spec 742 57 743
spec 1382 1 1383
spec 1373 1 1384
spec 1368 57 1385
spec 1363 20 1386
mp 681 1387 749
spec 3 57 296
mp 1359 1388 1389
mp 1300 1357 1390
mp 1246 1298 1391
= 8 1243
= 57 1241
+ 404 1247
= 57 1395
+ 1395 0
= 1238 1397
imp 209 1398
imp 1396 1399
= 57 8
= 1374 11
imp 1008 1402
imp 1401 1403
all 1404
= 1238 11
imp 209 1406
imp 1401 1407
all 1408
all 1409
spec 216 57 296
spec 1410 8 1411
spec 1405 1241 1412
spec 1400 1243 1413
= 57 1240
= 57 0
+ 404 0
= 57 1417
imp 1416 1418
spec 226 0 296
spec 225 57 1420
spec 1419 1240 1421
= 57 1082
= 57 222
imp 1416 1424
+ 416 0
= 8 1426
imp 105 1427
all 1428
spec 226 8 296
spec 1429 57 1430
spec 1425 1082 1431
= 57 57
= 57 1426
imp 1416 1434
+ 431 0
= 8 1436
imp 105 1437
all 1438
spec 226 20 296
spec 1439 57 1440
spec 1435 57 1441
refl 57
law 1443
mp 1433 1442 1444
mp 1423 1432 1445
mp 1415 1422 1446
mp 1394 1414 1447
+ 404 1248
= 0 1449
= 1449 0
+ 1 8
spec 6 8 296
+ 1 1242
+ 1 1248
= 1455 5
= 1248 0
+ 8 1
add0 8
law 1459
+ 8 405
+ 20 417
= 1462 28
= 417 0
add0 1
law 1465
= 417 2
spec 55 20 296
refl 405
law 1469
subst 1467 221 1 1468 1470
subst 1464 680 1 1466 1471
refl 1461
law 1473
subst 1463 405 1 1472 1474
+ 0 417
= 1248 1476
spec 62 8 296
refl 1242
law 1479
subst 1477 1081 8 1478 1480
subst 1457 1461 1458 1475 1481
subst 1457 1458 8 1460 1482
refl 1454
law 1484
subst 1456 1242 8 1483 1485
+ 0 1248
= 1449 1487
refl 1243
law 1489
subst 1488 54 1 1068 1490
subst 1451 1454 1452 1486 1491
subst 1451 1452 8 1453 1492
subst 1450 1243 8 1493 1490
mp 1393 1448 1494
subst 1239 1244 1084 1392 1495
spec 219 8 296
subst 1214 1237 1084 1496 1497
mp 1212 1236 1498
subst 1080 1085 676 1211 1499
* 160 0
* 0 160
= 1501 1502
spec 72 9 296
spec 1503 300 1504
subst 848 1078 676 1500 1505
mp 844 1077 1506
subst 670 677 403 843 1507
mp 642 669 1508
* 275 295
* 275 276
= 1511 0
+ 295 406
* 275 1513
* 275 406
= 1515 406
* 275 275
= 1517 395
* 275 418
= 1519 418
+ 295 418
* 275 1521
= 1522 422
imp 1520 1523
imp 1518 1524
* 275 433
= 1526 8
+ 295 433
* 275 1528
= 1529 439
imp 1527 1530
imp 1518 1531
all 1532
= 1517 20
* 275 451
= 1535 8
+ 295 451
* 275 1537
= 1538 239
imp 1536 1539
imp 1534 1540
all 1541
all 1542
+ 295 113
* 275 1544
= 1545 239
imp 914 1546
imp 1534 1547
all 1548
all 1549
all 1550
spec 930 275 931
spec 1551 406 1552
spec 1543 395 1553
spec 1533 406 1554
spec 1525 0 1555
= 1517 0
* 275 274
+ 1558 275
= 1559 0
+ 392 275
= 1561 0
+ 392 274
s 1563
= 1564 177
= 1563 0
+ 392 57
s 1567
= 1568 177
= 1567 0
+ 392 1
s 1571
= 1572 177
spec 3 392 296
refl 1572
law 1575
subst 1573 1571 392 1574 1576
addS 392 1
law 1578
subst 1570 1572 393 1577 1579
refl 1568
law 1581
subst 1569 1567 393 1580 1582
addS 392 57
law 1584
subst 1566 1568 394 1583 1585
refl 1564
law 1587
subst 1565 1563 394 1586 1588
addS 392 274
law 1590
subst 1562 1564 395 1589 1591
= 1558 392
= 275 0
+ 392 0
= 1559 1595
imp 1594 1596
imp 1593 1597
= 1558 8
= 1559 11
imp 1594 1600
imp 1599 1601
all 1602
+ 1558 20
= 1604 11
imp 209 1605
imp 1599 1606
all 1607
all 1608
spec 216 1558 296
spec 1609 275 1610
spec 1603 392 1611
spec 1598 275 1612
= 1558 0
+ 970 275
= 1615 0
+ 275 275
= 1617 0
+ 275 274
s 1619
= 1620 177
= 1619 0
+ 275 57
s 1623
= 1624 177
= 1623 0
s 580
= 1627 177
refl 1627
law 1629
subst 1628 580 275 636 1630
addS 275 1
law 1632
subst 1626 1627 300 1631 1633
refl 1624
law 1635
subst 1625 1623 300 1634 1636
addS 275 57
law 1638
subst 1622 1624 391 1637 1639
refl 1620
law 1641
subst 1621 1619 391 1640 1642
addS 275 274
law 1644
subst 1618 1620 392 1643 1645
+ 275 0
= 1615 1647
imp 1594 1648
imp 971 1649
= 970 8
= 1615 11
imp 1594 1652
imp 1651 1653
all 1654
+ 970 20
= 1656 11
imp 209 1657
imp 1651 1658
all 1659
all 1660
spec 216 970 296
spec 1661 275 1662
spec 1655 275 1663
spec 1650 275 1664
mp 971 1665 1001
mp 1007 1666 1028
subst 1616 1617 392 1646 1667
mulS 275 57
law 1669
subst 1614 1615 392 1668 1670
mp 1593 1613 1671
mp 1007 1672 1028
subst 1560 1561 395 1592 1673
mulS 275 274
law 1675
subst 1557 1559 395 1674 1676
mp 1518 1556 1677
* 275 405
= 1679 405
* 275 417
= 1681 417
* 275 514
= 1683 514
imp 1682 1684
imp 879 1685
* 275 432
= 1687 8
* 275 522
= 1689 703
imp 1688 1690
imp 879 1691
all 1692
* 275 450
= 1694 8
* 275 533
= 1696 239
imp 1695 1697
imp 901 1698
all 1699
all 1700
spec 921 405 932
spec 1701 1 1702
spec 1693 405 1703
spec 1686 8 1704
mp 879 1705 937
* 275 583
= 1707 583
imp 879 1708
imp 879 1709
= 1707 703
imp 977 1711
imp 879 1712
all 1713
= 1707 239
imp 977 1715
imp 901 1716
all 1717
all 1718
spec 921 1 932
spec 1719 1 1720
spec 1714 1 1721
spec 1710 20 1722
mp 879 1723 937
mp 879 1724 937
mp 1680 1706 1725
mp 1516 1678 1726
= 295 1513
= 276 0
= 1511 295
imp 1729 1730
imp 1007 1731
= 283 0
* 275 283
= 1734 65
imp 1733 1735
imp 1012 1736
all 1737
spec 1022 295 1023
spec 1738 275 1739
spec 1732 1513 1740
mp 1007 1741 1028
+ 61 406
* 275 1743
+ 61 418
* 275 1745
= 1746 1521
imp 1520 1747
imp 971 1748
+ 61 433
* 275 1750
= 1751 589
imp 1527 1752
imp 971 1753
all 1754
+ 61 451
* 275 1756
= 1757 239
imp 1536 1758
imp 982 1759
all 1760
all 1761
spec 995 406 996
spec 1762 275 1763
spec 1755 406 1764
spec 1749 0 1765
mp 971 1766 1001
mp 1516 1767 1726
= 0 1743
= 276 295
imp 105 1770
imp 1007 1771
spec 1022 0 1023
spec 1021 275 1773
spec 1772 1743 1774
mp 1007 1775 1028
+ 1081 418
= 0 1777
= 1777 0
add0 0
law 1780
+ 0 406
+ 8 418
= 1783 11
= 418 0
+ 1 405
+ 1 417
= 1787 5
refl 1786
law 1789
subst 1788 405 1 1472 1790
= 418 1476
refl 406
law 1793
subst 1792 404 1 1057 1794
subst 1785 1786 680 1791 1795
subst 1785 680 1 1466 1796
refl 1782
law 1798
subst 1784 406 1 1797 1799
+ 0 418
= 1777 1801
spec 62 0 296
refl 1743
law 1804
subst 1802 61 0 1803 1805
subst 1779 1782 2 1800 1806
subst 1779 2 0 1781 1807
subst 1778 1743 0 1808 1805
mp 1769 1776 1809
subst 1729 1744 1513 1768 1810
mp 1728 1742 1811
subst 1512 1514 407 1727 1812
* 276 0
* 0 276
= 1814 1815
spec 72 295 296
spec 1816 275 1817
subst 645 1510 407 1813 1818
mp 641 1509 1819
subst 402 408 400 640 1820
refl 381
law 1822
subst 401 381 400 1821 1823
+ 283 57
+ 397 1825
+ 396 1826
+ 221 275
+ 404 1828
+ 54 1829
+ 1827 1830
+ 1826 1829
= 1832 399
+ 395 1
= 1834 395
+ 317 57
+ 413 1836
+ 416 275
+ 221 1838
+ 1837 1839
= 1840 415
+ 396 1837
+ 54 1839
+ 1842 1843
= 1844 424
imp 1841 1845
imp 1835 1846
+ 338 57
+ 428 1848
+ 431 275
+ 416 1850
+ 1849 1851
= 1852 8
+ 396 1849
+ 54 1851
+ 1854 1855
= 1856 439
imp 1853 1857
imp 1835 1858
all 1859
= 1834 20
+ 446 57
+ 445 1862
+ 449 275
+ 431 1864
+ 1863 1865
= 1866 8
+ 396 1863
+ 54 1865
+ 1868 1869
= 1870 239
imp 1867 1871
imp 1861 1872
all 1873
all 1874
+ 463 57
+ 462 1876
+ 1877 113
= 1878 8
+ 396 1877
+ 1880 543
= 1881 239
imp 1879 1882
imp 1861 1883
all 1884
all 1885
all 1886
+ 396 128
+ 1888 543
= 1889 239
imp 233 1890
imp 1861 1891
all 1892
all 1893
all 1894
all 1895
+ 395 229
= 1897 20
+ 1888 237
= 1899 239
imp 233 1900
imp 1898 1901
all 1902
all 1903
all 1904
all 1905
all 1906
spec 248 395 296
spec 1907 1 1908
spec 1896 1826 1909
spec 1887 1829 1910
spec 1875 395 1911
spec 1860 399 1912
spec 1847 0 1913
spec 3 395 296
mp 1835 1914 1915
+ 1825 1828
= 1917 398
+ 1836 1838
= 1919 414
+ 512 1836
+ 54 1838
+ 1921 1922
= 1923 513
imp 1920 1924
imp 509 1925
+ 1848 1850
= 1927 8
+ 512 1848
+ 54 1850
+ 1929 1930
= 1931 524
imp 1928 1932
imp 509 1933
all 1934
+ 1862 1864
= 1936 8
+ 512 1862
+ 54 1864
+ 1938 1939
= 1940 239
imp 1937 1941
imp 529 1942
all 1943
all 1944
+ 1876 113
= 1946 8
+ 512 1876
+ 1948 543
= 1949 239
imp 1947 1950
imp 529 1951
all 1952
all 1953
all 1954
spec 559 1825 572
spec 1955 1828 1956
spec 1945 300 1957
spec 1935 398 1958
spec 1926 8 1959
mp 509 1960 578
+ 57 275
= 1962 300
+ 295 57
+ 54 275
+ 1964 1965
= 1966 582
imp 1963 1967
imp 581 1968
= 1962 8
= 1966 589
imp 1970 1971
imp 581 1972
all 1973
= 1966 239
imp 1970 1975
imp 594 1976
all 1977
all 1978
+ 1964 543
= 1980 239
imp 1375 1981
imp 594 1982
all 1983
all 1984
all 1985
spec 617 57 630
spec 1986 275 1987
spec 1979 275 1988
spec 1974 300 1989
spec 1969 20 1990
mp 581 1991 636
= 1962 0
+ 0 57
= 218 1994
spec 18 57 296
spec 1995 275 1996
subst 1993 1623 300 1634 1997
mp 1963 1992 1998
mp 1918 1961 1999
mp 1833 1916 2000
= 275 1830
= 382 1827
* 395 8
+ 2004 1837
= 305 2005
+ 2005 0
= 389 2007
imp 1594 2008
imp 2006 2009
= 336 8
+ 336 275
= 2012 11
imp 1594 2013
imp 2011 2014
all 2015
= 365 8
+ 365 20
= 2018 11
imp 209 2019
imp 2017 2020
all 2021
all 2022
spec 216 382 296
spec 2023 275 2024
spec 2016 1827 2025
spec 2010 1830 2026
= 305 0
+ 57 315
+ 57 304
= 2030 0
+ 397 671
+ 396 2032
+ 1241 2033
+ 1240 2032
= 2035 1826
+ 413 682
+ 1247 2037
= 2038 1837
+ 396 2037
+ 1251 2040
= 2041 1842
imp 2039 2042
imp 412 2043
+ 428 694
+ 1257 2045
= 2046 8
+ 396 2045
+ 1261 2048
= 2049 439
imp 2047 2050
imp 412 2051
all 2052
+ 445 709
+ 1268 2054
= 2055 8
+ 396 2054
+ 1272 2057
= 2058 239
imp 2056 2059
imp 444 2060
all 2061
all 2062
+ 1285 469
= 2064 239
imp 1284 2065
imp 444 2066
all 2067
all 2068
all 2069
spec 485 1240 498
spec 2070 2032 2071
spec 2063 395 2072
spec 2053 1826 2073
spec 2044 0 2074
mp 412 2075 504
+ 1082 671
= 2077 1825
+ 1090 682
= 2079 1836
+ 512 682
+ 1305 2081
= 2082 1921
imp 2080 2083
imp 754 2084
+ 1099 694
= 2086 8
+ 512 694
+ 1313 2088
= 2089 524
imp 2087 2090
imp 754 2091
all 2092
+ 1110 709
= 2094 8
+ 512 709
+ 1324 2096
= 2097 239
imp 2095 2098
imp 772 2099
all 2100
all 2101
+ 1334 786
= 2103 239
imp 1333 2104
imp 772 2105
all 2106
all 2107
all 2108
spec 801 1082 802
spec 2109 671 2110
spec 2102 300 2111
spec 2093 1825 2112
spec 2085 8 2113
mp 754 2114 808
+ 1 275
= 2116 275
+ 1189 810
= 2118 1964
imp 1359 2119
imp 2117 2120
= 2118 589
imp 1364 2122
imp 2117 2123
all 2124
= 2116 20
= 2118 239
imp 1364 2127
imp 2126 2128
all 2129
all 2130
+ 1189 1544
= 2132 239
imp 1375 2133
imp 2126 2134
all 2135
all 2136
all 2137
+ 477 1544
= 2139 239
imp 233 2140
imp 2126 2141
all 2142
all 2143
all 2144
all 2145
spec 496 275 497
spec 2146 57 2147
spec 2138 1 2148
spec 2131 275 2149
spec 2125 57 2150
spec 2121 20 2151
spec 6 275 296
mp 2117 2152 2153
mp 1359 2154 1389
mp 2078 2115 2155
mp 2036 2076 2156
= 315 2033
= 304 0
= 2030 1397
imp 2159 2160
imp 1396 2161
= 335 0
+ 57 335
= 2164 11
imp 2163 2165
imp 1401 2166
all 2167
spec 1410 315 1411
spec 2168 1241 2169
spec 2162 2033 2170
mp 1394 2171 1447
+ 396 1242
+ 276 671
+ 54 2174
+ 2173 2175
+ 1242 2174
= 2177 2032
+ 283 682
+ 1248 2179
= 2180 2037
+ 396 1248
+ 54 2179
+ 2182 2183
= 2184 2040
imp 2181 2185
imp 1835 2186
+ 317 694
+ 1258 2188
= 2189 8
+ 396 1258
+ 54 2188
+ 2191 2192
= 2193 439
imp 2190 2194
imp 1835 2195
all 2196
+ 338 709
+ 1269 2198
= 2199 8
+ 396 1269
+ 54 2198
+ 2201 2202
= 2203 239
imp 2200 2204
imp 1861 2205
all 2206
all 2207
+ 1280 1
+ 902 2209
+ 2210 113
= 2211 8
+ 396 2210
+ 2213 543
= 2214 239
imp 2212 2215
imp 1861 2216
all 2217
all 2218
all 2219
spec 1896 1242 1909
spec 2220 2174 2221
spec 2208 395 2222
spec 2197 2032 2223
spec 2187 0 2224
mp 1835 2225 1915
+ 405 671
= 2227 671
+ 417 682
= 2229 682
+ 295 682
+ 1306 2231
= 2232 2081
imp 2230 2233
imp 1963 2234
+ 432 694
= 2236 8
+ 295 694
+ 1314 2238
= 2239 524
imp 2237 2240
imp 1963 2241
all 2242
= 1962 20
+ 450 709
= 2245 8
+ 295 709
+ 1325 2247
= 2248 239
imp 2246 2249
imp 2244 2250
all 2251
all 2252
+ 2209 113
= 2254 8
+ 61 2209
+ 2256 1544
= 2257 239
imp 2255 2258
imp 2244 2259
all 2260
all 2261
all 2262
+ 61 128
+ 2264 1544
= 2265 239
imp 233 2266
imp 2244 2267
all 2268
all 2269
all 2270
all 2271
+ 57 229
= 2273 20
+ 2264 237
= 2275 239
imp 233 2276
imp 2274 2277
all 2278
all 2279
all 2280
all 2281
all 2282
spec 248 57 296
spec 2283 275 2284
spec 2272 405 2285
spec 2263 671 2286
spec 2253 300 2287
spec 2243 671 2288
spec 2235 8 2289
mp 1963 2290 1998
+ 583 810
= 2292 810
imp 681 2293
imp 2117 2294
= 680 8
= 2292 589
imp 2296 2297
imp 2117 2298
all 2299
= 2292 239
imp 2296 2301
imp 2126 2302
all 2303
all 2304
+ 583 1544
= 2306 239
imp 827 2307
imp 2126 2308
all 2309
all 2310
all 2311
spec 2146 1 2147
spec 2312 1 2313
spec 2305 275 2314
spec 2300 1 2315
spec 2295 20 2316
mp 2117 2317 2153
mp 681 2318 749
mp 2228 2291 2319
mp 2178 2226 2320
= 314 2175
= 313 2173
+ 2004 1248
= 302 2324
= 303 0
+ 2324 0
= 304 2327
imp 2326 2328
imp 2325 2329
= 333 8
= 334 0
= 335 11
imp 2332 2333
imp 2331 2334
all 2335
= 361 8
+ 361 20
= 2338 11
imp 209 2339
imp 2337 2340
all 2341
all 2342
spec 216 313 296
spec 2343 314 2344
spec 2336 2173 2345
spec 2330 2175 2346
= 302 0
+ 61 1242
* 394 0
+ 2350 406
+ 2349 2351
+ 1242 406
= 2353 1242
+ 57 394
= 2355 395
+ 1248 418
= 2357 1248
+ 61 1248
+ 2350 418
+ 2359 2360
= 2361 2182
imp 2358 2362
imp 2356 2363
+ 1258 433
= 2365 8
+ 61 1258
+ 2350 433
+ 2367 2368
= 2369 439
imp 2366 2370
imp 2356 2371
all 2372
= 2355 20
+ 1269 451
= 2375 8
+ 61 1269
+ 2350 451
+ 2377 2378
= 2379 239
imp 2376 2380
imp 2374 2381
all 2382
all 2383
+ 61 2210
+ 2350 113
+ 2385 2386
= 2387 239
imp 2212 2388
imp 2374 2389
all 2390
all 2391
all 2392
+ 2264 2386
= 2394 239
imp 233 2395
imp 2374 2396
all 2397
all 2398
all 2399
all 2400
spec 2283 394 2284
spec 2401 1242 2402
spec 2393 406 2403
spec 2384 395 2404
spec 2373 1242 2405
spec 2364 0 2406
= 2355 0
+ 394 57
= 2409 0
+ 394 1
s 2411
= 2412 177
spec 3 394 296
refl 2412
law 2415
subst 2413 2411 394 2414 2416
addS 394 1
law 2418
subst 2410 2412 395 2417 2419
spec 1995 394 1996
subst 2408 2409 395 2420 2421
mp 2356 2407 2422
+ 405 405
= 2424 405
+ 417 417
= 2426 417
+ 1306 514
= 2428 1306
imp 2427 2429
imp 1359 2430
+ 432 432
= 2432 8
+ 1314 522
= 2434 1316
imp 2433 2435
imp 1359 2436
all 2437
= 1358 20
+ 450 450
= 2440 8
+ 1325 533
= 2442 239
imp 2441 2443
imp 2439 2444
all 2445
all 2446
+ 2256 543
= 2448 239
imp 2255 2449
imp 2439 2450
all 2451
all 2452
all 2453
+ 2264 543
= 2455 239
imp 233 2456
imp 2439 2457
all 2458
all 2459
all 2460
all 2461
spec 2283 1 2284
spec 2462 405 2463
spec 2454 405 2464
spec 2447 57 2465
spec 2438 405 2466
spec 2431 8 2467
mp 1359 2468 1389
+ 583 583
= 2470 583
imp 681 2471
imp 681 2472
= 2470 703
imp 2296 2474
imp 681 2475
all 2476
= 2470 239
imp 2296 2478
imp 708 2479
all 2480
all 2481
+ 583 543
= 2483 239
imp 827 2484
imp 708 2485
all 2486
all 2487
all 2488
spec 742 1 743
spec 2489 1 2490
spec 2482 1 2491
spec 2477 1 2492
spec 2473 20 2493
mp 681 2494 749
mp 681 2495 749
mp 2425 2469 2496
mp 2354 2423 2497
= 312 2351
= 11 2349
+ 1081 1248
= 21 2501
= 301 0
+ 2501 0
= 302 2504
imp 2503 2505
imp 2502 2506
= 210 8
= 332 0
= 333 11
imp 2509 2510
imp 2508 2511
all 2512
+ 232 20
= 2514 11
imp 209 2515
imp 233 2516
all 2517
all 2518
spec 216 11 296
spec 2519 312 2520
spec 2513 2349 2521
spec 2507 2351 2522
= 21 0
+ 1243 1743
+ 1252 1745
= 2526 2359
imp 2358 2527
imp 1302 2528
+ 1262 1750
= 2530 1316
imp 2366 2531
imp 1302 2532
all 2533
+ 1273 1756
= 2535 239
imp 2376 2536
imp 1321 2537
all 2538
all 2539
+ 54 2210
+ 2541 988
= 2542 239
imp 2212 2543
imp 1321 2544
all 2545
all 2546
all 2547
spec 1349 1242 1350
spec 2548 406 2549
spec 2540 57 2550
spec 2534 1242 2551
spec 2529 0 2552
mp 1302 2553 1356
mp 2354 2554 2497
= 20 1449
+ 1449 0
= 21 2557
imp 105 2558
imp 2556 2559
= 128 8
= 134 11
imp 209 2562
imp 2561 2563
all 2564
all 2565
spec 216 8 296
spec 2566 0 2567
spec 214 1243 2568
spec 2560 1743 2569
mp 1393 2570 1494
mp 1769 2571 1809
subst 2524 2525 2349 2555 2572
mp 2500 2523 2573
* 300 311
* 300 299
= 2576 0
+ 311 406
* 300 2578
* 300 406
= 2580 406
* 300 274
= 2582 394
* 300 418
= 2584 418
+ 311 418
* 300 2586
= 2587 2360
imp 2585 2588
imp 2583 2589
* 300 433
= 2591 8
+ 311 433
* 300 2593
+ 2350 8
= 2594 2595
imp 2592 2596
imp 2583 2597
all 2598
= 2582 20
* 300 451
= 2601 8
+ 311 451
* 300 2603
= 2604 239
imp 2602 2605
imp 2600 2606
all 2607
all 2608
+ 311 113
* 300 2610
= 2611 239
imp 1121 2612
imp 2600 2613
all 2614
all 2615
all 2616
spec 1137 274 1138
spec 2617 406 2618
spec 2609 394 2619
spec 2599 406 2620
spec 2590 0 2621
= 2582 0
+ 1148 300
= 2624 0
+ 300 300
= 2626 0
+ 300 275
s 2628
= 2629 177
= 2628 0
+ 300 274
s 2632
= 2633 177
= 2632 0
+ 300 57
s 2636
= 2637 177
= 2636 0
s 508
= 2640 177
refl 2640
law 2642
subst 2641 508 300 578 2643
addS 300 1
law 2645
subst 2639 2640 391 2644 2646
refl 2637
law 2648
subst 2638 2636 391 2647 2649
addS 300 57
law 2651
subst 2635 2637 392 2650 2652
refl 2633
law 2654
subst 2634 2632 392 2653 2655
addS 300 274
law 2657
subst 2631 2633 393 2656 2658
refl 2629
law 2660
subst 2630 2628 393 2659 2661
addS 300 275
law 2663
subst 2627 2629 394 2662 2664
= 300 0
+ 300 0
= 2624 2667
imp 2666 2668
imp 1149 2669
= 2624 11
imp 2666 2671
imp 1194 2672
all 2673
+ 1148 20
= 2675 11
imp 209 2676
imp 1194 2677
all 2678
all 2679
spec 216 1148 296
spec 2680 300 2681
spec 2674 300 2682
spec 2670 300 2683
mp 1149 2684 1187
mp 1213 2685 1235
subst 2625 2626 394 2665 2686
mulS 300 57
law 2688
subst 2623 2624 394 2687 2689
mp 2583 2622 2690
* 300 405
= 2692 405
* 300 417
= 2694 417
* 300 514
= 2696 514
imp 2695 2697
imp 1089 2698
* 300 432
= 2700 8
* 300 522
= 2702 703
imp 2701 2703
imp 1089 2704
all 2705
* 300 450
= 2707 8
* 300 533
= 2709 239
imp 2708 2710
imp 1109 2711
all 2712
all 2713
spec 1128 405 1139
spec 2714 1 2715
spec 2706 405 2716
spec 2699 8 2717
mp 1089 2718 1144
* 300 583
= 2720 583
imp 1089 2721
imp 1089 2722
= 1088 8
= 2720 703
imp 2724 2725
imp 1089 2726
all 2727
= 2720 239
imp 2724 2729
imp 1109 2730
all 2731
all 2732
spec 1128 1 1139
spec 2733 1 2734
spec 2728 1 2735
spec 2723 20 2736
mp 1089 2737 1144
mp 1089 2738 1144
mp 2693 2719 2739
mp 2581 2691 2740
= 311 2578
= 299 0
= 2576 512
imp 2743 2744
imp 1213 2745
= 331 0
* 300 331
= 2748 65
imp 2747 2749
imp 1218 2750
all 2751
spec 1229 311 1230
spec 2752 300 2753
spec 2746 2578 2754
mp 1213 2755 1235
* 274 1743
* 274 406
= 2758 406
* 274 57
= 2760 274
* 274 418
= 2762 418
* 274 1745
= 2764 2586
imp 2763 2765
imp 2761 2766
* 274 433
= 2768 8
* 274 1750
+ 311 8
= 2770 2771
imp 2769 2772
imp 2761 2773
all 2774
= 2760 20
* 274 451
= 2777 8
* 274 1756
= 2779 239
imp 2778 2780
imp 2776 2781
all 2782
all 2783
= 359 8
* 274 988
= 2786 239
imp 2785 2787
imp 2776 2788
all 2789
all 2790
all 2791
* 274 128
= 2793 20
* 274 263
= 2795 239
imp 2785 2796
imp 2794 2797
all 2798
all 2799
all 2800
all 2801
spec 272 274 296
spec 2802 57 2803
spec 2792 406 2804
spec 2784 274 2805
spec 2775 406 2806
spec 2767 0 2807
spec 59 274 296
mp 2761 2808 2809
* 274 405
= 2811 405
* 274 1
= 2813 1
* 274 417
= 2815 417
* 274 514
= 2817 514
imp 2816 2818
imp 2814 2819
* 274 432
= 2821 8
* 274 522
= 2823 703
imp 2822 2824
imp 2814 2825
all 2826
= 2813 20
* 274 450
= 2829 8
* 274 533
= 2831 239
imp 2830 2832
imp 2828 2833
all 2834
all 2835
* 274 543
= 2837 239
imp 2785 2838
imp 2828 2839
all 2840
all 2841
all 2842
spec 2802 1 2803
spec 2843 405 2844
spec 2836 1 2845
spec 2827 405 2846
spec 2820 8 2847
spec 52 274 296
mp 2814 2848 2849
* 274 583
= 2851 583
imp 2814 2852
imp 2814 2853
= 2813 8
= 2851 703
imp 2855 2856
imp 2814 2857
all 2858
= 2851 239
imp 2855 2860
imp 2828 2861
all 2862
all 2863
spec 2843 1 2844
spec 2864 1 2865
spec 2859 1 2866
spec 2854 20 2867
mp 2814 2868 2849
mp 2814 2869 2849
mp 2812 2850 2870
mp 2759 2810 2871
= 274 274
= 299 311
imp 105 2874
imp 2873 2875
= 274 8
= 331 65
imp 209 2878
imp 2877 2879
all 2880
all 2881
spec 256 274 296
spec 2882 0 2883
spec 2881 274 2884
spec 2876 1743 2885
refl 274
law 2887
mp 2873 2886 2888
mp 1769 2889 1809
subst 2743 2757 2578 2872 2890
mp 2742 2756 2891
subst 2577 2579 2351 2741 2892
* 299 0
* 0 299
= 2894 2895
spec 72 311 296
spec 2896 300 2897
subst 2503 2575 2351 2893 2898
mp 2499 2574 2899
subst 2348 2352 2173 2498 2900
mp 2323 2347 2901
* 275 21
* 275 210
= 2904 0
+ 1081 872
+ 54 2906
* 275 2907
* 275 2906
= 2909 2174
+ 871 881
* 275 2911
= 2912 2179
+ 54 2911
* 275 2914
= 2915 2183
imp 2913 2916
imp 879 2917
+ 880 891
* 275 2919
= 2920 8
+ 54 2919
* 275 2922
= 2923 703
imp 2921 2924
imp 879 2925
all 2926
+ 890 903
* 275 2928
= 2929 8
+ 54 2928
* 275 2931
= 2932 239
imp 2930 2933
imp 901 2934
all 2935
all 2936
spec 921 2906 932
spec 2937 1 2938
spec 2927 2174 2939
spec 2918 0 2940
mp 879 2941 937
+ 61 881
* 275 2943
= 2944 2231
imp 942 2945
imp 971 2946
+ 61 891
* 275 2948
= 2949 589
imp 949 2950
imp 971 2951
all 2952
+ 61 903
* 275 2954
= 2955 239
imp 957 2956
imp 982 2957
all 2958
all 2959
spec 995 872 996
spec 2960 275 2961
spec 2953 671 2962
spec 2947 8 2963
mp 971 2964 1001
mp 940 2965 1003
mp 2910 2942 2966
= 21 2907
= 210 0
= 2904 295
imp 2969 2970
imp 1007 2971
= 232 0
* 275 232
= 2974 65
imp 2973 2975
imp 1012 2976
all 2977
spec 1022 21 1023
spec 2978 275 2979
spec 2972 2907 2980
mp 1007 2981 1028
+ 874 1243
+ 873 1242
= 2984 2906
+ 882 1248
= 2986 2911
+ 885 1252
= 2988 2914
imp 2987 2989
imp 681 2990
+ 892 1258
= 2992 8
+ 895 1262
= 2994 703
imp 2993 2995
imp 681 2996
all 2997
+ 904 1269
= 2999 8
+ 907 1273
= 3001 239
imp 3000 3002
imp 708 3003
all 3004
all 3005
* 57 228
+ 3007 1
+ 449 3008
+ 3009 113
= 3010 8
+ 54 3009
+ 3012 543
= 3013 239
imp 3011 3014
imp 708 3015
all 3016
all 3017
all 3018
spec 742 873 743
spec 3019 1242 3020
spec 3006 1 3021
spec 2998 2906 3022
spec 2991 0 3023
mp 681 3024 749
+ 872 405
= 3026 872
+ 881 417
= 3028 881
+ 943 1306
= 3030 2943
imp 3029 3031
imp 1302 3032
+ 891 432
= 3034 8
+ 950 1314
= 3036 1316
imp 3035 3037
imp 1302 3038
all 3039
+ 903 450
= 3041 8
+ 958 1325
= 3043 239
imp 3042 3044
imp 1321 3045
all 3046
all 3047
+ 3008 113
= 3049 8
+ 54 3008
+ 3051 988
= 3052 239
imp 3050 3053
imp 1321 3054
all 3055
all 3056
all 3057
spec 1349 872 1350
spec 3058 405 3059
spec 3048 57 3060
spec 3040 872 3061
spec 3033 8 3062
mp 1302 3063 1356
+ 972 583
= 3065 972
imp 681 3066
imp 1359 3067
= 3065 1316
imp 2296 3069
imp 1359 3070
all 3071
= 3065 239
imp 2296 3073
imp 2439 3074
all 3075
all 3076
+ 972 543
= 3078 239
imp 827 3079
imp 2439 3080
all 3081
all 3082
all 3083
spec 2462 1 2463
spec 3084 1 3085
spec 3077 57 3086
spec 3072 1 3087
spec 3068 20 3088
mp 1359 3089 1389
mp 681 3090 749
mp 3027 3064 3091
mp 2985 3025 3092
= 113 1030
+ 1030 0
= 210 3095
imp 209 3096
imp 3094 3097
= 232 11
imp 1008 3099
imp 2561 3100
all 3101
= 229 8
+ 229 20
= 3104 11
imp 209 3105
imp 3103 3106
all 3107
all 3108
spec 216 20 296
spec 3109 8 3110
spec 3102 874 3111
spec 3098 1243 3112
mp 1006 3113 1074
mp 1393 3114 1494
subst 2969 2983 2907 3093 3115
mp 2968 2982 3116
subst 2905 2908 2175 2967 3117
* 210 0
* 0 210
= 3119 3120
spec 72 21 296
spec 3121 275 3122
subst 2326 2903 2175 3118 3123
mp 2322 2902 3124
subst 2159 2176 2033 2321 3125
mp 2158 2172 3126
subst 2031 2034 1827 2157 3127
spec 219 315 296
subst 2028 2029 1827 3128 3129
mp 2003 2027 3130
= 275 1829
= 275 1417
imp 1594 3133
spec 225 275 1420
spec 3134 1829 3135
= 275 1828
= 275 222
imp 1594 3138
spec 1429 275 1430
spec 3139 1828 3140
= 275 1426
imp 1594 3142
spec 1439 275 1440
spec 3143 275 3144
mp 1007 3145 1028
mp 3137 3141 3146
mp 3132 3136 3147
mp 2002 3131 3148
subst 390 1831 400 2001 3149
subst 390 400 381 1824 3150
mp 387 388 3151
intro 3152
mp 330 385 3153
+ 320 0
= 3155 303
imp 3156 95
all 3157
imp 3158 95
+ 319 0
= 3160 302
imp 3161 95
all 3162
imp 3163 95
+ 341 0
= 3165 333
imp 3166 95
all 3167
imp 3168 95
+ 342 0
= 3170 8
imp 3171 95
all 3172
imp 3173 95
+ 333 8
= 348 3175
imp 3176 95
all 3177
imp 3178 95
imp 3174 3179
imp 3169 3180
+ 658 0
= 3182 361
imp 3183 95
all 3184
imp 3185 95
+ 660 0
+ 361 8
= 3187 3188
imp 3189 95
all 3190
imp 3191 95
imp 109 3192
imp 3186 3193
all 3194
s 229
* 3196 300
+ 463 3197
+ 3198 0
= 3199 113
imp 3200 95
all 3201
imp 3202 95
+ 3198 20
+ 3204 0
= 3205 136
imp 3206 95
all 3207
imp 3208 95
imp 109 3209
imp 3203 3210
all 3211
all 3212
spec 145 379 296
spec 3213 313 3214
spec 3195 380 3215
spec 3181 314 3216
+ 318 0
= 3218 301
imp 3219 95
all 3220
imp 3221 95
+ 317 0
= 3223 21
imp 3224 95
all 3225
imp 3226 95
+ 338 0
= 3228 210
imp 3229 95
all 3230
imp 3231 95
+ 340 0
= 3233 8
imp 3234 95
all 3235
imp 3236 95
+ 210 8
= 3165 3238
imp 3239 95
all 3240
imp 3241 95
imp 3237 3242
imp 3232 3243
+ 446 0
= 3245 232
imp 3246 95
all 3247
imp 3248 95
+ 860 0
+ 232 8
= 3250 3251
imp 3252 95
all 3253
imp 3254 95
imp 109 3255
imp 3249 3256
all 3257
+ 463 0
= 3259 113
imp 3260 95
all 3261
imp 3262 95
+ 463 20
+ 3264 0
= 3265 136
imp 3266 95
all 3267
imp 3268 95
imp 109 3269
imp 3263 3270
all 3271
all 3272
spec 145 283 296
spec 3273 11 3274
spec 3258 378 3275
spec 3244 312 3276
mp 3227 3277 296
= 2667 300
imp 3279 95
all 3280
imp 3281 95
= 161 299
imp 3283 95
all 3284
imp 3285 95
+ 339 0
= 3287 331
imp 3288 95
all 3289
imp 3290 95
= 2667 8
imp 3292 95
all 3293
imp 3294 95
* 331 8
= 3233 3296
imp 3297 95
all 3298
imp 3299 95
imp 3295 3300
imp 3291 3301
+ 656 0
= 3303 359
imp 3304 95
all 3305
imp 3306 95
* 656 20
+ 3308 0
* 359 8
= 3309 3310
imp 3311 95
all 3312
imp 3313 95
imp 109 3314
imp 3307 3315
all 3316
+ 3196 0
= 3318 113
imp 3319 95
all 3320
imp 3321 95
* 3196 20
+ 3323 0
= 3324 149
imp 3325 95
all 3326
imp 3327 95
imp 109 3328
imp 3322 3329
all 3330
all 3331
spec 158 9 296
spec 3332 311 3333
spec 3317 300 3334
spec 3302 300 3335
mp 3286 3336 296
spec 98 300 296
mp 3282 3337 3338
mp 3222 3278 3339
mp 3164 3217 3340
= 1647 275
imp 3342 95
all 3343
imp 3344 95
= 284 232
imp 3346 95
all 3347
imp 3348 95
= 1647 8
imp 3350 95
all 3351
imp 3352 95
* 232 8
= 3170 3354
imp 3355 95
all 3356
imp 3357 95
imp 3353 3358
imp 3349 3359
= 3223 362
imp 3361 95
all 3362
imp 3363 95
* 317 20
+ 3365 0
* 362 8
= 3366 3367
imp 3368 95
all 3369
imp 3370 95
imp 109 3371
imp 3364 3372
all 3373
= 3228 113
imp 3375 95
all 3376
imp 3377 95
* 338 20
+ 3379 0
= 3380 149
imp 3381 95
all 3382
imp 3383 95
imp 109 3384
imp 3378 3385
all 3386
all 3387
spec 158 295 296
spec 3388 21 3389
spec 3374 275 3390
spec 3360 275 3391
mp 281 3392 296
spec 98 275 296
mp 3345 3393 3394
mp 3159 3341 3395
mp 326 3154 3396
mp 310 316 3397
intro 3398
mp 282 298 3399
intro 3400
intro 3401
gen 3402
gen 3403
gen 3404
intro 3405
* 229 8
+ 3407 128
* 228 3408
= 3409 0
* 258 0
+ 3411 260
* 228 229
* 3413 8
* 228 128
+ 3414 3415
= 3416 0
+ 76 260
+ 149 3415
+ 149 0
= 3419 3420
refl 3418
law 3422
subst 3421 260 8 296 3423
+ 70 3415
= 3416 3425
refl 3412
law 3427
subst 3426 258 20 296 3428
subst 3417 3418 239 3424 3429
* 128 229
* 0 3431
* 113 229
+ 3432 3433
= 0 3416
+ 3432 260
* 229 228
* 8 3437
+ 3438 3415
+ 3438 0
= 3439 3440
* 0 228
= 234 3442
spec 72 229 296
spec 3443 113 3444
refl 3436
law 3446
subst 3441 260 3433 3445 3447
+ 0 3415
= 3416 3449
= 3414 0
* 3431 0
* 3437 8
= 3453 0
* 0 229
* 128 3455
* 8 228
* 229 3457
= 3458 0
* 0 128
* 3460 229
* 8 229
* 3462 0
* 8 236
= 3463 3464
spec 92 0 296
spec 91 128 3466
spec 3465 229 3467
* 262 229
* 3407 228
= 3470 3442
= 236 3455
spec 72 128 296
spec 3472 0 3473
refl 3469
law 3475
subst 3471 262 3460 3474 3476
= 0 3470
* 3407 0
* 229 65
= 3479 3480
* 228 8
* 3482 0
* 228 65
= 3483 3484
all 3485
spec 92 128 296
spec 3486 0 3487
spec 3481 229 3488
subst 3478 3469 3456 3489 3476
subst 3459 3469 3461 3477 3490
subst 3459 3461 3432 3468 3491
* 128 236
* 229 3482
= 3494 236
spec 3443 0 3444
refl 3493
law 3497
subst 3495 236 3455 3496 3498
* 3437 0
* 229 234
= 3500 3501
spec 3486 229 3487
spec 3502 0 3503
subst 3454 3493 3456 3499 3504
subst 3454 3456 3432 3492 3505
= 3414 70
spec 3443 128 3444
refl 3411
law 3509
subst 3507 258 3431 3508 3510
subst 3451 3452 3432 3506 3511
subst 3450 3411 3432 3512 3428
subst 3417 3436 3434 3448 3513
subst 3435 3412 3434 3514 3428
+ 3460 113
* 229 3516
+ 3462 128
* 228 3518
= 3519 0
* 229 3460
+ 3521 260
* 228 3462
+ 3523 3415
= 3524 0
= 3524 3449
= 3523 0
* 0 258
* 8 3413
= 3529 65
refl 3528
law 3531
subst 3530 258 3431 3508 3532
* 3455 128
* 3457 0
* 8 234
= 3535 3536
spec 91 229 3466
spec 3537 128 3538
* 236 128
* 3482 229
= 3541 3455
refl 3540
law 3543
subst 3542 236 3455 3496 3544
= 0 3541
v n7
* 3547 8
* 3548 0
* 3547 65
= 3549 3550
all 3551
spec 92 229 296
spec 3552 0 3553
spec 3485 128 3554
subst 3546 3540 3521 3555 3544
subst 3527 3540 3534 3545 3556
subst 3527 3534 3528 3539 3557
subst 3527 3528 3432 3533 3558
refl 3522
law 3560
subst 3526 3521 3432 3559 3561
subst 3525 3436 3434 3448 3562
+ 3462 0
* 228 3564
+ 3523 234
= 3565 3566
* 3547 11
* 3547 0
+ 3548 3569
= 3568 3570
all 3571
spec 80 229 296
spec 3572 3460 3573
spec 3567 113 3574
subst 3520 3522 3434 3563 3575
= 3409 234
+ 0 128
= 3408 3578
refl 263
law 3580
subst 3579 262 3460 3474 3581
refl 264
law 3583
subst 3577 263 3516 3582 3584
subst 3410 3517 3434 3576 3585
subst 3410 3434 3412 3515 3586
subst 3410 3412 239 3430 3587
intro 3588
intro 3589
gen 3590
gen 3591
gen 3592
gen 3593
gen 3594
gen 3595
mp 273 3406 3596
intro 3597
* 128 113
= 3599 0
* 8 20
* 20 113
= 3602 76
refl 3601
law 3604
subst 3603 20 0 296 3605
* 0 113
= 3599 3607
refl 250
law 3609
subst 3608 113 8 296 3610
subst 3600 3601 65 3606 3611
intro 3612
intro 3613
gen 3614
gen 3615
gen 3616
gen 3617
mp 257 3598 3618
intro 3619
+ 3548 229
+ 3482 128
+ 3621 3622
= 3623 0
* 230 0
+ 3625 232
+ 3547 228
* 3627 8
+ 3628 362
= 3629 0
+ 76 232
+ 149 362
= 3632 3420
refl 3631
law 3634
subst 3633 232 8 296 3635
+ 70 362
= 3629 3637
refl 3626
law 3639
subst 3638 230 20 296 3640
subst 3630 3631 239 3636 3641
+ 113 128
+ 3442 3643
+ 3455 3644
= 0 3629
+ 3455 3442
+ 3647 3643
* 8 3547
+ 3457 3649
+ 3650 0
+ 3649 0
+ 3457 3652
= 3651 3653
* 20 3547
+ 3655 8
+ 3656 0
+ 3655 11
= 3657 3658
all 3659
spec 26 3455 296
spec 3660 3442 3661
spec 3654 3643 3662
+ 3647 232
+ 3650 362
= 3665 3651
+ 229 0
+ 0 229
= 3667 3668
spec 18 128 296
spec 3669 113 3670
refl 3664
law 3672
subst 3666 232 3643 3671 3673
+ 0 362
= 3629 3675
= 3628 0
+ 229 228
* 3678 0
+ 228 3547
* 3680 8
= 3681 0
+ 236 234
+ 3482 3548
= 3684 0
+ 3455 234
+ 3457 3548
+ 3457 0
= 3687 3688
* 0 3547
= 3569 3690
spec 72 228 296
spec 3691 0 3692
refl 3686
law 3694
subst 3689 234 3442 3693 3695
+ 0 3548
= 3684 3697
refl 3683
law 3699
subst 3698 236 3455 3496 3700
subst 3685 3686 3647 3696 3701
* 3680 0
+ 234 3569
= 3703 3704
+ 3547 8
* 3706 0
+ 3569 65
= 3707 3708
all 3709
spec 86 229 296
spec 3710 228 3711
spec 3705 0 3712
subst 3682 3683 3647 3702 3713
= 3628 70
+ 3547 0
+ 0 3547
= 3716 3717
spec 18 228 296
spec 3718 229 3719
refl 3625
law 3721
subst 3715 230 3678 3720 3722
subst 3677 3679 3647 3714 3723
subst 3676 3625 3647 3724 3640
subst 3630 3664 3648 3674 3725
subst 3630 3648 3645 3663 3726
subst 3646 3626 3645 3727 3640
+ 3442 128
+ 3455 113
+ 3729 3730
+ 3649 229
+ 3457 128
+ 3732 3733
= 3734 0
+ 3455 3643
+ 3442 3736
+ 3649 3688
= 3738 3653
v n8
* 20 3740
+ 3741 11
+ 3741 0
+ 8 3743
= 3742 3744
all 3745
spec 37 3442 296
spec 3746 3455 3747
spec 3739 3643 3748
+ 128 3730
+ 3442 3750
+ 229 3733
+ 3649 3752
= 3753 3652
= 3752 0
+ 3455 232
+ 3457 362
= 3757 3688
refl 3756
law 3759
subst 3758 232 3643 3671 3760
+ 229 3688
+ 3457 3667
= 3762 3763
+ 228 11
+ 228 0
+ 8 3766
= 3765 3767
all 3768
spec 37 128 296
spec 3769 3455 3770
spec 3764 113 3771
subst 3755 3756 3736 3761 3772
refl 3751
law 3774
subst 3754 3750 3736 3773 3775
+ 3732 0
+ 3649 3667
= 3777 3778
+ 3741 8
+ 3780 0
= 3781 3742
all 3782
spec 26 3442 296
spec 3783 128 3784
spec 3779 3730 3785
subst 3735 3751 3737 3776 3786
subst 3735 3737 3645 3749 3787
+ 3729 237
+ 3732 3622
= 3790 3777
= 3622 3578
refl 237
law 3793
subst 3792 236 3455 3496 3794
refl 3789
law 3796
subst 3791 237 3730 3795 3797
+ 0 3622
= 3623 3799
= 3621 3668
refl 235
law 3802
subst 3801 234 3442 3693 3803
refl 238
law 3805
subst 3800 235 3729 3804 3806
subst 3624 3789 3731 3798 3807
subst 3624 3731 3645 3788 3808
subst 3624 3645 3626 3728 3809
subst 3624 3626 239 3642 3810
intro 3811
intro 3812
gen 3813
gen 3814
gen 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 249 3620 3820
intro 3821
+ 416 8
= 0 3823
= 3823 0
spec 6 0 296
= 3823 16
refl 222
law 3828
subst 3827 221 1 1468 3829
subst 3825 5 0 3826 3830
subst 3824 222 0 3831 3829
subst 209 0 222 3832 296
intro 3833
gen 3834
gen 3835
gen 3836
mp 227 3822 3837
intro 3838
= 9 0
spec 18 0 296
spec 17 57 3841
+ 8 57
= 0 3843
= 3843 0
s 2
s 1458
= 3847 177
refl 3846
law 3849
subst 3848 2 0 1781 3850
addS 0 1
law 3852
subst 3845 3846 177 3851 3853
refl 1994
law 3855
subst 3844 1994 177 3854 3856
subst 3840 1994 218 3842 3857
gen 3858
mp 220 3839 3859
intro 3860
+ 8 20
+ 20 113
= 3863 28
refl 3862
law 3865
subst 3864 20 0 296 3866
+ 0 113
= 232 3868
refl 210
law 3870
subst 3869 113 8 296 3871
subst 2973 3862 11 3867 3872
intro 3873
intro 3874
gen 3875
gen 3876
gen 3877
gen 3878
mp 217 3861 3879
intro 3880
= 0 8
imp 3882 95
spec 199 0 296
spec 198 8 3884
imp 122 95
= 11 113
imp 3887 95
all 3888
imp 3889 95
imp 3886 3890
spec 190 8 296
spec 3891 0 3892
mp 184 3893 296
mp 188 3885 3894
imp 209 122
spec 111 8 296
spec 3896 0 3897
refl 0
law 3899
subst 3882 0 8 296 3900
mp 105 3898 3901
mp 109 296 3902
intro 3903
mp 3883 3895 3904
intro 3905
gen 3906
gen 3907
mp 207 3881 3908
intro 3909
= 3287 20
imp 3911 95
all 3912
imp 3913 95
spec 182 0 296
mp 176 3915 296
= 3303 113
imp 3917 95
all 3918
imp 3919 95
spec 3918 0 296
+ 656 8
= 3922 0
= 0 113
= 0 134
refl 136
law 3926
subst 3925 136 20 296 3927
refl 20
law 3929
subst 3924 20 136 3928 3930
= 3922 129
= 0 20
refl 8
law 3934
subst 3933 8 177 296 3935
+ 57 3868
+ 113 177
+ 128 9
= 0 3939
= 3939 0
+ 113 218
+ 128 1237
= 3943 0
+ 57 114
+ 128 8
+ 57 3946
= 3947 218
= 129 3578
spec 18 113 296
spec 3949 0 3950
refl 3945
law 3952
subst 3948 114 3868 3951 3953
+ 128 218
+ 57 129
= 3955 3956
+ 229 11
+ 8 3667
= 3958 3959
all 3960
spec 37 113 296
spec 3961 57 3962
spec 3957 0 3963
subst 3944 3945 3937 3954 3964
= 3939 129
refl 3938
law 3967
subst 3966 177 218 3858 3968
subst 3941 3942 3937 3965 3969
subst 3940 3938 3937 3970 3968
+ 1374 0
+ 57 128
+ 3973 8
= 3974 0
+ 3973 0
= 3976 3956
+ 1237 0
+ 57 11
= 3978 3979
all 3980
spec 26 57 296
spec 3981 113 3982
spec 3977 0 3983
subst 3975 3945 3937 3954 3984
= 3922 16
= 656 0
+ 113 57
spec 3949 57 3950
+ 128 57
= 0 3990
= 3990 0
+ 113 1
s 3993
+ 128 1
s 3995
= 3996 177
add0 113
law 3998
refl 3994
law 4000
subst 3997 3993 113 3999 4001
addS 113 1
law 4003
subst 3992 3994 339 4002 4004
refl 3988
law 4006
subst 3991 3988 339 4005 4007
subst 3987 3988 1374 3989 4008
refl 3287
law 4010
subst 3986 339 1374 4009 4011
subst 3923 3972 3937 3985 4012
subst 3923 3937 3938 3971 4013
subst 3932 177 8 3936 4014
subst 3923 136 20 3931 4015
mp 3911 3921 4016
intro 4017
mp 3920 296 4018
intro 4019
gen 4020
mp 180 3916 4021
intro 4022
dne 4023
mp 3914 296 4024
intro 4025
= 113 114
subst 3882 0 1 296 3900
= 0 3993
refl 1043
law 4030
subst 4029 1043 20 1045 4031
subst 4027 1 0 4028 4032
subst 1008 28 8 296 4033
mp 40 296 4034
intro 4035
dne 4036
mp 3914 296 4037
intro 4038
mp 176 4026 4039
intro 4040
dne 4041
mp 3914 296 4042
intro 4043
gen 4044
mp 108 296 4045
intro 4046
dne 4047
intro 4048
intro 4049
gen 4050
gen 4051
mp 200 3910 4052
intro 4053
imp 196 95
= 11 160
imp 4056 95
all 4057
imp 4058 95
imp 4055 4059
all 4060
imp 190 4061
all 4062
imp 103 95
= 11 1
imp 4065 95
all 4066
imp 4067 95
imp 4064 4068
all 4069
ind 190
spec 103 0 296
mp 103 296 4072
intro 4073
dne 4074
intro 4075
gen 4076
mp 4070 4071 4077
= 28 339
imp 4079 95
all 4080
imp 4081 95
= 11 656
imp 4083 95
all 4084
imp 4085 95
spec 167 0 296
spec 166 20 4087
= 129 8
imp 4089 95
all 4090
imp 4091 95
imp 4092 95
= 11 128
imp 4094 95
all 4095
imp 4096 95
imp 4093 4097
spec 4098 0 296
= 3303 8
imp 4100 95
all 4101
imp 4102 95
= 3303 9
imp 4104 95
all 4105
imp 4106 95
imp 4092 4107
spec 167 20 296
spec 4108 0 4109
mp 122 4110 296
subst 4103 177 8 3936 4111
mp 3914 296 4112
intro 4113
mp 3886 4099 4114
mp 3890 4088 4115
subst 4086 177 8 3936 4116
mp 4082 296 4117
intro 4118
gen 4119
mp 180 3916 4120
intro 4121
dne 4122
mp 4059 296 4123
intro 4124
= 11 339
imp 4126 95
all 4127
imp 4128 95
spec 103 9 296
subst 4129 1 0 4028 4130
mp 4059 296 4131
intro 4132
mp 176 4125 4133
intro 4134
dne 4135
intro 4136
gen 4137
intro 4138
gen 4139
mp 4063 4078 4140
mp 191 4054 4141
intro 4142
= 177 1
imp 4144 95
= 9 177
imp 4146 95
all 4147
imp 4148 95
imp 4145 4149
imp 182 4150
all 4151
= 1 1
imp 4153 95
= 1 177
imp 4155 95
all 4156
imp 4157 95
imp 4154 4158
ind 182
refl 1
law 4161
mp 4153 296 4162
intro 4163
dne 4164
intro 4165
mp 4159 4160 4166
= 177 177
spec 4147 0 296
refl 177
law 4170
mp 4168 4169 4171
intro 4172
intro 4173
intro 4174
gen 4175
mp 4152 4167 4176
mp 183 4143 4177
intro 4178
nz 0
law 4180
+ 8 177
= 4182 1458
+ 0 9
= 4184 2
= 9 1
imp 4185 4186
+ 0 160
= 4188 16
= 160 8
imp 4189 4190
all 4191
spec 49 177 296
spec 4192 1 4193
spec 4187 8 4194
+ 20 9
= 4196 0
+ 160 8
= 4198 0
= 0 1043
refl 1458
law 4201
subst 4200 1458 8 1460 4202
subst 4199 8 1458 4203 296
+ 57 16
= 0 4198
+ 1238 8
= 4207 0
+ 57 21
= 4209 218
= 28 45
spec 18 8 296
spec 4211 0 4212
refl 3979
law 4214
subst 4210 11 16 4213 4215
+ 1238 0
+ 57 28
= 4217 4218
spec 3981 8 3982
spec 4219 0 4220
subst 4208 3979 4205 4216 4221
= 4198 16
spec 4211 57 4212
+ 20 57
= 0 4225
= 4225 0
s 1043
= 4228 177
refl 3847
law 4230
subst 4229 1458 8 1460 4231
addS 8 1
law 4233
subst 4227 3847 9 4232 4234
refl 3843
law 4236
subst 4226 3843 9 4235 4237
subst 1214 3843 1237 4224 4238
refl 10
law 4240
subst 4223 9 1237 4239 4241
subst 4199 3978 4205 4222 4242
subst 4206 10 4205 4243 4241
+ 8 218
+ 20 1237
= 4246 0
+ 20 218
= 4248 4218
+ 113 11
+ 8 114
= 4250 4251
all 4252
spec 37 8 296
spec 4253 57 4254
spec 4249 0 4255
subst 4247 3979 4205 4216 4256
= 4196 28
refl 4182
law 4259
subst 4258 177 218 3858 4260
subst 4197 4245 4205 4257 4261
subst 4197 4205 10 4244 4262
subst 4197 10 1458 4204 4263
mp 4183 4195 4264
mp 4144 4181 4265
mp 95 296 4266
intro 4267
gen 4268
mp 171 296 4269
intro 4270
dne 4271
intro 4272
gen 4273
mp 174 4179 4274
intro 4275
= 3287 160
imp 4277 95
all 4278
imp 4279 95
spec 4278 0 296
+ 339 8
= 4282 177
= 0 136
refl 28
law 4285
subst 4284 28 8 296 4286
subst 3933 8 28 4287 3935
= 4282 0
+ 57 45
s 28
s 136
= 0 4292
= 4292 0
+ 45 57
+ 8 113
+ 4296 57
= 4297 0
+ 0 1238
= 4245 3979
spec 37 0 296
spec 36 57 4301
spec 4300 20 4302
+ 0 4225
+ 8 3988
= 4305 11
= 114 3868
spec 18 20 296
spec 4307 57 4308
refl 4304
law 4310
subst 4306 4225 1238 4309 4311
+ 4296 0
= 4313 4251
spec 26 0 296
spec 25 20 4315
spec 4314 57 4316
subst 4298 4304 4299 4312 4317
subst 4298 4299 4290 4303 4318
s 45
= 0 4297
+ 45 1
s 4322
+ 4296 1
s 4324
= 4325 177
add0 45
law 4327
refl 4323
law 4329
subst 4326 4322 45 4328 4330
addS 45 1
law 4332
subst 4298 4323 4320 4331 4333
refl 4295
law 4335
subst 4321 4295 4320 4334 4336
= 4292 177
spec 4307 0 4308
refl 4291
law 4340
subst 4338 28 45 4339 4341
subst 4294 4320 4295 4337 4342
subst 4294 4295 4290 4319 4343
subst 4293 4291 4290 4344 4341
+ 1374 8
= 4346 0
+ 57 136
= 4348 218
refl 4218
law 4350
subst 4349 28 45 4339 4351
= 3972 3945
spec 3981 20 3982
spec 4353 0 4354
subst 4347 4218 4290 4352 4355
= 4282 16
= 0 3988
= 3988 0
= 3994 177
refl 4228
law 4361
subst 4360 1043 20 1045 4362
addS 20 1
law 4364
subst 4359 4228 160 4363 4365
refl 4225
law 4367
subst 4358 4225 160 4366 4368
subst 1219 4225 1238 4309 4369
refl 161
law 4371
subst 4357 160 1238 4370 4372
subst 4289 4217 4290 4356 4373
subst 4289 4290 4291 4345 4374
subst 4283 28 8 4288 4375
mp 162 4281 4376
intro 4377
mp 4280 296 4378
intro 4379
gen 4380
mp 108 296 4381
intro 4382
dne 4383
intro 4384
gen 4385
gen 4386
mp 168 4276 4387
intro 4388
+ 260 0
= 4390 147
imp 4391 95
all 4392
imp 4393 95
+ 3415 0
= 4395 260
imp 4396 95
all 4397
imp 4398 95
* 8 113
+ 4400 262
+ 260 4401
= 4402 147
spec 4397 4401 296
* 20 128
+ 4405 70
+ 3415 4406
= 4407 3607
+ 229 8
= 0 229
+ 228 20
= 0 4411
refl 4409
law 4413
subst 4412 4409 128 296 4414
refl 128
law 4416
subst 4410 128 4409 4415 4417
* 4411 8
+ 4405 4419
+ 3415 4420
* 4411 0
= 4421 4422
= 0 3946
refl 114
law 4425
subst 4424 114 20 296 4426
subst 3924 20 114 4427 3930
= 4421 0
+ 4400 3433
+ 3455 4430
+ 70 4431
* 4409 114
* 4411 3946
= 0 4434
= 4434 0
+ 8 229
* 4437 3868
+ 20 228
+ 8 128
* 4439 4440
= 4441 0
+ 70 4400
+ 3455 3433
+ 4443 4444
+ 3601 4405
* 128 228
+ 3457 4447
+ 4446 4448
= 4449 0
+ 4400 4444
+ 70 4451
+ 4405 4448
+ 3601 4453
+ 3601 0
= 4454 4455
+ 4405 3688
+ 4405 0
+ 3457 4458
= 4457 4459
+ 3433 11
+ 3433 0
+ 8 4462
= 4461 4463
all 4464
spec 37 4400 296
spec 4465 3455 4466
spec 4460 3433 4467
refl 4452
law 4469
subst 4456 4451 4431 4468 4470
+ 4446 0
+ 3601 4458
= 4472 4473
+ 3602 8
+ 4475 0
+ 3602 11
= 4476 4477
all 4478
spec 26 70 296
spec 4479 4400 4480
spec 4474 4444 4481
subst 4450 4452 4432 4471 4482
* 8 3868
* 229 3868
+ 4484 4485
* 20 4440
* 228 4440
+ 4487 4488
= 4489 0
+ 4443 4485
+ 4446 4488
= 4492 4472
= 4488 0
+ 236 260
+ 3482 3415
= 4496 0
+ 3455 260
+ 3457 3415
= 4499 3688
refl 4498
law 4501
subst 4500 260 3433 3445 4502
= 4496 3449
refl 4495
law 4505
subst 4504 236 3455 3496 4506
subst 4497 4498 4444 4503 4507
* 228 11
+ 3482 234
= 4509 4510
spec 3572 0 3573
spec 4511 113 4512
subst 4494 4495 4444 4508 4513
refl 4491
law 4515
subst 4493 4485 4444 4514 4516
+ 0 4488
= 4489 4518
= 4487 0
+ 65 4400
+ 75 4405
+ 0 4405
= 4522 4523
* 0 20
= 76 4525
spec 72 8 296
spec 4526 0 4527
refl 4521
law 4529
subst 4524 65 70 4528 4530
* 113 11
* 113 0
+ 149 4533
= 4532 4534
all 4535
spec 80 8 296
spec 4536 0 4537
spec 78 113 4538
subst 4520 4521 4443 4531 4539
refl 4486
law 4541
subst 4519 4484 4443 4540 4542
subst 4490 4491 4445 4517 4543
* 4439 0
+ 76 234
= 4545 4546
* 136 0
+ 4533 65
= 4548 4549
all 4550
spec 86 8 296
spec 4551 229 4552
spec 4547 3868 4553
subst 4442 4486 4445 4544 4554
subst 4442 4445 4432 4483 4555
* 4437 114
* 4439 3946
= 4558 4545
refl 4557
law 4560
subst 4559 114 3868 3951 4561
* 0 3946
= 4434 4563
+ 0 228
= 3766 4565
spec 18 229 296
spec 4566 8 4567
refl 4433
law 4569
subst 4564 4409 4437 4568 4570
subst 4436 4557 4438 4562 4571
subst 4436 4438 4432 4556 4572
subst 4435 4433 4432 4573 4570
+ 3455 4400
+ 70 4575
+ 3433 4576
+ 3457 4405
+ 3601 4578
+ 4447 4579
= 4580 0
+ 3433 4575
+ 70 4582
+ 4447 4578
+ 3601 4584
= 4585 4455
= 4584 0
+ 3433 4400
+ 3455 4588
+ 4447 4405
+ 3457 4590
= 4591 3688
+ 4447 0
+ 0 4447
= 4593 4594
spec 18 3433 296
spec 4595 4400 4596
refl 4589
law 4598
subst 4592 4588 4430 4597 4599
+ 4447 3688
+ 3457 4593
= 4601 4602
* 229 3547
+ 4604 11
+ 4604 0
+ 8 4606
= 4605 4607
all 4608
spec 37 3433 296
spec 4609 3455 4610
spec 4603 4400 4611
subst 4587 4589 4431 4600 4612
refl 4583
law 4614
subst 4586 4582 4431 4613 4615
+ 4447 4455
+ 3601 4593
= 4617 4618
spec 4609 70 4610
spec 4619 4575 4620
subst 4581 4583 4432 4616 4621
* 4409 0
+ 4400 4623
+ 3433 4624
+ 4447 4420
= 4626 4593
= 4420 0
+ 70 3455
+ 4400 4629
+ 3601 3457
+ 4405 4631
= 4632 0
+ 4400 3455
+ 70 4634
+ 4405 3457
+ 3601 4636
= 4637 4455
= 4458 4523
spec 18 4400 296
spec 4639 3455 4640
refl 4635
law 4642
subst 4638 4634 4575 4641 4643
+ 4405 4455
= 4645 4473
spec 4465 70 4466
spec 4646 3455 4647
subst 4633 4635 4576 4644 4648
= 4420 4458
= 4419 0
* 4437 0
* 4439 8
= 4653 0
+ 65 236
+ 75 3482
= 4656 0
+ 70 236
+ 3601 3482
= 4659 4455
refl 4658
law 4661
subst 4660 236 3455 3496 4662
+ 0 3482
= 4656 4664
refl 4655
law 4666
subst 4665 65 70 4528 4667
subst 4657 4658 4629 4663 4668
spec 4547 0 4553
subst 4654 4655 4629 4669 4670
= 4419 70
refl 4623
law 4673
subst 4672 4409 4437 4568 4674
subst 4651 4652 4629 4671 4675
refl 4624
law 4677
subst 4650 4623 4629 4676 4678
subst 4628 4630 4576 4649 4679
refl 4625
law 4681
subst 4627 4624 4576 4680 4682
+ 0 4420
= 4421 4684
+ 260 4624
refl 4686
law 4687
subst 4685 260 3433 3445 4688
subst 4429 4625 4577 4683 4689
subst 4429 4577 4432 4622 4690
subst 4429 4432 4433 4574 4691
subst 4423 114 20 4428 4692
subst 4408 4409 128 4418 4693
mp 4403 4404 4694
intro 4695
mp 4399 296 4696
intro 4697
gen 4698
mp 117 296 4699
intro 4700
dne 4701
mp 4394 296 4702
intro 4703
gen 4704
mp 132 296 4705
intro 4706
dne 4707
intro 4708
intro 4709
gen 4710
gen 4711
gen 4712
gen 4713
mp 159 4389 4714
intro 4715
+ 229 113
+ 4717 0
= 4718 134
imp 4719 95
all 4720
imp 4721 95
+ 228 128
+ 4723 0
= 4724 4717
imp 4725 95
all 4726
imp 4727 95
+ 4717 11
= 4729 134
spec 4726 11 296
+ 4723 21
= 4732 3868
+ 4411 0
= 4732 4734
= 4732 0
+ 113 229
+ 8 4737
+ 0 4738
+ 4409 114
+ 4411 3946
= 0 4741
= 4741 0
+ 4437 3868
+ 4439 4440
= 4745 0
+ 0 4737
+ 8 4747
spec 4253 0 4254
spec 35 4737 4749
+ 229 3868
+ 8 4751
+ 228 4440
+ 20 4753
= 4754 28
= 4753 0
+ 0 4717
+ 8 4723
= 4758 11
spec 4566 113 4567
refl 4757
law 4761
subst 4759 4717 4737 4760 4762
+ 3547 11
+ 8 3716
= 4764 4765
all 4766
spec 37 229 296
spec 4767 0 4768
spec 3768 113 4769
subst 4756 4757 4747 4763 4770
refl 4752
law 4772
subst 4755 4751 4747 4771 4773
+ 4439 0
+ 20 3766
= 4775 4776
+ 136 0
= 4778 4250
all 4779
spec 26 8 296
spec 4780 229 4781
spec 4777 3868 4782
subst 4746 4752 4748 4774 4783
subst 4746 4748 4739 4750 4784
+ 4437 114
+ 4439 3946
= 4787 4775
refl 4786
law 4789
subst 4788 114 3868 3951 4790
+ 0 3946
= 4741 4792
refl 4740
law 4794
subst 4793 4409 4437 4568 4795
subst 4743 4786 4744 4791 4796
subst 4743 4744 4739 4785 4797
subst 4742 4740 4739 4798 4795
+ 4737 16
+ 128 228
+ 4801 3862
= 4802 0
+ 0 4437
+ 113 4804
+ 8 4439
+ 128 4806
= 4807 0
+ 113 4437
+ 0 4809
+ 128 4439
+ 8 4811
= 4812 11
+ 128 28
+ 20 129
= 4814 4815
spec 3961 8 3962
spec 4816 229 4817
refl 4810
law 4819
subst 4813 4809 4738 4818 4820
+ 128 11
+ 8 129
= 4822 4823
spec 3961 0 3962
spec 4824 4437 4825
subst 4808 4810 4739 4821 4826
+ 229 16
+ 113 4828
+ 228 3862
+ 128 4830
= 4831 129
= 4830 0
+ 0 4409
+ 8 4411
= 4835 11
refl 4834
law 4837
subst 4836 4409 4437 4568 4838
spec 3768 8 4769
subst 4833 4834 4804 4839 4840
refl 4829
law 4842
subst 4832 4828 4804 4841 4843
+ 4801 0
+ 128 3766
= 4845 4846
+ 4409 0
= 4848 3958
all 4849
spec 26 113 296
spec 4850 229 4851
spec 4847 16 4852
subst 4803 4829 4805 4844 4853
subst 4803 4805 4739 4827 4854
+ 4737 11
+ 4801 21
= 4857 4845
refl 4856
law 4859
subst 4858 11 16 4213 4860
+ 0 21
= 4732 4862
refl 4729
law 4864
subst 4863 4717 4737 4760 4865
subst 4736 4856 4800 4861 4866
subst 4736 4800 4739 4855 4867
subst 4736 4739 4740 4799 4868
subst 4735 114 20 4428 4869
subst 4733 4409 128 4418 4870
mp 4730 4731 4871
intro 4872
mp 4728 296 4873
intro 4874
gen 4875
mp 117 296 4876
intro 4877
dne 4878
mp 4722 296 4879
intro 4880
gen 4881
mp 132 296 4882
intro 4883
dne 4884
intro 4885
intro 4886
gen 4887
gen 4888
gen 4889
gen 4890
mp 146 4716 4891
intro 4892
= 129 20
imp 4894 95
all 4895
imp 4896 95
= 3667 113
imp 4898 95
all 4899
imp 4900 95
= 4822 20
spec 4899 11 296
+ 229 21
= 4904 0
= 4904 16
= 0 128
= 0 3104
refl 3946
law 4909
subst 4908 3946 113 296 4910
refl 113
law 4912
subst 4907 113 3946 4911 4913
+ 0 4440
+ 3946 0
+ 3104 8
= 0 4917
= 4917 0
+ 4440 0
+ 20 229
+ 4921 8
= 4922 0
+ 8 3578
spec 35 128 4749
+ 20 4409
= 4926 28
spec 3669 0 3670
refl 4823
law 4929
subst 4927 129 3578 4928 4930
+ 4921 0
+ 20 3667
= 4932 4933
spec 4780 128 4781
spec 4934 0 4935
subst 4923 4823 4924 4931 4936
subst 4923 4924 4915 4925 4937
= 4917 16
spec 3669 8 3670
refl 4916
law 4941
subst 4939 3946 4440 4940 4942
subst 4919 4920 4915 4938 4943
subst 4918 4916 4915 4944 4942
+ 128 16
+ 229 3862
= 4947 0
+ 8 3104
= 4949 11
refl 4792
law 4951
subst 4950 3946 4440 4940 4952
spec 3769 0 3770
spec 3960 8 4954
subst 4948 4792 4915 4953 4955
= 4904 3667
refl 4822
law 4958
subst 4957 11 16 4213 4959
subst 4905 4946 4915 4956 4960
subst 4905 4915 4916 4945 4961
subst 4906 3946 113 4914 4962
subst 4905 114 20 4428 4963
mp 4902 4903 4964
intro 4965
mp 4901 296 4966
intro 4967
gen 4968
mp 117 296 4969
intro 4970
dne 4971
mp 4897 296 4972
intro 4973
gen 4974
mp 117 296 4975
intro 4976
dne 4977
intro 4978
intro 4979
gen 4980
gen 4981
gen 4982
mp 127 4893 4983
intro 4984
= 1458 0
spec 107 1 296
= 1043 0
subst 4988 8 0 296 1460
mp 4986 4987 4989
intro 4990
intro 4991
gen 4992
gen 4993
mp 112 4985 4994
intro 4995
spec 101 0 296
mp 6 4997 3826
intro 4998
gen 4999
mp 104 4996 5000
intro 5001
spec 96 1 296
mp 3 5003 1781
intro 5004
gen 5005
mp 99 5002 5006
intro 5007
* 75 177
* 8 177
* 20 5010
= 5009 5011
imp 90 5012
all 5013
* 65 1
* 8 51
= 5015 5016
ind 90
* 75 1
= 5019 0
= 1 0
* 8 1
* 20 1
= 5023 76
= 0 5022
mul0 0
law 5026
refl 51
law 5028
subst 5025 51 1 5027 5029
refl 5022
law 5031
subst 5024 1 51 5030 5032
= 0 5023
mul0 8
law 5035
subst 5034 5022 1 5036 5032
subst 5021 5022 5016 5033 5037
mul0 65
law 5039
subst 5020 1 5016 5038 5040
mp 5017 5018 5041
* 250 9
= 5043 0
+ 88 75
* 250 8
+ 5046 250
= 5047 0
+ 89 75
* 113 75
+ 5050 250
= 5051 0
+ 65 8
* 20 5053
+ 75 20
* 113 5055
= 5056 4533
* 20 9
= 0 5058
mulS 8 0
law 5060
refl 5010
law 5062
subst 5059 5010 5053 5061 5063
refl 5054
law 5065
subst 5057 5053 5010 5064 5066
= 0 5056
+ 75 0
* 113 5069
+ 5050 4533
= 5070 5071
* 128 11
* 128 8
+ 5074 262
= 5073 5075
all 5076
spec 80 20 296
spec 5077 65 5078
spec 5072 8 5079
subst 5068 5054 5049 5080 5066
subst 5052 5054 5011 5067 5081
+ 0 250
= 5047 5083
refl 5045
law 5085
subst 5084 88 89 296 5086
subst 5048 5049 5011 5082 5087
mulS 75 0
law 5089
subst 5044 5045 5011 5088 5090
intro 5091
gen 5092
mp 5014 5042 5093
gen 5094
gen 5095
mp 93 5008 5096
intro 5097
* 210 8
= 5099 0
* 0 21
* 8 210
= 5102 0
+ 4525 70
+ 4400 3601
= 5105 0
+ 76 70
+ 149 3601
= 5108 3420
spec 72 0 296
spec 71 8 5110
refl 5107
law 5112
subst 5109 70 65 5111 5113
+ 0 3601
= 5105 5115
spec 71 20 5110
refl 5104
law 5118
subst 5116 4525 76 5117 5119
subst 5106 5107 83 5114 5120
* 8 114
+ 4400 65
= 5122 5123
spec 80 0 296
spec 79 20 5125
spec 5124 8 5126
subst 5103 5104 83 5121 5127
spec 3121 0 3122
subst 5100 5101 83 5128 5129
gen 5130
gen 5131
gen 5132
mp 87 5098 5133
intro 5134
* 20 4182
* 20 177
+ 75 5137
= 5136 5138
imp 78 5139
all 5140
* 8 2
+ 65 5022
= 5142 5143
ind 78
* 20 1458
= 5146 0
= 75 0
+ 65 1
+ 75 1
= 5150 5069
refl 5149
law 5152
subst 5151 1 5022 5037 5153
= 0 5150
add0 65
law 5156
subst 5155 5149 65 5157 5153
subst 5148 5149 5143 5154 5158
= 5146 76
refl 5142
law 5161
subst 5160 2 0 1781 5162
subst 5147 65 5143 5159 5163
mp 5144 5145 5164
* 113 4196
= 5166 0
* 20 12
s 21
* 113 5169
= 5170 0
+ 74 20
* 113 21
+ 5173 113
= 5174 0
+ 77 20
+ 250 149
+ 5177 113
= 5178 0
+ 76 20
+ 75 5180
+ 149 113
+ 250 5182
+ 250 0
= 5183 5184
* 113 9
= 0 5186
mulS 20 0
law 5188
refl 5137
law 5190
subst 5187 5137 5180 5189 5191
refl 5181
law 5193
subst 5185 5180 5137 5192 5194
+ 5177 0
+ 250 3420
= 5196 5197
+ 3599 8
+ 5199 0
+ 3599 11
= 5200 5201
all 5202
spec 26 75 296
spec 5203 76 5204
spec 5198 20 5205
subst 5179 5181 5138 5195 5206
= 5174 3868
refl 5172
law 5209
subst 5208 74 77 296 5210
subst 5175 5176 5138 5207 5211
mulS 20 11
law 5213
subst 5171 5172 5138 5212 5214
= 5166 4533
addS 8 0
law 5217
refl 5136
law 5219
subst 5216 4182 12 5218 5220
subst 5167 5168 5138 5215 5221
intro 5222
gen 5223
mp 5141 5165 5224
gen 5225
gen 5226
mp 81 5135 5227
intro 5228
* 177 8
= 5010 5230
imp 71 5231
all 5232
= 51 54
ind 71
= 5022 0
= 0 404
refl 54
law 5238
subst 5237 54 1 1068 5239
subst 5236 1 54 5240 5027
mp 5234 5235 5241
= 5058 0
= 5055 0
+ 70 8
* 9 20
= 0 5246
spec 68 0 296
spec 67 8 5248
refl 5230
law 5250
subst 5247 5230 5245 5249 5251
= 5055 45
refl 5053
law 5254
subst 5253 65 70 296 5255
subst 5244 5245 5230 5252 5256
subst 5243 5053 5230 5257 5061
intro 5258
gen 5259
mp 5233 5242 5260
gen 5261
mp 73 5229 5262
intro 5263
* 9 177
+ 5010 177
= 5265 5266
imp 67 5267
all 5268
* 177 1
+ 51 1
= 5270 5271
ind 67
* 9 1
= 5274 0
+ 5022 1
= 0 5276
add0 51
law 5278
refl 5271
law 5280
subst 5277 5271 51 5279 5281
subst 5021 51 5271 5282 5030
mul0 177
law 5284
subst 5275 1 5271 5283 5285
mp 5272 5273 5286
* 160 9
= 5288 0
+ 64 9
* 160 8
+ 5291 160
= 5292 0
+ 66 9
+ 75 8
+ 5295 160
= 5296 0
+ 66 8
s 5298
+ 5295 20
s 5300
= 5301 0
+ 5053 0
s 5303
+ 5055 8
s 5305
= 5306 0
+ 5053 177
+ 5055 9
= 5309 4184
refl 5308
law 5311
subst 5310 5053 5010 5064 5312
= 0 5309
addS 5053 0
law 5315
subst 5314 5308 5304 5316 5312
subst 5307 5308 5266 5313 5317
= 5301 177
+ 5295 0
+ 5069 8
= 5320 5321
+ 250 8
+ 5323 0
+ 5184 8
= 5324 5325
all 5326
spec 32 65 296
spec 5327 0 5328
spec 5322 8 5329
refl 5299
law 5331
subst 5319 5298 5303 5330 5332
subst 5302 5304 5266 5318 5333
addS 66 8
law 5335
subst 5297 5299 5266 5334 5336
= 5292 4188
refl 5290
law 5339
subst 5338 64 66 296 5340
subst 5293 5294 5266 5337 5341
mulS 9 0
law 5343
subst 5289 5290 5266 5342 5344
intro 5345
gen 5346
mp 5269 5287 5347
gen 5348
mp 69 5264 5349
intro 5350
* 57 177
= 5352 177
imp 62 5353
all 5354
* 57 1
= 5356 1
ind 62
mul0 57
law 5359
mp 5357 5358 5360
* 57 9
= 5362 0
+ 61 57
+ 1081 57
= 5365 0
s 972
+ 1081 1
s 5368
= 5369 0
s 61
s 1081
= 5372 177
refl 5371
law 5374
subst 5373 61 0 296 5375
= 5369 177
add0 61
law 5378
refl 5367
law 5380
subst 5377 972 61 5379 5381
subst 5370 5371 177 5376 5382
addS 61 1
law 5384
subst 5366 5367 177 5383 5385
mulS 57 0
law 5387
subst 5363 5364 177 5386 5388
intro 5389
gen 5390
mp 5355 5361 5391
mp 63 5351 5392
intro 5393
* 8 57
= 5395 0
+ 51 0
+ 5022 8
= 5398 0
= 5398 16
refl 5397
law 5401
subst 5400 51 1 5027 5402
subst 5399 5 0 3826 5403
mulS 0 1
law 5405
subst 5396 5397 0 5404 5406
gen 5407
mp 60 5394 5408
intro 5409
* 1 177
= 5411 1
imp 55 5412
all 5413
* 1 1
= 5415 1
ind 55
mul0 1
law 5418
mp 5416 5417 5419
* 1 9
= 5421 0
+ 404 1
= 5423 0
add0 54
law 5425
subst 5424 54 1 296 5426
mulS 1 0
law 5428
subst 5422 583 1 5427 5429
intro 5430
gen 5431
mp 5414 5420 5432
mp 56 5410 5433
intro 5434
gen 5027
mp 53 5435 5436
intro 5437
= 114 28
= 113 20
imp 5439 5440
= 129 11
imp 5442 2561
all 5443
spec 43 20 296
spec 5444 8 5445
spec 5441 0 5446
= 136 0
= 4296 0
spec 17 8 3841
subst 5449 16 11 5450 296
subst 5448 45 11 5451 4339
mp 39 5447 5452
intro 5453
gen 5454
gen 5455
gen 5456
mp 50 5438 5457
intro 5458
+ 20 177
= 5460 4182
imp 5461 40
imp 41 5462
all 5463
= 1458 2
imp 5465 105
ind 41
subst 4988 2 0 1781 296
subst 209 1458 0 5468 4203
intro 5469
mp 5466 5467 5470
= 4291 12
inj 28 11
law 5473
+ 113 9
= 5475 0
subst 5476 4182 12 5218 296
= 0 5475
addS 20 0
law 5479
refl 5460
law 5481
subst 5478 5460 4291 5480 5482
subst 4294 5460 12 5477 5483
mp 5472 5474 5484
mp 39 296 5485
intro 5486
intro 5487
gen 5488
mp 5464 5471 5489
gen 5490
gen 5491
mp 44 5459 5492
intro 5493
+ 113 21
= 5495 0
= 3238 0
+ 3862 0
+ 3863 0
+ 20 114
= 5499 5500
spec 4780 20 4781
spec 5501 0 5502
= 3238 16
spec 4307 8 4308
refl 22
law 5506
subst 5504 21 3862 5505 5507
subst 5497 5498 34 5503 5508
= 0 3238
+ 210 0
+ 113 28
= 5511 5512
= 4916 4822
all 5514
spec 26 20 296
spec 5515 8 5516
spec 5513 0 5517
subst 5510 22 23 5518 5507
subst 5496 22 34 5509 5519
gen 5520
gen 5521
gen 5522
mp 38 5494 5523
intro 5524
+ 20 16
+ 136 20
= 0 5527
spec 5515 0 5516
spec 4779 8 5529
refl 29
law 5531
subst 5528 29 5526 5530 5532
= 5495 114
refl 23
law 5535
subst 5534 11 16 4213 5536
subst 5496 5526 29 5533 5537
subst 5497 23 29 5538 5518
gen 5539
gen 5540
gen 5541
mp 33 5525 5542
intro 5543
+ 21 177
+ 20 4182
= 5545 5546
imp 24 5547
all 5548
+ 11 1
+ 8 2
= 5550 5551
ind 24
+ 21 1
= 5554 0
= 21 28
= 0 1458
refl 2
law 5558
subst 5557 2 0 1781 5559
refl 11
law 5561
subst 5556 0 2 5560 5562
add0 11
law 5564
subst 5555 11 5551 5563 5565
mp 5552 5553 5566
+ 210 9
= 5568 0
s 22
s 3238
= 5571 0
s 23
s 5495
= 5574 0
+ 20 12
+ 113 5169
= 5577 114
= 0 4196
subst 5579 4182 12 5218 4260
refl 5576
law 5581
subst 5578 12 4182 5580 5582
= 0 5577
addS 20 11
law 5585
subst 5584 5576 5573 5586 5582
subst 5575 5576 5546 5583 5587
= 5571 177
refl 5570
law 5590
subst 5589 22 23 296 5591
subst 5572 5573 5546 5588 5592
addS 21 0
law 5594
subst 5569 5570 5546 5593 5595
intro 5596
gen 5597
mp 5549 5567 5598
gen 5599
gen 5600
mp 27 5544 5601
intro 5602
+ 177 8
= 4182 5604
imp 17 5605
all 5606
= 2 5
ind 17
= 0 1452
refl 5
law 5611
subst 5610 5 0 3826 5612
subst 4986 0 5 5613 1781
mp 5608 5609 5614
= 5169 0
s 16
+ 9 20
= 0 5618
spec 14 0 296
spec 13 8 5620
refl 5604
law 5622
subst 5619 5604 5617 5621 5623
= 5169 177
refl 12
law 5626
subst 5625 11 16 296 5627
subst 5616 5617 5604 5624 5628
subst 4197 12 5604 5629 5218
intro 5630
gen 5631
mp 5607 5615 5632
gen 5633
mp 19 5603 5634
intro 5635
+ 9 177
s 4182
= 5637 5638
imp 13 5639
all 5640
+ 177 1
= 5642 3846
ind 13
+ 9 1
= 5645 0
subst 4146 0 2 5560 4171
add0 177
law 5648
subst 5646 177 3846 5647 5649
mp 5643 5644 5650
+ 160 9
= 5652 0
s 10
s 4198
= 5655 0
s 12
s 5169
= 5658 177
refl 5657
law 5660
subst 5659 12 4182 5580 5661
= 5655 177
refl 5654
law 5664
subst 5663 10 12 296 5665
subst 5656 5657 5638 5662 5666
addS 9 0
law 5668
subst 5653 5654 5638 5667 5669
intro 5670
gen 5671
mp 5641 5651 5672
gen 5673
mp 15 5636 5674
intro 5675
+ 1 177
= 5677 177
imp 6 5678
all 5679
ind 6
mp 681 5681 1466
+ 1 9
= 5683 0
s 5
s 1452
= 5686 177
refl 5685
law 5688
subst 5687 5 0 296 5689
addS 1 0
law 5691
subst 5684 5685 177 5690 5692
intro 5693
gen 5694
mp 5680 5682 5695
mp 7 5676 5696
intro 5697
gen 1781
mp 4 5698 5699"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + n3) = (n1 + n2)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 + n1)) + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n0) + n3) = (n1 + n2))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n2))) → (∃ n3 : Nat, (((Nat.succ (n0 + n1)) + n3) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))))))) :=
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
