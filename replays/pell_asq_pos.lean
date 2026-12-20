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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
* 5 5
= 11 12
imp 13 7
all 14
imp 15 7
imp 10 16
all 17"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
v n3
+ 90 1
= 91 17
imp 92 77
all 93
imp 94 77
= 91 5
imp 96 77
all 97
imp 98 77
imp 86 99
imp 95 100
all 101
all 102
all 103
v n4
+ 105 1
= 106 90
imp 107 77
all 108
imp 109 77
* 105 17
+ 111 1
* 90 5
= 112 113
imp 114 77
all 115
imp 116 77
imp 86 117
imp 110 118
all 119
all 120
all 121
all 122
s 17
+ 124 1
= 125 6
imp 126 77
all 127
imp 128 77
imp 86 129
all 130
all 131
+ 39 1
= 133 17
imp 134 77
all 135
imp 136 77
= 133 5
imp 138 77
all 139
imp 140 77
= 133 57
imp 142 77
all 143
imp 144 77
imp 141 145
imp 137 146
all 147
all 148
hyp
spec 148 1 150
spec 147 1 151
s 39
+ 153 1
= 154 5
imp 155 77
all 156
imp 157 77
= 133 153
imp 159 77
all 160
imp 161 77
imp 158 141
imp 162 163
imp 86 141
imp 137 165
all 166
spec 103 39 150
spec 167 153 168
spec 164 1 169
= 2 39
imp 171 77
all 172
imp 173 77
= 133 6
imp 175 77
all 176
imp 177 77
imp 80 178
spec 131 0 150
spec 179 39 180
spec 80 39 150
mp 174 181 182
mp 162 170 183
mp 158 184 150
mp 141 152 185
mp 141 186 185
intro 187
gen 188
intro 189
* 39 39
+ 191 1
= 192 57
imp 193 77
all 194
imp 195 77
= 133 191
imp 197 77
all 198
imp 199 77
= 192 5
imp 201 77
all 202
imp 203 77
imp 204 141
imp 200 205
spec 167 191 168
spec 206 47 207
= 39 191
= 39 1
imp 210 141
spec 88 39 150
spec 211 191 212
= 1 191
spec 44 39 150
refl 191
law 216
subst 214 191 39 215 217
mp 209 213 218
mp 200 208 219
= 133 90
imp 221 77
all 222
imp 223 77
= 192 113
imp 225 77
all 226
imp 227 77
imp 141 228
imp 224 229
= 133 105
imp 231 77
all 232
imp 233 77
* 39 17
+ 235 1
* 105 5
= 236 237
imp 238 77
all 239
imp 240 77
imp 86 241
imp 234 242
all 243
= 236 113
imp 245 77
all 246
imp 247 77
imp 86 248
imp 224 249
all 250
all 251
spec 122 39 150
spec 252 5 253
spec 244 39 254
spec 230 1 255
mp 137 256 150
mp 141 257 150
mp 196 220 258
intro 259
intro 260
gen 261
gen 262
mp 149 190 263
intro 264
s 90
+ 266 1
= 267 124
imp 268 77
all 269
imp 270 77
spec 269 1 150
+ 266 5
s 1
= 273 274
= 1 17
+ 90 5
= 1 277
refl 25
law 279
subst 278 25 5 150 280
refl 5
law 282
subst 276 5 25 281 283
= 273 1
+ 1 17
+ 39 286
s 25
s 277
= 1 289
= 289 1
+ 286 39
+ 5 90
+ 293 39
= 294 1
+ 39 17
+ 1 296
+ 5 133
+ 39 8
= 298 299
spec 34 1 150
spec 33 39 301
spec 300 17 302
+ 17 39
+ 1 304
+ 90 39
+ 5 306
= 307 8
+ 1 90
= 91 309
spec 15 17 150
spec 310 39 311
refl 305
law 313
subst 308 304 296 312 314
+ 293 1
+ 5 91
= 316 317
spec 23 1 150
spec 22 17 319
spec 318 39 320
subst 295 305 297 315 321
subst 295 297 287 303 322
s 286
= 1 294
+ 286 0
s 326
+ 293 0
s 328
= 329 274
add0 286
law 331
refl 327
law 333
subst 330 326 286 332 334
addS 286 0
law 336
subst 295 327 324 335 337
refl 292
law 339
subst 325 292 324 338 340
= 289 274
spec 310 1 311
refl 288
law 344
subst 342 25 286 343 345
subst 291 324 292 341 346
subst 291 292 287 323 347
subst 290 288 287 348 345
+ 296 1
+ 39 90
+ 351 5
= 352 1
+ 39 25
+ 39 277
= 355 133
refl 354
law 357
subst 356 25 286 343 358
+ 351 1
+ 39 91
= 360 361
+ 39 5
+ 363 1
= 364 299
all 365
spec 23 39 150
spec 366 17 367
spec 362 1 368
subst 353 354 287 359 369
= 273 13
= 266 1
= 1 306
= 306 1
+ 17 0
s 375
+ 90 0
s 377
= 378 274
add0 17
law 380
refl 376
law 382
subst 379 375 17 381 383
addS 17 0
law 385
subst 374 376 124 384 386
refl 304
law 388
subst 373 304 124 387 389
subst 372 304 296 312 390
refl 125
law 392
subst 371 124 296 391 393
subst 285 350 287 370 394
subst 285 287 288 349 395
subst 275 25 5 284 396
mp 126 272 397
intro 398
mp 271 150 399
intro 400
gen 401
mp 85 150 402
intro 403
dne 404
intro 405
gen 406
gen 407
mp 132 265 408
intro 409
v n5
* 411 90
+ 412 1
= 413 111
imp 414 77
all 415
imp 416 77
v n6
* 418 105
+ 419 1
= 420 412
imp 421 77
all 422
imp 423 77
* 5 90
* 105 1
+ 425 426
+ 412 427
= 428 111
spec 422 427 150
* 17 105
+ 431 52
+ 419 432
* 1 90
= 433 434
+ 411 5
= 1 411
+ 418 17
= 1 438
refl 436
law 440
subst 439 436 105 150 441
refl 105
law 443
subst 437 105 436 442 444
* 438 5
+ 431 446
+ 419 447
* 438 1
= 448 449
= 1 90
+ 105 5
= 1 452
refl 91
law 454
subst 453 91 17 150 455
refl 17
law 457
subst 451 17 91 456 458
= 448 1
* 1 411
* 90 411
+ 425 462
+ 461 463
+ 52 464
* 436 91
* 438 452
= 1 467
= 467 1
+ 5 411
* 470 309
+ 17 418
+ 5 105
* 472 473
= 474 1
+ 52 425
+ 461 462
+ 476 477
* 5 17
+ 479 431
* 5 418
* 105 418
+ 481 482
+ 480 483
= 484 1
+ 425 477
+ 52 486
+ 431 483
+ 479 488
+ 479 1
= 489 490
+ 481 1
+ 431 492
+ 431 1
+ 481 494
= 493 495
+ 462 8
+ 462 1
+ 5 498
= 497 499
all 500
spec 34 425 150
spec 501 461 502
spec 496 462 503
refl 487
law 505
subst 491 486 464 504 506
+ 480 1
+ 479 494
= 508 509
* 17 90
+ 511 5
+ 512 1
+ 511 8
= 513 514
all 515
spec 23 52 150
spec 516 425 517
spec 510 477 518
subst 485 487 465 507 519
* 5 309
* 411 309
+ 521 522
* 17 473
* 418 473
+ 524 525
= 526 1
+ 476 522
+ 480 525
= 529 508
= 525 1
* 411 1
+ 532 412
* 418 5
+ 534 419
= 535 1
+ 461 412
+ 481 419
= 538 492
* 418 1
* 1 418
= 540 541
spec 54 411 150
spec 542 90 543
refl 537
law 545
subst 539 412 462 544 546
+ 1 419
= 535 548
spec 542 1 543
refl 533
law 551
subst 549 532 461 550 552
subst 536 537 477 547 553
* 418 8
+ 534 540
= 555 556
v n7
* 558 8
* 558 5
* 558 1
+ 560 561
= 559 562
all 563
spec 62 411 150
spec 564 1 565
spec 557 90 566
subst 531 533 477 554 567
refl 528
law 569
subst 530 522 477 568 570
+ 1 525
= 526 572
= 524 1
+ 47 425
+ 57 431
+ 1 431
= 576 577
* 1 17
= 58 579
spec 54 5 150
spec 580 1 581
refl 575
law 583
subst 578 47 52 582 584
* 90 8
* 90 1
+ 113 587
= 586 588
all 589
spec 62 5 150
spec 590 1 591
spec 60 90 592
subst 574 575 476 585 593
refl 523
law 595
subst 573 521 476 594 596
subst 527 528 478 571 597
* 472 1
+ 58 540
= 599 600
* 277 1
+ 587 47
= 602 603
all 604
spec 68 5 150
spec 605 411 606
spec 601 309 607
subst 475 523 478 598 608
subst 475 478 465 520 609
* 470 91
* 472 452
= 612 599
+ 1 105
= 106 614
spec 15 90 150
spec 615 1 616
refl 611
law 618
subst 613 91 309 617 619
* 1 452
= 467 621
+ 418 1
+ 1 418
= 623 624
spec 15 411 150
spec 625 5 626
refl 466
law 628
subst 622 436 470 627 629
subst 469 611 471 620 630
subst 469 471 465 610 631
subst 468 466 465 632 629
+ 461 425
+ 52 634
+ 462 635
+ 481 431
+ 479 637
+ 482 638
= 639 1
+ 462 634
+ 52 641
+ 482 637
+ 479 643
= 644 490
= 643 1
+ 462 425
+ 461 647
+ 482 431
+ 481 649
= 650 492
+ 482 1
+ 1 482
= 652 653
spec 15 462 150
spec 654 425 655
refl 648
law 657
subst 651 647 463 656 658
+ 482 492
+ 481 652
= 660 661
* 411 558
+ 663 8
+ 663 1
+ 5 665
= 664 666
all 667
spec 34 462 150
spec 668 461 669
spec 662 425 670
subst 646 648 464 659 671
refl 642
law 673
subst 645 641 464 672 674
+ 482 490
+ 479 652
= 676 677
spec 668 52 669
spec 678 634 679
subst 640 642 465 675 680
* 436 1
+ 425 682
+ 462 683
+ 482 447
= 685 652
= 447 1
+ 52 461
+ 425 688
+ 479 481
+ 431 690
= 691 1
+ 425 461
+ 52 693
+ 431 481
+ 479 695
= 696 490
= 494 577
spec 15 425 150
spec 698 461 699
refl 694
law 701
subst 697 693 634 700 702
+ 431 490
= 704 509
spec 501 52 502
spec 705 461 706
subst 692 694 635 703 707
= 447 494
= 446 1
* 470 1
* 472 5
= 712 1
+ 47 532
+ 57 534
= 715 1
+ 52 532
+ 479 534
= 718 490
refl 717
law 720
subst 719 532 461 550 721
+ 1 534
= 715 723
refl 714
law 725
subst 724 47 52 582 726
subst 716 717 688 722 727
spec 601 1 607
subst 713 714 688 728 729
= 446 52
refl 682
law 732
subst 731 436 470 627 733
subst 710 711 688 730 734
refl 683
law 736
subst 709 682 688 735 737
subst 687 689 635 708 738
refl 684
law 740
subst 686 683 635 739 741
+ 1 447
= 448 743
+ 412 683
refl 745
law 746
subst 744 412 462 544 747
subst 460 684 636 742 748
subst 460 636 465 681 749
subst 460 465 466 633 750
subst 450 91 17 459 751
subst 435 436 105 445 752
mp 429 430 753
intro 754
mp 424 150 755
intro 756
gen 757
mp 94 150 758
intro 759
dne 760
mp 417 150 761
intro 762
gen 763
mp 109 150 764
intro 765
dne 766
intro 767
intro 768
gen 769
gen 770
gen 771
gen 772
mp 123 410 773
intro 774
= 106 17
imp 776 77
all 777
imp 778 77
+ 411 1
= 780 90
imp 781 77
all 782
imp 783 77
+ 105 8
= 785 17
spec 782 8 150
+ 411 18
= 788 1
= 788 13
= 1 105
+ 411 17
= 1 792
refl 452
law 794
subst 793 452 90 150 795
refl 90
law 797
subst 791 90 452 796 798
+ 1 473
+ 452 1
+ 792 5
= 1 802
= 802 1
+ 473 1
+ 17 411
+ 806 5
= 807 1
+ 5 614
+ 90 8
= 810 317
all 811
spec 34 5 150
spec 812 1 813
spec 32 105 814
+ 5 106
+ 17 436
= 817 25
+ 1 411
= 780 819
spec 15 105 150
spec 820 1 821
refl 816
law 823
subst 818 106 614 822 824
+ 806 1
+ 17 780
= 826 827
+ 277 1
= 829 810
all 830
spec 23 5 150
spec 831 105 832
spec 828 1 833
subst 808 816 809 825 834
subst 808 809 800 815 835
= 802 13
spec 820 5 821
refl 801
law 839
subst 837 452 473 838 840
subst 804 805 800 836 841
subst 803 801 800 842 840
+ 105 13
+ 5 17
+ 411 845
= 846 1
+ 1 452
+ 5 792
= 849 8
refl 848
law 851
subst 850 452 473 838 852
+ 411 8
+ 5 780
= 854 855
+ 418 8
+ 5 623
= 857 858
all 859
spec 34 105 150
spec 860 1 861
spec 856 5 862
subst 847 848 800 853 863
= 788 780
= 25 286
spec 15 5 150
spec 866 1 867
refl 785
law 869
subst 865 8 13 868 870
subst 789 844 800 864 871
subst 789 800 801 843 872
subst 790 452 90 799 873
subst 789 91 17 459 874
mp 786 787 875
intro 876
mp 784 150 877
intro 878
gen 879
mp 94 150 880
intro 881
dne 882
mp 779 150 883
intro 884
gen 885
mp 94 150 886
intro 887
dne 888
intro 889
intro 890
gen 891
gen 892
gen 893
mp 104 775 894
intro 895
+ 5 0
= 897 1
spec 84 0 150
= 375 1
add0 5
law 901
subst 900 5 1 150 902
mp 898 899 903
intro 904
intro 905
gen 906
gen 907
mp 89 896 908
intro 909
spec 78 1 150
spec 3 1 150
mp 3 911 912
intro 913
gen 914
mp 81 910 915
intro 916
* 57 274
* 5 274
* 17 919
= 918 920
imp 72 921
all 922
* 47 0
* 1 0
* 5 925
= 924 926
ind 72
* 57 0
= 929 1
= 0 1
* 5 0
* 17 0
= 933 58
= 1 932
mul0 1
law 936
refl 925
law 938
subst 935 925 0 937 939
refl 932
law 941
subst 934 0 925 940 942
= 1 933
mul0 5
law 945
subst 944 932 0 946 942
subst 931 932 926 943 947
mul0 47
law 949
subst 930 0 926 948 950
mp 927 928 951
* 90 17
* 953 6
= 954 1
+ 70 57
* 953 5
+ 957 953
= 958 1
+ 71 57
* 90 57
+ 961 953
= 962 1
+ 47 5
* 17 964
+ 57 17
* 90 966
= 967 587
* 17 6
= 1 969
mulS 5 1
law 971
refl 919
law 973
subst 970 919 964 972 974
refl 965
law 976
subst 968 964 919 975 977
= 1 967
+ 57 1
* 90 980
+ 961 587
= 981 982
* 105 8
+ 237 426
= 984 985
all 986
spec 62 17 150
spec 987 47 988
spec 983 5 989
subst 979 965 960 990 977
subst 963 965 920 978 991
+ 1 953
= 958 993
refl 956
law 995
subst 994 70 71 150 996
subst 959 960 920 992 997
mulS 57 1
law 999
subst 955 956 920 998 1000
intro 1001
gen 1002
mp 923 952 1003
gen 1004
gen 1005
mp 75 917 1006
intro 1007
+ 90 17
* 1009 5
= 1010 1
* 1 18
* 5 1009
= 1013 1
+ 579 52
+ 425 479
= 1016 1
+ 58 52
+ 113 479
+ 113 1
= 1019 1020
spec 54 1 150
spec 53 5 1022
refl 1018
law 1024
subst 1021 52 47 1023 1025
+ 1 479
= 1016 1027
spec 53 17 1022
refl 1015
law 1030
subst 1028 579 58 1029 1031
subst 1017 1018 65 1026 1032
* 5 91
+ 425 47
= 1034 1035
spec 62 1 150
spec 61 17 1037
spec 1036 5 1038
subst 1014 1015 65 1033 1039
* 1009 1
* 1 1009
= 1041 1042
spec 54 18 150
spec 1043 1 1044
subst 1011 1012 65 1040 1045
gen 1046
gen 1047
gen 1048
mp 69 1008 1049
intro 1050
+ 5 274
* 17 1052
* 17 274
+ 57 1054
= 1053 1055
imp 60 1056
all 1057
+ 1 0
* 5 1059
+ 47 932
= 1060 1061
ind 60
* 17 897
= 1064 1
= 57 1
+ 47 0
+ 57 0
= 1068 980
refl 1067
law 1070
subst 1069 0 932 947 1071
= 1 1068
add0 47
law 1074
subst 1073 1067 47 1075 1071
subst 1066 1067 1061 1072 1076
= 1064 58
add0 1
law 1079
refl 1060
law 1081
subst 1078 1059 1 1080 1082
subst 1065 47 1061 1077 1083
mp 1062 1063 1084
+ 17 6
* 90 1086
= 1087 1
* 17 9
s 18
* 90 1090
= 1091 1
+ 56 17
* 90 18
+ 1094 90
= 1095 1
+ 59 17
+ 953 113
+ 1098 90
= 1099 1
+ 58 17
+ 57 1101
+ 113 90
+ 953 1103
+ 953 1
= 1104 1105
* 90 6
= 1 1107
mulS 17 1
law 1109
refl 1054
law 1111
subst 1108 1054 1101 1110 1112
refl 1102
law 1114
subst 1106 1101 1054 1113 1115
+ 1098 1
+ 953 1020
= 1117 1118
* 105 90
+ 1120 5
+ 1121 1
+ 1120 8
= 1122 1123
all 1124
spec 23 57 150
spec 1125 58 1126
spec 1119 17 1127
subst 1100 1102 1055 1116 1128
= 1095 309
refl 1093
law 1131
subst 1130 56 59 150 1132
subst 1096 1097 1055 1129 1133
mulS 17 8
law 1135
subst 1092 1093 1055 1134 1136
= 1087 587
addS 5 1
law 1139
refl 1053
law 1141
subst 1138 1052 9 1140 1142
subst 1088 1089 1055 1137 1143
intro 1144
gen 1145
mp 1058 1085 1146
gen 1147
gen 1148
mp 63 1051 1149
intro 1150
* 274 5
= 919 1152
imp 53 1153
all 1154
= 925 36
ind 53
= 932 1
* 0 5
= 1 1159
spec 37 1 150
refl 36
law 1162
subst 1160 36 0 1161 1163
subst 1158 0 36 1164 937
mp 1156 1157 1165
= 969 1
= 966 1
+ 52 5
* 6 17
= 1 1170
spec 50 1 150
spec 49 5 1172
refl 1152
law 1174
subst 1171 1152 1169 1173 1175
= 966 286
refl 964
law 1178
subst 1177 47 52 150 1179
subst 1168 1169 1152 1176 1180
subst 1167 964 1152 1181 972
intro 1182
gen 1183
mp 1155 1166 1184
gen 1185
mp 55 1151 1186
intro 1187
* 6 274
+ 919 274
= 1189 1190
imp 49 1191
all 1192
* 274 0
+ 925 0
= 1194 1195
ind 49
* 6 0
= 1198 1
+ 932 0
= 1 1200
add0 925
law 1202
refl 1195
law 1204
subst 1201 1195 925 1203 1205
subst 931 925 1195 1206 940
mul0 274
law 1208
subst 1199 0 1195 1207 1209
mp 1196 1197 1210
* 124 6
= 1212 1
+ 46 6
* 124 5
+ 1215 124
= 1216 1
+ 48 6
+ 57 5
+ 1219 124
= 1220 1
+ 48 5
s 1222
+ 1219 17
s 1224
= 1225 1
+ 964 1
s 1227
+ 966 5
s 1229
= 1230 1
+ 964 274
+ 966 6
+ 1 6
= 1233 1234
refl 1232
law 1236
subst 1235 964 919 975 1237
= 1 1233
addS 964 1
law 1240
subst 1239 1232 1228 1241 1237
subst 1231 1232 1190 1238 1242
= 1225 274
+ 1219 1
+ 980 5
= 1245 1246
+ 953 5
+ 1248 1
+ 1105 5
= 1249 1250
all 1251
spec 29 47 150
spec 1252 1 1253
spec 1247 5 1254
refl 1223
law 1256
subst 1244 1222 1227 1255 1257
subst 1226 1228 1190 1243 1258
addS 48 5
law 1260
subst 1221 1223 1190 1259 1261
+ 1 124
= 1216 1263
refl 1214
law 1265
subst 1264 46 48 150 1266
subst 1217 1218 1190 1262 1267
mulS 6 1
law 1269
subst 1213 1214 1190 1268 1270
intro 1271
gen 1272
mp 1193 1211 1273
gen 1274
mp 51 1188 1275
intro 1276
* 39 274
= 1278 274
imp 44 1279
all 1280
* 39 0
= 1282 0
ind 44
mul0 39
law 1285
mp 1283 1284 1286
* 39 6
= 1288 1
+ 43 39
* 39 5
+ 1291 39
= 1292 1
+ 43 0
s 1294
+ 1291 0
s 1296
= 1297 1
s 43
s 1291
= 1300 274
refl 1299
law 1302
subst 1301 43 1 150 1303
= 1297 274
add0 43
law 1306
refl 1295
law 1308
subst 1305 1294 43 1307 1309
subst 1298 1299 274 1304 1310
addS 43 0
law 1312
subst 1293 1295 274 1311 1313
mulS 39 1
law 1315
subst 1289 1290 274 1314 1316
intro 1317
gen 1318
mp 1281 1287 1319
mp 45 1277 1320
intro 1321
* 5 39
= 1323 1
+ 925 1
+ 932 5
= 1326 1
= 1326 13
refl 1325
law 1329
subst 1328 925 0 937 1330
subst 1327 2 1 912 1331
mulS 1 0
law 1333
subst 1324 1325 1 1332 1334
gen 1335
mp 42 1322 1336
intro 1337
* 0 274
= 1339 0
imp 37 1340
all 1341
* 0 0
= 1343 0
ind 37
mul0 0
law 1346
mp 1344 1345 1347
* 0 6
= 1349 1
+ 36 0
+ 1159 0
= 1352 1
add0 36
law 1354
subst 1353 36 0 150 1355
mulS 0 1
law 1357
subst 1350 1351 0 1356 1358
intro 1359
gen 1360
mp 1342 1348 1361
mp 38 1338 1362
intro 1363
+ 90 18
= 1365 1
+ 1009 5
= 1367 1
+ 845 1
+ 17 90
+ 1370 1
+ 17 91
= 1371 1372
spec 831 17 832
spec 1373 1 1374
= 1367 13
spec 310 5 311
refl 19
law 1378
subst 1376 18 845 1377 1379
subst 1368 1369 31 1375 1380
= 1 1367
+ 1009 1
+ 90 25
= 1383 1384
= 801 785
all 1386
spec 23 17 150
spec 1387 5 1388
spec 1385 1 1389
subst 1382 19 20 1390 1379
subst 1366 19 31 1381 1391
gen 1392
gen 1393
gen 1394
mp 35 1364 1395
intro 1396
+ 17 13
+ 277 17
= 1 1399
spec 1387 1 1388
spec 830 5 1401
refl 26
law 1403
subst 1400 26 1398 1402 1404
= 1365 91
refl 20
law 1407
subst 1406 8 13 868 1408
subst 1366 1398 26 1405 1409
subst 1368 20 26 1410 1390
gen 1411
gen 1412
gen 1413
mp 30 1397 1414
intro 1415
+ 18 274
+ 17 1052
= 1417 1418
imp 21 1419
all 1420
+ 8 0
+ 5 1059
= 1422 1423
ind 21
+ 18 0
= 1426 1
= 18 25
= 1 897
refl 1059
law 1430
subst 1429 1059 1 1080 1431
refl 8
law 1433
subst 1428 1 1059 1432 1434
add0 8
law 1436
subst 1427 8 1423 1435 1437
mp 1424 1425 1438
+ 1009 6
= 1440 1
s 19
s 1367
= 1443 1
s 20
s 1365
= 1446 1
+ 17 9
+ 90 1090
= 1449 91
= 1 1086
refl 1052
law 1452
subst 1451 1052 9 1140 1453
refl 1448
law 1455
subst 1450 9 1052 1454 1456
= 1 1449
addS 17 8
law 1459
subst 1458 1448 1445 1460 1456
subst 1447 1448 1418 1457 1461
= 1443 274
refl 1442
law 1464
subst 1463 19 20 150 1465
subst 1444 1445 1418 1462 1466
addS 18 1
law 1468
subst 1441 1442 1418 1467 1469
intro 1470
gen 1471
mp 1421 1439 1472
gen 1473
gen 1474
mp 24 1416 1475
intro 1476
+ 274 5
= 1052 1478
imp 14 1479
all 1480
= 1059 2
ind 14
+ 0 5
= 1 1484
refl 2
law 1486
subst 1485 2 1 912 1487
subst 898 1 2 1488 1080
mp 1482 1483 1489
= 1086 1
= 1090 1
s 13
+ 6 17
= 1 1494
spec 11 1 150
spec 10 5 1496
refl 1478
law 1498
subst 1495 1478 1493 1497 1499
= 1090 274
refl 9
law 1502
subst 1501 8 13 150 1503
subst 1492 1493 1478 1500 1504
subst 1491 9 1478 1505 1140
intro 1506
gen 1507
mp 1481 1490 1508
gen 1509
mp 16 1477 1510
intro 1511
+ 6 274
s 1052
= 1513 1514
imp 10 1515
all 1516
+ 274 0
s 1059
= 1518 1519
ind 10
+ 6 0
= 1522 1
= 6 274
refl 274
law 1525
subst 1524 1 1059 1432 1526
add0 274
law 1528
subst 1523 274 1519 1527 1529
mp 1520 1521 1530
+ 124 6
= 1532 1
s 7
+ 124 5
s 1535
= 1536 1
s 9
s 1090
= 1539 274
refl 1538
law 1541
subst 1540 9 1052 1454 1542
= 1536 274
refl 1534
law 1545
subst 1544 7 9 150 1546
subst 1537 1538 1514 1543 1547
addS 6 1
law 1549
subst 1533 1534 1514 1548 1550
intro 1551
gen 1552
mp 1517 1531 1553
gen 1554
mp 12 1512 1555
intro 1556
+ 0 274
= 1558 274
imp 3 1559
all 1560
+ 0 0
= 1562 0
ind 3
add0 0
law 1565
mp 1563 1564 1566
+ 0 6
= 1568 1
s 2
s 1484
= 1571 274
refl 1570
law 1573
subst 1572 2 1 150 1574
addS 0 1
law 1576
subst 1569 1570 274 1575 1577
intro 1578
gen 1579
mp 1561 1567 1580
mp 4 1557 1581"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (n0 * n0)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = (n0 * n0))))) :=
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
