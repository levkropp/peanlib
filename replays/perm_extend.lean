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
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
= 10 3
imp 11 5
all 12
imp 13 5
s 9
+ 15 1
s 0
v n6
* 17 18
s 19
= 16 20
imp 21 5
all 22
imp 23 5
v n7
* 1 20
+ 26 9
= 25 27
imp 28 5
all 29
imp 30 5
imp 31 5
imp 24 32
imp 33 5
v n4
s 35
+ 36 1
= 37 25
imp 38 5
all 39
imp 40 5
s 3
+ 42 1
v n8
* 36 44
s 45
= 43 46
imp 47 5
all 48
imp 49 5
v n9
* 1 46
+ 52 3
= 51 53
imp 54 5
all 55
imp 56 5
imp 57 5
imp 50 58
imp 59 5
= 37 18
imp 61 5
all 62
imp 63 5
= 9 3
imp 64 65
+ 18 1
= 67 35
imp 68 5
all 69
imp 70 5
= 9 42
imp 71 72
imp 73 5
imp 66 74
imp 75 5
v n10
* 17 77
s 78
= 16 79
imp 80 5
all 81
imp 82 5
v n11
* 1 79
+ 85 9
= 84 86
imp 87 5
all 88
imp 89 5
imp 90 5
imp 83 91
imp 92 5
v n5
= 43 94
imp 95 5
all 96
imp 97 5
= 1 0
imp 98 99
+ 94 1
= 101 3
imp 102 5
all 103
imp 104 5
= 1 17
imp 105 106
imp 107 5
imp 100 108
imp 109 5
imp 93 110
imp 76 111
imp 60 112
imp 41 113
all 114
all 115
all 116
all 117
imp 118 5
imp 34 119
imp 120 5
+ 17 1
= 122 94
imp 123 5
all 124
imp 125 5
= 16 94
imp 127 5
all 128
imp 129 5
imp 34 130
imp 126 131
all 132
all 133
= 43 18
imp 135 5
all 136
imp 137 5
= 122 18
imp 139 5
all 140
imp 141 5
* 42 25
s 143
= 16 144
imp 145 5
all 146
imp 147 5
* 1 144
+ 149 9
= 44 150
imp 151 5
all 152
imp 153 5
imp 154 5
imp 148 155
imp 156 5
* 17 25
s 158
= 16 159
imp 160 5
all 161
imp 162 5
* 1 159
+ 164 9
= 44 165
imp 166 5
all 167
imp 168 5
imp 169 5
imp 163 170
imp 171 5
= 0 9
imp 172 173
imp 157 174
imp 142 175
imp 138 176
all 177
all 178
all 179
imp 180 5
imp 134 181
imp 182 5
s 94
= 122 184
imp 185 5
all 186
imp 187 5
* 17 44
s 189
= 16 190
imp 191 5
all 192
imp 193 5
* 1 190
+ 195 9
= 51 196
imp 197 5
all 198
imp 199 5
imp 200 5
imp 194 201
imp 202 5
= 16 184
imp 204 5
all 205
imp 206 5
imp 203 207
imp 188 208
all 209
all 210
s 18
= 43 212
imp 213 5
all 214
imp 215 5
= 122 212
imp 217 5
all 218
imp 219 5
* 42 51
s 221
= 16 222
imp 223 5
all 224
imp 225 5
* 1 222
+ 227 9
= 77 228
imp 229 5
all 230
imp 231 5
imp 232 5
imp 226 233
imp 234 5
* 17 51
s 236
= 16 237
imp 238 5
all 239
imp 240 5
* 1 237
+ 242 9
= 77 243
imp 244 5
all 245
imp 246 5
imp 247 5
imp 241 248
imp 249 5
imp 250 173
imp 235 251
imp 220 252
imp 216 253
all 254
all 255
all 256
imp 257 5
imp 211 258
imp 259 5
imp 183 260
imp 121 261
imp 14 262
imp 8 263
all 264
all 265
all 266
all 267
all 268
all 269
all 270"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
+ 122 1
= 146 18
imp 147 76
all 148
imp 149 76
imp 150 104
all 151
all 152
all 153
s 17
+ 155 1
= 156 6
imp 157 76
all 158
imp 159 76
imp 95 160
all 161
all 162
= 7 5
imp 164 76
all 165
imp 166 76
imp 167 76
all 168
= 156 5
imp 170 76
all 171
imp 172 76
imp 91 76
imp 173 174
all 175
all 176
= 1 0
imp 178 76
s 1
= 5 180
imp 181 76
all 182
imp 183 76
imp 179 184
all 185
imp 95 76
= 8 17
imp 188 76
all 189
imp 190 76
imp 187 191
all 192
all 193
imp 174 173
imp 95 195
all 196
all 197
imp 191 91
imp 95 199
all 200
all 201
= 7 17
imp 203 76
all 204
imp 205 76
imp 187 206
all 207
all 208
imp 173 76
imp 210 191
all 211
all 212
s 0
+ 214 1
= 215 5
imp 216 76
all 217
imp 218 76
imp 219 184
all 220
imp 160 95
all 222
all 223
= 1 5
imp 225 76
= 7 99
imp 227 76
all 228
imp 229 76
imp 230 91
imp 108 181
imp 232 76
imp 231 233
imp 234 76
imp 235 76
all 236
imp 237 76
imp 226 238
all 239
all 240
= 115 5
imp 242 76
all 243
imp 244 76
s 99
+ 246 1
= 247 114
imp 248 76
all 249
imp 250 76
= 5 17
imp 251 252
= 5 155
imp 119 254
imp 255 76
imp 253 256
imp 257 76
= 247 5
imp 259 76
all 260
imp 261 76
imp 262 160
imp 160 262
imp 264 76
imp 263 265
imp 266 76
imp 258 267
imp 245 268
all 269
all 270
all 271
all 272
= 215 6
imp 274 76
all 275
imp 276 76
all 277
= 7 246
imp 279 76
all 280
imp 281 76
* 246 1
+ 283 5
= 284 17
imp 285 76
all 286
imp 287 76
imp 288 76
imp 282 289
imp 290 76
imp 291 76
all 292
imp 293 76
all 294
all 295
* 155 99
s 297
= 7 298
imp 299 76
all 300
imp 301 76
* 298 1
+ 303 5
= 304 114
imp 305 76
all 306
imp 307 76
imp 308 76
imp 302 309
imp 310 76
* 1 298
+ 312 5
= 114 313
imp 314 76
all 315
imp 316 76
imp 317 76
imp 302 318
imp 319 76
imp 311 320
all 321
all 322
all 323
all 324
imp 320 76
all 326
imp 327 76
all 328
all 329
all 330
s 114
+ 332 1
v n5
s 334
= 333 335
imp 336 76
all 337
imp 338 76
* 332 5
+ 340 99
= 341 334
* 332 1
+ 343 17
= 344 334
imp 345 191
imp 342 346
imp 339 347
all 348
all 349
all 350
all 351
all 352
all 353
= 156 246
imp 355 76
all 356
imp 357 76
+ 283 17
= 359 114
imp 360 76
all 361
imp 362 76
imp 363 76
imp 358 364
imp 365 76
= 284 114
imp 367 76
all 368
imp 369 76
imp 370 76
imp 282 371
imp 372 76
imp 373 91
imp 366 374
all 375
all 376
all 377
all 378
imp 320 311
all 380
all 381
all 382
all 383
* 246 114
s 385
= 156 386
imp 387 76
all 388
imp 389 76
* 1 386
+ 391 17
= 334 392
imp 393 76
all 394
imp 395 76
imp 396 76
imp 390 397
imp 398 76
= 7 386
imp 400 76
all 401
imp 402 76
+ 391 5
= 334 404
imp 405 76
all 406
imp 407 76
imp 408 76
imp 403 409
imp 410 76
imp 411 91
imp 399 412
all 413
all 414
all 415
all 416
all 417
= 1 17
imp 251 419
= 1 155
imp 119 421
imp 422 76
imp 420 423
imp 424 76
imp 425 91
imp 258 426
all 427
all 428
all 429
all 430
imp 251 254
= 17 99
= 5 0
imp 433 434
= 333 99
imp 436 76
all 437
imp 438 76
imp 439 252
imp 440 76
imp 435 441
imp 442 76
imp 443 76
imp 432 444
imp 445 76
imp 251 421
imp 433 178
imp 439 419
imp 449 76
imp 448 450
imp 451 76
imp 452 76
imp 447 453
imp 454 76
imp 455 91
imp 446 456
all 457
all 458
all 459
all 460
= 156 99
imp 462 76
all 463
imp 464 76
imp 465 225
= 1 6
imp 104 467
imp 468 76
imp 466 469
imp 470 76
= 6 180
imp 230 472
= 6 0
imp 419 474
= 6 1
imp 262 476
imp 477 76
imp 475 478
imp 479 76
imp 480 76
imp 473 481
imp 482 76
imp 471 483
all 484
all 485
all 486
= 156 114
imp 488 76
all 489
imp 490 76
imp 491 225
= 115 17
imp 493 76
all 494
imp 495 76
imp 496 467
imp 497 76
imp 492 498
imp 499 76
imp 500 37
imp 425 501
all 502
all 503
all 504
all 505
imp 419 76
imp 471 507
all 508
all 509
all 510
v n6
* 155 512
s 513
= 7 514
imp 515 76
all 516
imp 517 76
v n7
* 1 514
+ 520 5
= 519 521
imp 522 76
all 523
imp 524 76
imp 525 76
imp 518 526
imp 527 76
= 333 519
imp 529 76
all 530
imp 531 76
v n8
* 332 533
s 534
= 247 535
imp 536 76
all 537
imp 538 76
v n9
* 1 535
+ 541 99
= 540 542
imp 543 76
all 544
imp 545 76
imp 546 76
imp 539 547
imp 548 76
= 333 512
imp 550 76
all 551
imp 552 76
= 5 99
imp 553 554
+ 512 1
= 556 114
imp 557 76
all 558
imp 559 76
= 5 246
imp 560 561
imp 562 76
imp 555 563
imp 564 76
v n10
* 155 566
s 567
= 7 568
imp 569 76
all 570
imp 571 76
v n11
* 1 568
+ 574 5
= 573 575
imp 576 76
all 577
imp 578 76
imp 579 76
imp 572 580
imp 581 76
= 247 334
imp 583 76
all 584
imp 585 76
imp 586 419
+ 334 1
= 588 99
imp 589 76
all 590
imp 591 76
imp 592 421
imp 593 76
imp 587 594
imp 595 76
imp 582 596
imp 565 597
imp 549 598
imp 532 599
all 600
all 601
all 602
all 603
imp 604 76
imp 528 605
imp 606 76
= 156 334
imp 608 76
all 609
imp 610 76
= 7 334
imp 612 76
all 613
imp 614 76
imp 528 615
imp 611 616
all 617
all 618
= 247 512
imp 620 76
all 621
imp 622 76
= 156 512
imp 624 76
all 625
imp 626 76
* 246 519
s 628
= 7 629
imp 630 76
all 631
imp 632 76
* 1 629
+ 634 5
= 533 635
imp 636 76
all 637
imp 638 76
imp 639 76
imp 633 640
imp 641 76
* 155 519
s 643
= 7 644
imp 645 76
all 646
imp 647 76
* 1 644
+ 649 5
= 533 650
imp 651 76
all 652
imp 653 76
imp 654 76
imp 648 655
imp 656 76
imp 657 37
imp 642 658
imp 627 659
imp 623 660
all 661
all 662
all 663
imp 664 76
imp 619 665
imp 666 76
s 512
= 247 668
imp 669 76
all 670
imp 671 76
= 156 668
imp 673 76
all 674
imp 675 76
* 246 540
s 677
= 7 678
imp 679 76
all 680
imp 681 76
* 1 678
+ 683 5
= 566 684
imp 685 76
all 686
imp 687 76
imp 688 76
imp 682 689
imp 690 76
* 155 540
s 692
= 7 693
imp 694 76
all 695
imp 696 76
* 1 693
+ 698 5
= 566 699
imp 700 76
all 701
imp 702 76
imp 703 76
imp 697 704
imp 705 76
imp 706 37
imp 691 707
imp 676 708
imp 672 709
all 710
all 711
all 712
= 156 335
imp 714 76
all 715
imp 716 76
* 155 533
s 718
= 7 719
imp 720 76
all 721
imp 722 76
* 1 719
+ 724 5
= 540 725
imp 726 76
all 727
imp 728 76
imp 729 76
imp 723 730
imp 731 76
= 7 335
imp 733 76
all 734
imp 735 76
imp 732 736
imp 717 737
all 738
all 739
hyp
imp 554 76
= 17 1
imp 615 743
= 588 5
imp 745 76
all 746
imp 747 76
= 17 180
imp 748 749
imp 750 76
imp 744 751
imp 752 76
imp 753 76
all 754
= 1 114
imp 756 76
= 7 512
imp 758 76
all 759
imp 760 76
imp 761 91
= 556 5
imp 763 76
all 764
imp 765 76
imp 766 181
imp 767 76
imp 762 768
imp 769 76
imp 770 76
all 771
imp 772 76
imp 757 773
spec 240 99 741
spec 774 5 775
mp 742 776 741
imp 732 76
all 778
imp 706 76
all 780
imp 781 76
= 573 313
imp 783 76
all 784
imp 785 76
imp 786 76
imp 302 787
imp 788 76
imp 789 76
all 790
imp 791 76
all 792
spec 330 519 741
spec 793 512 794
spec 782 1 795
s 519
= 247 797
imp 798 76
all 799
imp 800 76
= 7 519
imp 802 76
all 803
imp 804 76
imp 805 801
imp 801 805
imp 807 76
imp 806 808
= 588 519
imp 810 76
all 811
imp 812 76
= 99 5
imp 627 814
= 556 17
imp 816 76
all 817
imp 818 76
= 99 6
imp 819 820
imp 821 76
imp 815 822
imp 823 76
= 333 6
imp 825 76
all 826
imp 827 76
imp 173 828
imp 828 173
imp 830 76
imp 829 831
imp 832 76
imp 824 833
imp 766 834
+ 519 1
= 836 5
imp 837 76
all 838
imp 839 76
= 247 519
imp 841 76
all 842
imp 843 76
imp 844 252
= 836 99
imp 846 76
all 847
imp 848 76
imp 849 254
imp 850 76
imp 845 851
imp 852 76
imp 853 267
imp 840 854
all 855
+ 533 1
= 857 5
imp 858 76
all 859
imp 860 76
= 247 533
imp 862 76
all 863
imp 864 76
imp 865 252
= 857 99
imp 867 76
all 868
imp 869 76
imp 870 254
imp 871 76
imp 866 872
imp 873 76
imp 874 267
imp 861 875
all 876
all 877
spec 272 114 741
spec 878 1 879
spec 856 17 880
spec 835 512 881
mp 813 882 741
* 332 566
s 884
= 247 885
imp 886 76
all 887
imp 888 76
* 1 885
+ 890 99
= 573 891
imp 892 76
all 893
imp 894 76
imp 895 76
imp 889 896
imp 897 76
= 156 519
imp 899 76
all 900
imp 901 76
= 156 678
imp 903 76
all 904
imp 905 76
+ 683 17
= 566 907
imp 908 76
all 909
imp 910 76
imp 911 76
imp 906 912
imp 913 76
= 114 17
imp 844 915
= 114 155
imp 849 917
imp 918 76
imp 916 919
imp 920 76
* 335 573
s 922
= 7 923
imp 924 76
all 925
imp 926 76
v n12
* 1 923
+ 929 5
= 928 930
imp 931 76
all 932
imp 933 76
imp 934 76
imp 927 935
imp 936 76
imp 627 225
imp 819 467
imp 939 76
imp 938 940
imp 941 76
imp 937 942
imp 921 943
imp 914 944
imp 865 945
= 333 540
imp 947 76
all 948
imp 949 76
= 333 533
imp 951 76
all 952
imp 953 76
imp 954 554
= 857 114
imp 956 76
all 957
imp 958 76
imp 959 561
imp 960 76
imp 955 961
imp 962 76
* 155 928
s 964
= 7 965
imp 966 76
all 967
imp 968 76
v n13
* 1 965
+ 971 5
= 970 972
imp 973 76
all 974
imp 975 76
imp 976 76
imp 969 977
imp 978 76
imp 844 419
imp 849 421
imp 981 76
imp 980 982
imp 983 76
imp 979 984
imp 963 985
imp 898 986
imp 950 987
all 988
+ 335 1
= 990 566
imp 991 76
all 992
imp 993 76
= 247 923
imp 995 76
all 996
imp 997 76
+ 929 99
= 928 999
imp 1000 76
all 1001
imp 1002 76
imp 1003 76
imp 998 1004
imp 1005 76
= 990 540
imp 1007 76
all 1008
imp 1009 76
= 5 114
imp 1010 1011
+ 540 1
= 1013 334
imp 1014 76
all 1015
imp 1016 76
= 5 332
imp 1017 1018
imp 1019 76
imp 1012 1020
imp 1021 76
* 155 970
s 1023
= 7 1024
imp 1025 76
all 1026
imp 1027 76
v n14
* 1 1024
+ 1030 5
= 1029 1031
imp 1032 76
all 1033
imp 1034 76
imp 1035 76
imp 1028 1036
imp 1037 76
imp 865 419
imp 870 421
imp 1040 76
imp 1039 1041
imp 1042 76
imp 1038 1043
imp 1022 1044
imp 1006 1045
imp 994 1046
all 1047
all 1048
= 333 573
imp 1050 76
all 1051
imp 1052 76
* 332 928
s 1054
= 247 1055
imp 1056 76
all 1057
imp 1058 76
* 1 1055
+ 1060 99
= 970 1061
imp 1062 76
all 1063
imp 1064 76
imp 1065 76
imp 1059 1066
imp 1067 76
= 333 566
imp 1069 76
all 1070
imp 1071 76
imp 1072 554
+ 566 1
= 1074 114
imp 1075 76
all 1076
imp 1077 76
imp 1078 561
imp 1079 76
imp 1073 1080
imp 1081 76
* 155 1029
s 1083
= 7 1084
imp 1085 76
all 1086
imp 1087 76
v n15
* 1 1084
+ 1090 5
= 1089 1091
imp 1092 76
all 1093
imp 1094 76
imp 1095 76
imp 1088 1096
imp 1097 76
= 247 540
imp 1099 76
all 1100
imp 1101 76
imp 1102 419
= 1013 99
imp 1104 76
all 1105
imp 1106 76
imp 1107 421
imp 1108 76
imp 1103 1109
imp 1110 76
imp 1098 1111
imp 1082 1112
imp 1068 1113
imp 1053 1114
all 1115
all 1116
all 1117
spec 1118 5 741
spec 1049 1 1119
spec 989 99 1120
spec 946 17 1121
mp 902 1122 741
mp 732 1123 741
mp 824 1124 741
mp 898 1125 741
mp 753 883 1126
mp 806 741 741
intro 1128
intro 1129
mp 809 1127 1130
intro 1131
dne 1132
= 7 533
imp 1134 76
all 1135
imp 1136 76
imp 691 1137
imp 865 1138
= 156 540
imp 1140 76
all 1141
imp 1142 76
= 7 540
imp 1144 76
all 1145
imp 1146 76
imp 582 1147
imp 1143 1148
all 1149
spec 1150 5 741
spec 1139 1 1151
mp 902 1152 741
mp 732 1153 741
mp 805 1133 1154
mp 801 741 1155
intro 1156
gen 1157
mp 779 796 1158
intro 1159
dne 1160
intro 1161
imp 761 672
imp 672 761
imp 1164 76
imp 1163 1165
= 588 512
imp 1167 76
all 1168
imp 1169 76
spec 835 334 881
mp 1170 1171 741
mp 753 1172 741
mp 1164 741 741
intro 1174
intro 1175
mp 1166 1173 1176
intro 1177
dne 1178
mp 672 1179 741
mp 761 1162 1180
mp 676 741 1181
intro 1182
gen 1183
mp 755 777 1184
intro 1185
dne 1186
mp 736 741 1187
intro 1188
= 7 668
imp 1190 76
all 1191
imp 1192 76
= 7 535
imp 1194 76
all 1195
imp 1196 76
+ 541 5
= 540 1198
imp 1199 76
all 1200
imp 1201 76
imp 1202 76
imp 1197 1203
imp 1204 76
* 335 540
s 1206
= 156 1207
imp 1208 76
all 1209
imp 1210 76
* 1 1207
+ 1212 17
= 566 1213
imp 1214 76
all 1215
imp 1216 76
imp 1217 76
imp 1211 1218
imp 1219 76
= 7 1207
imp 1221 76
all 1222
imp 1223 76
+ 1212 5
= 566 1225
imp 1226 76
all 1227
imp 1228 76
imp 1229 76
imp 1224 1230
imp 1231 76
imp 1232 91
imp 1220 1233
* 668 566
s 1235
= 156 1236
imp 1237 76
all 1238
imp 1239 76
* 1 1236
+ 1241 17
= 573 1242
imp 1243 76
all 1244
imp 1245 76
imp 1246 76
imp 1240 1247
imp 1248 76
= 7 1236
imp 1250 76
all 1251
imp 1252 76
+ 1241 5
= 573 1254
imp 1255 76
all 1256
imp 1257 76
imp 1258 76
imp 1253 1259
imp 1260 76
imp 1261 91
imp 1249 1262
all 1263
* 246 573
s 1265
= 156 1266
imp 1267 76
all 1268
imp 1269 76
* 1 1266
+ 1271 17
= 928 1272
imp 1273 76
all 1274
imp 1275 76
imp 1276 76
imp 1270 1277
imp 1278 76
= 7 1266
imp 1280 76
all 1281
imp 1282 76
+ 1271 5
= 928 1284
imp 1285 76
all 1286
imp 1287 76
imp 1288 76
imp 1283 1289
imp 1290 76
imp 1291 91
imp 1279 1292
all 1293
all 1294
= 970 392
imp 1296 76
all 1297
imp 1298 76
imp 1299 76
imp 390 1300
imp 1301 76
= 970 404
imp 1303 76
all 1304
imp 1305 76
imp 1306 76
imp 403 1307
imp 1308 76
imp 1309 91
imp 1302 1310
all 1311
all 1312
all 1313
spec 417 533 741
spec 1314 519 1315
spec 1295 99 1316
spec 1264 1 1317
spec 1234 17 1318
* 6 540
s 1320
= 156 1321
imp 1322 76
all 1323
imp 1324 76
* 1 1321
+ 1326 17
= 566 1327
imp 1328 76
all 1329
imp 1330 76
imp 1331 76
imp 1325 1332
imp 1333 76
subst 1334 5 99 741 741
mp 1205 1319 1335
mp 549 1336 741
refl 1
law 1338
subst 225 1 17 1337 1339
= 100 334
imp 1341 76
all 1342
imp 1343 76
imp 245 828
spec 162 17 741
spec 1345 114 1346
mp 1344 1347 741
subst 1193 17 1 1340 1348
mp 736 741 1349
intro 1350
mp 742 1189 1351
intro 1352
dne 1353
intro 1354
intro 1355
gen 1356
gen 1357
mp 740 741 1358
= 17 114
imp 1360 76
imp 1011 76
= 99 1
imp 761 1363
= 99 180
imp 766 1365
imp 1366 76
imp 1364 1367
imp 1368 76
imp 1369 76
all 1370
= 1 334
imp 1372 76
imp 805 91
imp 840 181
imp 1375 76
imp 1374 1376
imp 1377 76
imp 1378 76
all 1379
imp 1380 76
imp 1373 1381
spec 240 114 741
spec 1382 17 1383
mp 1361 1384 741
= 99 17
imp 805 1363
imp 840 1365
imp 1388 76
imp 1387 1389
imp 1390 76
imp 1391 76
all 1392
= 17 334
imp 1394 76
= 1 512
imp 1396 76
imp 1137 91
imp 861 181
imp 1399 76
imp 1398 1400
imp 1401 76
imp 1402 76
all 1403
imp 1404 76
imp 1397 1405
spec 240 334 741
spec 1406 17 1407
mp 1395 1408 741
= 114 99
* 246 566
s 1411
= 7 1412
imp 1413 76
all 1414
imp 1415 76
* 1 1412
+ 1417 5
= 573 1418
imp 1419 76
all 1420
imp 1421 76
imp 1422 76
imp 1416 1423
imp 1424 76
imp 1425 76
all 1426
* 155 573
s 1428
= 7 1429
imp 1430 76
all 1431
imp 1432 76
* 1 1429
+ 1434 5
= 928 1435
imp 1436 76
all 1437
imp 1438 76
imp 1439 76
imp 1433 1440
imp 1441 76
imp 1442 76
all 1443
imp 1444 76
= 970 313
imp 1446 76
all 1447
imp 1448 76
imp 1449 76
imp 302 1450
imp 1451 76
imp 1452 76
all 1453
imp 1454 76
all 1455
spec 330 540 741
spec 1456 533 1457
spec 1445 5 1458
= 334 114
imp 1291 76
all 1461
imp 979 76
all 1463
imp 1464 76
= 1029 313
imp 1466 76
all 1467
imp 1468 76
imp 1469 76
imp 302 1470
imp 1471 76
imp 1472 76
all 1473
imp 1474 76
all 1475
spec 330 566 741
spec 1476 540 1477
spec 1465 5 1478
= 512 334
= 334 99
imp 950 1481
= 1013 114
imp 1483 76
all 1484
imp 1485 76
= 334 246
imp 1486 1487
imp 1488 76
imp 1482 1489
imp 1490 76
= 512 99
imp 950 1492
= 512 246
imp 1486 1494
imp 1495 76
imp 1493 1496
imp 1497 76
= 519 114
imp 994 1499
= 1074 334
imp 1501 76
all 1502
imp 1503 76
= 519 332
imp 1504 1505
imp 1506 76
imp 1500 1507
imp 1508 76
imp 994 756
= 1 332
imp 1504 1511
imp 1512 76
imp 1510 1513
imp 1514 76
= 519 1
imp 1515 1516
imp 1509 1517
+ 668 1
= 1519 573
imp 1520 76
all 1521
imp 1522 76
= 5 334
imp 1523 1524
+ 573 1
= 1526 512
imp 1527 76
all 1528
imp 1529 76
= 5 335
imp 1530 1531
imp 1532 76
imp 1525 1533
imp 1534 76
imp 1523 1372
= 1 335
imp 1530 1537
imp 1538 76
imp 1536 1539
imp 1540 76
imp 1541 91
imp 1535 1542
all 1543
= 247 928
imp 1545 76
all 1546
imp 1547 76
imp 1548 252
+ 928 1
= 1550 99
imp 1551 76
all 1552
imp 1553 76
imp 1554 254
imp 1555 76
imp 1549 1556
imp 1557 76
imp 1548 419
imp 1554 421
imp 1560 76
imp 1559 1561
imp 1562 76
imp 1563 91
imp 1558 1564
all 1565
all 1566
spec 430 533 741
spec 1567 99 1568
spec 1544 512 1569
spec 1518 334 1570
mp 1498 1571 741
= 7 566
imp 1573 76
all 1574
imp 1575 76
= 512 1
imp 1576 1577
= 1074 5
imp 1579 76
all 1580
imp 1581 76
= 512 180
imp 1582 1583
imp 1584 76
imp 1578 1585
imp 1586 76
* 332 573
s 1588
= 156 1589
imp 1590 76
all 1591
imp 1592 76
* 1 1589
+ 1594 17
= 928 1595
imp 1596 76
all 1597
imp 1598 76
imp 1599 76
imp 1593 1600
imp 1601 76
= 247 566
imp 1603 76
all 1604
imp 1605 76
= 990 573
imp 1607 76
all 1608
imp 1609 76
* 335 928
s 1611
= 7 1612
imp 1613 76
all 1614
imp 1615 76
* 1 1612
+ 1617 5
= 970 1618
imp 1619 76
all 1620
imp 1621 76
imp 1622 76
imp 1616 1623
imp 1624 76
= 7 1055
imp 1626 76
all 1627
imp 1628 76
+ 1060 5
= 970 1630
imp 1631 76
all 1632
imp 1633 76
imp 1634 76
imp 1629 1635
imp 1636 76
imp 1637 1410
imp 1625 1638
imp 1053 1639
imp 1610 1640
= 1519 928
imp 1642 76
all 1643
imp 1644 76
= 156 928
imp 1646 76
all 1647
imp 1648 76
* 668 970
s 1650
= 7 1651
imp 1652 76
all 1653
imp 1654 76
* 1 1651
+ 1656 5
= 1029 1657
imp 1658 76
all 1659
imp 1660 76
imp 1661 76
imp 1655 1662
imp 1663 76
= 334 5
imp 1038 1665
imp 1664 1666
imp 1649 1667
imp 1645 1668
all 1669
= 247 970
imp 1671 76
all 1672
imp 1673 76
= 156 970
imp 1675 76
all 1676
imp 1677 76
* 246 1029
s 1679
= 7 1680
imp 1681 76
all 1682
imp 1683 76
* 1 1680
+ 1685 5
= 1089 1686
imp 1687 76
all 1688
imp 1689 76
imp 1690 76
imp 1684 1691
imp 1692 76
imp 1098 37
imp 1693 1694
imp 1678 1695
imp 1674 1696
all 1697
all 1698
spec 1699 99 741
spec 1670 17 1700
spec 1641 5 1701
mp 1072 1702 741
mp 1606 1703 741
mp 1602 1704 741
= 114 1
imp 1137 1706
= 114 180
imp 861 1708
imp 1709 76
imp 1707 1710
imp 1711 76
= 156 533
imp 1713 76
all 1714
imp 1715 76
= 114 5
imp 1716 1717
= 857 17
imp 1719 76
all 1720
imp 1721 76
= 114 6
imp 1722 1723
imp 1724 76
imp 1718 1725
imp 1726 76
imp 1143 225
= 1013 17
imp 1729 76
all 1730
imp 1731 76
imp 1732 467
imp 1733 76
imp 1728 1734
imp 1735 76
imp 1736 37
imp 1111 1737
= 1 99
imp 1072 1739
= 1 246
imp 1078 1741
imp 1742 76
imp 1740 1743
imp 1744 76
= 156 566
imp 1746 76
all 1747
imp 1748 76
imp 1749 225
= 1074 17
imp 1751 76
all 1752
imp 1753 76
imp 1754 467
imp 1755 76
imp 1750 1756
imp 1757 76
imp 1758 814
imp 1745 1759
all 1760
= 247 573
imp 1762 76
all 1763
imp 1764 76
imp 1765 419
= 1526 99
imp 1767 76
all 1768
imp 1769 76
imp 1770 421
imp 1771 76
imp 1766 1772
imp 1773 76
= 156 573
imp 1775 76
all 1776
imp 1777 76
imp 1778 225
= 1526 17
imp 1780 76
all 1781
imp 1782 76
imp 1783 467
imp 1784 76
imp 1779 1785
imp 1786 76
imp 1787 37
imp 1774 1788
all 1789
all 1790
spec 505 519 741
spec 1791 5 1792
spec 1761 1 1793
spec 1738 114 1794
* 797 970
s 1796
= 990 1797
imp 1798 76
all 1799
imp 1800 76
* 1 1797
+ 1802 334
= 1029 1803
imp 1804 76
all 1805
imp 1806 76
imp 1807 76
imp 1801 1808
imp 1809 76
= 247 1612
imp 1811 76
all 1812
imp 1813 76
+ 1617 99
= 970 1815
imp 1816 76
all 1817
imp 1818 76
imp 1819 76
imp 1814 1820
imp 1821 76
s 533
* 1823 1029
s 1824
= 7 1825
imp 1826 76
all 1827
imp 1828 76
* 1 1825
+ 1830 5
= 1089 1831
imp 1832 76
all 1833
imp 1834 76
imp 1835 76
imp 1829 1836
imp 1837 76
imp 1838 1111
imp 1509 1839
imp 1822 1840
imp 1610 1841
= 333 1651
imp 1843 76
all 1844
imp 1845 76
+ 1656 114
= 1029 1847
imp 1848 76
all 1849
imp 1850 76
imp 1851 76
imp 1846 1852
imp 1853 76
* 155 1089
s 1855
= 7 1856
imp 1857 76
all 1858
imp 1859 76
v n16
* 1 1856
+ 1862 5
= 1861 1863
imp 1864 76
all 1865
imp 1866 76
imp 1867 76
imp 1860 1868
imp 1869 76
imp 1870 1745
imp 1535 1871
imp 1854 1872
imp 1645 1873
all 1874
+ 797 1
= 1876 970
imp 1877 76
all 1878
imp 1879 76
* 797 1029
s 1881
= 247 1882
imp 1883 76
all 1884
imp 1885 76
* 1 1882
+ 1887 99
= 1089 1888
imp 1889 76
all 1890
imp 1891 76
imp 1892 76
imp 1886 1893
imp 1894 76
= 1876 928
imp 1896 76
all 1897
imp 1898 76
= 5 512
imp 1899 1900
= 1550 519
imp 1902 76
all 1903
imp 1904 76
= 5 668
imp 1905 1906
imp 1907 76
imp 1901 1908
imp 1909 76
* 155 1861
s 1911
= 7 1912
imp 1913 76
all 1914
imp 1915 76
v n17
* 1 1912
+ 1918 5
= 1917 1919
imp 1920 76
all 1921
imp 1922 76
imp 1923 76
imp 1916 1924
imp 1925 76
imp 1926 1774
imp 1910 1927
imp 1895 1928
imp 1880 1929
all 1930
all 1931
= 333 1029
imp 1933 76
all 1934
imp 1935 76
* 332 1089
s 1937
= 247 1938
imp 1939 76
all 1940
imp 1941 76
* 1 1938
+ 1943 99
= 1861 1944
imp 1945 76
all 1946
imp 1947 76
imp 1948 76
imp 1942 1949
imp 1950 76
= 333 970
imp 1952 76
all 1953
imp 1954 76
imp 1955 554
+ 970 1
= 1957 114
imp 1958 76
all 1959
imp 1960 76
imp 1961 561
imp 1962 76
imp 1956 1963
imp 1964 76
* 155 1917
s 1966
= 7 1967
imp 1968 76
all 1969
imp 1970 76
v n18
* 1 1967
+ 1973 5
= 1972 1974
imp 1975 76
all 1976
imp 1977 76
imp 1978 76
imp 1971 1979
imp 1980 76
imp 1981 1563
imp 1965 1982
imp 1951 1983
imp 1936 1984
all 1985
all 1986
all 1987
spec 1988 99 741
spec 1932 5 1989
spec 1875 512 1990
spec 1842 114 1991
mp 1072 1992 741
mp 1602 1993 741
mp 1498 1994 741
mp 1810 1995 741
mp 1727 1795 1996
= 990 1651
imp 1998 76
all 1999
imp 2000 76
+ 1656 334
= 1029 2002
imp 2003 76
all 2004
imp 2005 76
imp 2006 76
imp 2001 2007
imp 2008 76
= 334 17
imp 1102 2010
= 334 155
imp 1107 2012
imp 2013 76
imp 2011 2014
imp 2015 76
= 156 1055
imp 2017 76
all 2018
imp 2019 76
+ 1060 17
= 970 2021
imp 2022 76
all 2023
imp 2024 76
imp 2025 76
imp 2020 2026
imp 2027 76
imp 1072 1492
imp 1078 1494
imp 2030 76
imp 2029 2031
imp 2032 76
= 7 1882
imp 2034 76
all 2035
imp 2036 76
+ 1887 5
= 1089 2038
imp 2039 76
all 2040
imp 2041 76
imp 2042 76
imp 2037 2043
imp 2044 76
imp 2045 1736
imp 2033 2046
imp 2028 2047
imp 1053 2048
= 990 928
imp 2050 76
all 2051
imp 2052 76
* 335 970
s 2054
= 247 2055
imp 2056 76
all 2057
imp 2058 76
* 1 2055
+ 2060 99
= 1029 2061
imp 2062 76
all 2063
imp 2064 76
imp 2065 76
imp 2059 2066
imp 2067 76
imp 1610 1011
= 1526 334
imp 2070 76
all 2071
imp 2072 76
imp 2073 1018
imp 2074 76
imp 2069 2075
imp 2076 76
imp 1606 419
= 1074 99
imp 2079 76
all 2080
imp 2081 76
imp 2082 421
imp 2083 76
imp 2078 2084
imp 2085 76
imp 1870 2086
imp 2077 2087
imp 2068 2088
imp 2053 2089
all 2090
= 1519 970
imp 2092 76
all 2093
imp 2094 76
* 668 1029
s 2096
= 247 2097
imp 2098 76
all 2099
imp 2100 76
* 1 2097
+ 2102 99
= 1089 2103
imp 2104 76
all 2105
imp 2106 76
imp 2107 76
imp 2101 2108
imp 2109 76
imp 1645 1524
= 1550 512
imp 2112 76
all 2113
imp 2114 76
imp 2115 1531
imp 2116 76
imp 2111 2117
imp 2118 76
imp 2119 1927
imp 2110 2120
imp 2095 2121
all 2122
all 2123
spec 1988 17 741
spec 2124 1 2125
spec 2091 334 2126
spec 2049 114 2127
mp 1606 2128 741
mp 1291 2129 741
mp 2016 2130 741
mp 2009 2131 741
mp 1712 1997 2132
refl 5
law 2134
subst 419 5 1 2133 2135
subst 1637 1 5 2136 741
mp 1279 1705 2137
refl 99
law 2139
subst 756 99 17 2138 2140
subst 1587 17 99 2141 741
mp 1491 1572 2142
mp 1480 741 2143
intro 2144
gen 2145
mp 1462 1479 2146
intro 2147
dne 2148
mp 1460 741 2149
intro 2150
gen 2151
mp 1427 1459 2152
intro 2153
dne 2154
intro 2155
= 333 1823
imp 2157 76
all 2158
imp 2159 76
imp 1137 2160
imp 2160 1137
imp 2162 76
imp 2161 2163
= 836 533
imp 2165 76
all 2166
imp 2167 76
= 990 6
imp 2169 76
all 2170
imp 2171 76
imp 173 2172
imp 2172 173
imp 2174 76
imp 2173 2175
imp 2176 76
imp 1727 2177
imp 861 2178
= 1013 5
imp 2180 76
all 2181
imp 2182 76
imp 1102 252
imp 1107 254
imp 2185 76
imp 2184 2186
imp 2187 76
imp 2188 267
imp 2183 2189
all 2190
imp 1606 252
imp 2082 254
imp 2193 76
imp 2192 2194
imp 2195 76
imp 2196 267
imp 1582 2197
all 2198
all 2199
spec 272 512 741
spec 2200 1 2201
spec 2191 99 2202
spec 2179 519 2203
mp 2168 2204 741
mp 1391 2205 741
mp 2162 741 741
intro 2207
intro 2208
mp 2164 2206 2209
intro 2210
dne 2211
mp 2160 2212 741
mp 1137 2156 2213
mp 1410 741 2214
intro 2215
gen 2216
mp 1393 1409 2217
intro 2218
dne 2219
intro 2220
= 333 797
imp 2222 76
all 2223
imp 2224 76
imp 805 2225
imp 2225 805
imp 2227 76
imp 2226 2228
= 556 519
imp 2230 76
all 2231
imp 2232 76
imp 902 1717
= 836 17
imp 2235 76
all 2236
imp 2237 76
imp 2238 1723
imp 2239 76
imp 2234 2240
imp 2241 76
imp 2242 2177
imp 840 2243
all 2191
spec 272 334 741
spec 2245 1 2246
spec 877 99 2247
spec 2244 512 2248
mp 2233 2249 741
mp 1369 2250 741
mp 2227 741 741
intro 2252
intro 2253
mp 2229 2251 2254
intro 2255
dne 2256
mp 2225 2257 741
mp 805 2221 2258
mp 1386 741 2259
intro 2260
gen 2261
mp 1371 1385 2262
intro 2263
dne 2264
mp 37 741 2265
intro 2266
imp 582 76
all 2268
imp 2269 76
= 928 313
imp 2271 76
all 2272
imp 2273 76
imp 2274 76
imp 302 2275
imp 2276 76
imp 2277 76
all 2278
imp 2279 76
all 2280
spec 330 533 741
spec 2281 519 2282
spec 2270 1 2283
imp 761 743
imp 766 749
imp 2286 76
imp 2285 2287
imp 2288 76
imp 902 225
imp 2238 467
imp 2291 76
imp 2290 2292
imp 2293 76
imp 2294 1397
imp 1716 225
imp 1722 467
imp 2297 76
imp 2296 2298
imp 2299 76
= 1 519
imp 2301 76
imp 2300 2302
all 2303
spec 510 334 741
spec 2304 1 2305
spec 2295 17 2306
= 156 1412
imp 2308 76
all 2309
imp 2310 76
+ 1417 17
= 573 2312
imp 2313 76
all 2314
imp 2315 76
imp 2316 76
imp 2311 2317
imp 2318 76
imp 865 2010
imp 870 2012
imp 2321 76
imp 2320 2322
imp 2323 76
* 668 928
s 2325
= 7 2326
imp 2327 76
all 2328
imp 2329 76
* 1 2326
+ 2331 5
= 970 2332
imp 2333 76
all 2334
imp 2335 76
imp 2336 76
imp 2330 2337
imp 2338 76
imp 2339 2294
imp 2324 2340
imp 2319 2341
imp 1102 2342
= 247 1589
imp 2344 76
all 2345
imp 2346 76
+ 1594 99
= 928 2348
imp 2349 76
all 2350
imp 2351 76
imp 2352 76
imp 2347 2353
imp 2354 76
imp 950 554
imp 1486 561
imp 2357 76
imp 2356 2358
imp 2359 76
imp 2360 1044
imp 2355 2361
imp 1072 2362
all 2363
imp 994 1011
imp 1504 1018
imp 2366 76
imp 2365 2367
imp 2368 76
imp 2369 1112
imp 1822 2370
imp 1610 2371
all 2372
all 2373
= 333 928
imp 2375 76
all 2376
imp 2377 76
* 332 970
s 2379
= 247 2380
imp 2381 76
all 2382
imp 2383 76
* 1 2380
+ 2385 99
= 1029 2386
imp 2387 76
all 2388
imp 2389 76
imp 2390 76
imp 2384 2391
imp 2392 76
imp 1053 554
= 1526 114
imp 2395 76
all 2396
imp 2397 76
imp 2398 561
imp 2399 76
imp 2394 2400
imp 2401 76
imp 2402 2087
imp 2393 2403
imp 2378 2404
all 2405
all 2406
all 2407
spec 2408 5 741
spec 2374 1 2409
spec 2364 114 2410
spec 2343 17 2411
mp 1716 2412 741
mp 706 2413 741
mp 2242 2414 741
mp 1006 2415 741
mp 2289 2307 2416
* 797 573
s 2418
= 1519 2419
imp 2420 76
all 2421
imp 2422 76
* 1 2419
+ 2424 512
= 928 2425
imp 2426 76
all 2427
imp 2428 76
imp 2429 76
imp 2423 2430
imp 2431 76
= 247 2419
imp 2433 76
all 2434
imp 2435 76
+ 2424 99
= 928 2437
imp 2438 76
all 2439
imp 2440 76
imp 2441 76
imp 2436 2442
imp 2443 76
* 1823 928
s 2445
= 333 2446
imp 2447 76
all 2448
imp 2449 76
* 1 2446
+ 2451 114
= 970 2452
imp 2453 76
all 2454
imp 2455 76
imp 2456 76
imp 2450 2457
imp 2458 76
= 7 2446
imp 2460 76
all 2461
imp 2462 76
+ 2451 5
= 970 2464
imp 2465 76
all 2466
imp 2467 76
imp 2468 76
imp 2463 2469
imp 2470 76
imp 2471 1363
imp 2459 2472
s 540
* 2474 970
s 2475
= 156 2476
imp 2477 76
all 2478
imp 2479 76
* 1 2476
+ 2481 17
= 1029 2482
imp 2483 76
all 2484
imp 2485 76
imp 2486 76
imp 2480 2487
imp 2488 76
= 7 2476
imp 2490 76
all 2491
imp 2492 76
+ 2481 5
= 1029 2494
imp 2495 76
all 2496
imp 2497 76
imp 2498 76
imp 2493 2499
imp 2500 76
imp 2501 91
imp 2489 2502
all 2503
= 156 1680
imp 2505 76
all 2506
imp 2507 76
+ 1685 17
= 1089 2509
imp 2510 76
all 2511
imp 2512 76
imp 2513 76
imp 2508 2514
imp 2515 76
imp 1693 91
imp 2516 2517
all 2518
all 2519
= 1861 392
imp 2521 76
all 2522
imp 2523 76
imp 2524 76
imp 390 2525
imp 2526 76
= 1861 404
imp 2528 76
all 2529
imp 2530 76
imp 2531 76
imp 403 2532
imp 2533 76
imp 2534 91
imp 2527 2535
all 2536
all 2537
all 2538
spec 417 573 741
spec 2539 566 2540
spec 2520 512 2541
spec 2504 17 2542
spec 2473 334 2543
* 6 928
s 2545
= 333 2546
imp 2547 76
all 2548
imp 2549 76
* 1 2546
+ 2551 114
= 970 2552
imp 2553 76
all 2554
imp 2555 76
imp 2556 76
imp 2550 2557
imp 2558 76
subst 2559 99 512 741 741
mp 2444 2544 2560
mp 2432 2561 741
mp 1394 2417 2562
intro 2563
dne 2564
mp 1410 741 2565
intro 2566
gen 2567
mp 781 2284 2568
intro 2569
dne 2570
intro 2571
mp 805 2572 2258
mp 1386 741 2573
intro 2574
gen 2575
mp 1371 1385 2576
intro 2577
dne 2578
mp 37 741 2579
intro 2580
mp 1362 2267 2581
intro 2582
dne 2583
mp 37 741 2584
intro 2585
imp 2289 76
all 2587
spec 1382 5 1383
mp 1362 2589 741
imp 902 814
imp 2238 820
imp 2592 76
imp 2591 2593
imp 2594 76
imp 865 915
imp 870 917
imp 2597 76
imp 2596 2598
imp 2599 76
imp 1625 2294
imp 2600 2601
imp 2319 2602
imp 1102 2603
spec 2364 99 2410
spec 2604 17 2605
mp 1716 2606 741
mp 706 2607 741
mp 2595 2608 741
mp 2355 2609 741
mp 2289 2307 2610
subst 2559 114 512 741 741
mp 2444 2544 2612
mp 2432 2613 741
mp 1394 2611 2614
intro 2615
dne 2616
mp 1410 741 2617
intro 2618
gen 2619
mp 781 2284 2620
intro 2621
dne 2622
intro 2623
imp 2595 833
imp 840 2625
spec 877 17 2247
spec 2626 512 2627
mp 2233 2628 741
mp 2289 2629 741
mp 807 741 741
intro 2631
intro 2632
mp 809 2630 2633
intro 2634
dne 2635
mp 801 2636 741
mp 805 2624 2637
mp 1386 741 2638
intro 2639
gen 2640
mp 2588 2590 2641
intro 2642
dne 2643
mp 37 741 2644
intro 2645
subst 419 5 114 741 2135
subst 1363 114 5 2647 741
mp 37 741 2648
intro 2649
mp 1362 2646 2650
intro 2651
dne 2652
mp 37 741 2653
intro 2654
mp 1361 2586 2655
intro 2656
dne 2657
intro 2658
intro 2659
intro 2660
intro 2661
gen 2662
gen 2663
gen 2664
mp 713 1359 2665
intro 2666
intro 2667
mp 664 741 741
intro 2669
intro 2670
mp 666 741 2671
intro 2672
dne 2673
mp 664 2668 2674
intro 2675
mp 619 741 741
intro 2677
intro 2678
mp 666 741 2679
intro 2680
dne 2681
mp 619 2676 2682
intro 2683
mp 667 2684 741
intro 2685
mp 604 741 741
intro 2687
intro 2688
mp 606 741 2689
intro 2690
dne 2691
mp 604 2686 2692
intro 2693
mp 528 741 741
intro 2695
intro 2696
mp 606 741 2697
intro 2698
dne 2699
mp 528 2694 2700
intro 2701
mp 607 2702 741
intro 2703
intro 2704
intro 2705
intro 2706
gen 2707
gen 2708
gen 2709
gen 2710
gen 2711
gen 2712
gen 2713
intro 2714
imp 465 76
= 17 6
= 247 155
imp 2718 76
all 2719
imp 2720 76
= 333 5
imp 2722 76
all 2723
imp 2724 76
imp 1363 76
imp 2725 2726
spec 176 17 741
spec 2727 6 2728
spec 1345 5 1346
mp 104 2730 741
mp 2721 2729 2731
mp 468 741 741
intro 2733
intro 2734
mp 470 741 2735
intro 2736
dne 2737
mp 104 2738 741
subst 225 1 17 741 1339
subst 1363 1 6 2739 2740
mp 2717 2732 2741
intro 2742
intro 2743
imp 262 76
= 8 99
imp 2746 76
all 2747
imp 2748 76
imp 2745 2749
spec 212 5 741
spec 2750 17 2751
mp 2716 2752 741
mp 104 2744 2753
mp 507 741 2754
intro 2755
imp 1739 76
mp 466 741 741
intro 2758
intro 2759
mp 470 741 2760
intro 2761
dne 2762
mp 465 2763 741
subst 225 1 5 2764 1339
imp 743 76
imp 262 2766
spec 176 5 741
spec 2767 17 2768
mp 465 2769 741
subst 2757 5 1 2765 2770
mp 507 741 2771
intro 2772
mp 2716 2756 2773
intro 2774
dne 2775
intro 2776
gen 2777
gen 2778
gen 2779
mp 511 2715 2780
intro 2781
= 155 6
inj 17 5
law 2784
= 7 114
imp 2786 76
all 2787
imp 2788 76
imp 2789 472
imp 1739 474
imp 2725 476
imp 2792 76
imp 2791 2793
imp 2794 76
imp 2795 76
imp 2790 2796
imp 2797 76
= 155 180
imp 2789 2799
= 155 0
imp 1739 2801
= 155 1
imp 2725 2803
imp 2804 76
imp 2802 2805
imp 2806 76
imp 2807 76
imp 2800 2808
imp 2809 76
= 246 6
imp 611 2811
= 246 0
imp 1011 2813
= 990 17
imp 2815 76
all 2816
imp 2817 76
= 246 5
imp 2818 2819
imp 2820 76
imp 2814 2821
imp 2822 76
imp 2823 76
imp 2812 2824
imp 2825 76
imp 611 467
imp 1011 178
imp 2818 225
imp 2829 76
imp 2828 2830
imp 2831 76
imp 2832 76
imp 2827 2833
imp 2834 76
= 246 1
imp 2835 2836
imp 2826 2837
imp 623 254
imp 1394 434
= 1519 99
imp 2841 76
all 2842
imp 2843 76
imp 2844 252
imp 2845 76
imp 2840 2846
imp 2847 76
imp 2848 76
imp 2839 2849
imp 2850 76
imp 623 421
imp 1394 178
imp 2844 419
imp 2854 76
imp 2853 2855
imp 2856 76
imp 2857 76
imp 2852 2858
imp 2859 76
imp 2860 91
imp 2851 2861
all 2862
imp 844 254
= 17 512
imp 2865 434
= 1876 99
imp 2867 76
all 2868
imp 2869 76
imp 2870 252
imp 2871 76
imp 2866 2872
imp 2873 76
imp 2874 76
imp 2864 2875
imp 2876 76
imp 844 421
imp 2865 178
imp 2870 419
imp 2880 76
imp 2879 2881
imp 2882 76
imp 2883 76
imp 2878 2884
imp 2885 76
imp 2886 91
imp 2877 2887
all 2888
all 2889
spec 460 99 741
spec 2890 1 2891
spec 2863 155 2892
spec 2838 6 2893
= 333 334
imp 2895 76
all 2896
imp 2897 76
imp 2898 1739
= 588 114
imp 2900 76
all 2901
imp 2902 76
imp 2903 1741
imp 2904 76
imp 2899 2905
imp 2906 76
= 246 180
imp 615 2908
imp 756 2813
= 990 5
imp 2911 76
all 2912
imp 2913 76
imp 2914 2836
imp 2915 76
imp 2910 2916
imp 2917 76
imp 2918 76
imp 2909 2919
imp 2920 76
imp 2907 2921
imp 761 472
imp 1372 474
= 1519 5
imp 2925 76
all 2926
imp 2927 76
imp 2928 476
imp 2929 76
imp 2924 2930
imp 2931 76
imp 2932 76
imp 2923 2933
imp 2934 76
imp 942 2935
all 2936
spec 486 99 741
spec 2937 17 2938
spec 2922 1 2939
mp 425 2940 741
mp 2810 2894 2941
imp 615 2799
imp 756 2801
imp 2914 2803
imp 2945 76
imp 2944 2946
imp 2947 76
imp 2948 76
imp 2943 2949
imp 2950 76
imp 596 2951
spec 2937 5 2938
spec 2952 1 2953
mp 500 2954 741
mp 2798 2942 2955
mp 2783 2785 2956
intro 2957
intro 2958
gen 2959
gen 2960
gen 2961
gen 2962
mp 506 2782 2963
intro 2964
subst 225 1 6 2739 1339
= 6 17
imp 2967 474
= 6 6
imp 2721 2969
imp 2970 76
imp 2968 2971
imp 2972 76
s 155
+ 2974 1
= 2975 99
imp 2976 76
all 2977
imp 2978 76
s 6
= 6 2980
imp 2979 2981
= 247 99
imp 2983 76
all 2984
imp 2985 76
spec 168 17 741
= 333 246
imp 2988 76
all 2989
imp 2990 76
imp 262 2725
imp 2991 2992
imp 95 2914
imp 2818 2994
all 2995
spec 112 155 741
spec 2996 6 2997
spec 2993 17 2998
mp 2721 2999 741
= 156 2974
imp 3001 76
all 3002
imp 3003 76
s 246
= 247 3005
imp 3006 76
all 3007
imp 3008 76
+ 3005 1
= 3010 5
imp 3011 76
all 3012
imp 3013 76
imp 3014 262
imp 3009 3015
= 333 17
imp 3017 76
all 3018
imp 3019 76
imp 95 2725
imp 3020 3021
all 3022
spec 112 6 741
spec 3023 2980 3024
spec 3016 17 3025
spec 89 6 741
mp 3004 3026 3027
mp 2979 3028 741
mp 465 3000 3029
mp 2986 2987 3030
intro 3031
dne 3032
intro 3033
mp 2982 741 3034
mp 2721 2729 741
refl 6
law 3037
subst 421 6 17 741 3038
mp 2717 3036 3039
intro 3040
dne 3041
intro 3042
mp 2968 741 3043
intro 3038
mp 2970 3044 3045
intro 3046
mp 2973 3035 3047
intro 3048
subst 2810 6 1 2966 3049
intro 3050
mp 2721 3051 2731
intro 3052
mp 104 3053 2753
mp 483 741 3054
intro 3055
imp 252 474
= 247 17
imp 3058 76
all 3059
imp 3060 76
= 6 5
imp 3061 3062
imp 3063 76
imp 3057 3064
imp 3065 76
imp 465 2969
mp 3067 741 3045
mp 252 2770 741
intro 3069
dne 3070
intro 3071
mp 3057 741 3072
= 156 17
imp 3074 76
all 3075
imp 3076 76
spec 168 5 741
imp 245 262
imp 251 3079
spec 3023 17 3024
spec 3080 5 3081
mp 465 3082 741
= 100 246
imp 3084 76
all 3085
imp 3086 76
= 115 332
imp 3088 76
all 3089
imp 3090 76
imp 2725 245
imp 3091 3092
= 588 17
imp 3094 76
all 3095
imp 3096 76
imp 95 748
imp 3097 3098
all 3099
spec 112 17 741
spec 3100 155 3101
spec 3093 5 3102
spec 89 17 741
mp 3087 3103 3104
mp 3061 3105 741
mp 104 3083 3106
mp 3077 3078 3107
intro 3108
dne 3109
intro 3110
mp 3063 3073 3111
intro 3112
mp 3066 3068 3113
intro 3114
subst 2810 5 1 2765 3115
mp 483 741 3116
intro 3117
mp 2716 3056 3118
intro 3119
dne 3120
intro 3121
gen 3122
gen 3123
gen 3124
mp 487 2965 3125
intro 3126
imp 251 76
imp 433 76
mp 439 741 741
subst 225 1 17 3130 1339
subst 743 17 1 3131 3130
intro 3132
imp 1386 76
imp 1706 76
imp 3135 2914
imp 748 3136
spec 197 99 741
spec 3137 17 3138
imp 2725 76
= 8 114
imp 3141 76
all 3142
imp 3143 76
imp 3140 3144
spec 212 17 741
spec 3145 99 3146
mp 3128 3147 741
mp 119 3139 3148
subst 756 99 17 741 2140
mp 433 741 3150
intro 3151
mp 3134 3149 3152
mp 439 3133 3153
mp 91 741 3154
intro 3155
mp 433 741 741
subst 225 1 0 3157 1339
subst 743 0 1 3158 3157
mp 91 741 3159
intro 3160
mp 3129 3156 3161
intro 3162
dne 3163
mp 91 741 3164
intro 3165
mp 251 741 741
subst 225 1 155 3167 1339
subst 743 155 1 3168 3167
mp 91 741 3169
intro 3170
mp 3128 3166 3171
intro 3172
dne 3173
intro 3174
mp 449 741 741
intro 3176
intro 3177
mp 451 741 3178
intro 3179
dne 3180
mp 449 3175 3181
intro 3182
mp 448 741 741
intro 3184
intro 3185
mp 451 741 3186
intro 3187
dne 3188
mp 448 3183 3189
intro 3190
mp 452 741 741
intro 3192
intro 3193
mp 454 741 3194
intro 3195
dne 3196
mp 452 3191 3197
intro 3198
mp 447 741 741
intro 3200
intro 3201
mp 454 741 3202
intro 3203
dne 3204
mp 447 3199 3205
intro 3206
mp 455 3207 741
intro 3208
mp 440 741 741
intro 3210
intro 3211
mp 442 741 3212
intro 3213
dne 3214
mp 440 3209 3215
intro 3216
mp 435 741 741
intro 3218
intro 3219
mp 442 741 3220
intro 3221
dne 3222
mp 435 3217 3223
intro 3224
mp 443 741 741
intro 3226
intro 3227
mp 445 741 3228
intro 3229
dne 3230
mp 443 3225 3231
intro 3232
mp 432 741 741
intro 3234
intro 3235
mp 445 741 3236
intro 3237
dne 3238
mp 432 3233 3239
intro 3240
mp 446 3241 741
intro 3242
intro 3243
gen 3244
gen 3245
gen 3246
gen 3247
mp 461 3127 3248
intro 3249
mp 422 741 741
intro 3251
intro 3252
mp 424 741 3253
intro 3254
dne 3255
mp 119 3256 741
subst 225 1 155 3257 1339
mp 255 741 741
intro 3259
intro 3260
mp 257 741 3261
intro 3262
dne 3263
mp 119 3264 741
subst 743 155 1 3258 3265
intro 3266
mp 119 3267 3148
mp 91 741 3268
intro 3269
mp 420 741 741
intro 3271
intro 3272
mp 424 741 3273
intro 3274
dne 3275
mp 251 3276 741
subst 225 1 17 3277 1339
mp 253 741 741
intro 3279
intro 3280
mp 257 741 3281
intro 3282
dne 3283
mp 251 3284 741
subst 743 17 1 3278 3285
mp 91 741 3286
intro 3287
mp 3128 3270 3288
intro 3289
dne 3290
intro 3291
intro 3292
gen 3293
gen 3294
gen 3295
gen 3296
mp 431 3250 3297
intro 3298
* 386 1
+ 3300 5
= 3301 334
imp 3302 76
all 3303
imp 3304 76
imp 3305 76
imp 403 3306
imp 3307 76
+ 3300 17
= 3309 334
imp 3310 76
all 3311
imp 3312 76
imp 3313 76
imp 390 3314
imp 3315 76
* 332 334
s 3317
= 247 3318
imp 3319 76
all 3320
imp 3321 76
* 3318 1
+ 3323 99
= 3324 512
imp 3325 76
all 3326
imp 3327 76
imp 3328 76
imp 3322 3329
imp 3330 76
= 7 3318
imp 3332 76
all 3333
imp 3334 76
+ 3323 5
= 3336 512
imp 3337 76
all 3338
imp 3339 76
imp 3340 76
imp 3335 3341
imp 3342 76
imp 3343 743
imp 3331 3344
* 335 512
s 3346
= 156 3347
imp 3348 76
all 3349
imp 3350 76
* 3347 1
+ 3352 17
= 3353 519
imp 3354 76
all 3355
imp 3356 76
imp 3357 76
imp 3351 3358
imp 3359 76
= 7 3347
imp 3361 76
all 3362
imp 3363 76
+ 3352 5
= 3365 519
imp 3366 76
all 3367
imp 3368 76
imp 3369 76
imp 3364 3370
imp 3371 76
imp 3372 91
imp 3360 3373
all 3374
= 359 533
imp 3376 76
all 3377
imp 3378 76
imp 3379 76
imp 358 3380
imp 3381 76
= 284 533
imp 3383 76
all 3384
imp 3385 76
imp 3386 76
imp 282 3387
imp 3388 76
imp 3389 91
imp 3382 3390
all 3391
all 3392
spec 378 114 741
spec 3393 297 3394
spec 3375 5 3395
spec 3345 1 3396
* 1 3318
+ 3398 5
= 512 3399
imp 3400 76
all 3401
imp 3402 76
imp 3403 76
imp 3335 3404
imp 3405 76
imp 3406 3343
* 514 1
+ 3408 5
= 3409 519
imp 3410 76
all 3411
imp 3412 76
imp 3413 76
imp 518 3414
imp 3415 76
imp 528 3416
all 3417
= 533 313
imp 3419 76
all 3420
imp 3421 76
imp 3422 76
imp 302 3423
imp 3424 76
= 304 533
imp 3426 76
all 3427
imp 3428 76
imp 3429 76
imp 302 3430
imp 3431 76
imp 3425 3432
all 3433
all 3434
spec 383 114 741
spec 3435 99 3436
spec 3418 17 3437
spec 3407 5 3438
mp 399 3439 741
mp 3316 3397 3440
spec 3407 1 3438
mp 411 3442 741
mp 3308 3441 3443
intro 3444
intro 3445
gen 3446
gen 3447
gen 3448
gen 3449
gen 3450
mp 418 3299 3451
intro 3452
mp 302 741 741
intro 3454
intro 3455
mp 319 741 3456
intro 3457
dne 3458
mp 302 741 3459
mp 317 741 741
intro 3461
intro 3462
mp 319 741 3463
intro 3464
dne 3465
spec 3311 1 741
* 386 5
+ 3468 17
= 3469 1
refl 114
law 3471
subst 1372 114 313 741 3472
= 3469 42
= 3300 391
spec 59 298 741
spec 3475 1 3476
refl 304
law 3478
subst 3474 303 312 3477 3479
subst 3470 313 114 3473 3480
mp 305 3467 3481
intro 3482
mp 3313 741 3483
intro 3484
gen 3485
mp 316 3466 3486
intro 3487
dne 3488
mp 308 3460 3489
intro 3490
intro 3491
gen 3492
gen 3493
gen 3494
gen 3495
mp 384 3453 3496
intro 3497
imp 345 76
all 3499
+ 340 17
= 341 3501
+ 1 114
+ 1 99
= 3503 3504
imp 3505 1410
+ 1 334
= 3507 13
imp 3508 1665
all 3509
spec 46 99 741
spec 3510 17 3511
spec 3506 340 3512
* 335 17
+ 3514 114
= 3515 1
* 335 1
+ 3517 99
+ 3514 99
= 3518 3519
imp 2749 743
imp 108 3521
spec 201 5 741
spec 3522 1 3523
= 247 335
imp 3525 76
all 3526
imp 3527 76
= 333 668
imp 3529 76
all 3530
imp 3531 76
* 335 5
+ 3533 99
= 3534 512
+ 3517 114
= 3536 512
imp 3537 191
imp 3535 3538
imp 3532 3539
= 990 797
imp 3541 76
all 3542
imp 3543 76
* 668 5
+ 3545 114
= 3546 519
* 668 1
+ 3548 334
= 3549 519
imp 3550 191
imp 3547 3551
imp 3544 3552
all 3553
= 1519 1823
imp 3555 76
all 3556
imp 3557 76
* 797 5
+ 3559 334
= 3560 533
* 797 1
+ 3562 17
= 3563 533
imp 3564 191
imp 3561 3565
imp 3558 3566
all 3567
all 3568
= 333 2474
imp 3570 76
all 3571
imp 3572 76
* 1823 5
+ 3574 99
= 3575 540
* 1823 1
+ 3577 17
= 3578 540
imp 3579 191
imp 3576 3580
imp 3573 3581
all 3582
all 3583
all 3584
= 341 566
= 344 566
imp 3587 191
imp 3586 3588
imp 339 3589
all 3590
all 3591
all 3592
all 3593
spec 353 334 741
spec 3594 114 3595
spec 3585 17 3596
spec 3569 99 3597
spec 3554 1 3598
spec 3540 5 3599
mp 3528 3600 741
mp 345 3601 741
mp 342 3602 741
mp 95 3524 3603
= 990 668
imp 3605 76
all 3606
imp 3607 76
= 3515 512
= 3518 512
imp 3610 2749
imp 3609 3611
imp 3608 3612
= 1519 797
imp 3614 76
all 3615
imp 3616 76
+ 3545 334
= 3618 519
+ 3548 114
= 3620 519
imp 3621 191
imp 3619 3622
imp 3617 3623
all 3624
= 1876 1823
imp 3626 76
all 3627
imp 3628 76
+ 3559 512
= 3630 533
imp 3631 3565
imp 3629 3632
all 3633
all 3634
spec 3585 99 3596
spec 3635 17 3636
spec 3625 5 3637
spec 3613 1 3638
mp 339 3639 741
mp 342 3640 741
mp 345 3641 741
mp 191 3604 3642
subst 419 5 1 3643 2135
subst 225 1 5 3644 1339
refl 3501
law 3646
subst 3520 5 1 3645 3647
= 1 3534
refl 344
law 3650
subst 3649 344 334 741 3651
subst 1577 344 3501 3648 3652
subst 3516 334 3501 3653 741
mp 3502 3513 3654
mp 1386 741 3655
intro 3656
gen 3657
mp 3500 741 3658
intro 3659
dne 3660
mp 37 741 3661
intro 3662
gen 3663
mp 362 741 3664
intro 3665
dne 3666
intro 3667
mp 370 741 741
intro 3669
intro 3670
mp 372 741 3671
intro 3672
dne 3673
mp 370 3668 3674
intro 3675
mp 282 741 741
intro 3677
intro 3678
mp 372 741 3679
intro 3680
dne 3681
mp 282 3676 3682
intro 3683
mp 373 3684 741
intro 3685
mp 363 741 741
intro 3687
intro 3688
mp 365 741 3689
intro 3690
dne 3691
mp 363 3686 3692
intro 3693
mp 358 741 741
intro 3695
intro 3696
mp 365 741 3697
intro 3698
dne 3699
mp 358 3694 3700
intro 3701
mp 366 3702 741
intro 3703
intro 3704
gen 3705
gen 3706
gen 3707
gen 3708
mp 379 3498 3709
intro 3710
s 3515
+ 3712 1
= 3713 3515
imp 3714 76
all 3715
imp 3716 76
spec 168 341 741
+ 3534 1
= 3719 3515
imp 3720 76
all 3721
imp 3722 76
= 3713 3534
imp 3724 76
all 3725
imp 3726 76
* 668 99
+ 3728 334
s 3729
+ 3730 1
* 668 17
+ 3732 114
= 3731 3733
imp 3734 76
all 3735
imp 3736 76
+ 3733 1
= 3738 5
imp 3739 76
all 3740
imp 3741 76
= 3731 5
imp 3743 76
all 3744
imp 3745 76
imp 3742 3746
imp 3737 3747
* 797 114
+ 3749 512
s 3750
+ 3751 1
= 3752 17
imp 3753 76
all 3754
imp 3755 76
= 3752 5
imp 3757 76
all 3758
imp 3759 76
imp 95 3760
imp 3756 3761
all 3762
s 341
spec 112 3764 741
spec 3763 344 3765
spec 3748 341 3766
+ 3514 335
+ 3768 1
= 3769 3534
imp 3770 76
all 3771
imp 3772 76
= 3713 3768
imp 3774 76
all 3775
imp 3776 76
+ 3728 668
= 3731 3778
imp 3779 76
all 3780
imp 3781 76
+ 3778 1
= 3783 5
imp 3784 76
all 3785
imp 3786 76
imp 3787 3746
imp 3782 3788
+ 340 332
spec 3763 3790 3765
spec 3789 344 3791
+ 3514 332
+ 3793 1
= 3794 3768
imp 3795 76
all 3796
imp 3797 76
= 3713 3793
imp 3799 76
all 3800
imp 3801 76
+ 3728 335
= 3731 3803
imp 3804 76
all 3805
imp 3806 76
+ 3803 1
= 3808 5
imp 3809 76
all 3810
imp 3811 76
imp 3812 3746
imp 3807 3813
+ 340 246
spec 3763 3815 3765
spec 3814 3790 3816
= 3764 3815
= 3712 1
imp 3819 3746
spec 97 3764 741
spec 3820 3815 3821
= 1 3793
addS 340 99
law 3824
refl 3815
law 3826
subst 3823 3815 3764 3825 3827
mp 3818 3822 3828
mp 3802 3817 3829
+ 3514 1
= 3831 3514
imp 3832 76
all 3833
imp 3834 76
+ 3728 1
= 3836 3728
imp 3837 76
all 3838
imp 3839 76
+ 3728 5
= 3808 3841
imp 3842 76
all 3843
imp 3844 76
imp 2914 3845
imp 3840 3846
+ 3749 1
= 3848 3749
imp 3849 76
all 3850
imp 3851 76
+ 3749 17
+ 3853 1
+ 3749 5
= 3854 3855
imp 3856 76
all 3857
imp 3858 76
imp 95 3859
imp 3852 3860
all 3861
* 1823 334
+ 3863 1
= 3864 99
imp 3865 76
all 3866
imp 3867 76
+ 3863 17
+ 3869 1
= 3870 122
imp 3871 76
all 3872
imp 3873 76
imp 95 3874
imp 3868 3875
all 3876
all 3877
spec 131 340 741
spec 3878 340 3879
spec 3862 246 3880
spec 3847 332 3881
spec 79 340 741
mp 3835 3882 3883
mp 339 3884 741
mp 3798 3830 3885
mp 3777 3792 3886
+ 3533 1
= 3888 3534
imp 3889 76
all 3890
imp 3891 76
= 3769 3533
imp 3893 76
all 3894
imp 3895 76
= 3783 3732
imp 3897 76
all 3898
imp 3899 76
+ 3732 1
= 3901 5
imp 3902 76
all 3903
imp 3904 76
imp 3905 3787
imp 3900 3906
+ 3749 797
+ 3908 1
= 3909 17
imp 3910 76
all 3911
imp 3912 76
= 3909 5
imp 3914 76
all 3915
imp 3916 76
imp 95 3917
imp 3913 3918
all 3919
spec 112 3790 741
spec 3920 343 3921
spec 3907 344 3922
* 335 155
+ 3924 1
= 3925 3533
imp 3926 76
all 3927
imp 3928 76
= 3769 3924
imp 3930 76
all 3931
imp 3932 76
* 668 246
= 3783 3934
imp 3935 76
all 3936
imp 3937 76
+ 3934 1
= 3939 5
imp 3940 76
all 3941
imp 3942 76
imp 3943 3787
imp 3938 3944
* 332 6
spec 3920 3946 3921
spec 3945 343 3947
= 3790 3946
= 3768 1
imp 3950 3787
spec 97 3790 741
spec 3951 3946 3952
= 1 3924
mulS 332 5
law 3955
refl 3946
law 3957
subst 3954 3946 3790 3956 3958
mp 3949 3953 3959
mp 3933 3948 3960
= 990 335
imp 3962 76
all 3963
imp 3964 76
= 1519 668
imp 3966 76
all 3967
imp 3968 76
= 3939 3545
imp 3970 76
all 3971
imp 3972 76
imp 262 3973
imp 3969 3974
= 1876 797
imp 3976 76
all 3977
imp 3978 76
* 797 17
+ 3980 1
= 3981 3559
imp 3982 76
all 3983
imp 3984 76
imp 95 3985
imp 3979 3986
all 3987
+ 1823 1
= 3989 99
imp 3990 76
all 3991
imp 3992 76
* 1823 17
+ 3994 1
= 3995 135
imp 3996 76
all 3997
imp 3998 76
imp 95 3999
imp 3993 4000
all 4001
all 4002
spec 144 332 741
spec 4003 332 4004
spec 3988 6 4005
spec 3975 1 4006
spec 79 332 741
mp 3965 4007 4008
mp 173 4009 741
mp 3929 3961 4010
mp 3896 3923 4011
= 344 344
spec 3890 17 741
mp 4013 4014 3651
intro 4015
mp 3892 4012 4016
mp 3773 3887 4017
mp 3727 3767 4018
= 344 341
= 3534 1
imp 4021 3742
spec 97 344 741
spec 4022 341 4023
= 1 3515
refl 341
law 4026
subst 4025 341 334 741 4027
subst 4021 334 341 4028 741
mp 4020 4024 4029
mp 3723 4019 4030
mp 3717 3718 4031
intro 4032
imp 191 76
spec 208 1 741
spec 207 5 4035
mp 4034 4036 741
mp 173 4033 4037
intro 4038
dne 4039
intro 4040
intro 4041
intro 4042
gen 4043
gen 4044
gen 4045
gen 4046
gen 4047
gen 4048
mp 354 3711 4049
intro 4050
imp 311 76
all 4052
= 3301 17
imp 4054 76
all 4055
imp 4056 76
imp 4057 76
imp 403 4058
imp 4059 76
imp 4060 76
all 4061
imp 4062 76
* 180 5
spec 295 4064 741
spec 4063 17 4065
imp 411 76
all 4067
imp 4068 76
spec 4067 1 741
imp 3308 411
* 155 334
s 4072
= 7 4073
imp 4074 76
all 4075
imp 4076 76
* 4073 1
+ 4078 5
= 4079 512
imp 4080 76
all 4081
imp 4082 76
imp 4083 76
imp 4077 4084
imp 4085 76
* 1 4073
+ 4087 5
= 512 4088
imp 4089 76
all 4090
imp 4091 76
imp 4092 76
imp 4077 4093
imp 4094 76
imp 4086 4095
all 4096
= 304 519
imp 4098 76
all 4099
imp 4100 76
imp 4101 76
imp 302 4102
imp 4103 76
= 519 313
imp 4105 76
all 4106
imp 4107 76
imp 4108 76
imp 302 4109
imp 4110 76
imp 4104 4111
all 4112
all 4113
spec 324 99 741
spec 4114 17 4115
spec 4097 5 4116
spec 4071 1 4117
mp 311 4118 741
mp 320 4070 4119
intro 4120
mp 4069 741 4121
intro 4122
gen 4123
mp 4053 4066 4124
intro 4125
dne 4126
gen 4127
gen 4128
gen 4129
mp 331 4051 4130
intro 4131
mp 310 741 3456
intro 4133
dne 4134
mp 302 741 4135
mp 308 741 741
intro 4137
intro 4138
mp 310 741 4139
intro 4140
dne 4141
spec 394 1 741
= 334 1
= 1 3469
subst 4145 304 114 741 3479
subst 4144 304 313 3480 4146
mp 314 4143 4147
intro 4148
mp 396 741 4149
intro 4150
gen 4151
mp 307 4142 4152
intro 4153
dne 4154
mp 317 4136 4155
intro 4156
intro 4157
gen 4158
gen 4159
gen 4160
gen 4161
mp 325 4132 4162
intro 4163
= 284 155
imp 4165 76
all 4166
imp 4167 76
imp 4168 76
imp 282 4169
imp 4170 76
imp 4171 76
all 4172
imp 4173 76
imp 294 4174
all 4175
= 7 155
imp 4177 76
all 4178
imp 4179 76
* 155 1
+ 4181 5
= 4182 0
imp 4183 76
all 4184
imp 4185 76
imp 4186 76
imp 4180 4187
imp 4188 76
imp 4189 76
all 4190
imp 4191 76
ind 294
+ 51 0
= 4194 0
imp 4195 76
all 4196
imp 4197 76
imp 4198 76
imp 277 4199
imp 4200 76
spec 4190 0 741
spec 277 1 741
mp 277 741 4203
* 180 0
+ 4205 0
= 4206 0
spec 4196 0 741
* 6 0
+ 4209 0
= 4210 1
mul0 180
law 4212
add0 4205
law 4214
subst 4211 4205 0 4213 4215
mp 4207 4208 4216
intro 4217
mp 4198 4204 4218
intro 4219
mp 4201 4202 4220
intro 4221
mp 4192 4193 4222
= 7 332
imp 4224 76
all 4225
imp 4226 76
+ 343 5
= 4228 246
imp 4229 76
all 4230
imp 4231 76
imp 4232 76
imp 4227 4233
imp 4234 76
imp 4235 76
all 4236
imp 4237 76
mp 288 741 741
intro 4239
intro 4240
mp 290 741 4241
intro 4242
dne 4243
+ 3517 5
= 4245 332
imp 4246 76
all 4247
imp 4248 76
imp 4249 76
imp 736 4250
imp 4251 76
imp 4252 76
all 4253
imp 4254 76
= 6 246
imp 4256 76
= 2975 332
imp 4258 76
all 4259
imp 4260 76
+ 343 155
= 4262 246
imp 4263 76
all 4264
imp 4265 76
imp 4266 76
imp 4261 4267
imp 4268 76
spec 4253 6 741
= 156 332
imp 4271 76
all 4272
imp 4273 76
imp 2803 76
imp 4275 3014
imp 262 4276
spec 197 6 741
spec 4277 246 4278
mp 4274 4279 741
mp 4257 4280 741
mp 4261 741 4281
+ 283 6
= 4283 155
spec 4264 1 741
+ 340 155
= 4286 1
s 284
s 3501
= 4289 180
refl 4288
law 4291
subst 4290 284 17 741 4292
addS 283 5
law 4294
subst 4287 4288 155 4293 4295
mp 4284 4285 4296
intro 4297
mp 4266 4282 4298
intro 4299
mp 4269 4270 4300
intro 4301
mp 4255 741 4302
intro 4303
= 215 332
imp 4305 76
all 4306
imp 4307 76
+ 343 0
= 4309 246
imp 4310 76
all 4311
imp 4312 76
imp 4313 76
imp 4308 4314
imp 4315 76
spec 4253 0 741
spec 277 99 741
mp 4308 741 4318
* 246 180
+ 4320 0
= 4321 155
spec 4311 180 741
+ 3946 0
= 4324 1
+ 283 246
= 3790 1
+ 57 1
+ 57 155
= 4328 4329
subst 421 6 246 741 3038
refl 246
law 4332
subst 1511 246 6 4331 4333
+ 51 6
refl 4335
law 4336
subst 4330 6 246 4334 4337
subst 4327 4283 155 4296 4338
mulS 246 1
law 4340
add0 4320
law 4342
subst 4325 4320 4326 4341 4343
subst 4325 4326 155 4339 4344
mp 4322 4323 4345
intro 4346
mp 4313 4319 4347
intro 4348
mp 4316 4317 4349
intro 4350
mp 4255 741 4351
intro 4352
mp 4257 4304 4353
intro 4354
dne 4355
mp 4255 741 4356
intro 4357
gen 4358
mp 287 4244 4359
intro 4360
dne 4361
intro 4362
mp 290 741 3679
intro 4364
dne 4365
mp 282 4363 4366
mp 4238 741 4367
intro 4368
gen 4369
mp 293 741 4370
intro 4371
dne 4372
intro 4373
gen 4374
mp 4176 4223 4375
gen 4376
mp 296 4164 4377
intro 4378
imp 84 277
spec 162 0 741
spec 4380 1 4381
spec 84 1 741
mp 84 4382 4383
gen 4384
mp 278 4379 4385
intro 4386
subst 419 5 155 3265 2135
s 332
+ 4389 1
= 4390 6
imp 4391 76
all 4392
imp 4393 76
imp 2725 4394
spec 162 155 741
spec 4395 1 4396
mp 262 4397 741
subst 4180 155 5 4388 4398
intro 4399
mp 263 741 4400
= 3010 6
imp 4402 76
all 4403
imp 4404 76
imp 4394 2725
spec 223 155 741
spec 4406 1 4407
subst 4180 5 155 3265 741
mp 4405 4408 4409
intro 4410
mp 264 4401 4411
intro 4412
intro 4413
mp 119 4414 3148
mp 267 741 4415
intro 4416
subst 419 5 17 3285 2135
spec 2996 1 2997
spec 3022 180 4419
mp 262 4420 741
spec 89 1 741
mp 89 4421 4422
subst 4180 17 5 4418 4423
intro 4424
mp 263 741 4425
imp 748 2725
imp 2898 4427
spec 2996 99 2997
spec 4428 1 4429
mp 251 4430 741
mp 245 4431 741
intro 4432
mp 264 4426 4433
intro 4434
mp 267 741 4435
intro 4436
mp 3128 4417 4437
intro 4438
dne 4439
intro 4440
intro 4441
gen 4442
gen 4443
gen 4444
gen 4445
mp 273 4387 4446
intro 4447
imp 206 76
spec 220 1 741
= 215 155
imp 4451 76
all 4452
imp 4453 76
= 215 246
imp 4455 76
all 4456
imp 4457 76
imp 262 219
imp 4458 4459
= 215 17
imp 4461 76
all 4462
imp 4463 76
imp 95 219
imp 4464 4465
all 4466
spec 112 214 741
spec 4467 6 4468
spec 4460 1 4469
= 2 17
imp 4471 76
all 4472
imp 4473 76
spec 4380 5 4381
spec 84 5 741
mp 4474 4475 4476
mp 4454 4470 4477
mp 173 4478 741
mp 219 4450 4479
imp 2789 743
imp 245 749
imp 4482 76
imp 4481 4483
imp 4484 76
imp 4485 76
all 4486
imp 4487 76
spec 4486 1 741
subst 419 5 180 741 2135
= 180 180
imp 108 4491
= 180 1
imp 230 4493
spec 168 1 741
imp 245 173
imp 491 4496
imp 95 262
imp 3061 4498
all 4499
spec 112 180 741
spec 4500 17 4501
spec 4497 1 4502
mp 230 4503 741
mp 108 4504 741
mp 167 4495 4505
intro 4506
dne 4507
intro 4508
mp 4494 741 4509
refl 180
law 4511
intro 4512
mp 4492 4510 4513
intro 4514
subst 500 180 5 4490 4515
mp 235 4489 4516
intro 4517
intro 4518
= 247 6
imp 4520 76
all 4521
imp 4522 76
imp 828 245
spec 223 17 741
spec 4524 1 4525
subst 2725 5 180 741 741
mp 4523 4526 4527
mp 108 4519 4528
mp 4488 741 4529
intro 4530
gen 4531
mp 183 4480 4532
intro 4533
dne 4534
intro 4535
imp 2766 262
imp 108 4537
spec 197 5 741
spec 4538 1 4539
spec 212 1 741
spec 211 5 4541
mp 4449 4542 741
mp 95 4540 4543
subst 419 5 1 741 2135
mp 225 741 4545
intro 4546
mp 174 4544 4547
mp 173 4536 4548
mp 238 741 4549
intro 4550
= 1 1
imp 206 4552
= 1 180
imp 95 4554
imp 4555 76
imp 4553 4556
imp 4557 76
spec 236 1 741
intro 1339
mp 4553 741 4560
imp 108 173
imp 465 4562
spec 4500 5 4501
spec 4563 1 4564
mp 206 4565 741
mp 95 4566 741
mp 167 4495 4567
intro 4568
dne 4569
intro 4570
mp 4555 4561 4571
intro 4572
mp 4558 4559 4573
intro 4574
mp 238 741 4575
intro 4576
mp 4449 4551 4577
intro 4578
dne 4579
intro 4580
gen 4581
gen 4582
mp 241 4448 4583
intro 4584
+ 17 214
+ 4586 1
+ 5 214
= 4587 4588
imp 4589 76
all 4590
imp 4591 76
+ 114 5
+ 4593 1
= 4594 18
imp 4595 76
all 4596
imp 4597 76
imp 4598 496
all 4599
spec 153 5 741
spec 4600 1 4601
spec 151 214 4602
= 156 4588
imp 4604 76
all 4605
imp 4606 76
= 4587 155
imp 4608 76
all 4609
imp 4610 76
+ 99 214
+ 4612 1
= 4613 246
imp 4614 76
all 4615
imp 4616 76
= 4613 5
imp 4618 76
all 4619
imp 4620 76
imp 262 4621
imp 4617 4622
+ 1 214
+ 114 214
+ 4625 1
= 4626 17
imp 4627 76
all 4628
imp 4629 76
= 4626 5
imp 4631 76
all 4632
imp 4633 76
imp 95 4634
imp 4630 4635
all 4636
spec 112 4588 741
spec 4637 6 4638
spec 4623 4624 4639
= 4588 6
= 4586 1
imp 4642 4621
spec 97 4588 741
spec 4643 6 4644
+ 214 5
= 25 42
spec 15 5 741
spec 4647 214 4648
= 1 4586
+ 5 0
s 4651
+ 17 0
s 4653
= 4654 180
add0 5
law 4656
refl 4652
law 4658
subst 4655 4651 5 4657 4659
addS 5 0
law 4661
subst 4642 4652 6 4660 4662
refl 4588
law 4664
subst 4650 4588 6 4663 4665
subst 2803 4588 4646 4649 4666
subst 421 6 4646 4667 3038
subst 4642 4646 6 4668 4649
mp 4641 4645 4669
mp 4611 4640 4670
= 7 4588
imp 4672 76
all 4673
imp 4674 76
imp 173 262
imp 2721 4676
spec 3023 180 3024
spec 4677 4624 4678
mp 160 4679 741
= 180 4624
imp 476 173
spec 97 180 741
spec 4682 4624 4683
= 1 4588
spec 15 1 741
spec 14 214 4686
refl 4624
law 4688
subst 4685 4624 215 4687 4689
= 4588 1
+ 1 0
s 4692
= 4652 180
add0 1
law 4695
refl 4693
law 4697
subst 4694 4692 1 4696 4698
addS 1 0
law 4700
subst 4691 4693 180 4699 4701
subst 4685 4624 180 4702 4689
subst 476 4624 215 4687 4703
subst 476 215 4624 4690 4704
mp 4681 4684 4705
mp 4675 4680 4706
mp 4607 4671 4707
mp 4592 4603 4708
intro 4709
gen 4710
gen 4711
mp 224 4585 4712
intro 4713
spec 185 1 741
= 0 1
imp 4716 76
imp 219 4717
spec 176 0 741
spec 4718 1 4719
mp 219 4720 741
subst 225 1 0 741 1339
mp 4716 4721 4722
intro 4723
mp 179 4715 4724
intro 4725
gen 4726
mp 221 4714 4727
intro 4728
mp 173 741 4037
intro 4730
dne 4731
intro 4732
gen 4733
gen 4734
mp 213 4729 4735
intro 4736
spec 197 1 741
spec 196 5 4738
imp 108 76
imp 4740 2749
spec 193 5 741
spec 4741 1 4742
mp 187 4743 741
mp 191 4739 4744
imp 743 108
spec 97 5 741
spec 4746 1 4747
subst 225 1 5 741 1339
mp 91 4748 4749
mp 95 741 4750
intro 4751
mp 226 4745 4752
intro 4753
gen 4754
gen 4755
mp 209 4737 4756
intro 4757
spec 3023 1 3024
spec 4499 5 4759
mp 95 4540 741
mp 174 4761 741
mp 173 4760 4762
mp 191 4763 741
mp 3077 3078 4764
intro 4765
dne 4766
intro 4767
intro 4768
gen 4769
gen 4770
mp 202 4758 4771
intro 4772
mp 179 4715 741
spec 437 1 741
+ 332 5
= 4776 1
= 1 120
refl 122
law 4779
subst 4778 122 17 741 4780
refl 17
law 4782
subst 1739 17 122 4781 4783
= 4776 115
+ 214 3504
+ 99 180
+ 114 6
= 1 4788
= 4788 1
+ 99 215
+ 114 4646
= 4792 1
+ 214 100
+ 214 4593
= 4795 215
= 115 3503
spec 15 99 741
spec 4797 1 4798
refl 4794
law 4800
subst 4796 100 3504 4799 4801
+ 114 215
+ 214 115
= 4803 4804
+ 334 8
+ 5 588
= 4806 4807
all 4808
spec 34 99 741
spec 4809 214 4810
spec 4805 1 4811
subst 4793 4794 4786 4802 4812
= 4788 115
refl 4787
law 4815
subst 4814 180 215 4704 4816
subst 4790 4791 4786 4813 4817
subst 4789 4787 4786 4818 4816
+ 214 99
+ 4820 1
+ 214 114
+ 4822 5
= 4823 1
+ 4822 1
= 4825 4804
+ 4646 1
+ 214 8
= 4827 4828
all 4829
spec 23 214 741
spec 4830 99 4831
spec 4826 1 4832
subst 4824 4794 4786 4802 4833
= 4776 13
= 332 1
spec 4797 214 4798
= 1 4625
= 4625 1
+ 99 0
s 4840
+ 114 0
s 4842
= 4843 180
add0 99
law 4845
refl 4841
law 4847
subst 4844 4840 99 4846 4848
addS 99 0
law 4850
subst 4839 4841 246 4849 4851
refl 4612
law 4853
subst 4838 4612 246 4852 4854
subst 4836 4612 4820 4837 4855
refl 247
law 4857
subst 4835 246 4820 4856 4858
subst 4777 4821 4786 4834 4859
subst 4777 4786 4787 4819 4860
subst 4785 180 5 4490 4861
subst 4777 122 17 4784 4862
mp 3058 4775 4863
intro 4864
mp 439 741 4865
intro 4866
gen 4867
mp 183 4774 4868
intro 4869
dne 4870
mp 3061 741 4871
intro 4872
= 99 100
= 1 4840
add0 17
law 4876
refl 4653
law 4878
subst 4875 4653 17 4877 4879
subst 4874 0 1 4722 4880
subst 1363 25 5 741 4881
mp 37 741 4882
intro 4883
dne 4884
mp 3061 741 4885
intro 4886
mp 179 4873 4887
intro 4888
dne 4889
mp 3061 741 4890
intro 4891
gen 4892
mp 94 741 4893
intro 4894
dne 4895
intro 4896
intro 4897
gen 4898
gen 4899
mp 198 4773 4900
intro 4901
= 8 155
imp 4903 76
all 4904
imp 4905 76
imp 210 4906
all 4907
imp 193 4908
all 4909
imp 84 76
= 8 0
imp 4912 76
all 4913
imp 4914 76
imp 4911 4915
all 4916
ind 193
mp 84 741 4383
intro 4919
dne 4920
intro 4921
gen 4922
mp 4917 4918 4923
= 25 246
imp 4925 76
all 4926
imp 4927 76
= 8 332
imp 4929 76
all 4930
imp 4931 76
spec 162 1 741
spec 161 17 4933
imp 245 76
imp 4935 3144
spec 4936 1 741
spec 1345 1 1346
mp 108 4938 741
subst 2725 180 5 4490 4939
mp 3061 741 4940
intro 4941
mp 4740 4937 4942
mp 2749 4934 4943
subst 4932 180 5 4490 4944
mp 4928 741 4945
intro 4946
gen 4947
mp 183 4774 4948
intro 4949
dne 4950
mp 4906 741 4951
intro 4952
= 8 246
imp 4954 76
all 4955
imp 4956 76
spec 84 6 741
subst 4957 0 1 4722 4958
mp 4906 741 4959
intro 4960
mp 179 4953 4961
intro 4962
dne 4963
intro 4964
gen 4965
intro 4966
gen 4967
mp 4910 4924 4968
mp 194 4902 4969
intro 4970
= 180 0
imp 4972 76
imp 472 76
all 4974
imp 4975 76
imp 4973 4976
imp 185 4977
all 4978
= 0 0
imp 4980 76
= 0 180
imp 4982 76
all 4983
imp 4984 76
imp 4981 4985
ind 185
refl 0
law 4988
mp 4980 741 4989
intro 4990
dne 4991
intro 4992
mp 4986 4987 4993
spec 4974 1 741
mp 4491 4995 4512
intro 4996
intro 4997
intro 4998
gen 4999
mp 4979 4994 5000
mp 186 4971 5001
intro 5002
mp 173 4760 741
spec 97 1 741
spec 96 5 5005
mp 225 5006 4545
mp 191 5004 5007
mp 3077 3078 5008
intro 5009
intro 5010
gen 5011
gen 5012
mp 177 5003 5013
intro 5014
nz 1
law 5016
+ 5 180
= 5018 4651
+ 1 6
= 5020 4692
imp 5021 474
+ 1 155
= 5023 13
= 155 5
imp 5024 5025
all 5026
spec 46 180 741
spec 5027 0 5028
spec 5022 5 5029
+ 17 6
= 5031 1
+ 155 5
= 5033 1
= 1 4653
refl 4651
law 5036
subst 5035 4651 5 4657 5037
subst 5034 5 4651 5038 741
+ 214 13
= 1 5033
+ 214 17
+ 5042 5
= 5043 1
+ 214 18
= 5045 215
spec 4647 1 4648
refl 4828
law 5048
subst 5046 8 13 5047 5049
+ 5042 1
+ 214 25
= 5051 5052
spec 4830 5 4831
spec 5053 1 5054
subst 5044 4828 5040 5050 5055
= 5033 13
refl 7
law 5058
subst 5057 6 4646 4667 5059
subst 5034 4827 5040 5056 5060
subst 5041 7 5040 5061 5059
+ 5 215
+ 17 4646
= 5064 1
+ 17 215
= 5066 5052
+ 99 8
+ 5 100
= 5068 5069
all 5070
spec 34 5 741
spec 5071 214 5072
spec 5067 1 5073
subst 5065 4828 5040 5050 5074
= 5031 25
refl 5018
law 5077
subst 5076 180 215 4704 5078
subst 5032 5063 5040 5075 5079
subst 5032 5040 7 5062 5080
subst 5032 7 4651 5039 5081
mp 5019 5030 5082
mp 4972 5017 5083
mp 76 741 5084
intro 5085
gen 5086
mp 166 741 5087
intro 5088
dne 5089
intro 5090
gen 5091
mp 169 5015 5092
intro 5093
spec 2719 1 741
+ 246 5
= 5096 180
= 1 122
refl 25
law 5099
subst 5098 25 5 741 5100
subst 419 5 25 5101 2135
= 5096 1
+ 214 42
s 25
s 122
= 1 5106
= 5106 1
+ 42 214
+ 5 99
+ 5110 214
= 5111 1
+ 1 5042
= 5063 4828
spec 34 1 741
spec 33 214 5115
spec 5114 17 5116
+ 1 4586
+ 5 4612
= 5119 8
= 100 3504
spec 15 17 741
spec 5121 214 5122
refl 5118
law 5124
subst 5120 4586 5042 5123 5125
+ 5110 1
= 5127 5069
spec 23 1 741
spec 22 17 5129
spec 5128 214 5130
subst 5112 5118 5113 5126 5131
subst 5112 5113 5104 5117 5132
s 42
= 1 5111
+ 42 0
s 5136
+ 5110 0
s 5138
= 5139 180
add0 42
law 5141
refl 5137
law 5143
subst 5140 5136 42 5142 5144
addS 42 0
law 5146
subst 5112 5137 5134 5145 5147
refl 5109
law 5149
subst 5135 5109 5134 5148 5150
= 5106 180
spec 5121 1 5122
refl 5105
law 5154
subst 5152 25 42 5153 5155
subst 5108 5134 5109 5151 5156
subst 5108 5109 5104 5133 5157
subst 5107 5105 5104 5158 5155
+ 4820 5
= 5160 1
+ 214 122
= 5162 215
refl 5052
law 5164
subst 5163 25 42 5153 5165
= 4821 4794
spec 4830 17 4831
spec 5167 1 5168
subst 5161 5052 5104 5166 5169
= 5096 13
= 1 4612
= 4612 1
= 4841 180
refl 4654
law 5175
subst 5174 4653 17 4877 5176
addS 17 0
law 5178
subst 5173 4654 155 5177 5179
refl 4586
law 5181
subst 5172 4586 155 5180 5182
subst 2836 4586 5042 5123 5183
refl 156
law 5185
subst 5171 155 5042 5184 5186
subst 5103 5051 5104 5170 5187
subst 5103 5104 5105 5159 5188
subst 5097 25 5 5102 5189
mp 157 5095 5190
intro 5191
mp 2721 741 5192
intro 5193
gen 5194
mp 94 741 5195
intro 5196
dne 5197
intro 5198
gen 5199
gen 5200
mp 163 5094 5201
intro 5202
spec 117 1 741
+ 100 5
= 5205 18
= 4594 100
= 4593 99
imp 5207 5208
+ 334 17
+ 5210 1
= 5211 8
= 5210 5
imp 5212 5213
all 5214
spec 40 100 741
spec 5215 17 5216
spec 5209 5 5217
+ 4593 17
= 5219 1
+ 1 5110
+ 120 5
= 1 5222
= 5222 1
+ 17 114
+ 5225 5
= 5226 1
+ 5 3504
spec 5071 1 5072
spec 32 99 5229
+ 17 4593
= 5231 25
refl 5069
law 5233
subst 5232 100 3504 4799 5234
+ 5225 1
+ 17 115
= 5236 5237
= 146 5068
all 5239
spec 23 5 741
spec 5240 99 5241
spec 5238 1 5242
subst 5227 5069 5228 5235 5243
subst 5227 5228 5221 5230 5244
= 5222 13
spec 4797 5 4798
refl 146
law 5248
subst 5246 122 5110 5247 5249
subst 5224 5127 5221 5245 5250
subst 5223 146 5221 5251 5249
+ 3504 5
+ 5 114
+ 5254 17
= 5255 1
+ 1 122
+ 5 120
= 5258 8
refl 5257
law 5260
subst 5259 122 5110 5247 5261
+ 5254 1
+ 5 115
= 5263 5264
spec 22 99 5129
spec 5265 5 5266
subst 5256 5257 5221 5262 5267
= 5219 42
refl 5205
law 5270
subst 5269 100 3504 4799 5271
subst 5220 5253 5221 5268 5272
subst 5220 5221 146 5252 5273
subst 5220 146 18 741 5274
mp 5206 5218 5275
mp 101 5204 5276
intro 5277
mp 119 741 5278
intro 5279
gen 5280
mp 149 741 5281
intro 5282
dne 5283
intro 5284
gen 5285
gen 5286
gen 5287
mp 154 5203 5288
intro 5289
* 334 99
+ 5291 1
= 5292 133
imp 5293 76
all 5294
imp 5295 76
* 512 114
+ 5297 1
= 5298 5291
imp 5299 76
all 5300
imp 5301 76
* 5 99
* 114 1
+ 5303 5304
+ 5291 5305
= 5306 133
spec 5300 5305 741
* 17 114
+ 5309 57
+ 5297 5310
* 1 99
= 5311 5312
+ 334 5
+ 512 17
= 1 5315
refl 5314
law 5317
subst 5316 5314 114 741 5318
subst 1372 114 5314 5319 3472
* 5315 5
+ 5309 5321
+ 5297 5322
* 5315 1
= 5323 5324
= 1 4593
refl 100
law 5327
subst 5326 100 17 741 5328
subst 1739 17 100 5329 4783
= 5323 1
* 1 334
* 99 334
+ 5303 5333
+ 5332 5334
+ 57 5335
* 5314 100
* 5315 4593
= 1 5338
= 5338 1
+ 5 334
* 5341 3504
+ 17 512
* 5343 5254
= 5344 1
+ 57 5303
+ 5332 5333
+ 5346 5347
* 5 17
+ 5349 5309
* 5 512
* 114 512
+ 5351 5352
+ 5350 5353
= 5354 1
+ 5303 5347
+ 57 5356
+ 5309 5353
+ 5349 5358
+ 5349 1
= 5359 5360
+ 5351 1
+ 5309 5362
+ 5309 1
+ 5351 5364
= 5363 5365
+ 5333 8
+ 5333 1
+ 5 5368
= 5367 5369
all 5370
spec 34 5303 741
spec 5371 5332 5372
spec 5366 5333 5373
refl 5357
law 5375
subst 5361 5356 5335 5374 5376
+ 5350 1
+ 5349 5364
= 5378 5379
* 17 99
+ 5381 5
+ 5382 1
+ 5381 8
= 5383 5384
all 5385
spec 23 57 741
spec 5386 5303 5387
spec 5380 5347 5388
subst 5355 5357 5336 5377 5389
* 5 3504
* 334 3504
+ 5391 5392
* 17 5254
* 512 5254
+ 5394 5395
= 5396 1
+ 5346 5392
+ 5350 5395
= 5399 5378
= 5395 1
* 334 1
+ 5402 5291
* 512 5
+ 5404 5297
= 5405 1
+ 5332 5291
+ 5351 5297
= 5408 5362
* 512 1
* 1 512
= 5410 5411
spec 59 334 741
spec 5412 99 5413
refl 5407
law 5415
subst 5409 5291 5333 5414 5416
+ 1 5297
= 5405 5418
spec 5412 1 5413
refl 5403
law 5421
subst 5419 5402 5332 5420 5422
subst 5406 5407 5347 5417 5423
* 512 8
+ 5404 5410
= 5425 5426
* 519 8
* 519 5
* 519 1
+ 5429 5430
= 5428 5431
all 5432
spec 67 334 741
spec 5433 1 5434
spec 5427 99 5435
subst 5401 5403 5347 5424 5436
refl 5398
law 5438
subst 5400 5392 5347 5437 5439
+ 1 5395
= 5396 5441
= 5394 1
+ 52 5303
+ 62 5309
+ 1 5309
= 5445 5446
* 1 17
= 63 5448
spec 59 5 741
spec 5449 1 5450
refl 5444
law 5452
subst 5447 52 57 5451 5453
* 99 8
* 99 1
+ 135 5456
= 5455 5457
all 5458
spec 67 5 741
spec 5459 1 5460
spec 65 99 5461
subst 5443 5444 5346 5454 5462
refl 5393
law 5464
subst 5442 5391 5346 5463 5465
subst 5397 5398 5348 5440 5466
* 5343 1
+ 63 5410
= 5468 5469
* 122 1
+ 5456 52
= 5471 5472
all 5473
spec 73 5 741
spec 5474 334 5475
spec 5470 3504 5476
subst 5345 5393 5348 5467 5477
subst 5345 5348 5336 5390 5478
* 5341 100
* 5343 4593
= 5481 5468
refl 5480
law 5483
subst 5482 100 3504 4799 5484
* 1 4593
= 5338 5486
+ 1 512
= 556 5488
spec 15 334 741
spec 5489 5 5490
refl 5337
law 5492
subst 5487 5314 5341 5491 5493
subst 5340 5480 5342 5485 5494
subst 5340 5342 5336 5479 5495
subst 5339 5337 5336 5496 5493
+ 5332 5303
+ 57 5498
+ 5333 5499
+ 5351 5309
+ 5349 5501
+ 5352 5502
= 5503 1
+ 5333 5498
+ 57 5505
+ 5352 5501
+ 5349 5507
= 5508 5360
= 5507 1
+ 5333 5303
+ 5332 5511
+ 5352 5309
+ 5351 5513
= 5514 5362
+ 5352 1
+ 1 5352
= 5516 5517
spec 15 5333 741
spec 5518 5303 5519
refl 5512
law 5521
subst 5515 5511 5334 5520 5522
+ 5352 5362
+ 5351 5516
= 5524 5525
* 334 519
+ 5527 8
+ 5527 1
+ 5 5529
= 5528 5530
all 5531
spec 34 5333 741
spec 5532 5332 5533
spec 5526 5303 5534
subst 5510 5512 5335 5523 5535
refl 5506
law 5537
subst 5509 5505 5335 5536 5538
+ 5352 5360
+ 5349 5516
= 5540 5541
spec 5532 57 5533
spec 5542 5498 5543
subst 5504 5506 5336 5539 5544
* 5314 1
+ 5303 5546
+ 5333 5547
+ 5352 5322
= 5549 5516
= 5322 1
+ 57 5332
+ 5303 5552
+ 5349 5351
+ 5309 5554
= 5555 1
+ 5303 5332
+ 57 5557
+ 5309 5351
+ 5349 5559
= 5560 5360
= 5364 5446
spec 15 5303 741
spec 5562 5332 5563
refl 5558
law 5565
subst 5561 5557 5498 5564 5566
+ 5309 5360
= 5568 5379
spec 5371 57 5372
spec 5569 5332 5570
subst 5556 5558 5499 5567 5571
= 5322 5364
= 5321 1
* 5341 1
* 5343 5
= 5576 1
+ 52 5402
+ 62 5404
= 5579 1
+ 57 5402
+ 5349 5404
= 5582 5360
refl 5581
law 5584
subst 5583 5402 5332 5420 5585
+ 1 5404
= 5579 5587
refl 5578
law 5589
subst 5588 52 57 5451 5590
subst 5580 5581 5552 5586 5591
spec 5470 1 5476
subst 5577 5578 5552 5592 5593
= 5321 57
refl 5546
law 5596
subst 5595 5314 5341 5491 5597
subst 5574 5575 5552 5594 5598
refl 5547
law 5600
subst 5573 5546 5552 5599 5601
subst 5551 5553 5499 5572 5602
refl 5548
law 5604
subst 5550 5547 5499 5603 5605
+ 1 5322
= 5323 5607
+ 5291 5547
refl 5609
law 5610
subst 5608 5291 5333 5414 5611
subst 5331 5548 5500 5606 5612
subst 5331 5500 5336 5545 5613
subst 5331 5336 5337 5497 5614
subst 5325 100 17 5330 5615
subst 5313 5314 114 5320 5616
mp 5307 5308 5617
intro 5618
mp 5302 741 5619
intro 5620
gen 5621
mp 103 741 5622
intro 5623
dne 5624
mp 5296 741 5625
intro 5626
gen 5627
mp 118 741 5628
intro 5629
dne 5630
intro 5631
intro 5632
gen 5633
gen 5634
gen 5635
gen 5636
mp 145 5290 5637
intro 5638
+ 334 99
+ 5640 1
= 5641 120
imp 5642 76
all 5643
imp 5644 76
+ 512 114
+ 5646 1
= 5647 5640
imp 5648 76
all 5649
imp 5650 76
+ 5640 8
= 5652 120
spec 5649 8 741
+ 5646 18
= 5655 3504
+ 5315 1
= 5655 5657
= 5655 1
+ 99 334
+ 5 5660
+ 1 5661
+ 5314 100
+ 5315 4593
= 1 5664
= 5664 1
+ 5341 3504
+ 5343 5254
= 5668 1
+ 1 5660
+ 5 5670
spec 32 5660 5229
+ 334 3504
+ 5 5673
+ 512 5254
+ 17 5675
= 5676 25
= 5675 1
+ 1 5640
+ 5 5646
= 5680 8
spec 5489 99 5490
refl 5679
law 5683
subst 5681 5640 5660 5682 5684
+ 512 8
+ 5 556
= 5686 5687
+ 519 8
+ 5 836
= 5689 5690
all 5691
spec 34 334 741
spec 5692 1 5693
spec 5688 99 5694
subst 5678 5679 5670 5685 5695
refl 5674
law 5697
subst 5677 5673 5670 5696 5698
+ 5343 1
+ 17 556
= 5700 5701
spec 5240 334 5241
spec 5702 3504 5703
subst 5669 5674 5671 5699 5704
subst 5669 5671 5662 5672 5705
+ 5341 100
+ 5343 4593
= 5708 5700
refl 5707
law 5710
subst 5709 100 3504 4799 5711
+ 1 4593
= 5664 5713
refl 5663
law 5715
subst 5714 5314 5341 5491 5716
subst 5666 5707 5667 5712 5717
subst 5666 5667 5662 5706 5718
subst 5665 5663 5662 5719 5716
+ 5660 13
+ 114 512
+ 5 17
+ 5722 5723
= 5724 1
+ 1 5341
+ 99 5726
+ 5 5343
+ 114 5728
= 5729 1
+ 99 5341
+ 1 5731
+ 114 5343
+ 5 5733
= 5734 8
+ 114 25
= 5736 5237
spec 4809 5 4810
spec 5737 334 5738
refl 5732
law 5740
subst 5735 5731 5661 5739 5741
+ 114 8
= 5743 5264
spec 4809 1 4810
spec 5744 5341 5745
subst 5730 5732 5662 5742 5746
+ 334 13
+ 99 5748
+ 512 5723
+ 114 5750
= 5751 115
= 5750 1
+ 1 5314
+ 5 5315
= 5755 8
refl 5754
law 5757
subst 5756 5314 5341 5491 5758
spec 5688 5 5694
subst 5753 5754 5726 5759 5760
refl 5749
law 5762
subst 5752 5748 5726 5761 5763
+ 5722 1
+ 114 556
= 5765 5766
+ 5314 1
= 5768 4806
all 5769
spec 23 99 741
spec 5770 334 5771
spec 5767 13 5772
subst 5725 5749 5727 5764 5773
subst 5725 5727 5662 5747 5774
+ 5660 8
+ 5722 18
= 5777 5765
refl 5776
law 5779
subst 5778 8 13 5047 5780
+ 1 18
= 5655 5782
refl 5652
law 5784
subst 5783 5640 5660 5682 5785
subst 5659 5776 5721 5781 5786
subst 5659 5721 5662 5775 5787
subst 5659 5662 5663 5720 5788
subst 5658 100 17 5330 5789
subst 5656 5314 114 5320 5790
mp 5653 5654 5791
intro 5792
mp 5651 741 5793
intro 5794
gen 5795
mp 103 741 5796
intro 5797
dne 5798
mp 5645 741 5799
intro 5800
gen 5801
mp 118 741 5802
intro 5803
dne 5804
intro 5805
intro 5806
gen 5807
gen 5808
gen 5809
gen 5810
mp 132 5639 5811
intro 5812
= 5743 17
spec 590 8 741
+ 334 18
= 5816 1
= 5816 13
= 1 5210
refl 4593
law 5820
subst 5819 4593 99 741 5821
subst 756 99 4593 5822 2140
+ 1 5254
+ 5210 5
= 1 5825
= 5825 1
+ 17 334
+ 5828 5
= 5829 1
+ 5 3503
spec 32 114 5229
+ 17 5314
= 5833 25
= 588 3507
spec 15 114 741
spec 5835 1 5836
refl 5264
law 5838
subst 5834 115 3503 5837 5839
+ 5828 1
+ 17 588
= 5841 5842
spec 5240 114 5241
spec 5843 1 5844
subst 5830 5264 5831 5840 5845
subst 5830 5831 5824 5832 5846
= 5825 13
spec 5835 5 5836
refl 4594
law 5850
subst 5848 4593 5254 5849 5851
subst 5827 5263 5824 5847 5852
subst 5826 4594 5824 5853 5851
+ 114 13
+ 334 5723
= 5856 1
+ 5 5210
= 5858 8
refl 5713
law 5860
subst 5859 4593 5254 5849 5861
all 5688
spec 34 114 741
spec 5863 1 5864
spec 4808 5 5865
subst 5857 5713 5824 5862 5866
= 5816 588
refl 5743
law 5869
subst 5868 8 13 5047 5870
subst 5817 5855 5824 5867 5871
subst 5817 5824 4594 5854 5872
subst 5818 4593 99 5823 5873
subst 5817 100 17 5330 5874
mp 5814 5815 5875
intro 5876
mp 592 741 5877
intro 5878
gen 5879
mp 103 741 5880
intro 5881
dne 5882
mp 496 741 5883
intro 5884
gen 5885
mp 103 741 5886
intro 5887
dne 5888
intro 5889
intro 5890
gen 5891
gen 5892
gen 5893
mp 113 5813 5894
intro 5895
= 4651 1
spec 93 0 741
= 4653 1
subst 5899 5 1 741 4657
mp 5897 5898 5900
intro 5901
intro 5902
gen 5903
gen 5904
mp 98 5896 5905
intro 5906
= 4624 180
spec 87 214 741
subst 467 180 215 4704 4512
subst 4691 215 180 5910 4687
mp 5908 5909 5911
intro 5912
gen 5913
mp 90 5907 5914
intro 5915
spec 82 1 741
spec 3 1 741
mp 3 5917 5918
intro 5919
gen 5920
mp 85 5916 5921
intro 5922
= 4692 1
spec 77 0 741
mp 5924 5925 4696
intro 5926
gen 5927
mp 80 5923 5928
intro 5929
+ 99 17
* 5931 5
= 5932 1
* 1 18
* 5 5931
= 5935 1
+ 5448 57
+ 5303 5349
= 5938 1
+ 63 57
+ 135 5349
+ 135 1
= 5941 5942
spec 59 1 741
spec 58 5 5944
refl 5940
law 5946
subst 5943 57 52 5945 5947
+ 1 5349
= 5938 5949
spec 58 17 5944
refl 5937
law 5952
subst 5950 5448 63 5951 5953
subst 5939 5940 70 5948 5954
* 5 100
+ 5303 52
= 5956 5957
spec 67 1 741
spec 66 17 5959
spec 5958 5 5960
subst 5936 5937 70 5955 5961
* 5931 1
* 1 5931
= 5963 5964
spec 59 18 741
spec 5965 1 5966
subst 5933 5934 70 5962 5967
gen 5968
gen 5969
gen 5970
mp 74 5930 5971
intro 5972
* 17 5018
* 17 180
+ 62 5975
= 5974 5976
imp 65 5977
all 5978
* 5 4692
* 5 0
+ 52 5981
= 5980 5982
ind 65
* 17 4651
= 5985 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 5989 5990
* 17 0
= 1 5992
mul0 5
law 5994
refl 5981
law 5996
subst 5993 5981 0 5995 5997
refl 5988
law 5999
subst 5991 0 5981 5998 6000
= 1 5989
add0 52
law 6003
subst 6002 5988 52 6004 6000
subst 5987 5988 5982 6001 6005
= 5985 63
refl 5980
law 6008
subst 6007 4692 1 4696 6009
subst 5986 52 5982 6006 6010
mp 5983 5984 6011
* 99 5031
= 6013 1
* 17 9
s 18
* 99 6016
= 6017 1
+ 61 17
* 99 18
+ 6020 99
= 6021 1
+ 64 17
* 99 17
+ 6024 135
+ 6025 99
= 6026 1
+ 63 17
+ 62 6028
+ 135 99
+ 6024 6030
+ 6024 1
= 6031 6032
* 99 6
= 1 6034
mulS 17 1
law 6036
refl 5975
law 6038
subst 6035 5975 6028 6037 6039
refl 6029
law 6041
subst 6033 6028 5975 6040 6042
+ 6025 1
+ 6024 5942
= 6044 6045
* 114 99
+ 6047 5
+ 6048 1
+ 6047 8
= 6049 6050
all 6051
spec 23 62 741
spec 6052 63 6053
spec 6046 17 6054
subst 6027 6029 5976 6043 6055
= 6021 3504
refl 6019
law 6058
subst 6057 61 64 741 6059
subst 6022 6023 5976 6056 6060
mulS 17 8
law 6062
subst 6018 6019 5976 6061 6063
= 6013 5456
addS 5 1
law 6066
refl 5974
law 6068
subst 6065 5018 9 6067 6069
subst 6014 6015 5976 6064 6070
intro 6071
gen 6072
mp 5979 6012 6073
gen 6074
gen 6075
mp 68 5973 6076
intro 6077
* 5 180
= 6079 4064
imp 58 6080
all 6081
* 1 0
= 6083 48
ind 58
= 5981 1
* 0 5
= 1 6087
spec 49 1 741
refl 48
law 6090
subst 6088 48 0 6089 6091
mul0 1
law 6093
subst 6086 0 48 6092 6094
mp 6084 6085 6095
* 17 6
= 6097 1
+ 52 5
+ 62 17
= 6100 1
+ 57 5
* 6 17
= 1 6103
spec 55 1 741
spec 54 5 6105
refl 4064
law 6107
subst 6104 4064 6102 6106 6108
= 6100 42
refl 6099
law 6111
subst 6110 52 57 741 6112
subst 6101 6102 4064 6109 6113
mulS 5 1
law 6115
subst 6098 6099 4064 6114 6116
intro 6117
gen 6118
mp 6082 6096 6119
gen 6120
mp 60 6078 6121
intro 6122
* 6 180
+ 6079 180
= 6124 6125
imp 54 6126
all 6127
+ 6083 0
= 4205 6129
ind 54
= 4209 1
+ 5981 0
= 1 6133
add0 6083
law 6135
refl 6129
law 6137
subst 6134 6129 6083 6136 6138
= 1 5981
refl 6083
law 6141
subst 6140 6083 0 6094 6142
subst 4716 6083 6129 6139 6143
subst 6132 0 6129 6144 4213
mp 6130 6131 6145
* 155 6
= 6147 1
* 155 5
+ 6149 155
= 6150 1
+ 53 6
+ 62 5
+ 6153 155
= 6154 1
+ 53 5
s 6156
+ 6153 17
s 6158
= 6159 1
+ 6099 1
s 6161
+ 6100 5
s 6163
= 6164 1
+ 6099 180
+ 6100 6
= 6167 5020
= 1 6097
refl 6079
law 6170
subst 6169 6079 6099 6116 6171
refl 6166
law 6173
subst 6168 6099 6079 6172 6174
= 1 6167
addS 6099 1
law 6177
subst 6176 6166 6162 6178 6174
subst 6165 6166 6125 6175 6179
= 6159 180
+ 6153 1
+ 5990 5
= 6182 6183
+ 6024 5
+ 6185 1
+ 6032 5
= 6186 6187
all 6188
spec 29 52 741
spec 6189 1 6190
spec 6184 5 6191
refl 6157
law 6193
subst 6181 6156 6161 6192 6194
subst 6160 6162 6125 6180 6195
addS 53 5
law 6197
subst 6155 6157 6125 6196 6198
= 6150 5023
subst 6200 51 53 741 4337
subst 6151 6152 6125 6199 6201
mulS 6 1
law 6203
subst 6148 4335 6125 6202 6204
intro 6205
gen 6206
mp 6128 6146 6207
gen 6208
mp 56 6123 6209
intro 6210
* 0 180
= 6212 0
imp 49 6213
all 6214
* 0 0
= 6216 0
ind 49
mul0 0
law 6219
mp 6217 6218 6220
* 0 6
= 6222 1
+ 48 0
+ 6087 0
= 6225 1
add0 48
law 6227
subst 6226 48 0 741 6228
mulS 0 1
law 6230
subst 6223 6224 0 6229 6231
intro 6232
gen 6233
mp 6215 6221 6234
mp 50 6211 6235
intro 6236
= 100 25
imp 6238 1386
= 115 8
imp 6240 1717
all 6241
spec 40 17 741
spec 6242 5 6243
spec 6239 1 6244
= 122 1
= 5110 1
spec 14 5 4686
subst 6247 13 8 6248 741
subst 6246 42 8 6249 5153
mp 36 6245 6250
intro 6251
gen 6252
gen 6253
gen 6254
mp 47 6237 6255
intro 6256
+ 17 180
= 6258 5018
imp 6259 37
imp 38 6260
all 6261
= 4651 4692
imp 6263 91
ind 38
subst 5899 4692 1 4696 741
subst 743 4651 1 6266 5038
intro 6267
mp 6264 6265 6268
= 5105 9
inj 25 8
law 6271
+ 99 6
= 6273 1
subst 6274 5018 9 6067 741
= 1 6273
addS 17 1
law 6277
refl 6258
law 6279
subst 6276 6258 5105 6278 6280
subst 5108 6258 9 6275 6281
mp 6270 6272 6282
mp 36 741 6283
intro 6284
intro 6285
gen 6286
mp 6262 6269 6287
gen 6288
gen 6289
mp 41 6257 6290
intro 6291
+ 99 18
= 6293 1
+ 5931 5
= 6295 1
+ 5723 1
+ 17 99
+ 6298 1
+ 17 100
= 6299 6300
spec 5240 17 5241
spec 6301 1 6302
= 6295 13
spec 5121 5 5122
refl 19
law 6306
subst 6304 18 5723 6305 6307
subst 6296 6297 31 6303 6308
= 1 6295
+ 5931 1
+ 99 25
= 6311 6312
= 4594 5743
all 6314
spec 23 17 741
spec 6315 5 6316
spec 6313 1 6317
subst 6310 19 20 6318 6307
subst 6294 19 31 6309 6319
gen 6320
gen 6321
gen 6322
mp 35 6292 6323
intro 6324
+ 17 13
+ 122 17
= 1 6327
spec 6315 1 6316
spec 5239 5 6329
refl 26
law 6331
subst 6328 26 6326 6330 6332
= 6293 100
refl 20
law 6335
subst 6334 8 13 5047 6336
subst 6294 6326 26 6333 6337
subst 6296 20 26 6338 6318
gen 6339
gen 6340
gen 6341
mp 30 6325 6342
intro 6343
+ 18 180
+ 17 5018
= 6345 6346
imp 21 6347
all 6348
+ 8 0
+ 5 4692
= 6350 6351
ind 21
+ 18 0
= 6354 1
= 18 25
= 1 4651
refl 4692
law 6358
subst 6357 4692 1 4696 6359
refl 8
law 6361
subst 6356 1 4692 6360 6362
add0 8
law 6364
subst 6355 8 6351 6363 6365
mp 6352 6353 6366
+ 5931 6
= 6368 1
s 19
s 6295
= 6371 1
s 20
s 6293
= 6374 1
+ 17 9
+ 99 6016
= 6377 100
= 1 5031
subst 6379 5018 9 6067 5078
refl 6376
law 6381
subst 6378 9 5018 6380 6382
= 1 6377
addS 17 8
law 6385
subst 6384 6376 6373 6386 6382
subst 6375 6376 6346 6383 6387
= 6371 180
refl 6370
law 6390
subst 6389 19 20 741 6391
subst 6372 6373 6346 6388 6392
addS 18 1
law 6394
subst 6369 6370 6346 6393 6395
intro 6396
gen 6397
mp 6349 6367 6398
gen 6399
gen 6400
mp 24 6344 6401
intro 6402
+ 180 5
= 5018 6404
imp 14 6405
all 6406
= 4692 2
ind 14
+ 0 5
= 1 6410
refl 2
law 6412
subst 6411 2 1 5918 6413
subst 5897 1 2 6414 4696
mp 6408 6409 6415
= 6016 1
s 13
+ 6 17
= 1 6419
spec 11 1 741
spec 10 5 6421
refl 6404
law 6423
subst 6420 6404 6418 6422 6424
= 6016 180
refl 9
law 6427
subst 6426 8 13 741 6428
subst 6417 6418 6404 6425 6429
subst 5032 9 6404 6430 6067
intro 6431
gen 6432
mp 6407 6416 6433
gen 6434
mp 16 6403 6435
intro 6436
+ 6 180
s 5018
= 6438 6439
imp 10 6440
all 6441
+ 180 0
= 6443 4693
ind 10
+ 6 0
= 6446 1
subst 472 1 4692 6360 4512
add0 180
law 6449
subst 6447 180 4693 6448 6450
mp 6444 6445 6451
+ 155 6
= 6453 1
s 7
s 5033
= 6456 1
s 9
s 6016
= 6459 180
refl 6458
law 6461
subst 6460 9 5018 6380 6462
= 6456 180
refl 6455
law 6465
subst 6464 7 9 741 6466
subst 6457 6458 6439 6463 6467
addS 6 1
law 6469
subst 6454 6455 6439 6468 6470
intro 6471
gen 6472
mp 6442 6452 6473
gen 6474
mp 12 6437 6475
intro 6476
+ 0 180
= 6478 180
imp 3 6479
all 6480
+ 0 0
= 6482 0
ind 3
add0 0
law 6485
mp 6483 6484 6486
+ 0 6
= 6488 1
s 2
s 6410
= 6491 180
refl 6490
law 6493
subst 6492 2 1 741 6494
addS 0 1
law 6496
subst 6489 6490 180 6495 6497
intro 6498
gen 6499
mp 6481 6487 6500
mp 4 6477 6501"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n4) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n5) → False)) → False) → (n9 = n7)) → ((((∀ n11 : Nat, (((n5 + n11) = n7) → False)) → False) → (n9 = (Nat.succ n7))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (n10 = n8)) → ((((∀ n11 : Nat, (((n6 + n11) = n8) → False)) → False) → (n10 = (Nat.succ n8))) → False)) → False))))))))) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False) → (((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n4)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n4)) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ n4)) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → ((∃ n7 : Nat, ((n6 + n7) = n4)) → ((((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((((∃ n11 : Nat, (((Nat.succ n7) + n11) = n5)) → (n9 = n7)) ∧ ((∃ n11 : Nat, ((n5 + n11) = n7)) → (n9 = (Nat.succ n7)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (n10 = n8)) ∧ ((∃ n11 : Nat, ((n6 + n11) = n8)) → (n10 = (Nat.succ n8))))))))))))) → (((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (n7 = n8))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n4))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n4))))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ n4))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (n7 = n8)))))))))))))))))))) :=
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
