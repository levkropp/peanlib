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
s 94
= 122 123
imp 124 5
all 125
imp 126 5
* 17 44
s 128
= 16 129
imp 130 5
all 131
imp 132 5
* 1 129
+ 134 9
= 51 135
imp 136 5
all 137
imp 138 5
imp 139 5
imp 133 140
imp 141 5
= 16 123
imp 143 5
all 144
imp 145 5
imp 142 146
imp 127 147
all 148
all 149
s 18
= 43 151
imp 152 5
all 153
imp 154 5
= 122 151
imp 156 5
all 157
imp 158 5
* 42 51
s 160
= 16 161
imp 162 5
all 163
imp 164 5
* 1 161
+ 166 9
= 77 167
imp 168 5
all 169
imp 170 5
imp 171 5
imp 165 172
imp 173 5
* 17 51
s 175
= 16 176
imp 177 5
all 178
imp 179 5
* 1 176
+ 181 9
= 77 182
imp 183 5
all 184
imp 185 5
imp 186 5
imp 180 187
imp 188 5
= 0 9
imp 189 190
imp 174 191
imp 159 192
imp 155 193
all 194
all 195
all 196
imp 197 5
imp 150 198
imp 199 5
= 122 94
imp 201 5
all 202
imp 203 5
= 16 94
imp 205 5
all 206
imp 207 5
imp 34 208
imp 204 209
all 210
all 211
= 43 18
imp 213 5
all 214
imp 215 5
= 122 18
imp 217 5
all 218
imp 219 5
* 42 25
s 221
= 16 222
imp 223 5
all 224
imp 225 5
* 1 222
+ 227 9
= 44 228
imp 229 5
all 230
imp 231 5
imp 232 5
imp 226 233
imp 234 5
* 17 25
s 236
= 16 237
imp 238 5
all 239
imp 240 5
* 1 237
+ 242 9
= 44 243
imp 244 5
all 245
imp 246 5
imp 247 5
imp 241 248
imp 249 5
imp 250 190
imp 235 251
imp 220 252
imp 216 253
all 254
all 255
all 256
imp 257 5
imp 212 258
imp 259 5
imp 200 260
imp 260 200
imp 262 5
imp 261 263
imp 264 5
imp 121 265
imp 14 266
imp 8 267
all 268
all 269
all 270
all 271
all 272
all 273
all 274"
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
= 156 99
imp 214 76
all 215
imp 216 76
= 1 5
imp 217 218
= 1 6
imp 104 220
imp 221 76
imp 219 222
imp 223 76
imp 224 76
all 225
imp 226 76
all 227
all 228
s 0
+ 230 1
= 231 6
imp 232 76
all 233
imp 234 76
all 235
s 99
= 7 237
imp 238 76
all 239
imp 240 76
* 237 1
+ 242 5
= 243 17
imp 244 76
all 245
imp 246 76
imp 247 76
imp 241 248
imp 249 76
imp 250 76
all 251
imp 252 76
all 253
all 254
* 155 99
s 256
= 7 257
imp 258 76
all 259
imp 260 76
* 257 1
+ 262 5
= 263 114
imp 264 76
all 265
imp 266 76
imp 267 76
imp 261 268
imp 269 76
* 1 257
+ 271 5
= 114 272
imp 273 76
all 274
imp 275 76
imp 276 76
imp 261 277
imp 278 76
imp 270 279
all 280
all 281
all 282
all 283
imp 279 76
all 285
imp 286 76
all 287
all 288
all 289
imp 160 95
all 291
all 292
= 115 5
imp 294 76
all 295
imp 296 76
+ 237 1
= 298 114
imp 299 76
all 300
imp 301 76
= 5 17
imp 302 303
= 5 155
imp 119 305
imp 306 76
imp 304 307
imp 308 76
= 298 5
imp 310 76
all 311
imp 312 76
imp 313 160
imp 160 313
imp 315 76
imp 314 316
imp 317 76
imp 309 318
imp 297 319
all 320
all 321
all 322
all 323
imp 302 305
= 17 99
= 5 0
imp 326 327
s 114
+ 329 1
= 330 99
imp 331 76
all 332
imp 333 76
imp 334 303
imp 335 76
imp 328 336
imp 337 76
imp 338 76
imp 325 339
imp 340 76
= 1 155
imp 302 342
imp 326 178
= 1 17
imp 334 345
imp 346 76
imp 344 347
imp 348 76
imp 349 76
imp 343 350
imp 351 76
imp 352 91
imp 341 353
all 354
all 355
all 356
all 357
= 7 99
imp 359 76
all 360
imp 361 76
= 6 180
imp 362 363
= 6 0
imp 345 365
= 6 1
imp 313 367
imp 368 76
imp 366 369
imp 370 76
imp 371 76
imp 364 372
imp 373 76
imp 224 374
all 375
all 376
all 377
imp 302 345
imp 119 342
imp 380 76
imp 379 381
imp 382 76
= 156 114
imp 384 76
all 385
imp 386 76
imp 387 218
= 115 17
imp 389 76
all 390
imp 391 76
imp 392 220
imp 393 76
imp 388 394
imp 395 76
imp 396 37
imp 383 397
all 398
all 399
all 400
all 401
imp 383 91
imp 309 403
all 404
all 405
all 406
all 407
= 25 99
imp 409 76
all 410
imp 411 76
= 8 99
imp 413 76
all 414
imp 415 76
v n7
= 330 417
imp 418 76
all 419
imp 420 76
v n8
* 329 422
s 423
= 298 424
imp 425 76
all 426
imp 427 76
v n9
* 1 424
+ 430 99
= 429 431
imp 432 76
all 433
imp 434 76
imp 435 76
imp 428 436
imp 437 76
v n6
= 330 439
imp 440 76
all 441
imp 442 76
= 5 99
imp 443 444
+ 439 1
= 446 114
imp 447 76
all 448
imp 449 76
= 5 237
imp 450 451
imp 452 76
imp 445 453
imp 454 76
v n10
* 155 456
s 457
= 7 458
imp 459 76
all 460
imp 461 76
v n11
* 1 458
+ 464 5
= 463 465
imp 466 76
all 467
imp 468 76
imp 469 76
imp 462 470
imp 471 76
v n5
= 298 473
imp 474 76
all 475
imp 476 76
imp 477 345
+ 473 1
= 479 99
imp 480 76
all 481
imp 482 76
imp 483 342
imp 484 76
imp 478 485
imp 486 76
imp 472 487
imp 455 488
imp 438 489
imp 421 490
all 491
all 492
all 493
all 494
s 473
= 156 496
imp 497 76
all 498
imp 499 76
* 155 422
s 501
= 7 502
imp 503 76
all 504
imp 505 76
* 1 502
+ 507 5
= 429 508
imp 509 76
all 510
imp 511 76
imp 512 76
imp 506 513
imp 514 76
= 7 496
imp 516 76
all 517
imp 518 76
imp 515 519
imp 500 520
all 521
all 522
s 439
= 298 524
imp 525 76
all 526
imp 527 76
= 156 524
imp 529 76
all 530
imp 531 76
* 237 429
s 533
= 7 534
imp 535 76
all 536
imp 537 76
* 1 534
+ 539 5
= 456 540
imp 541 76
all 542
imp 543 76
imp 544 76
imp 538 545
imp 546 76
* 155 429
s 548
= 7 549
imp 550 76
all 551
imp 552 76
* 1 549
+ 554 5
= 456 555
imp 556 76
all 557
imp 558 76
imp 559 76
imp 553 560
imp 561 76
imp 562 37
imp 547 563
imp 532 564
imp 528 565
all 566
all 567
all 568
imp 569 76
imp 523 570
imp 571 76
= 156 473
imp 573 76
all 574
imp 575 76
* 155 439
s 577
= 7 578
imp 579 76
all 580
imp 581 76
* 1 578
+ 583 5
= 417 584
imp 585 76
all 586
imp 587 76
imp 588 76
imp 582 589
imp 590 76
= 7 473
imp 592 76
all 593
imp 594 76
imp 591 595
imp 576 596
all 597
all 598
= 298 439
imp 600 76
all 601
imp 602 76
= 156 439
imp 604 76
all 605
imp 606 76
* 237 417
s 608
= 7 609
imp 610 76
all 611
imp 612 76
* 1 609
+ 614 5
= 422 615
imp 616 76
all 617
imp 618 76
imp 619 76
imp 613 620
imp 621 76
* 155 417
s 623
= 7 624
imp 625 76
all 626
imp 627 76
* 1 624
+ 629 5
= 422 630
imp 631 76
all 632
imp 633 76
imp 634 76
imp 628 635
imp 636 76
imp 637 37
imp 622 638
imp 607 639
imp 603 640
all 641
all 642
all 643
imp 644 76
imp 599 645
imp 646 76
imp 572 647
imp 495 648
imp 416 649
imp 412 650
all 651
all 652
all 653
all 654
all 655
all 656
all 657
= 231 5
imp 659 76
all 660
imp 661 76
imp 662 184
all 663
imp 218 76
imp 362 91
imp 108 181
imp 667 76
imp 666 668
imp 669 76
imp 670 76
all 671
imp 672 76
imp 665 673
all 674
all 675
= 330 496
imp 677 76
all 678
imp 679 76
* 329 5
+ 681 99
= 682 473
* 329 1
+ 684 17
= 685 473
imp 686 191
imp 683 687
imp 680 688
all 689
all 690
all 691
all 692
all 693
all 694
= 156 237
imp 696 76
all 697
imp 698 76
+ 242 17
= 700 114
imp 701 76
all 702
imp 703 76
imp 704 76
imp 699 705
imp 706 76
= 243 114
imp 708 76
all 709
imp 710 76
imp 711 76
imp 241 712
imp 713 76
imp 714 91
imp 707 715
all 716
all 717
all 718
all 719
imp 279 270
all 721
all 722
all 723
all 724
* 237 114
s 726
= 156 727
imp 728 76
all 729
imp 730 76
* 1 727
+ 732 17
= 473 733
imp 734 76
all 735
imp 736 76
imp 737 76
imp 731 738
imp 739 76
= 7 727
imp 741 76
all 742
imp 743 76
+ 732 5
= 473 745
imp 746 76
all 747
imp 748 76
imp 749 76
imp 744 750
imp 751 76
imp 752 91
imp 740 753
all 754
all 755
all 756
all 757
all 758
imp 345 76
imp 224 760
all 761
all 762
all 763
imp 495 76
imp 591 765
imp 766 76
imp 647 572
imp 767 768
imp 416 769
imp 412 770
all 771
all 772
all 773
all 774
all 775
all 776
all 777
hyp
= 100 114
imp 780 76
all 781
imp 782 76
= 8 114
imp 784 76
all 785
imp 786 76
= 330 422
imp 788 76
all 789
imp 790 76
* 329 429
s 792
= 298 793
imp 794 76
all 795
imp 796 76
* 1 793
+ 798 99
= 456 799
imp 800 76
all 801
imp 802 76
imp 803 76
imp 797 804
imp 805 76
imp 421 444
+ 417 1
= 808 114
imp 809 76
all 810
imp 811 76
imp 812 451
imp 813 76
imp 807 814
imp 815 76
* 155 463
s 817
= 7 818
imp 819 76
all 820
imp 821 76
v n12
* 1 818
+ 824 5
= 823 825
imp 826 76
all 827
imp 828 76
imp 829 76
imp 822 830
imp 831 76
imp 832 487
imp 816 833
imp 806 834
imp 791 835
all 836
all 837
all 838
all 839
= 7 524
imp 841 76
all 842
imp 843 76
imp 562 844
imp 532 845
all 846
all 847
s 417
= 298 849
imp 850 76
all 851
imp 852 76
= 156 849
imp 854 76
all 855
imp 856 76
* 237 456
s 858
= 7 859
imp 860 76
all 861
imp 862 76
* 1 859
+ 864 5
= 463 865
imp 866 76
all 867
imp 868 76
imp 869 76
imp 863 870
imp 871 76
imp 472 37
imp 872 873
imp 857 874
imp 853 875
all 876
all 877
all 878
imp 879 76
imp 848 880
imp 881 76
= 7 439
imp 883 76
all 884
imp 885 76
imp 637 886
imp 607 887
all 888
all 889
= 298 417
imp 891 76
all 892
imp 893 76
= 156 417
imp 895 76
all 896
imp 897 76
* 237 422
s 899
= 7 900
imp 901 76
all 902
imp 903 76
* 1 900
+ 905 5
= 429 906
imp 907 76
all 908
imp 909 76
imp 910 76
imp 904 911
imp 912 76
imp 515 37
imp 913 914
imp 898 915
imp 894 916
all 917
all 918
all 919
imp 920 76
imp 890 921
imp 922 76
imp 882 923
imp 840 924
imp 787 925
imp 783 926
= 25 473
imp 928 76
all 929
imp 930 76
= 8 473
imp 932 76
all 933
imp 934 76
= 330 429
imp 936 76
all 937
imp 938 76
* 329 456
s 940
= 298 941
imp 942 76
all 943
imp 944 76
* 1 941
+ 946 99
= 463 947
imp 948 76
all 949
imp 950 76
imp 951 76
imp 945 952
imp 953 76
* 155 823
s 955
= 7 956
imp 957 76
all 958
imp 959 76
v n13
* 1 956
+ 962 5
= 961 963
imp 964 76
all 965
imp 966 76
imp 967 76
imp 960 968
imp 969 76
imp 970 487
imp 455 971
imp 954 972
imp 939 973
all 974
all 975
all 976
all 977
= 7 849
imp 979 76
all 980
imp 981 76
imp 472 982
imp 857 983
all 984
all 985
s 422
= 298 987
imp 988 76
all 989
imp 990 76
= 156 987
imp 992 76
all 993
imp 994 76
* 237 463
s 996
= 7 997
imp 998 76
all 999
imp 1000 76
* 1 997
+ 1002 5
= 823 1003
imp 1004 76
all 1005
imp 1006 76
imp 1007 76
imp 1001 1008
imp 1009 76
imp 832 37
imp 1010 1011
imp 995 1012
imp 991 1013
all 1014
all 1015
all 1016
imp 1017 76
imp 986 1018
imp 1019 76
= 7 417
imp 1021 76
all 1022
imp 1023 76
imp 515 1024
imp 898 1025
all 1026
all 1027
= 298 422
imp 1029 76
all 1030
imp 1031 76
= 156 422
imp 1033 76
all 1034
imp 1035 76
imp 1036 564
imp 1032 1037
all 1038
all 1039
all 1040
imp 1041 76
imp 1028 1042
imp 1043 76
imp 1020 1044
imp 978 1045
imp 935 1046
imp 931 1047
all 1048
* 329 463
s 1050
= 298 1051
imp 1052 76
all 1053
imp 1054 76
* 1 1051
+ 1056 99
= 823 1057
imp 1058 76
all 1059
imp 1060 76
imp 1061 76
imp 1055 1062
imp 1063 76
* 155 961
s 1065
= 7 1066
imp 1067 76
all 1068
imp 1069 76
v n14
* 1 1066
+ 1072 5
= 1071 1073
imp 1074 76
all 1075
imp 1076 76
imp 1077 76
imp 1070 1078
imp 1079 76
imp 1080 487
imp 455 1081
imp 1064 1082
imp 421 1083
all 1084
all 1085
all 1086
all 1087
imp 832 519
imp 500 1089
all 1090
all 1091
* 237 823
s 1093
= 7 1094
imp 1095 76
all 1096
imp 1097 76
* 1 1094
+ 1099 5
= 961 1100
imp 1101 76
all 1102
imp 1103 76
imp 1104 76
imp 1098 1105
imp 1106 76
imp 970 37
imp 1107 1108
imp 532 1109
imp 528 1110
all 1111
all 1112
all 1113
imp 1114 76
imp 1092 1115
imp 1116 76
imp 562 595
imp 576 1118
all 1119
all 1120
imp 607 874
imp 603 1122
all 1123
all 1124
all 1125
imp 1126 76
imp 1121 1127
imp 1128 76
imp 1117 1129
imp 1088 1130
imp 416 1131
imp 412 1132
all 1133
all 1134
= 961 431
imp 1136 76
all 1137
imp 1138 76
imp 1139 76
imp 428 1140
imp 1141 76
* 155 1071
s 1143
= 7 1144
imp 1145 76
all 1146
imp 1147 76
v n15
* 1 1144
+ 1150 5
= 1149 1151
imp 1152 76
all 1153
imp 1154 76
imp 1155 76
imp 1148 1156
imp 1157 76
imp 1158 487
imp 455 1159
imp 1142 1160
imp 421 1161
all 1162
all 1163
all 1164
all 1165
imp 970 519
imp 500 1167
all 1168
all 1169
* 237 961
s 1171
= 7 1172
imp 1173 76
all 1174
imp 1175 76
* 1 1172
+ 1177 5
= 1071 1178
imp 1179 76
all 1180
imp 1181 76
imp 1182 76
imp 1176 1183
imp 1184 76
imp 1080 37
imp 1185 1186
imp 532 1187
imp 528 1188
all 1189
all 1190
all 1191
imp 1192 76
imp 1170 1193
imp 1194 76
= 463 584
imp 1196 76
all 1197
imp 1198 76
imp 1199 76
imp 582 1200
imp 1201 76
imp 1202 595
imp 576 1203
all 1204
all 1205
= 823 615
imp 1207 76
all 1208
imp 1209 76
imp 1210 76
imp 613 1211
imp 1212 76
= 823 630
imp 1214 76
all 1215
imp 1216 76
imp 1217 76
imp 628 1218
imp 1219 76
imp 1220 37
imp 1213 1221
imp 607 1222
imp 603 1223
all 1224
all 1225
all 1226
imp 1227 76
imp 1206 1228
imp 1229 76
imp 1195 1230
imp 1166 1231
imp 416 1232
imp 412 1233
all 1234
all 1235
all 1236
* 155 1149
s 1238
= 7 1239
imp 1240 76
all 1241
imp 1242 76
v n16
* 1 1239
+ 1245 5
= 1244 1246
imp 1247 76
all 1248
imp 1249 76
imp 1250 76
imp 1243 1251
imp 1252 76
imp 1253 487
imp 455 1254
imp 438 1255
imp 421 1256
all 1257
all 1258
all 1259
all 1260
imp 1080 519
imp 500 1262
all 1263
all 1264
* 237 1071
s 1266
= 7 1267
imp 1268 76
all 1269
imp 1270 76
* 1 1267
+ 1272 5
= 1149 1273
imp 1274 76
all 1275
imp 1276 76
imp 1277 76
imp 1271 1278
imp 1279 76
imp 1158 37
imp 1280 1281
imp 532 1282
imp 528 1283
all 1284
all 1285
all 1286
imp 1287 76
imp 1265 1288
imp 1289 76
imp 1290 647
imp 1261 1291
imp 416 1292
imp 412 1293
all 1294
all 1295
all 1296
all 1297
v n17
= 1299 465
imp 1300 76
all 1301
imp 1302 76
imp 1303 76
imp 462 1304
imp 1305 76
imp 1306 487
imp 455 1307
imp 438 1308
imp 421 1309
all 1310
all 1311
all 1312
all 1313
= 1149 508
imp 1315 76
all 1316
imp 1317 76
imp 1318 76
imp 506 1319
imp 1320 76
imp 1321 519
imp 500 1322
all 1323
all 1324
= 1244 540
imp 1326 76
all 1327
imp 1328 76
imp 1329 76
imp 538 1330
imp 1331 76
= 1244 555
imp 1333 76
all 1334
imp 1335 76
imp 1336 76
imp 553 1337
imp 1338 76
imp 1339 37
imp 1332 1340
imp 532 1341
imp 528 1342
all 1343
all 1344
all 1345
imp 1346 76
imp 1325 1347
imp 1348 76
imp 1349 647
imp 1314 1350
imp 416 1351
imp 412 1352
all 1353
all 1354
all 1355
all 1356
all 1357
spec 657 439 779
spec 1358 473 1359
spec 1298 114 1360
spec 1237 99 1361
spec 1135 17 1362
spec 1049 5 1363
spec 927 1 1364
mp 412 1365 779
mp 416 1366 779
mp 495 779 779
intro 1368
intro 1369
mp 766 779 1370
intro 1371
dne 1372
mp 495 1367 1373
mp 572 1374 779
intro 1375
mp 648 779 1376
imp 840 76
imp 622 1378
imp 1379 76
imp 923 882
imp 1380 1381
imp 787 1382
imp 783 1383
imp 978 76
imp 515 1385
imp 1386 76
imp 1044 1020
imp 1387 1388
imp 935 1389
imp 931 1390
all 1391
imp 1088 76
imp 562 1393
imp 1394 76
imp 1129 1117
imp 1395 1396
imp 416 1397
imp 412 1398
all 1399
all 1400
imp 1166 76
imp 472 1402
imp 1403 76
imp 1230 1195
imp 1404 1405
imp 416 1406
imp 412 1407
all 1408
all 1409
all 1410
imp 1261 76
imp 832 1412
imp 1413 76
imp 647 1290
imp 1414 1415
imp 416 1416
imp 412 1417
all 1418
all 1419
all 1420
all 1421
= 961 584
imp 1423 76
all 1424
imp 1425 76
imp 1426 76
imp 582 1427
imp 1428 76
imp 1314 76
imp 1429 1430
imp 1431 76
imp 647 1349
imp 1432 1433
imp 416 1434
imp 412 1435
all 1436
all 1437
all 1438
all 1439
all 1440
spec 777 439 779
spec 1441 473 1442
spec 1422 114 1443
spec 1411 99 1444
spec 1401 17 1445
spec 1392 5 1446
spec 1384 1 1447
mp 412 1448 779
mp 416 1449 779
mp 767 1450 779
mp 647 1451 779
intro 1452
mp 768 1377 1453
intro 1454
intro 1455
intro 1456
intro 1457
gen 1458
gen 1459
gen 1460
gen 1461
gen 1462
gen 1463
gen 1464
intro 1465
imp 444 76
= 17 1
imp 595 1468
= 479 5
imp 1470 76
all 1471
imp 1472 76
= 17 180
imp 1473 1474
imp 1475 76
imp 1469 1476
imp 1477 76
imp 1478 76
all 1479
= 1 114
imp 1481 76
imp 886 91
= 446 5
imp 1484 76
all 1485
imp 1486 76
imp 1487 181
imp 1488 76
imp 1483 1489
imp 1490 76
imp 1491 76
all 1492
imp 1493 76
imp 1482 1494
spec 675 99 779
spec 1495 5 1496
mp 1467 1497 779
imp 515 76
all 1499
imp 562 76
all 1501
imp 1502 76
= 463 272
imp 1504 76
all 1505
imp 1506 76
imp 1507 76
imp 261 1508
imp 1509 76
imp 1510 76
all 1511
imp 1512 76
all 1513
spec 289 417 779
spec 1514 439 1515
spec 1503 1 1516
imp 1024 853
imp 853 1024
imp 1519 76
imp 1518 1520
= 479 417
imp 1522 76
all 1523
imp 1524 76
= 99 5
imp 607 1526
= 446 17
imp 1528 76
all 1529
imp 1530 76
= 99 6
imp 1531 1532
imp 1533 76
imp 1527 1534
imp 1535 76
= 330 6
imp 1537 76
all 1538
imp 1539 76
imp 173 1540
imp 1540 173
imp 1542 76
imp 1541 1543
imp 1544 76
imp 1536 1545
imp 1487 1546
= 808 5
imp 1548 76
all 1549
imp 1550 76
imp 894 303
= 808 99
imp 1553 76
all 1554
imp 1555 76
imp 1556 305
imp 1557 76
imp 1552 1558
imp 1559 76
imp 1560 318
imp 1551 1561
all 1562
+ 422 1
= 1564 5
imp 1565 76
all 1566
imp 1567 76
imp 1032 303
= 1564 99
imp 1570 76
all 1571
imp 1572 76
imp 1573 305
imp 1574 76
imp 1569 1575
imp 1576 76
imp 1577 318
imp 1568 1578
all 1579
all 1580
spec 323 114 779
spec 1581 1 1582
spec 1563 17 1583
spec 1547 439 1584
mp 1525 1585 779
= 156 534
imp 1587 76
all 1588
imp 1589 76
+ 539 17
= 456 1591
imp 1592 76
all 1593
imp 1594 76
imp 1595 76
imp 1590 1596
imp 1597 76
= 114 17
imp 894 1599
= 114 155
imp 1556 1601
imp 1602 76
imp 1600 1603
imp 1604 76
* 496 463
s 1606
= 7 1607
imp 1608 76
all 1609
imp 1610 76
* 1 1607
+ 1612 5
= 823 1613
imp 1614 76
all 1615
imp 1616 76
imp 1617 76
imp 1611 1618
imp 1619 76
imp 607 218
imp 1531 220
imp 1622 76
imp 1621 1623
imp 1624 76
imp 1620 1625
imp 1605 1626
imp 1598 1627
imp 1032 1628
imp 791 444
= 1564 114
imp 1631 76
all 1632
imp 1633 76
imp 1634 451
imp 1635 76
imp 1630 1636
imp 1637 76
imp 894 345
imp 1556 342
imp 1640 76
imp 1639 1641
imp 1642 76
imp 970 1643
imp 1638 1644
imp 954 1645
imp 939 1646
all 1647
+ 496 1
= 1649 456
imp 1650 76
all 1651
imp 1652 76
= 298 1607
imp 1654 76
all 1655
imp 1656 76
+ 1612 99
= 823 1658
imp 1659 76
all 1660
imp 1661 76
imp 1662 76
imp 1657 1663
imp 1664 76
= 1649 429
imp 1666 76
all 1667
imp 1668 76
= 5 114
imp 1669 1670
+ 429 1
= 1672 473
imp 1673 76
all 1674
imp 1675 76
= 5 329
imp 1676 1677
imp 1678 76
imp 1671 1679
imp 1680 76
imp 1032 345
imp 1573 342
imp 1683 76
imp 1682 1684
imp 1685 76
imp 1080 1686
imp 1681 1687
imp 1665 1688
imp 1653 1689
all 1690
all 1691
= 330 463
imp 1693 76
all 1694
imp 1695 76
* 329 823
s 1697
= 298 1698
imp 1699 76
all 1700
imp 1701 76
* 1 1698
+ 1703 99
= 961 1704
imp 1705 76
all 1706
imp 1707 76
imp 1708 76
imp 1702 1709
imp 1710 76
= 330 456
imp 1712 76
all 1713
imp 1714 76
imp 1715 444
+ 456 1
= 1717 114
imp 1718 76
all 1719
imp 1720 76
imp 1721 451
imp 1722 76
imp 1716 1723
imp 1724 76
= 298 429
imp 1726 76
all 1727
imp 1728 76
imp 1729 345
= 1672 99
imp 1731 76
all 1732
imp 1733 76
imp 1734 342
imp 1735 76
imp 1730 1736
imp 1737 76
imp 1158 1738
imp 1725 1739
imp 1711 1740
imp 1696 1741
all 1742
all 1743
all 1744
spec 1745 5 779
spec 1692 1 1746
spec 1648 99 1747
spec 1629 17 1748
mp 898 1749 779
mp 515 1750 779
mp 1536 1751 779
mp 954 1752 779
mp 1478 1586 1753
mp 1518 779 779
intro 1755
intro 1756
mp 1521 1754 1757
intro 1758
dne 1759
= 7 422
imp 1761 76
all 1762
imp 1763 76
imp 547 1764
imp 1032 1765
= 156 429
imp 1767 76
all 1768
imp 1769 76
= 7 429
imp 1771 76
all 1772
imp 1773 76
imp 472 1774
imp 1770 1775
all 1776
spec 1777 5 779
spec 1766 1 1778
mp 898 1779 779
mp 515 1780 779
mp 1024 1760 1781
mp 853 779 1782
intro 1783
gen 1784
mp 1500 1517 1785
intro 1786
dne 1787
intro 1788
imp 886 528
imp 528 886
imp 1791 76
imp 1790 1792
= 479 439
imp 1794 76
all 1795
imp 1796 76
spec 1547 473 1584
mp 1797 1798 779
mp 1478 1799 779
mp 1791 779 779
intro 1801
intro 1802
mp 1793 1800 1803
intro 1804
dne 1805
mp 528 1806 779
mp 886 1789 1807
mp 532 779 1808
intro 1809
gen 1810
mp 1480 1498 1811
intro 1812
dne 1813
mp 519 779 1814
intro 1815
= 7 424
imp 1817 76
all 1818
imp 1819 76
+ 430 5
= 429 1821
imp 1822 76
all 1823
imp 1824 76
imp 1825 76
imp 1820 1826
imp 1827 76
* 496 429
s 1829
= 156 1830
imp 1831 76
all 1832
imp 1833 76
* 1 1830
+ 1835 17
= 456 1836
imp 1837 76
all 1838
imp 1839 76
imp 1840 76
imp 1834 1841
imp 1842 76
= 7 1830
imp 1844 76
all 1845
imp 1846 76
+ 1835 5
= 456 1848
imp 1849 76
all 1850
imp 1851 76
imp 1852 76
imp 1847 1853
imp 1854 76
imp 1855 91
imp 1843 1856
* 524 456
s 1858
= 156 1859
imp 1860 76
all 1861
imp 1862 76
* 1 1859
+ 1864 17
= 463 1865
imp 1866 76
all 1867
imp 1868 76
imp 1869 76
imp 1863 1870
imp 1871 76
= 7 1859
imp 1873 76
all 1874
imp 1875 76
+ 1864 5
= 463 1877
imp 1878 76
all 1879
imp 1880 76
imp 1881 76
imp 1876 1882
imp 1883 76
imp 1884 91
imp 1872 1885
all 1886
= 156 997
imp 1888 76
all 1889
imp 1890 76
+ 1002 17
= 823 1892
imp 1893 76
all 1894
imp 1895 76
imp 1896 76
imp 1891 1897
imp 1898 76
imp 1010 91
imp 1899 1900
all 1901
all 1902
= 961 733
imp 1904 76
all 1905
imp 1906 76
imp 1907 76
imp 731 1908
imp 1909 76
= 961 745
imp 1911 76
all 1912
imp 1913 76
imp 1914 76
imp 744 1915
imp 1916 76
imp 1917 91
imp 1910 1918
all 1919
all 1920
all 1921
spec 758 422 779
spec 1922 417 1923
spec 1903 99 1924
spec 1887 1 1925
spec 1857 17 1926
* 6 429
s 1928
= 156 1929
imp 1930 76
all 1931
imp 1932 76
* 1 1929
+ 1934 17
= 456 1935
imp 1936 76
all 1937
imp 1938 76
imp 1939 76
imp 1933 1940
imp 1941 76
subst 1942 5 99 779 779
mp 1828 1927 1943
mp 438 1944 779
refl 1
law 1946
subst 218 1 17 1945 1947
= 100 473
imp 1949 76
all 1950
imp 1951 76
imp 297 1540
spec 162 17 779
spec 1953 114 1954
mp 1952 1955 779
subst 844 17 1 1948 1956
mp 519 779 1957
intro 1958
mp 1467 1816 1959
intro 1960
dne 1961
intro 1962
intro 1963
gen 1964
gen 1965
mp 523 779 1966
= 17 114
imp 1968 76
imp 1670 76
= 99 1
imp 886 1971
= 99 180
imp 1487 1973
imp 1974 76
imp 1972 1975
imp 1976 76
imp 1977 76
all 1978
= 1 473
imp 1980 76
imp 1024 91
imp 1551 181
imp 1983 76
imp 1982 1984
imp 1985 76
imp 1986 76
all 1987
imp 1988 76
imp 1981 1989
spec 675 114 779
spec 1990 17 1991
mp 1969 1992 779
= 99 17
imp 1024 1971
imp 1551 1973
imp 1996 76
imp 1995 1997
imp 1998 76
imp 1999 76
all 2000
= 17 473
imp 2002 76
= 1 439
imp 2004 76
imp 1764 91
imp 1568 181
imp 2007 76
imp 2006 2008
imp 2009 76
imp 2010 76
all 2011
imp 2012 76
imp 2005 2013
spec 675 473 779
spec 2014 17 2015
mp 2003 2016 779
= 114 99
imp 872 76
all 2019
imp 832 76
all 2021
imp 2022 76
= 961 272
imp 2024 76
all 2025
imp 2026 76
imp 2027 76
imp 261 2028
imp 2029 76
imp 2030 76
all 2031
imp 2032 76
all 2033
spec 289 429 779
spec 2034 422 2035
spec 2023 5 2036
= 473 114
imp 1010 76
all 2039
imp 970 76
all 2041
imp 2042 76
= 1071 272
imp 2044 76
all 2045
imp 2046 76
imp 2047 76
imp 261 2048
imp 2049 76
imp 2050 76
all 2051
imp 2052 76
all 2053
spec 289 456 779
spec 2054 429 2055
spec 2043 5 2056
= 439 473
= 473 99
imp 939 2059
= 1672 114
imp 2061 76
all 2062
imp 2063 76
= 473 237
imp 2064 2065
imp 2066 76
imp 2060 2067
imp 2068 76
= 439 99
imp 939 2070
= 439 237
imp 2064 2072
imp 2073 76
imp 2071 2074
imp 2075 76
= 417 114
imp 1653 2077
= 1717 473
imp 2079 76
all 2080
imp 2081 76
= 417 329
imp 2082 2083
imp 2084 76
imp 2078 2085
imp 2086 76
imp 1653 1481
= 1 329
imp 2082 2089
imp 2090 76
imp 2088 2091
imp 2092 76
= 417 1
imp 2093 2094
imp 2087 2095
+ 524 1
= 2097 463
imp 2098 76
all 2099
imp 2100 76
= 5 473
imp 2101 2102
+ 463 1
= 2104 439
imp 2105 76
all 2106
imp 2107 76
= 5 496
imp 2108 2109
imp 2110 76
imp 2103 2111
imp 2112 76
imp 2101 1980
= 1 496
imp 2108 2115
imp 2116 76
imp 2114 2117
imp 2118 76
imp 2119 91
imp 2113 2120
all 2121
= 298 823
imp 2123 76
all 2124
imp 2125 76
imp 2126 303
+ 823 1
= 2128 99
imp 2129 76
all 2130
imp 2131 76
imp 2132 305
imp 2133 76
imp 2127 2134
imp 2135 76
imp 2126 345
imp 2132 342
imp 2138 76
imp 2137 2139
imp 2140 76
imp 2141 91
imp 2136 2142
all 2143
all 2144
spec 407 422 779
spec 2145 99 2146
spec 2122 439 2147
spec 2096 473 2148
mp 2076 2149 779
= 7 456
imp 2151 76
all 2152
imp 2153 76
= 439 1
imp 2154 2155
= 1717 5
imp 2157 76
all 2158
imp 2159 76
= 439 180
imp 2160 2161
imp 2162 76
imp 2156 2163
imp 2164 76
= 156 1051
imp 2166 76
all 2167
imp 2168 76
+ 1056 17
= 823 2170
imp 2171 76
all 2172
imp 2173 76
imp 2174 76
imp 2169 2175
imp 2176 76
= 298 456
imp 2178 76
all 2179
imp 2180 76
= 1649 463
imp 2182 76
all 2183
imp 2184 76
* 496 823
s 2186
= 7 2187
imp 2188 76
all 2189
imp 2190 76
* 1 2187
+ 2192 5
= 961 2193
imp 2194 76
all 2195
imp 2196 76
imp 2197 76
imp 2191 2198
imp 2199 76
= 7 1698
imp 2201 76
all 2202
imp 2203 76
+ 1703 5
= 961 2205
imp 2206 76
all 2207
imp 2208 76
imp 2209 76
imp 2204 2210
imp 2211 76
imp 2212 2018
imp 2200 2213
imp 1696 2214
imp 2185 2215
= 2097 823
imp 2217 76
all 2218
imp 2219 76
= 156 823
imp 2221 76
all 2222
imp 2223 76
* 524 961
s 2225
= 7 2226
imp 2227 76
all 2228
imp 2229 76
* 1 2226
+ 2231 5
= 1071 2232
imp 2233 76
all 2234
imp 2235 76
imp 2236 76
imp 2230 2237
imp 2238 76
= 473 5
imp 1080 2240
imp 2239 2241
imp 2224 2242
imp 2220 2243
all 2244
= 298 961
imp 2246 76
all 2247
imp 2248 76
= 156 961
imp 2250 76
all 2251
imp 2252 76
imp 2253 1282
imp 2249 2254
all 2255
all 2256
spec 2257 99 779
spec 2245 17 2258
spec 2216 5 2259
mp 1715 2260 779
mp 2181 2261 779
mp 2177 2262 779
= 114 1
imp 1764 2264
= 114 180
imp 1568 2266
imp 2267 76
imp 2265 2268
imp 2269 76
= 114 5
imp 1036 2271
= 1564 17
imp 2273 76
all 2274
imp 2275 76
= 114 6
imp 2276 2277
imp 2278 76
imp 2272 2279
imp 2280 76
imp 1770 218
= 1672 17
imp 2283 76
all 2284
imp 2285 76
imp 2286 220
imp 2287 76
imp 2282 2288
imp 2289 76
imp 2290 37
imp 1738 2291
= 1 99
imp 1715 2293
= 1 237
imp 1721 2295
imp 2296 76
imp 2294 2297
imp 2298 76
= 156 456
imp 2300 76
all 2301
imp 2302 76
imp 2303 218
= 1717 17
imp 2305 76
all 2306
imp 2307 76
imp 2308 220
imp 2309 76
imp 2304 2310
imp 2311 76
imp 2312 1526
imp 2299 2313
all 2314
= 298 463
imp 2316 76
all 2317
imp 2318 76
imp 2319 345
= 2104 99
imp 2321 76
all 2322
imp 2323 76
imp 2324 342
imp 2325 76
imp 2320 2326
imp 2327 76
= 156 463
imp 2329 76
all 2330
imp 2331 76
imp 2332 218
= 2104 17
imp 2334 76
all 2335
imp 2336 76
imp 2337 220
imp 2338 76
imp 2333 2339
imp 2340 76
imp 2341 37
imp 2328 2342
all 2343
all 2344
spec 401 417 779
spec 2345 5 2346
spec 2315 1 2347
spec 2292 114 2348
* 849 961
s 2350
= 1649 2351
imp 2352 76
all 2353
imp 2354 76
* 1 2351
+ 2356 473
= 1071 2357
imp 2358 76
all 2359
imp 2360 76
imp 2361 76
imp 2355 2362
imp 2363 76
= 298 2187
imp 2365 76
all 2366
imp 2367 76
+ 2192 99
= 961 2369
imp 2370 76
all 2371
imp 2372 76
imp 2373 76
imp 2368 2374
imp 2375 76
* 987 1071
s 2377
= 7 2378
imp 2379 76
all 2380
imp 2381 76
* 1 2378
+ 2383 5
= 1149 2384
imp 2385 76
all 2386
imp 2387 76
imp 2388 76
imp 2382 2389
imp 2390 76
imp 2391 1738
imp 2087 2392
imp 2376 2393
imp 2185 2394
= 330 2226
imp 2396 76
all 2397
imp 2398 76
+ 2231 114
= 1071 2400
imp 2401 76
all 2402
imp 2403 76
imp 2404 76
imp 2399 2405
imp 2406 76
imp 1253 2299
imp 2113 2408
imp 2407 2409
imp 2220 2410
all 2411
+ 849 1
= 2413 961
imp 2414 76
all 2415
imp 2416 76
* 849 1071
s 2418
= 298 2419
imp 2420 76
all 2421
imp 2422 76
* 1 2419
+ 2424 99
= 1149 2425
imp 2426 76
all 2427
imp 2428 76
imp 2429 76
imp 2423 2430
imp 2431 76
= 2413 823
imp 2433 76
all 2434
imp 2435 76
= 5 439
imp 2436 2437
= 2128 417
imp 2439 76
all 2440
imp 2441 76
= 5 524
imp 2442 2443
imp 2444 76
imp 2438 2445
imp 2446 76
* 155 1244
s 2448
= 7 2449
imp 2450 76
all 2451
imp 2452 76
* 1 2449
+ 2454 5
= 1299 2455
imp 2456 76
all 2457
imp 2458 76
imp 2459 76
imp 2453 2460
imp 2461 76
imp 2462 2328
imp 2447 2463
imp 2432 2464
imp 2417 2465
all 2466
all 2467
= 330 1071
imp 2469 76
all 2470
imp 2471 76
* 329 1149
s 2473
= 298 2474
imp 2475 76
all 2476
imp 2477 76
* 1 2474
+ 2479 99
= 1244 2480
imp 2481 76
all 2482
imp 2483 76
imp 2484 76
imp 2478 2485
imp 2486 76
= 330 961
imp 2488 76
all 2489
imp 2490 76
imp 2491 444
+ 961 1
= 2493 114
imp 2494 76
all 2495
imp 2496 76
imp 2497 451
imp 2498 76
imp 2492 2499
imp 2500 76
* 155 1299
s 2502
= 7 2503
imp 2504 76
all 2505
imp 2506 76
v n18
* 1 2503
+ 2509 5
= 2508 2510
imp 2511 76
all 2512
imp 2513 76
imp 2514 76
imp 2507 2515
imp 2516 76
imp 2517 2141
imp 2501 2518
imp 2487 2519
imp 2472 2520
all 2521
all 2522
all 2523
spec 2524 99 779
spec 2468 5 2525
spec 2412 439 2526
spec 2395 114 2527
mp 1715 2528 779
mp 2177 2529 779
mp 2076 2530 779
mp 2364 2531 779
mp 2281 2349 2532
= 1649 2226
imp 2534 76
all 2535
imp 2536 76
+ 2231 473
= 1071 2538
imp 2539 76
all 2540
imp 2541 76
imp 2542 76
imp 2537 2543
imp 2544 76
= 473 17
imp 1729 2546
= 473 155
imp 1734 2548
imp 2549 76
imp 2547 2550
imp 2551 76
= 156 1698
imp 2553 76
all 2554
imp 2555 76
+ 1703 17
= 961 2557
imp 2558 76
all 2559
imp 2560 76
imp 2561 76
imp 2556 2562
imp 2563 76
imp 1715 2070
imp 1721 2072
imp 2566 76
imp 2565 2567
imp 2568 76
= 7 2419
imp 2570 76
all 2571
imp 2572 76
+ 2424 5
= 1149 2574
imp 2575 76
all 2576
imp 2577 76
imp 2578 76
imp 2573 2579
imp 2580 76
imp 2581 2290
imp 2569 2582
imp 2564 2583
imp 1696 2584
= 1649 823
imp 2586 76
all 2587
imp 2588 76
* 496 961
s 2590
= 298 2591
imp 2592 76
all 2593
imp 2594 76
* 1 2591
+ 2596 99
= 1071 2597
imp 2598 76
all 2599
imp 2600 76
imp 2601 76
imp 2595 2602
imp 2603 76
imp 2185 1670
= 2104 473
imp 2606 76
all 2607
imp 2608 76
imp 2609 1677
imp 2610 76
imp 2605 2611
imp 2612 76
imp 2181 345
= 1717 99
imp 2615 76
all 2616
imp 2617 76
imp 2618 342
imp 2619 76
imp 2614 2620
imp 2621 76
imp 1253 2622
imp 2613 2623
imp 2604 2624
imp 2589 2625
all 2626
= 2097 961
imp 2628 76
all 2629
imp 2630 76
* 524 1071
s 2632
= 298 2633
imp 2634 76
all 2635
imp 2636 76
* 1 2633
+ 2638 99
= 1149 2639
imp 2640 76
all 2641
imp 2642 76
imp 2643 76
imp 2637 2644
imp 2645 76
imp 2220 2102
= 2128 439
imp 2648 76
all 2649
imp 2650 76
imp 2651 2109
imp 2652 76
imp 2647 2653
imp 2654 76
imp 2655 2463
imp 2646 2656
imp 2631 2657
all 2658
all 2659
spec 2524 17 779
spec 2660 1 2661
spec 2627 473 2662
spec 2585 114 2663
mp 2181 2664 779
mp 1010 2665 779
mp 2552 2666 779
mp 2545 2667 779
mp 2270 2533 2668
refl 5
law 2670
subst 345 5 1 2669 2671
subst 2212 1 5 2672 779
mp 1899 2263 2673
refl 99
law 2675
subst 1481 99 17 2674 2676
subst 2165 17 99 2677 779
mp 2069 2150 2678
mp 2058 779 2679
intro 2680
gen 2681
mp 2040 2057 2682
intro 2683
dne 2684
mp 2038 779 2685
intro 2686
gen 2687
mp 2020 2037 2688
intro 2689
dne 2690
intro 2691
= 330 987
imp 2693 76
all 2694
imp 2695 76
imp 1764 2696
imp 2696 1764
imp 2698 76
imp 2697 2699
= 808 422
imp 2701 76
all 2702
imp 2703 76
= 1649 6
imp 2705 76
all 2706
imp 2707 76
imp 173 2708
imp 2708 173
imp 2710 76
imp 2709 2711
imp 2712 76
imp 2281 2713
imp 1568 2714
= 1672 5
imp 2716 76
all 2717
imp 2718 76
imp 1729 303
imp 1734 305
imp 2721 76
imp 2720 2722
imp 2723 76
imp 2724 318
imp 2719 2725
all 2726
imp 2181 303
imp 2618 305
imp 2729 76
imp 2728 2730
imp 2731 76
imp 2732 318
imp 2160 2733
all 2734
all 2735
spec 323 439 779
spec 2736 1 2737
spec 2727 99 2738
spec 2715 417 2739
mp 2704 2740 779
mp 1999 2741 779
mp 2698 779 779
intro 2743
intro 2744
mp 2700 2742 2745
intro 2746
dne 2747
mp 2696 2748 779
mp 1764 2692 2749
mp 2018 779 2750
intro 2751
gen 2752
mp 2001 2017 2753
intro 2754
dne 2755
intro 2756
= 330 849
imp 2758 76
all 2759
imp 2760 76
imp 1024 2761
imp 2761 1024
imp 2763 76
imp 2762 2764
= 446 417
imp 2766 76
all 2767
imp 2768 76
imp 898 2271
= 808 17
imp 2771 76
all 2772
imp 2773 76
imp 2774 2277
imp 2775 76
imp 2770 2776
imp 2777 76
imp 2778 2713
imp 1551 2779
all 2727
spec 323 473 779
spec 2781 1 2782
spec 1580 99 2783
spec 2780 439 2784
mp 2769 2785 779
mp 1977 2786 779
mp 2763 779 779
intro 2788
intro 2789
mp 2765 2787 2790
intro 2791
dne 2792
mp 2761 2793 779
mp 1024 2757 2794
mp 1994 779 2795
intro 2796
gen 2797
mp 1979 1993 2798
intro 2799
dne 2800
mp 37 779 2801
intro 2802
imp 472 76
all 2804
imp 2805 76
= 823 272
imp 2807 76
all 2808
imp 2809 76
imp 2810 76
imp 261 2811
imp 2812 76
imp 2813 76
all 2814
imp 2815 76
all 2816
spec 289 422 779
spec 2817 417 2818
spec 2806 1 2819
imp 886 1468
imp 1487 1474
imp 2822 76
imp 2821 2823
imp 2824 76
imp 898 218
imp 2774 220
imp 2827 76
imp 2826 2828
imp 2829 76
imp 2830 2005
imp 1036 218
imp 2276 220
imp 2833 76
imp 2832 2834
imp 2835 76
= 1 417
imp 2837 76
imp 2836 2838
all 2839
spec 763 473 779
spec 2840 1 2841
spec 2831 17 2842
= 156 859
imp 2844 76
all 2845
imp 2846 76
+ 864 17
= 463 2848
imp 2849 76
all 2850
imp 2851 76
imp 2852 76
imp 2847 2853
imp 2854 76
imp 1032 2546
imp 1573 2548
imp 2857 76
imp 2856 2858
imp 2859 76
* 524 823
s 2861
= 7 2862
imp 2863 76
all 2864
imp 2865 76
* 1 2862
+ 2867 5
= 961 2868
imp 2869 76
all 2870
imp 2871 76
imp 2872 76
imp 2866 2873
imp 2874 76
imp 2875 2830
imp 2860 2876
imp 2855 2877
imp 1729 2878
imp 939 444
imp 2064 451
imp 2881 76
imp 2880 2882
imp 2883 76
imp 2884 1687
imp 1064 2885
imp 1715 2886
all 2887
imp 1653 1670
imp 2082 1677
imp 2890 76
imp 2889 2891
imp 2892 76
imp 2893 1739
imp 2376 2894
imp 2185 2895
all 2896
all 2897
= 330 823
imp 2899 76
all 2900
imp 2901 76
* 329 961
s 2903
= 298 2904
imp 2905 76
all 2906
imp 2907 76
* 1 2904
+ 2909 99
= 1071 2910
imp 2911 76
all 2912
imp 2913 76
imp 2914 76
imp 2908 2915
imp 2916 76
imp 1696 444
= 2104 114
imp 2919 76
all 2920
imp 2921 76
imp 2922 451
imp 2923 76
imp 2918 2924
imp 2925 76
imp 2926 2623
imp 2917 2927
imp 2902 2928
all 2929
all 2930
all 2931
spec 2932 5 779
spec 2898 1 2933
spec 2888 114 2934
spec 2879 17 2935
mp 1036 2936 779
mp 562 2937 779
mp 2778 2938 779
mp 1665 2939 779
mp 2825 2843 2940
* 849 463
s 2942
= 2097 2943
imp 2944 76
all 2945
imp 2946 76
* 1 2943
+ 2948 439
= 823 2949
imp 2950 76
all 2951
imp 2952 76
imp 2953 76
imp 2947 2954
imp 2955 76
= 298 2943
imp 2957 76
all 2958
imp 2959 76
+ 2948 99
= 823 2961
imp 2962 76
all 2963
imp 2964 76
imp 2965 76
imp 2960 2966
imp 2967 76
* 987 823
s 2969
= 330 2970
imp 2971 76
all 2972
imp 2973 76
* 1 2970
+ 2975 114
= 961 2976
imp 2977 76
all 2978
imp 2979 76
imp 2980 76
imp 2974 2981
imp 2982 76
= 7 2970
imp 2984 76
all 2985
imp 2986 76
+ 2975 5
= 961 2988
imp 2989 76
all 2990
imp 2991 76
imp 2992 76
imp 2987 2993
imp 2994 76
imp 2995 1971
imp 2983 2996
s 429
* 2998 961
s 2999
= 156 3000
imp 3001 76
all 3002
imp 3003 76
* 1 3000
+ 3005 17
= 1071 3006
imp 3007 76
all 3008
imp 3009 76
imp 3010 76
imp 3004 3011
imp 3012 76
= 7 3000
imp 3014 76
all 3015
imp 3016 76
+ 3005 5
= 1071 3018
imp 3019 76
all 3020
imp 3021 76
imp 3022 76
imp 3017 3023
imp 3024 76
imp 3025 91
imp 3013 3026
all 3027
= 156 1267
imp 3029 76
all 3030
imp 3031 76
+ 1272 17
= 1149 3033
imp 3034 76
all 3035
imp 3036 76
imp 3037 76
imp 3032 3038
imp 3039 76
imp 1280 91
imp 3040 3041
all 3042
all 3043
= 1244 733
imp 3045 76
all 3046
imp 3047 76
imp 3048 76
imp 731 3049
imp 3050 76
= 1244 745
imp 3052 76
all 3053
imp 3054 76
imp 3055 76
imp 744 3056
imp 3057 76
imp 3058 91
imp 3051 3059
all 3060
all 3061
all 3062
spec 758 463 779
spec 3063 456 3064
spec 3044 439 3065
spec 3028 17 3066
spec 2997 473 3067
* 6 823
s 3069
= 330 3070
imp 3071 76
all 3072
imp 3073 76
* 1 3070
+ 3075 114
= 961 3076
imp 3077 76
all 3078
imp 3079 76
imp 3080 76
imp 3074 3081
imp 3082 76
subst 3083 99 439 779 779
mp 2968 3068 3084
mp 2956 3085 779
mp 2002 2941 3086
intro 3087
dne 3088
mp 2018 779 3089
intro 3090
gen 3091
mp 1502 2820 3092
intro 3093
dne 3094
intro 3095
mp 1024 3096 2794
mp 1994 779 3097
intro 3098
gen 3099
mp 1979 1993 3100
intro 3101
dne 3102
mp 37 779 3103
intro 3104
mp 1970 2803 3105
intro 3106
dne 3107
mp 37 779 3108
intro 3109
imp 2825 76
all 3111
spec 1990 5 1991
mp 1970 3113 779
imp 898 1526
imp 2774 1532
imp 3116 76
imp 3115 3117
imp 3118 76
imp 1032 1599
imp 1573 1601
imp 3121 76
imp 3120 3122
imp 3123 76
imp 2200 2830
imp 3124 3125
imp 2855 3126
imp 1729 3127
spec 2888 99 2934
spec 3128 17 3129
mp 1036 3130 779
mp 562 3131 779
mp 3119 3132 779
mp 1064 3133 779
mp 2825 2843 3134
subst 3083 114 439 779 779
mp 2968 3068 3136
mp 2956 3137 779
mp 2002 3135 3138
intro 3139
dne 3140
mp 2018 779 3141
intro 3142
gen 3143
mp 1502 2820 3144
intro 3145
dne 3146
intro 3147
imp 3119 1545
imp 1551 3149
spec 1580 17 2783
spec 3150 439 3151
mp 2769 3152 779
mp 2825 3153 779
mp 1519 779 779
intro 3155
intro 3156
mp 1521 3154 3157
intro 3158
dne 3159
mp 853 3160 779
mp 1024 3148 3161
mp 1994 779 3162
intro 3163
gen 3164
mp 3112 3114 3165
intro 3166
dne 3167
mp 37 779 3168
intro 3169
subst 345 5 114 779 2671
subst 1971 114 5 3171 779
mp 37 779 3172
intro 3173
mp 1970 3170 3174
intro 3175
dne 3176
mp 37 779 3177
intro 3178
mp 1969 3110 3179
intro 3180
dne 3181
intro 3182
intro 3183
intro 3184
intro 3185
gen 3186
gen 3187
gen 3188
mp 569 1967 3189
intro 3190
intro 3191
mp 644 779 779
intro 3193
intro 3194
mp 646 779 3195
intro 3196
dne 3197
mp 644 3192 3198
intro 3199
mp 599 779 779
intro 3201
intro 3202
mp 646 779 3203
intro 3204
dne 3205
mp 599 3200 3206
intro 3207
mp 647 3208 779
intro 3209
mp 495 3210 1373
intro 3211
mp 591 779 779
intro 3213
intro 3214
mp 766 779 3215
intro 3216
dne 3217
mp 591 3212 3218
intro 3219
mp 767 3220 779
intro 3221
intro 3222
intro 3223
intro 3224
gen 3225
gen 3226
gen 3227
gen 3228
gen 3229
gen 3230
gen 3231
mp 778 1466 3232
intro 3233
imp 217 76
= 17 6
= 298 155
imp 3237 76
all 3238
imp 3239 76
= 330 5
imp 3241 76
all 3242
imp 3243 76
imp 1971 76
imp 3244 3245
spec 176 17 779
spec 3246 6 3247
spec 1953 5 1954
mp 104 3249 779
mp 3240 3248 3250
mp 221 779 779
intro 3252
intro 3253
mp 223 779 3254
intro 3255
dne 3256
mp 104 3257 779
subst 218 1 17 779 1947
subst 1971 1 6 3258 3259
mp 3236 3251 3260
intro 3261
intro 3262
imp 313 76
imp 3264 416
spec 212 5 779
spec 3265 17 3266
mp 3235 3267 779
mp 104 3263 3268
mp 760 779 3269
intro 3270
imp 2293 76
mp 219 779 779
intro 3273
intro 3274
mp 223 779 3275
intro 3276
dne 3277
mp 217 3278 779
subst 218 1 5 3279 1947
imp 1468 76
imp 313 3281
spec 176 5 779
spec 3282 17 3283
mp 217 3284 779
subst 3272 5 1 3280 3285
mp 760 779 3286
intro 3287
mp 3235 3271 3288
intro 3289
dne 3290
intro 3291
gen 3292
gen 3293
gen 3294
mp 764 3234 3295
intro 3296
* 727 1
+ 3298 5
= 3299 473
imp 3300 76
all 3301
imp 3302 76
imp 3303 76
imp 744 3304
imp 3305 76
+ 3298 17
= 3307 473
imp 3308 76
all 3309
imp 3310 76
imp 3311 76
imp 731 3312
imp 3313 76
* 329 473
s 3315
= 298 3316
imp 3317 76
all 3318
imp 3319 76
* 3316 1
+ 3321 99
= 3322 439
imp 3323 76
all 3324
imp 3325 76
imp 3326 76
imp 3320 3327
imp 3328 76
= 7 3316
imp 3330 76
all 3331
imp 3332 76
+ 3321 5
= 3334 439
imp 3335 76
all 3336
imp 3337 76
imp 3338 76
imp 3333 3339
imp 3340 76
imp 3341 1468
imp 3329 3342
* 496 439
s 3344
= 156 3345
imp 3346 76
all 3347
imp 3348 76
* 3345 1
+ 3350 17
= 3351 417
imp 3352 76
all 3353
imp 3354 76
imp 3355 76
imp 3349 3356
imp 3357 76
= 7 3345
imp 3359 76
all 3360
imp 3361 76
+ 3350 5
= 3363 417
imp 3364 76
all 3365
imp 3366 76
imp 3367 76
imp 3362 3368
imp 3369 76
imp 3370 91
imp 3358 3371
all 3372
= 700 422
imp 3374 76
all 3375
imp 3376 76
imp 3377 76
imp 699 3378
imp 3379 76
= 243 422
imp 3381 76
all 3382
imp 3383 76
imp 3384 76
imp 241 3385
imp 3386 76
imp 3387 91
imp 3380 3388
all 3389
all 3390
spec 719 114 779
spec 3391 256 3392
spec 3373 5 3393
spec 3343 1 3394
* 1 3316
+ 3396 5
= 439 3397
imp 3398 76
all 3399
imp 3400 76
imp 3401 76
imp 3333 3402
imp 3403 76
imp 3404 3341
* 578 1
+ 3406 5
= 3407 417
imp 3408 76
all 3409
imp 3410 76
imp 3411 76
imp 582 3412
imp 3413 76
imp 591 3414
all 3415
= 422 272
imp 3417 76
all 3418
imp 3419 76
imp 3420 76
imp 261 3421
imp 3422 76
= 263 422
imp 3424 76
all 3425
imp 3426 76
imp 3427 76
imp 261 3428
imp 3429 76
imp 3423 3430
all 3431
all 3432
spec 724 114 779
spec 3433 99 3434
spec 3416 17 3435
spec 3405 5 3436
mp 740 3437 779
mp 3314 3395 3438
spec 3405 1 3436
mp 752 3440 779
mp 3306 3439 3441
intro 3442
intro 3443
gen 3444
gen 3445
gen 3446
gen 3447
gen 3448
mp 759 3297 3449
intro 3450
mp 261 779 779
intro 3452
intro 3453
mp 278 779 3454
intro 3455
dne 3456
mp 261 779 3457
mp 276 779 779
intro 3459
intro 3460
mp 278 779 3461
intro 3462
dne 3463
spec 3309 1 779
* 727 5
+ 3466 17
= 3467 1
refl 114
law 3469
subst 1980 114 272 779 3470
= 3467 42
= 3298 732
spec 59 257 779
spec 3473 1 3474
refl 263
law 3476
subst 3472 262 271 3475 3477
subst 3468 272 114 3471 3478
mp 264 3465 3479
intro 3480
mp 3311 779 3481
intro 3482
gen 3483
mp 275 3464 3484
intro 3485
dne 3486
mp 267 3458 3487
intro 3488
intro 3489
gen 3490
gen 3491
gen 3492
gen 3493
mp 725 3451 3494
intro 3495
imp 686 76
all 3497
+ 681 17
= 682 3499
+ 1 114
+ 1 99
= 3501 3502
imp 3503 2018
+ 1 473
= 3505 13
imp 3506 2240
all 3507
spec 46 99 779
spec 3508 17 3509
spec 3504 681 3510
* 496 17
+ 3512 114
= 3513 1
* 496 1
+ 3515 99
+ 3512 99
= 3516 3517
imp 416 1468
imp 108 3519
spec 201 5 779
spec 3520 1 3521
= 298 496
imp 3523 76
all 3524
imp 3525 76
= 330 524
imp 3527 76
all 3528
imp 3529 76
* 496 5
+ 3531 99
= 3532 439
+ 3515 114
= 3534 439
imp 3535 191
imp 3533 3536
imp 3530 3537
= 1649 849
imp 3539 76
all 3540
imp 3541 76
* 524 5
+ 3543 114
= 3544 417
* 524 1
+ 3546 473
= 3547 417
imp 3548 191
imp 3545 3549
imp 3542 3550
all 3551
= 2097 987
imp 3553 76
all 3554
imp 3555 76
* 849 5
+ 3557 473
= 3558 422
* 849 1
+ 3560 17
= 3561 422
imp 3562 191
imp 3559 3563
imp 3556 3564
all 3565
all 3566
= 330 2998
imp 3568 76
all 3569
imp 3570 76
* 987 5
+ 3572 99
= 3573 429
* 987 1
+ 3575 17
= 3576 429
imp 3577 191
imp 3574 3578
imp 3571 3579
all 3580
all 3581
all 3582
= 682 456
= 685 456
imp 3585 191
imp 3584 3586
imp 680 3587
all 3588
all 3589
all 3590
all 3591
spec 694 473 779
spec 3592 114 3593
spec 3583 17 3594
spec 3567 99 3595
spec 3552 1 3596
spec 3538 5 3597
mp 3526 3598 779
mp 686 3599 779
mp 683 3600 779
mp 95 3522 3601
= 1649 524
imp 3603 76
all 3604
imp 3605 76
= 3513 439
= 3516 439
imp 3608 416
imp 3607 3609
imp 3606 3610
= 2097 849
imp 3612 76
all 3613
imp 3614 76
+ 3543 473
= 3616 417
+ 3546 114
= 3618 417
imp 3619 191
imp 3617 3620
imp 3615 3621
all 3622
= 2413 987
imp 3624 76
all 3625
imp 3626 76
+ 3557 439
= 3628 422
imp 3629 3563
imp 3627 3630
all 3631
all 3632
spec 3583 99 3594
spec 3633 17 3634
spec 3623 5 3635
spec 3611 1 3636
mp 680 3637 779
mp 683 3638 779
mp 686 3639 779
mp 191 3602 3640
subst 345 5 1 3641 2671
subst 218 1 5 3642 1947
refl 3499
law 3644
subst 3518 5 1 3643 3645
= 1 3532
refl 685
law 3648
subst 3647 685 473 779 3649
subst 2155 685 3499 3646 3650
subst 3514 473 3499 3651 779
mp 3500 3511 3652
mp 1994 779 3653
intro 3654
gen 3655
mp 3498 779 3656
intro 3657
dne 3658
mp 37 779 3659
intro 3660
gen 3661
mp 703 779 3662
intro 3663
dne 3664
intro 3665
mp 711 779 779
intro 3667
intro 3668
mp 713 779 3669
intro 3670
dne 3671
mp 711 3666 3672
intro 3673
mp 241 779 779
intro 3675
intro 3676
mp 713 779 3677
intro 3678
dne 3679
mp 241 3674 3680
intro 3681
mp 714 3682 779
intro 3683
mp 704 779 779
intro 3685
intro 3686
mp 706 779 3687
intro 3688
dne 3689
mp 704 3684 3690
intro 3691
mp 699 779 779
intro 3693
intro 3694
mp 706 779 3695
intro 3696
dne 3697
mp 699 3692 3698
intro 3699
mp 707 3700 779
intro 3701
intro 3702
gen 3703
gen 3704
gen 3705
gen 3706
mp 720 3496 3707
intro 3708
s 3513
+ 3710 1
= 3711 3513
imp 3712 76
all 3713
imp 3714 76
spec 168 682 779
+ 3532 1
= 3717 3513
imp 3718 76
all 3719
imp 3720 76
= 3711 3532
imp 3722 76
all 3723
imp 3724 76
* 524 99
+ 3726 473
s 3727
+ 3728 1
* 524 17
+ 3730 114
= 3729 3731
imp 3732 76
all 3733
imp 3734 76
+ 3731 1
= 3736 5
imp 3737 76
all 3738
imp 3739 76
= 3729 5
imp 3741 76
all 3742
imp 3743 76
imp 3740 3744
imp 3735 3745
* 849 114
+ 3747 439
s 3748
+ 3749 1
= 3750 17
imp 3751 76
all 3752
imp 3753 76
= 3750 5
imp 3755 76
all 3756
imp 3757 76
imp 95 3758
imp 3754 3759
all 3760
s 682
spec 112 3762 779
spec 3761 685 3763
spec 3746 682 3764
+ 3512 496
+ 3766 1
= 3767 3532
imp 3768 76
all 3769
imp 3770 76
= 3711 3766
imp 3772 76
all 3773
imp 3774 76
+ 3726 524
= 3729 3776
imp 3777 76
all 3778
imp 3779 76
+ 3776 1
= 3781 5
imp 3782 76
all 3783
imp 3784 76
imp 3785 3744
imp 3780 3786
+ 681 329
spec 3761 3788 3763
spec 3787 685 3789
+ 3512 329
+ 3791 1
= 3792 3766
imp 3793 76
all 3794
imp 3795 76
= 3711 3791
imp 3797 76
all 3798
imp 3799 76
+ 3726 496
= 3729 3801
imp 3802 76
all 3803
imp 3804 76
+ 3801 1
= 3806 5
imp 3807 76
all 3808
imp 3809 76
imp 3810 3744
imp 3805 3811
+ 681 237
spec 3761 3813 3763
spec 3812 3788 3814
= 3762 3813
= 3710 1
imp 3817 3744
spec 97 3762 779
spec 3818 3813 3819
= 1 3791
addS 681 99
law 3822
refl 3813
law 3824
subst 3821 3813 3762 3823 3825
mp 3816 3820 3826
mp 3800 3815 3827
+ 3512 1
= 3829 3512
imp 3830 76
all 3831
imp 3832 76
+ 3726 1
= 3834 3726
imp 3835 76
all 3836
imp 3837 76
= 1649 5
imp 3839 76
all 3840
imp 3841 76
+ 3726 5
= 3806 3843
imp 3844 76
all 3845
imp 3846 76
imp 3842 3847
imp 3838 3848
+ 3747 1
= 3850 3747
imp 3851 76
all 3852
imp 3853 76
+ 3747 17
+ 3855 1
+ 3747 5
= 3856 3857
imp 3858 76
all 3859
imp 3860 76
imp 95 3861
imp 3854 3862
all 3863
* 987 473
+ 3865 1
= 3866 99
imp 3867 76
all 3868
imp 3869 76
+ 3865 17
+ 3871 1
= 3872 122
imp 3873 76
all 3874
imp 3875 76
imp 95 3876
imp 3870 3877
all 3878
all 3879
spec 131 681 779
spec 3880 681 3881
spec 3864 237 3882
spec 3849 329 3883
spec 79 681 779
mp 3833 3884 3885
mp 680 3886 779
mp 3796 3828 3887
mp 3775 3790 3888
+ 3531 1
= 3890 3532
imp 3891 76
all 3892
imp 3893 76
= 3767 3531
imp 3895 76
all 3896
imp 3897 76
= 3781 3730
imp 3899 76
all 3900
imp 3901 76
+ 3730 1
= 3903 5
imp 3904 76
all 3905
imp 3906 76
imp 3907 3785
imp 3902 3908
+ 3747 849
+ 3910 1
= 3911 17
imp 3912 76
all 3913
imp 3914 76
= 3911 5
imp 3916 76
all 3917
imp 3918 76
imp 95 3919
imp 3915 3920
all 3921
spec 112 3788 779
spec 3922 684 3923
spec 3909 685 3924
* 496 155
+ 3926 1
= 3927 3531
imp 3928 76
all 3929
imp 3930 76
= 3767 3926
imp 3932 76
all 3933
imp 3934 76
* 524 237
= 3781 3936
imp 3937 76
all 3938
imp 3939 76
+ 3936 1
= 3941 5
imp 3942 76
all 3943
imp 3944 76
imp 3945 3785
imp 3940 3946
* 329 6
spec 3922 3948 3923
spec 3947 684 3949
= 3788 3948
= 3766 1
imp 3952 3785
spec 97 3788 779
spec 3953 3948 3954
= 1 3926
mulS 329 5
law 3957
refl 3948
law 3959
subst 3956 3948 3788 3958 3960
mp 3951 3955 3961
mp 3935 3950 3962
= 1649 496
imp 3964 76
all 3965
imp 3966 76
= 2097 524
imp 3968 76
all 3969
imp 3970 76
= 3941 3543
imp 3972 76
all 3973
imp 3974 76
imp 313 3975
imp 3971 3976
= 2413 849
imp 3978 76
all 3979
imp 3980 76
* 849 17
+ 3982 1
= 3983 3557
imp 3984 76
all 3985
imp 3986 76
imp 95 3987
imp 3981 3988
all 3989
+ 987 1
= 3991 99
imp 3992 76
all 3993
imp 3994 76
* 987 17
+ 3996 1
= 3997 135
imp 3998 76
all 3999
imp 4000 76
imp 95 4001
imp 3995 4002
all 4003
all 4004
spec 144 329 779
spec 4005 329 4006
spec 3990 6 4007
spec 3977 1 4008
spec 79 329 779
mp 3967 4009 4010
mp 173 4011 779
mp 3931 3963 4012
mp 3898 3925 4013
= 685 685
spec 3892 17 779
mp 4015 4016 3649
intro 4017
mp 3894 4014 4018
mp 3771 3889 4019
mp 3725 3765 4020
= 685 682
= 3532 1
imp 4023 3740
spec 97 685 779
spec 4024 682 4025
= 1 3513
refl 682
law 4028
subst 4027 682 473 779 4029
subst 4023 473 682 4030 779
mp 4022 4026 4031
mp 3721 4021 4032
mp 3715 3716 4033
intro 4034
imp 191 76
spec 208 1 779
spec 207 5 4037
mp 4036 4038 779
mp 173 4035 4039
intro 4040
dne 4041
intro 4042
intro 4043
intro 4044
gen 4045
gen 4046
gen 4047
gen 4048
gen 4049
gen 4050
mp 695 3709 4051
intro 4052
imp 206 76
spec 663 1 779
= 231 155
imp 4056 76
all 4057
imp 4058 76
= 231 237
imp 4060 76
all 4061
imp 4062 76
imp 313 662
imp 4063 4064
= 231 17
imp 4066 76
all 4067
imp 4068 76
imp 95 662
imp 4069 4070
all 4071
spec 112 230 779
spec 4072 6 4073
spec 4065 1 4074
= 2 17
imp 4076 76
all 4077
imp 4078 76
imp 84 235
spec 162 0 779
spec 4080 5 4081
spec 84 5 779
mp 4079 4082 4083
mp 4059 4075 4084
mp 173 4085 779
mp 662 4055 4086
= 7 114
imp 4088 76
all 4089
imp 4090 76
imp 4091 1468
imp 297 1474
imp 4093 76
imp 4092 4094
imp 4095 76
imp 4096 76
all 4097
imp 4098 76
spec 4097 1 779
subst 345 5 180 779 2671
= 180 180
imp 108 4102
= 180 1
imp 362 4104
spec 168 1 779
imp 297 173
imp 387 4107
= 298 17
imp 4109 76
all 4110
imp 4111 76
imp 95 313
imp 4112 4113
all 4114
spec 112 180 779
spec 4115 17 4116
spec 4108 1 4117
mp 362 4118 779
mp 108 4119 779
mp 167 4106 4120
intro 4121
dne 4122
intro 4123
mp 4105 779 4124
refl 180
law 4126
intro 4127
mp 4103 4125 4128
intro 4129
subst 396 180 5 4101 4130
mp 670 4100 4131
intro 4132
intro 4133
= 298 6
imp 4135 76
all 4136
imp 4137 76
imp 1540 297
spec 292 17 779
spec 4139 1 4140
subst 3244 5 180 779 779
mp 4138 4141 4142
mp 108 4134 4143
mp 4099 779 4144
intro 4145
gen 4146
mp 183 4087 4147
intro 4148
dne 4149
intro 4150
imp 3281 313
imp 108 4152
spec 197 5 779
spec 4153 1 4154
spec 212 1 779
spec 211 5 4156
mp 4054 4157 779
mp 95 4155 4158
subst 345 5 1 779 2671
mp 218 779 4160
intro 4161
mp 174 4159 4162
mp 173 4151 4163
mp 673 779 4164
intro 4165
= 1 1
imp 206 4167
= 1 180
imp 95 4169
imp 4170 76
imp 4168 4171
imp 4172 76
spec 671 1 779
intro 1947
mp 4168 779 4175
imp 108 173
imp 217 4177
spec 4115 5 4116
spec 4178 1 4179
mp 206 4180 779
mp 95 4181 779
mp 167 4106 4182
intro 4183
dne 4184
intro 4185
mp 4170 4176 4186
intro 4187
mp 4173 4174 4188
intro 4189
mp 673 779 4190
intro 4191
mp 4054 4166 4192
intro 4193
dne 4194
intro 4195
gen 4196
gen 4197
mp 676 4053 4198
intro 4199
spec 185 1 779
= 0 1
imp 4202 76
imp 662 4203
spec 176 0 779
spec 4204 1 4205
mp 662 4206 779
subst 218 1 0 779 1947
mp 4202 4207 4208
intro 4209
mp 179 4201 4210
intro 4211
gen 4212
mp 664 4200 4213
intro 4214
imp 487 76
all 4216
imp 1625 76
all 4218
imp 4219 76
spec 228 99 779
spec 4220 5 4221
spec 2023 1 2036
imp 894 982
imp 982 894
imp 4225 76
imp 4224 4226
imp 3244 160
imp 160 3244
imp 4229 76
imp 4228 4230
imp 4231 76
imp 455 4232
imp 1487 4233
= 1649 417
imp 4235 76
all 4236
imp 4237 76
imp 4238 1670
= 808 473
imp 4240 76
all 4241
imp 4242 76
imp 4243 1677
imp 4244 76
imp 4239 4245
imp 4246 76
imp 3842 160
imp 160 3842
imp 4249 76
imp 4248 4250
imp 4251 76
imp 4247 4252
imp 1551 4253
all 4254
spec 1581 17 1582
spec 4255 1 4256
spec 4234 439 4257
mp 1525 4258 779
= 1649 422
imp 4260 76
all 4261
imp 4262 76
= 330 1830
imp 4264 76
all 4265
imp 4266 76
+ 1835 114
= 456 4268
imp 4269 76
all 4270
imp 4271 76
imp 4272 76
imp 4267 4273
imp 4274 76
imp 4238 1968
= 17 329
imp 4243 4277
imp 4278 76
imp 4276 4279
imp 4280 76
imp 443 2293
imp 450 2295
imp 4283 76
imp 4282 4284
imp 4285 76
imp 1010 4286
imp 4281 4287
imp 4275 4288
imp 4263 4289
= 2097 429
imp 4291 76
all 4292
imp 4293 76
= 1649 1859
imp 4295 76
all 4296
imp 4297 76
+ 1864 473
= 463 4299
imp 4300 76
all 4301
imp 4302 76
imp 4303 76
imp 4298 4304
imp 4305 76
= 2097 422
imp 4307 76
all 4308
imp 4309 76
imp 4310 2102
= 1564 439
imp 4312 76
all 4313
imp 4314 76
imp 4315 2109
imp 4316 76
imp 4311 4317
imp 4318 76
imp 4238 1481
imp 4243 2089
imp 4321 76
imp 4320 4322
imp 4323 76
imp 970 4324
imp 4319 4325
imp 4306 4326
imp 4294 4327
all 4328
= 2413 456
imp 4330 76
all 4331
imp 4332 76
= 2413 429
imp 4334 76
all 4335
imp 4336 76
imp 4337 2437
= 1672 417
imp 4339 76
all 4340
imp 4341 76
imp 4342 2443
imp 4343 76
imp 4338 4344
imp 4345 76
imp 4346 1687
imp 2968 4347
imp 4333 4348
all 4349
all 4350
spec 1745 99 779
spec 4351 17 4352
spec 4329 5 4353
spec 4290 1 4354
mp 421 4355 779
mp 438 4356 779
mp 455 4357 779
mp 472 4358 779
mp 487 4259 4359
mp 4225 779 779
intro 4361
intro 4362
mp 4227 4360 4363
intro 4364
dne 4365
= 7 987
imp 4367 76
all 4368
imp 4369 76
imp 1010 4370
imp 991 4371
= 156 2998
imp 4373 76
all 4374
imp 4375 76
= 7 2998
imp 4377 76
all 4378
imp 4379 76
imp 970 4380
imp 4376 4381
all 4382
spec 4383 5 779
spec 4372 1 4384
imp 421 857
imp 857 421
imp 4387 76
imp 4386 4388
imp 3842 4138
imp 4138 3842
imp 4391 76
imp 4390 4392
imp 4393 76
imp 4281 4394
imp 1551 4395
= 2097 5
imp 4397 76
all 4398
imp 4399 76
imp 4400 160
imp 160 4400
imp 4402 76
imp 4401 4403
imp 4404 76
imp 4319 4405
imp 1568 4406
all 4407
spec 2781 99 2782
spec 4408 5 4409
spec 4396 439 4410
mp 2769 4411 779
mp 455 4412 779
mp 4386 779 779
intro 4414
intro 4415
mp 4389 4413 4416
intro 4417
dne 4418
mp 421 4419 779
mp 857 4385 4420
mp 472 4421 779
mp 982 4366 4422
mp 894 779 4423
intro 4424
gen 4425
mp 2805 4223 4426
intro 4427
dne 4428
mp 607 779 4429
intro 4430
gen 4431
mp 4217 4222 4432
intro 4433
dne 4434
intro 4435
intro 4436
gen 4437
gen 4438
mp 599 779 4439
imp 4286 76
all 4441
imp 2830 76
all 4443
imp 4444 76
spec 228 114 779
spec 4445 17 4446
imp 421 2293
imp 812 2295
imp 4449 76
imp 4448 4450
imp 4451 76
imp 4452 76
all 4453
imp 2836 76
all 4455
imp 4456 76
spec 228 473 779
spec 4457 17 4458
imp 1107 76
all 4460
imp 1080 76
all 4462
imp 4463 76
= 1149 272
imp 4465 76
all 4466
imp 4467 76
imp 4468 76
imp 261 4469
imp 4470 76
imp 4471 76
all 4472
imp 4473 76
all 4474
spec 289 463 779
spec 4475 456 4476
spec 4464 5 4477
imp 1185 76
all 4479
imp 1158 76
all 4481
imp 4482 76
= 1244 272
imp 4484 76
all 4485
imp 4486 76
imp 4487 76
imp 261 4488
imp 4489 76
imp 4490 76
all 4491
imp 4492 76
all 4493
spec 289 823 779
spec 4494 463 4495
spec 4483 5 4496
= 99 473
imp 4294 4498
= 1672 439
imp 4500 76
all 4501
imp 4502 76
= 99 496
imp 4503 4504
imp 4505 76
imp 4499 4506
imp 4507 76
= 99 439
imp 4337 4509
= 99 524
imp 4342 4511
imp 4512 76
imp 4510 4513
imp 4514 76
= 3991 456
imp 4516 76
all 4517
imp 4518 76
imp 4519 2837
= 1717 422
imp 4521 76
all 4522
imp 4523 76
= 1 849
imp 4524 4525
imp 4526 76
imp 4520 4527
imp 4528 76
imp 4333 2004
= 1717 417
imp 4531 76
all 4532
imp 4533 76
= 1 524
imp 4534 4535
imp 4536 76
imp 4530 4537
imp 4538 76
= 417 439
imp 4539 4540
imp 4529 4541
+ 2998 1
= 4543 463
imp 4544 76
all 4545
imp 4546 76
= 1 422
imp 4547 4548
= 2104 429
imp 4550 76
all 4551
imp 4552 76
= 1 987
imp 4553 4554
imp 4555 76
imp 4549 4556
imp 4557 76
= 422 5
imp 2341 4559
imp 4558 4560
all 4561
imp 2224 218
= 2128 17
imp 4564 76
all 4565
imp 4566 76
imp 4567 220
imp 4568 76
imp 4563 4569
imp 4570 76
imp 4571 37
imp 2141 4572
all 4573
all 4574
spec 401 422 779
spec 4575 439 4576
spec 4562 473 4577
spec 4542 99 4578
mp 4515 4579 779
= 156 1172
imp 4581 76
all 4582
imp 4583 76
+ 1177 17
= 1071 4585
imp 4586 76
all 4587
imp 4588 76
imp 4589 76
imp 4584 4590
imp 4591 76
= 156 2904
imp 4593 76
all 4594
imp 4595 76
+ 2909 17
= 1071 4597
imp 4598 76
all 4599
imp 4600 76
imp 4601 76
imp 4596 4602
imp 4603 76
s 456
= 298 4605
imp 4606 76
all 4607
imp 4608 76
= 330 4605
imp 4610 76
all 4611
imp 4612 76
s 463
= 1649 4614
imp 4615 76
all 4616
imp 4617 76
= 330 4614
imp 4619 76
all 4620
imp 4621 76
* 496 1071
s 4623
= 7 4624
imp 4625 76
all 4626
imp 4627 76
* 1 4624
+ 4629 5
= 1149 4630
imp 4631 76
all 4632
imp 4633 76
imp 4634 76
imp 4628 4635
imp 4636 76
* 329 1071
s 4638
= 7 4639
imp 4640 76
all 4641
imp 4642 76
* 1 4639
+ 4644 5
= 1149 4645
imp 4646 76
all 4647
imp 4648 76
imp 4649 76
imp 4643 4650
imp 4651 76
imp 4652 2018
imp 4637 4653
imp 4622 4654
imp 4618 4655
s 823
= 2097 4657
imp 4658 76
all 4659
imp 4660 76
= 156 4657
imp 4662 76
all 4663
imp 4664 76
* 524 1149
s 4666
= 7 4667
imp 4668 76
all 4669
imp 4670 76
* 1 4667
+ 4672 5
= 1244 4673
imp 4674 76
all 4675
imp 4676 76
imp 4677 76
imp 4671 4678
imp 4679 76
imp 1253 2240
imp 4680 4681
imp 4665 4682
imp 4661 4683
all 4684
s 961
= 298 4686
imp 4687 76
all 4688
imp 4689 76
= 156 4686
imp 4691 76
all 4692
imp 4693 76
* 237 1244
s 4695
= 7 4696
imp 4697 76
all 4698
imp 4699 76
* 1 4696
+ 4701 5
= 1299 4702
imp 4703 76
all 4704
imp 4705 76
imp 4706 76
imp 4700 4707
imp 4708 76
imp 2462 37
imp 4709 4710
imp 4694 4711
imp 4690 4712
all 4713
all 4714
spec 4715 99 779
spec 4685 17 4716
spec 4656 5 4717
imp 4333 4613
imp 4613 4333
imp 4720 76
imp 4719 4721
= 1672 456
imp 4723 76
all 4724
imp 4725 76
= 114 417
imp 4519 4727
= 114 849
imp 4524 4729
imp 4730 76
imp 4728 4731
imp 4732 76
= 3991 5
imp 4734 76
all 4735
imp 4736 76
imp 4737 2708
imp 2708 4737
imp 4739 76
imp 4738 4740
imp 4741 76
imp 4733 4742
imp 2160 4743
= 2104 5
imp 4745 76
all 4746
imp 4747 76
= 5 422
imp 4547 4749
= 5 987
imp 4553 4751
imp 4752 76
imp 4750 4753
imp 4754 76
= 4543 5
imp 4756 76
all 4757
imp 4758 76
imp 4759 160
imp 160 4759
imp 4761 76
imp 4760 4762
imp 4763 76
imp 4755 4764
imp 4748 4765
all 4766
= 2128 5
imp 4768 76
all 4769
imp 4770 76
imp 2136 318
imp 4771 4772
all 4773
all 4774
spec 323 422 779
spec 4775 439 4776
spec 4767 99 4777
spec 4744 429 4778
mp 4726 4779 779
mp 4515 4780 779
mp 4719 779 779
intro 4782
intro 4783
mp 4722 4781 4784
intro 4785
dne 4786
mp 4333 4787 779
mp 4613 4718 4788
= 2097 456
imp 4790 76
all 4791
imp 4792 76
imp 4793 4609
imp 4609 4793
imp 4795 76
imp 4794 4796
imp 4294 2002
= 17 496
imp 4503 4799
imp 4800 76
imp 4798 4801
imp 4802 76
imp 4333 4509
imp 4534 4511
imp 4805 76
imp 4804 4806
imp 4807 76
= 2413 5
imp 4809 76
all 4810
imp 4811 76
imp 4812 1540
imp 1540 4812
imp 4814 76
imp 4813 4815
imp 4816 76
imp 4808 4817
imp 2160 4818
= 3991 463
imp 4820 76
all 4821
imp 4822 76
= 5 417
imp 4823 4824
= 2104 422
imp 4826 76
all 4827
imp 4828 76
= 5 849
imp 4829 4830
imp 4831 76
imp 4825 4832
imp 4833 76
imp 4737 160
imp 160 4737
imp 4836 76
imp 4835 4837
imp 4838 76
imp 4834 4839
imp 4748 4840
all 4841
spec 4775 473 4776
spec 4842 17 4843
spec 4819 429 4844
mp 4726 4845 779
mp 4803 4846 779
mp 4794 779 779
intro 4848
intro 4849
mp 4797 4847 4850
intro 4851
dne 4852
mp 4793 4853 779
mp 4609 4789 4854
mp 4604 4855 779
imp 4263 1481
= 1564 473
imp 4858 76
all 4859
imp 4860 76
imp 4861 2089
imp 4862 76
imp 4857 4863
imp 4864 76
imp 4263 1670
imp 4861 1677
imp 4867 76
imp 4866 4868
imp 4869 76
imp 4294 1980
imp 4503 2115
imp 4872 76
imp 4871 4873
imp 4874 76
imp 4875 1468
imp 4803 4876
imp 4333 2437
imp 4534 2443
imp 4879 76
imp 4878 4880
imp 4881 76
imp 4539 91
imp 4882 4883
all 4884
imp 2319 303
imp 2324 305
imp 4887 76
imp 4886 4888
imp 4889 76
imp 2328 91
imp 4890 4891
all 4892
all 4893
spec 407 417 779
spec 4894 114 4895
spec 4885 5 4896
spec 4877 1 4897
= 1649 2943
imp 4899 76
all 4900
imp 4901 76
+ 2948 473
= 823 4903
imp 4904 76
all 4905
imp 4906 76
imp 4907 76
imp 4902 4908
imp 4909 76
= 2097 2970
imp 4911 76
all 4912
imp 4913 76
+ 2975 439
= 961 4915
imp 4916 76
all 4917
imp 4918 76
imp 4919 76
imp 4914 4920
imp 4921 76
imp 4637 4875
imp 4733 4923
imp 4922 4924
imp 4823 4925
= 4543 823
imp 4927 76
all 4928
imp 4929 76
= 2413 3000
imp 4931 76
all 4932
imp 4933 76
+ 3005 417
= 1071 4935
imp 4936 76
all 4937
imp 4938 76
imp 4939 76
imp 4934 4940
imp 4941 76
imp 1253 4539
imp 4755 4943
imp 4942 4944
imp 4930 4945
all 4946
+ 4605 1
= 4948 961
imp 4949 76
all 4950
imp 4951 76
* 4605 1071
s 4953
= 298 4954
imp 4955 76
all 4956
imp 4957 76
* 1 4954
+ 4959 99
= 1149 4960
imp 4961 76
all 4962
imp 4963 76
imp 4964 76
imp 4958 4965
imp 4966 76
= 4948 823
imp 4968 76
all 4969
imp 4970 76
= 5 429
imp 4971 4972
= 2128 456
imp 4974 76
all 4975
imp 4976 76
= 5 2998
imp 4977 4978
imp 4979 76
imp 4973 4980
imp 4981 76
imp 4982 2463
imp 4967 4983
imp 4952 4984
all 4985
all 4986
spec 2524 439 779
spec 4987 114 4988
spec 4947 99 4989
spec 4926 5 4990
mp 4333 4991 779
mp 4910 4992 779
mp 4515 4993 779
mp 4604 4994 779
mp 4870 4898 4995
* 524 463
s 4997
= 1649 4998
imp 4999 76
all 5000
imp 5001 76
* 1 4998
+ 5003 473
= 823 5004
imp 5005 76
all 5006
imp 5007 76
imp 5008 76
imp 5002 5009
imp 5010 76
= 2413 463
imp 5012 76
all 5013
imp 5014 76
* 849 823
s 5016
= 2097 5017
imp 5018 76
all 5019
imp 5020 76
* 1 5017
+ 5022 439
= 961 5023
imp 5024 76
all 5025
imp 5026 76
imp 5027 76
imp 5021 5028
imp 5029 76
imp 4652 4875
imp 4808 5031
imp 5030 5032
imp 5015 5033
= 3991 823
imp 5035 76
all 5036
imp 5037 76
* 987 961
s 5039
= 2413 5040
imp 5041 76
all 5042
imp 5043 76
* 1 5040
+ 5045 417
= 1071 5046
imp 5047 76
all 5048
imp 5049 76
imp 5050 76
imp 5044 5051
imp 5052 76
imp 4834 4943
imp 5053 5054
imp 5038 5055
all 5056
= 4543 961
imp 5058 76
all 5059
imp 5060 76
* 2998 1071
s 5062
= 298 5063
imp 5064 76
all 5065
imp 5066 76
* 1 5063
+ 5068 99
= 1149 5069
imp 5070 76
all 5071
imp 5072 76
imp 5073 76
imp 5067 5074
imp 5075 76
imp 4930 4749
= 2128 429
imp 5078 76
all 5079
imp 5080 76
imp 5081 4751
imp 5082 76
imp 5077 5083
imp 5084 76
imp 5085 2463
imp 5076 5086
imp 5061 5087
all 5088
all 5089
spec 2524 473 779
spec 5090 114 5091
spec 5057 17 5092
spec 5034 1 5093
mp 4793 5094 779
mp 5011 5095 779
mp 4803 5096 779
mp 1185 5097 779
mp 4865 4996 5098
subst 345 5 1 5099 2671
subst 4652 1 5 5100 779
mp 4592 4856 5101
subst 1481 99 17 5102 2676
subst 4539 17 99 5103 779
mp 4508 4580 5104
mp 2058 779 5105
intro 5106
gen 5107
mp 4480 4497 5108
intro 5109
dne 5110
mp 2038 779 5111
intro 5112
gen 5113
mp 4461 4478 5114
intro 5115
dne 5116
mp 2018 779 5117
intro 5118
gen 5119
mp 4454 4459 5120
intro 5121
dne 5122
mp 1994 779 5123
intro 5124
gen 5125
mp 4442 4447 5126
intro 5127
dne 5128
intro 5129
intro 5130
intro 5131
intro 5132
gen 5133
gen 5134
gen 5135
mp 644 4440 5136
intro 5137
intro 5138
mp 569 779 779
intro 5140
intro 5141
mp 571 779 5142
intro 5143
dne 5144
mp 569 5139 5145
intro 5146
mp 523 779 779
intro 5148
intro 5149
mp 571 779 5150
intro 5151
dne 5152
mp 523 5147 5153
intro 5154
mp 572 5155 779
intro 5156
intro 5157
intro 5158
intro 5159
gen 5160
gen 5161
gen 5162
gen 5163
gen 5164
gen 5165
gen 5166
mp 658 4215 5167
intro 5168
imp 302 76
mp 380 779 779
intro 5171
intro 5172
mp 382 779 5173
intro 5174
dne 5175
mp 119 5176 779
subst 218 1 155 5177 1947
mp 306 779 779
intro 5179
intro 5180
mp 308 779 5181
intro 5182
dne 5183
mp 119 5184 779
subst 1468 155 1 5178 5185
intro 5186
imp 3244 76
imp 5188 787
spec 212 17 779
spec 5189 99 5190
mp 5170 5191 779
mp 119 5187 5192
mp 91 779 5193
intro 5194
mp 379 779 779
intro 5196
intro 5197
mp 382 779 5198
intro 5199
dne 5200
mp 302 5201 779
subst 218 1 17 5202 1947
mp 304 779 779
intro 5204
intro 5205
mp 308 779 5206
intro 5207
dne 5208
mp 302 5209 779
subst 1468 17 1 5203 5210
mp 91 779 5211
intro 5212
mp 5170 5195 5213
intro 5214
dne 5215
intro 5216
intro 5217
gen 5218
gen 5219
gen 5220
gen 5221
mp 408 5169 5222
intro 5223
= 155 6
inj 17 5
law 5226
imp 4091 363
imp 2293 365
imp 3244 367
imp 5230 76
imp 5229 5231
imp 5232 76
imp 5233 76
imp 5228 5234
imp 5235 76
= 155 180
imp 4091 5237
= 155 0
imp 2293 5239
= 155 1
imp 3244 5241
imp 5242 76
imp 5240 5243
imp 5244 76
imp 5245 76
imp 5238 5246
imp 5247 76
= 237 6
imp 576 5249
= 237 0
imp 1670 5251
= 1649 17
imp 5253 76
all 5254
imp 5255 76
= 237 5
imp 5256 5257
imp 5258 76
imp 5252 5259
imp 5260 76
imp 5261 76
imp 5250 5262
imp 5263 76
imp 576 220
imp 1670 178
imp 5256 218
imp 5267 76
imp 5266 5268
imp 5269 76
imp 5270 76
imp 5265 5271
imp 5272 76
= 237 1
imp 5273 5274
imp 5264 5275
imp 603 305
imp 2002 327
= 2097 99
imp 5279 76
all 5280
imp 5281 76
imp 5282 303
imp 5283 76
imp 5278 5284
imp 5285 76
imp 5286 76
imp 5277 5287
imp 5288 76
imp 603 342
imp 2002 178
imp 5282 345
imp 5292 76
imp 5291 5293
imp 5294 76
imp 5295 76
imp 5290 5296
imp 5297 76
imp 5298 91
imp 5289 5299
all 5300
imp 894 305
= 17 439
imp 5303 327
= 2413 99
imp 5305 76
all 5306
imp 5307 76
imp 5308 303
imp 5309 76
imp 5304 5310
imp 5311 76
imp 5312 76
imp 5302 5313
imp 5314 76
imp 894 342
imp 5303 178
imp 5308 345
imp 5318 76
imp 5317 5319
imp 5320 76
imp 5321 76
imp 5316 5322
imp 5323 76
imp 5324 91
imp 5315 5325
all 5326
all 5327
spec 357 99 779
spec 5328 1 5329
spec 5301 155 5330
spec 5276 6 5331
= 330 473
imp 5333 76
all 5334
imp 5335 76
imp 5336 2293
= 479 114
imp 5338 76
all 5339
imp 5340 76
imp 5341 2295
imp 5342 76
imp 5337 5343
imp 5344 76
= 237 180
imp 595 5346
imp 1481 5251
imp 3842 5274
imp 5349 76
imp 5348 5350
imp 5351 76
imp 5352 76
imp 5347 5353
imp 5354 76
imp 5345 5355
imp 886 363
imp 1980 365
imp 4400 367
imp 5359 76
imp 5358 5360
imp 5361 76
imp 5362 76
imp 5357 5363
imp 5364 76
imp 1625 5365
all 5366
spec 377 99 779
spec 5367 17 5368
spec 5356 1 5369
mp 383 5370 779
mp 5248 5332 5371
imp 595 5237
imp 1481 5239
imp 3842 5241
imp 5375 76
imp 5374 5376
imp 5377 76
imp 5378 76
imp 5373 5379
imp 5380 76
imp 487 5381
spec 5367 5 5368
spec 5382 1 5383
mp 396 5384 779
mp 5236 5372 5385
mp 5225 5227 5386
intro 5387
intro 5388
gen 5389
gen 5390
gen 5391
gen 5392
mp 402 5224 5393
intro 5394
subst 218 1 6 3258 1947
= 6 17
imp 5397 365
= 6 6
imp 3240 5399
imp 5400 76
imp 5398 5401
imp 5402 76
s 155
+ 5404 1
= 5405 99
imp 5406 76
all 5407
imp 5408 76
s 6
= 6 5410
imp 5409 5411
= 298 99
imp 5413 76
all 5414
imp 5415 76
spec 168 17 779
= 330 237
imp 5418 76
all 5419
imp 5420 76
imp 313 3244
imp 5421 5422
imp 95 3842
imp 5256 5424
all 5425
spec 112 155 779
spec 5426 6 5427
spec 5423 17 5428
mp 3240 5429 779
= 156 5404
imp 5431 76
all 5432
imp 5433 76
s 237
= 298 5435
imp 5436 76
all 5437
imp 5438 76
+ 5435 1
= 5440 5
imp 5441 76
all 5442
imp 5443 76
imp 5444 313
imp 5439 5445
= 330 17
imp 5447 76
all 5448
imp 5449 76
imp 95 3244
imp 5450 5451
all 5452
spec 112 6 779
spec 5453 5410 5454
spec 5446 17 5455
spec 89 6 779
mp 5434 5456 5457
mp 5409 5458 779
mp 217 5430 5459
mp 5416 5417 5460
intro 5461
dne 5462
intro 5463
mp 5412 779 5464
mp 3240 3248 779
refl 6
law 5467
subst 342 6 17 779 5468
mp 3236 5466 5469
intro 5470
dne 5471
intro 5472
mp 5398 779 5473
intro 5468
mp 5400 5474 5475
intro 5476
mp 5403 5465 5477
intro 5478
subst 5248 6 1 5396 5479
intro 5480
mp 3240 5481 3250
intro 5482
mp 104 5483 3268
mp 374 779 5484
intro 5485
imp 303 365
= 6 5
imp 4112 5488
imp 5489 76
imp 5487 5490
imp 5491 76
imp 217 5399
mp 5493 779 5475
mp 303 3285 779
intro 5495
dne 5496
intro 5497
mp 5487 779 5498
= 156 17
imp 5500 76
all 5501
imp 5502 76
spec 168 5 779
imp 297 313
imp 302 5505
spec 5453 17 5454
spec 5506 5 5507
mp 217 5508 779
= 100 237
imp 5510 76
all 5511
imp 5512 76
= 115 329
imp 5514 76
all 5515
imp 5516 76
imp 3244 297
imp 5517 5518
= 479 17
imp 5520 76
all 5521
imp 5522 76
imp 95 1473
imp 5523 5524
all 5525
spec 112 17 779
spec 5526 155 5527
spec 5519 5 5528
spec 89 17 779
mp 5513 5529 5530
mp 4112 5531 779
mp 104 5509 5532
mp 5503 5504 5533
intro 5534
dne 5535
intro 5536
mp 5489 5499 5537
intro 5538
mp 5492 5494 5539
intro 5540
subst 5248 5 1 3280 5541
mp 374 779 5542
intro 5543
mp 3235 5486 5544
intro 5545
dne 5546
intro 5547
gen 5548
gen 5549
gen 5550
mp 378 5395 5551
intro 5552
imp 326 76
mp 334 779 779
subst 218 1 17 5555 1947
subst 1468 17 1 5556 5555
intro 5557
imp 1994 76
imp 2264 76
imp 5560 3842
imp 1473 5561
spec 197 99 779
spec 5562 17 5563
mp 119 5564 5192
subst 1481 99 17 779 2676
mp 326 779 5566
intro 5567
mp 5559 5565 5568
mp 334 5558 5569
mp 91 779 5570
intro 5571
mp 326 779 779
subst 218 1 0 5573 1947
subst 1468 0 1 5574 5573
mp 91 779 5575
intro 5576
mp 5554 5572 5577
intro 5578
dne 5579
mp 91 779 5580
intro 5581
mp 302 779 779
subst 218 1 155 5583 1947
subst 1468 155 1 5584 5583
mp 91 779 5585
intro 5586
mp 5170 5582 5587
intro 5588
dne 5589
intro 5590
mp 346 779 779
intro 5592
intro 5593
mp 348 779 5594
intro 5595
dne 5596
mp 346 5591 5597
intro 5598
mp 344 779 779
intro 5600
intro 5601
mp 348 779 5602
intro 5603
dne 5604
mp 344 5599 5605
intro 5606
mp 349 779 779
intro 5608
intro 5609
mp 351 779 5610
intro 5611
dne 5612
mp 349 5607 5613
intro 5614
mp 343 779 779
intro 5616
intro 5617
mp 351 779 5618
intro 5619
dne 5620
mp 343 5615 5621
intro 5622
mp 352 5623 779
intro 5624
mp 335 779 779
intro 5626
intro 5627
mp 337 779 5628
intro 5629
dne 5630
mp 335 5625 5631
intro 5632
mp 328 779 779
intro 5634
intro 5635
mp 337 779 5636
intro 5637
dne 5638
mp 328 5633 5639
intro 5640
mp 338 779 779
intro 5642
intro 5643
mp 340 779 5644
intro 5645
dne 5646
mp 338 5641 5647
intro 5648
mp 325 779 779
intro 5650
intro 5651
mp 340 779 5652
intro 5653
dne 5654
mp 325 5649 5655
intro 5656
mp 341 5657 779
intro 5658
intro 5659
gen 5660
gen 5661
gen 5662
gen 5663
mp 358 5553 5664
intro 5665
= 7 155
imp 5667 76
all 5668
imp 5669 76
subst 345 5 155 5185 2671
s 329
+ 5672 1
= 5673 6
imp 5674 76
all 5675
imp 5676 76
imp 3244 5677
spec 162 155 779
spec 5678 1 5679
mp 313 5680 779
subst 5670 155 5 5671 5681
intro 5682
mp 314 779 5683
= 5440 6
imp 5685 76
all 5686
imp 5687 76
imp 5677 3244
spec 292 155 779
spec 5689 1 5690
subst 5670 5 155 5185 779
mp 5688 5691 5692
intro 5693
mp 315 5684 5694
intro 5695
intro 5696
mp 119 5697 5192
mp 318 779 5698
intro 5699
subst 345 5 17 5210 2671
spec 5426 1 5427
spec 5452 180 5702
mp 313 5703 779
spec 89 1 779
mp 89 5704 5705
subst 5670 17 5 5701 5706
intro 5707
mp 314 779 5708
imp 1473 3244
imp 5336 5710
spec 5426 99 5427
spec 5711 1 5712
mp 302 5713 779
mp 297 5714 779
intro 5715
mp 315 5709 5716
intro 5717
mp 318 779 5718
intro 5719
mp 5170 5700 5720
intro 5721
dne 5722
intro 5723
intro 5724
gen 5725
gen 5726
gen 5727
gen 5728
mp 324 5666 5729
intro 5730
+ 17 230
+ 5732 1
+ 5 230
= 5733 5734
imp 5735 76
all 5736
imp 5737 76
+ 114 5
+ 5739 1
= 5740 18
imp 5741 76
all 5742
imp 5743 76
imp 5744 392
all 5745
spec 153 5 779
spec 5746 1 5747
spec 151 230 5748
= 156 5734
imp 5750 76
all 5751
imp 5752 76
= 5733 155
imp 5754 76
all 5755
imp 5756 76
+ 99 230
+ 5758 1
= 5759 237
imp 5760 76
all 5761
imp 5762 76
= 5759 5
imp 5764 76
all 5765
imp 5766 76
imp 313 5767
imp 5763 5768
+ 1 230
+ 114 230
+ 5771 1
= 5772 17
imp 5773 76
all 5774
imp 5775 76
= 5772 5
imp 5777 76
all 5778
imp 5779 76
imp 95 5780
imp 5776 5781
all 5782
spec 112 5734 779
spec 5783 6 5784
spec 5769 5770 5785
= 5734 6
= 5732 1
imp 5788 5767
spec 97 5734 779
spec 5789 6 5790
+ 230 5
= 25 42
spec 15 5 779
spec 5793 230 5794
= 1 5732
+ 5 0
s 5797
+ 17 0
s 5799
= 5800 180
add0 5
law 5802
refl 5798
law 5804
subst 5801 5797 5 5803 5805
addS 5 0
law 5807
subst 5788 5798 6 5806 5808
refl 5734
law 5810
subst 5796 5734 6 5809 5811
subst 5241 5734 5792 5795 5812
subst 342 6 5792 5813 5468
subst 5788 5792 6 5814 5795
mp 5787 5791 5815
mp 5757 5786 5816
= 7 5734
imp 5818 76
all 5819
imp 5820 76
imp 173 313
imp 3240 5822
spec 5453 180 5454
spec 5823 5770 5824
mp 160 5825 779
= 180 5770
imp 367 173
spec 97 180 779
spec 5828 5770 5829
= 1 5734
spec 15 1 779
spec 14 230 5832
refl 5770
law 5834
subst 5831 5770 231 5833 5835
= 5734 1
+ 1 0
s 5838
= 5798 180
add0 1
law 5841
refl 5839
law 5843
subst 5840 5838 1 5842 5844
addS 1 0
law 5846
subst 5837 5839 180 5845 5847
subst 5831 5770 180 5848 5835
subst 367 5770 231 5833 5849
subst 367 231 5770 5836 5850
mp 5827 5830 5851
mp 5821 5826 5852
mp 5753 5817 5853
mp 5738 5749 5854
intro 5855
gen 5856
gen 5857
mp 293 5731 5858
intro 5859
imp 270 76
all 5861
= 3299 17
imp 5863 76
all 5864
imp 5865 76
imp 5866 76
imp 744 5867
imp 5868 76
imp 5869 76
all 5870
imp 5871 76
* 180 5
spec 254 5873 779
spec 5872 17 5874
imp 752 76
all 5876
imp 5877 76
spec 5876 1 779
imp 3306 752
* 155 473
s 5881
= 7 5882
imp 5883 76
all 5884
imp 5885 76
* 5882 1
+ 5887 5
= 5888 439
imp 5889 76
all 5890
imp 5891 76
imp 5892 76
imp 5886 5893
imp 5894 76
* 1 5882
+ 5896 5
= 439 5897
imp 5898 76
all 5899
imp 5900 76
imp 5901 76
imp 5886 5902
imp 5903 76
imp 5895 5904
all 5905
= 263 417
imp 5907 76
all 5908
imp 5909 76
imp 5910 76
imp 261 5911
imp 5912 76
= 417 272
imp 5914 76
all 5915
imp 5916 76
imp 5917 76
imp 261 5918
imp 5919 76
imp 5913 5920
all 5921
all 5922
spec 283 99 779
spec 5923 17 5924
spec 5906 5 5925
spec 5880 1 5926
mp 270 5927 779
mp 279 5879 5928
intro 5929
mp 5878 779 5930
intro 5931
gen 5932
mp 5862 5875 5933
intro 5934
dne 5935
gen 5936
gen 5937
gen 5938
mp 290 5860 5939
intro 5940
mp 269 779 3454
intro 5942
dne 5943
mp 261 779 5944
mp 267 779 779
intro 5946
intro 5947
mp 269 779 5948
intro 5949
dne 5950
spec 735 1 779
= 473 1
= 1 3467
subst 5954 263 114 779 3477
subst 5953 263 272 3478 5955
mp 273 5952 5956
intro 5957
mp 737 779 5958
intro 5959
gen 5960
mp 266 5951 5961
intro 5962
dne 5963
mp 276 5945 5964
intro 5965
intro 5966
gen 5967
gen 5968
gen 5969
gen 5970
mp 284 5941 5971
intro 5972
= 243 155
imp 5974 76
all 5975
imp 5976 76
imp 5977 76
imp 241 5978
imp 5979 76
imp 5980 76
all 5981
imp 5982 76
imp 253 5983
all 5984
* 155 1
+ 5986 5
= 5987 0
imp 5988 76
all 5989
imp 5990 76
imp 5991 76
imp 5670 5992
imp 5993 76
imp 5994 76
all 5995
imp 5996 76
ind 253
+ 51 0
= 5999 0
imp 6000 76
all 6001
imp 6002 76
imp 6003 76
imp 235 6004
imp 6005 76
spec 5995 0 779
spec 235 1 779
mp 235 779 6008
* 180 0
+ 6010 0
= 6011 0
spec 6001 0 779
* 6 0
+ 6014 0
= 6015 1
mul0 180
law 6017
add0 6010
law 6019
subst 6016 6010 0 6018 6020
mp 6012 6013 6021
intro 6022
mp 6003 6009 6023
intro 6024
mp 6006 6007 6025
intro 6026
mp 5997 5998 6027
= 7 329
imp 6029 76
all 6030
imp 6031 76
+ 684 5
= 6033 237
imp 6034 76
all 6035
imp 6036 76
imp 6037 76
imp 6032 6038
imp 6039 76
imp 6040 76
all 6041
imp 6042 76
mp 247 779 779
intro 6044
intro 6045
mp 249 779 6046
intro 6047
dne 6048
+ 3515 5
= 6050 329
imp 6051 76
all 6052
imp 6053 76
imp 6054 76
imp 519 6055
imp 6056 76
imp 6057 76
all 6058
imp 6059 76
= 6 237
imp 6061 76
= 5405 329
imp 6063 76
all 6064
imp 6065 76
+ 684 155
= 6067 237
imp 6068 76
all 6069
imp 6070 76
imp 6071 76
imp 6066 6072
imp 6073 76
spec 6058 6 779
= 156 329
imp 6076 76
all 6077
imp 6078 76
imp 5241 76
imp 6080 5444
imp 313 6081
spec 197 6 779
spec 6082 237 6083
mp 6079 6084 779
mp 6062 6085 779
mp 6066 779 6086
+ 242 6
= 6088 155
spec 6069 1 779
+ 681 155
= 6091 1
s 243
s 3499
= 6094 180
refl 6093
law 6096
subst 6095 243 17 779 6097
addS 242 5
law 6099
subst 6092 6093 155 6098 6100
mp 6089 6090 6101
intro 6102
mp 6071 6087 6103
intro 6104
mp 6074 6075 6105
intro 6106
mp 6060 779 6107
intro 6108
= 231 329
imp 6110 76
all 6111
imp 6112 76
+ 684 0
= 6114 237
imp 6115 76
all 6116
imp 6117 76
imp 6118 76
imp 6113 6119
imp 6120 76
spec 6058 0 779
spec 235 99 779
mp 6113 779 6123
* 237 180
+ 6125 0
= 6126 155
spec 6116 180 779
+ 3948 0
= 6129 1
+ 242 237
= 3788 1
+ 57 1
+ 57 155
= 6133 6134
subst 342 6 237 779 5468
refl 237
law 6137
subst 2089 237 6 6136 6138
+ 51 6
refl 6140
law 6141
subst 6135 6 237 6139 6142
subst 6132 6088 155 6101 6143
mulS 237 1
law 6145
add0 6125
law 6147
subst 6130 6125 6131 6146 6148
subst 6130 6131 155 6144 6149
mp 6127 6128 6150
intro 6151
mp 6118 6124 6152
intro 6153
mp 6121 6122 6154
intro 6155
mp 6060 779 6156
intro 6157
mp 6062 6109 6158
intro 6159
dne 6160
mp 6060 779 6161
intro 6162
gen 6163
mp 246 6049 6164
intro 6165
dne 6166
intro 6167
mp 249 779 3677
intro 6169
dne 6170
mp 241 6168 6171
mp 6043 779 6172
intro 6173
gen 6174
mp 252 779 6175
intro 6176
dne 6177
intro 6178
gen 6179
mp 5985 6028 6180
gen 6181
mp 255 5973 6182
intro 6183
spec 4080 1 4081
spec 84 1 779
mp 84 6185 6186
gen 6187
mp 236 6184 6188
intro 6189
imp 206 4104
imp 95 4102
imp 6192 76
imp 6191 6193
imp 6194 76
spec 225 180 779
mp 6191 779 4186
mp 6192 6197 4128
intro 6198
mp 6195 6196 6199
intro 6200
intro 6201
mp 95 6202 4158
mp 227 779 6203
intro 6204
spec 225 1 779
mp 4173 6206 4188
intro 6207
mp 227 779 6208
intro 6209
mp 4054 6205 6210
intro 6211
dne 6212
gen 6213
gen 6214
mp 229 6190 6215
intro 6216
mp 173 779 4039
intro 6218
dne 6219
intro 6220
gen 6221
gen 6222
mp 213 6217 6223
intro 6224
spec 197 1 779
spec 196 5 6226
imp 108 76
imp 6228 416
spec 193 5 779
spec 6229 1 6230
mp 187 6231 779
mp 191 6227 6232
imp 1468 108
spec 97 5 779
spec 6234 1 6235
subst 218 1 5 779 1947
mp 91 6236 6237
mp 95 779 6238
intro 6239
mp 665 6233 6240
intro 6241
gen 6242
gen 6243
mp 209 6225 6244
intro 6245
spec 5453 1 5454
spec 4114 5 6247
mp 95 4155 779
mp 174 6249 779
mp 173 6248 6250
mp 191 6251 779
mp 5503 5504 6252
intro 6253
dne 6254
intro 6255
intro 6256
gen 6257
gen 6258
mp 202 6246 6259
intro 6260
mp 179 4201 779
spec 332 1 779
+ 329 5
= 6264 1
= 1 120
refl 122
law 6267
subst 6266 122 17 779 6268
refl 17
law 6270
subst 2293 17 122 6269 6271
= 6264 115
+ 230 3502
+ 99 180
+ 114 6
= 1 6276
= 6276 1
+ 99 231
+ 114 5792
= 6280 1
+ 230 100
+ 230 5739
= 6283 231
= 115 3501
spec 15 99 779
spec 6285 1 6286
refl 6282
law 6288
subst 6284 100 3502 6287 6289
+ 114 231
+ 230 115
= 6291 6292
+ 473 8
+ 5 479
= 6294 6295
all 6296
spec 34 99 779
spec 6297 230 6298
spec 6293 1 6299
subst 6281 6282 6274 6290 6300
= 6276 115
refl 6275
law 6303
subst 6302 180 231 5850 6304
subst 6278 6279 6274 6301 6305
subst 6277 6275 6274 6306 6304
+ 230 99
+ 6308 1
+ 230 114
+ 6310 5
= 6311 1
+ 6310 1
= 6313 6292
+ 5792 1
+ 230 8
= 6315 6316
all 6317
spec 23 230 779
spec 6318 99 6319
spec 6314 1 6320
subst 6312 6282 6274 6290 6321
= 6264 13
= 329 1
spec 6285 230 6286
= 1 5771
= 5771 1
+ 99 0
s 6328
+ 114 0
s 6330
= 6331 180
add0 99
law 6333
refl 6329
law 6335
subst 6332 6328 99 6334 6336
addS 99 0
law 6338
subst 6327 6329 237 6337 6339
refl 5758
law 6341
subst 6326 5758 237 6340 6342
subst 6324 5758 6308 6325 6343
refl 298
law 6345
subst 6323 237 6308 6344 6346
subst 6265 6309 6274 6322 6347
subst 6265 6274 6275 6307 6348
subst 6273 180 5 4101 6349
subst 6265 122 17 6272 6350
mp 4109 6263 6351
intro 6352
mp 334 779 6353
intro 6354
gen 6355
mp 183 6262 6356
intro 6357
dne 6358
mp 4112 779 6359
intro 6360
= 99 100
= 1 6328
add0 17
law 6364
refl 5799
law 6366
subst 6363 5799 17 6365 6367
subst 6362 0 1 4208 6368
subst 1971 25 5 779 6369
mp 37 779 6370
intro 6371
dne 6372
mp 4112 779 6373
intro 6374
mp 179 6361 6375
intro 6376
dne 6377
mp 4112 779 6378
intro 6379
gen 6380
mp 94 779 6381
intro 6382
dne 6383
intro 6384
intro 6385
gen 6386
gen 6387
mp 198 6261 6388
intro 6389
= 8 155
imp 6391 76
all 6392
imp 6393 76
imp 210 6394
all 6395
imp 193 6396
all 6397
imp 84 76
= 8 0
imp 6400 76
all 6401
imp 6402 76
imp 6399 6403
all 6404
ind 193
mp 84 779 6186
intro 6407
dne 6408
intro 6409
gen 6410
mp 6405 6406 6411
= 25 237
imp 6413 76
all 6414
imp 6415 76
= 8 329
imp 6417 76
all 6418
imp 6419 76
spec 162 1 779
spec 161 17 6421
imp 297 76
imp 6423 787
spec 6424 1 779
spec 1953 1 1954
mp 108 6426 779
subst 3244 180 5 4101 6427
mp 4112 779 6428
intro 6429
mp 6228 6425 6430
mp 416 6422 6431
subst 6420 180 5 4101 6432
mp 6416 779 6433
intro 6434
gen 6435
mp 183 6262 6436
intro 6437
dne 6438
mp 6394 779 6439
intro 6440
= 8 237
imp 6442 76
all 6443
imp 6444 76
spec 84 6 779
subst 6445 0 1 4208 6446
mp 6394 779 6447
intro 6448
mp 179 6441 6449
intro 6450
dne 6451
intro 6452
gen 6453
intro 6454
gen 6455
mp 6398 6412 6456
mp 194 6390 6457
intro 6458
= 180 0
imp 6460 76
imp 363 76
all 6462
imp 6463 76
imp 6461 6464
imp 185 6465
all 6466
= 0 0
imp 6468 76
= 0 180
imp 6470 76
all 6471
imp 6472 76
imp 6469 6473
ind 185
refl 0
law 6476
mp 6468 779 6477
intro 6478
dne 6479
intro 6480
mp 6474 6475 6481
spec 6462 1 779
mp 4102 6483 4127
intro 6484
intro 6485
intro 6486
gen 6487
mp 6467 6482 6488
mp 186 6459 6489
intro 6490
mp 173 6248 779
spec 97 1 779
spec 96 5 6493
mp 218 6494 4160
mp 191 6492 6495
mp 5503 5504 6496
intro 6497
intro 6498
gen 6499
gen 6500
mp 177 6491 6501
intro 6502
nz 1
law 6504
+ 5 180
= 6506 5797
+ 1 6
= 6508 5838
imp 6509 365
+ 1 155
= 6511 13
= 155 5
imp 6512 6513
all 6514
spec 46 180 779
spec 6515 0 6516
spec 6510 5 6517
+ 17 6
= 6519 1
+ 155 5
= 6521 1
= 1 5799
refl 5797
law 6524
subst 6523 5797 5 5803 6525
subst 6522 5 5797 6526 779
+ 230 13
= 1 6521
+ 230 17
+ 6530 5
= 6531 1
+ 230 18
= 6533 231
spec 5793 1 5794
refl 6316
law 6536
subst 6534 8 13 6535 6537
+ 6530 1
+ 230 25
= 6539 6540
spec 6318 5 6319
spec 6541 1 6542
subst 6532 6316 6528 6538 6543
= 6521 13
refl 7
law 6546
subst 6545 6 5792 5813 6547
subst 6522 6315 6528 6544 6548
subst 6529 7 6528 6549 6547
+ 5 231
+ 17 5792
= 6552 1
+ 17 231
= 6554 6540
+ 99 8
+ 5 100
= 6556 6557
all 6558
spec 34 5 779
spec 6559 230 6560
spec 6555 1 6561
subst 6553 6316 6528 6538 6562
= 6519 25
refl 6506
law 6565
subst 6564 180 231 5850 6566
subst 6520 6551 6528 6563 6567
subst 6520 6528 7 6550 6568
subst 6520 7 5797 6527 6569
mp 6507 6518 6570
mp 6460 6505 6571
mp 76 779 6572
intro 6573
gen 6574
mp 166 779 6575
intro 6576
dne 6577
intro 6578
gen 6579
mp 169 6503 6580
intro 6581
spec 3238 1 779
+ 237 5
= 6584 180
= 1 122
refl 25
law 6587
subst 6586 25 5 779 6588
subst 345 5 25 6589 2671
= 6584 1
+ 230 42
s 25
s 122
= 1 6594
= 6594 1
+ 42 230
+ 5 99
+ 6598 230
= 6599 1
+ 1 6530
= 6551 6316
spec 34 1 779
spec 33 230 6603
spec 6602 17 6604
+ 1 5732
+ 5 5758
= 6607 8
= 100 3502
spec 15 17 779
spec 6609 230 6610
refl 6606
law 6612
subst 6608 5732 6530 6611 6613
+ 6598 1
= 6615 6557
spec 23 1 779
spec 22 17 6617
spec 6616 230 6618
subst 6600 6606 6601 6614 6619
subst 6600 6601 6592 6605 6620
s 42
= 1 6599
+ 42 0
s 6624
+ 6598 0
s 6626
= 6627 180
add0 42
law 6629
refl 6625
law 6631
subst 6628 6624 42 6630 6632
addS 42 0
law 6634
subst 6600 6625 6622 6633 6635
refl 6597
law 6637
subst 6623 6597 6622 6636 6638
= 6594 180
spec 6609 1 6610
refl 6593
law 6642
subst 6640 25 42 6641 6643
subst 6596 6622 6597 6639 6644
subst 6596 6597 6592 6621 6645
subst 6595 6593 6592 6646 6643
+ 6308 5
= 6648 1
+ 230 122
= 6650 231
refl 6540
law 6652
subst 6651 25 42 6641 6653
= 6309 6282
spec 6318 17 6319
spec 6655 1 6656
subst 6649 6540 6592 6654 6657
= 6584 13
= 1 5758
= 5758 1
= 6329 180
refl 5800
law 6663
subst 6662 5799 17 6365 6664
addS 17 0
law 6666
subst 6661 5800 155 6665 6667
refl 5732
law 6669
subst 6660 5732 155 6668 6670
subst 5274 5732 6530 6611 6671
refl 156
law 6673
subst 6659 155 6530 6672 6674
subst 6591 6539 6592 6658 6675
subst 6591 6592 6593 6647 6676
subst 6585 25 5 6590 6677
mp 157 6583 6678
intro 6679
mp 3240 779 6680
intro 6681
gen 6682
mp 94 779 6683
intro 6684
dne 6685
intro 6686
gen 6687
gen 6688
mp 163 6582 6689
intro 6690
spec 117 1 779
+ 100 5
= 6693 18
= 5740 100
= 5739 99
imp 6695 6696
+ 473 17
+ 6698 1
= 6699 8
= 6698 5
imp 6700 6701
all 6702
spec 40 100 779
spec 6703 17 6704
spec 6697 5 6705
+ 5739 17
= 6707 1
+ 1 6598
+ 120 5
= 1 6710
= 6710 1
+ 17 114
+ 6713 5
= 6714 1
+ 5 3502
spec 6559 1 6560
spec 32 99 6717
+ 17 5739
= 6719 25
refl 6557
law 6721
subst 6720 100 3502 6287 6722
+ 6713 1
+ 17 115
= 6724 6725
= 146 6556
all 6727
spec 23 5 779
spec 6728 99 6729
spec 6726 1 6730
subst 6715 6557 6716 6723 6731
subst 6715 6716 6709 6718 6732
= 6710 13
spec 6285 5 6286
refl 146
law 6736
subst 6734 122 6598 6735 6737
subst 6712 6615 6709 6733 6738
subst 6711 146 6709 6739 6737
+ 3502 5
+ 5 114
+ 6742 17
= 6743 1
+ 1 122
+ 5 120
= 6746 8
refl 6745
law 6748
subst 6747 122 6598 6735 6749
+ 6742 1
+ 5 115
= 6751 6752
spec 22 99 6617
spec 6753 5 6754
subst 6744 6745 6709 6750 6755
= 6707 42
refl 6693
law 6758
subst 6757 100 3502 6287 6759
subst 6708 6741 6709 6756 6760
subst 6708 6709 146 6740 6761
subst 6708 146 18 779 6762
mp 6694 6706 6763
mp 101 6692 6764
intro 6765
mp 119 779 6766
intro 6767
gen 6768
mp 149 779 6769
intro 6770
dne 6771
intro 6772
gen 6773
gen 6774
gen 6775
mp 154 6691 6776
intro 6777
* 473 99
+ 6779 1
= 6780 133
imp 6781 76
all 6782
imp 6783 76
* 439 114
+ 6785 1
= 6786 6779
imp 6787 76
all 6788
imp 6789 76
* 5 99
* 114 1
+ 6791 6792
+ 6779 6793
= 6794 133
spec 6788 6793 779
* 17 114
+ 6797 57
+ 6785 6798
* 1 99
= 6799 6800
+ 473 5
+ 439 17
= 1 6803
refl 6802
law 6805
subst 6804 6802 114 779 6806
subst 1980 114 6802 6807 3470
* 6803 5
+ 6797 6809
+ 6785 6810
* 6803 1
= 6811 6812
= 1 5739
refl 100
law 6815
subst 6814 100 17 779 6816
subst 2293 17 100 6817 6271
= 6811 1
* 1 473
* 99 473
+ 6791 6821
+ 6820 6822
+ 57 6823
* 6802 100
* 6803 5739
= 1 6826
= 6826 1
+ 5 473
* 6829 3502
+ 17 439
* 6831 6742
= 6832 1
+ 57 6791
+ 6820 6821
+ 6834 6835
* 5 17
+ 6837 6797
* 5 439
* 114 439
+ 6839 6840
+ 6838 6841
= 6842 1
+ 6791 6835
+ 57 6844
+ 6797 6841
+ 6837 6846
+ 6837 1
= 6847 6848
+ 6839 1
+ 6797 6850
+ 6797 1
+ 6839 6852
= 6851 6853
+ 6821 8
+ 6821 1
+ 5 6856
= 6855 6857
all 6858
spec 34 6791 779
spec 6859 6820 6860
spec 6854 6821 6861
refl 6845
law 6863
subst 6849 6844 6823 6862 6864
+ 6838 1
+ 6837 6852
= 6866 6867
* 17 99
+ 6869 5
+ 6870 1
+ 6869 8
= 6871 6872
all 6873
spec 23 57 779
spec 6874 6791 6875
spec 6868 6835 6876
subst 6843 6845 6824 6865 6877
* 5 3502
* 473 3502
+ 6879 6880
* 17 6742
* 439 6742
+ 6882 6883
= 6884 1
+ 6834 6880
+ 6838 6883
= 6887 6866
= 6883 1
* 473 1
+ 6890 6779
* 439 5
+ 6892 6785
= 6893 1
+ 6820 6779
+ 6839 6785
= 6896 6850
* 439 1
* 1 439
= 6898 6899
spec 59 473 779
spec 6900 99 6901
refl 6895
law 6903
subst 6897 6779 6821 6902 6904
+ 1 6785
= 6893 6906
spec 6900 1 6901
refl 6891
law 6909
subst 6907 6890 6820 6908 6910
subst 6894 6895 6835 6905 6911
* 439 8
+ 6892 6898
= 6913 6914
* 417 8
* 417 5
* 417 1
+ 6917 6918
= 6916 6919
all 6920
spec 67 473 779
spec 6921 1 6922
spec 6915 99 6923
subst 6889 6891 6835 6912 6924
refl 6886
law 6926
subst 6888 6880 6835 6925 6927
+ 1 6883
= 6884 6929
= 6882 1
+ 52 6791
+ 62 6797
+ 1 6797
= 6933 6934
* 1 17
= 63 6936
spec 59 5 779
spec 6937 1 6938
refl 6932
law 6940
subst 6935 52 57 6939 6941
* 99 8
* 99 1
+ 135 6944
= 6943 6945
all 6946
spec 67 5 779
spec 6947 1 6948
spec 65 99 6949
subst 6931 6932 6834 6942 6950
refl 6881
law 6952
subst 6930 6879 6834 6951 6953
subst 6885 6886 6836 6928 6954
* 6831 1
+ 63 6898
= 6956 6957
* 122 1
+ 6944 52
= 6959 6960
all 6961
spec 73 5 779
spec 6962 473 6963
spec 6958 3502 6964
subst 6833 6881 6836 6955 6965
subst 6833 6836 6824 6878 6966
* 6829 100
* 6831 5739
= 6969 6956
refl 6968
law 6971
subst 6970 100 3502 6287 6972
* 1 5739
= 6826 6974
+ 1 439
= 446 6976
spec 15 473 779
spec 6977 5 6978
refl 6825
law 6980
subst 6975 6802 6829 6979 6981
subst 6828 6968 6830 6973 6982
subst 6828 6830 6824 6967 6983
subst 6827 6825 6824 6984 6981
+ 6820 6791
+ 57 6986
+ 6821 6987
+ 6839 6797
+ 6837 6989
+ 6840 6990
= 6991 1
+ 6821 6986
+ 57 6993
+ 6840 6989
+ 6837 6995
= 6996 6848
= 6995 1
+ 6821 6791
+ 6820 6999
+ 6840 6797
+ 6839 7001
= 7002 6850
+ 6840 1
+ 1 6840
= 7004 7005
spec 15 6821 779
spec 7006 6791 7007
refl 7000
law 7009
subst 7003 6999 6822 7008 7010
+ 6840 6850
+ 6839 7004
= 7012 7013
* 473 417
+ 7015 8
+ 7015 1
+ 5 7017
= 7016 7018
all 7019
spec 34 6821 779
spec 7020 6820 7021
spec 7014 6791 7022
subst 6998 7000 6823 7011 7023
refl 6994
law 7025
subst 6997 6993 6823 7024 7026
+ 6840 6848
+ 6837 7004
= 7028 7029
spec 7020 57 7021
spec 7030 6986 7031
subst 6992 6994 6824 7027 7032
* 6802 1
+ 6791 7034
+ 6821 7035
+ 6840 6810
= 7037 7004
= 6810 1
+ 57 6820
+ 6791 7040
+ 6837 6839
+ 6797 7042
= 7043 1
+ 6791 6820
+ 57 7045
+ 6797 6839
+ 6837 7047
= 7048 6848
= 6852 6934
spec 15 6791 779
spec 7050 6820 7051
refl 7046
law 7053
subst 7049 7045 6986 7052 7054
+ 6797 6848
= 7056 6867
spec 6859 57 6860
spec 7057 6820 7058
subst 7044 7046 6987 7055 7059
= 6810 6852
= 6809 1
* 6829 1
* 6831 5
= 7064 1
+ 52 6890
+ 62 6892
= 7067 1
+ 57 6890
+ 6837 6892
= 7070 6848
refl 7069
law 7072
subst 7071 6890 6820 6908 7073
+ 1 6892
= 7067 7075
refl 7066
law 7077
subst 7076 52 57 6939 7078
subst 7068 7069 7040 7074 7079
spec 6958 1 6964
subst 7065 7066 7040 7080 7081
= 6809 57
refl 7034
law 7084
subst 7083 6802 6829 6979 7085
subst 7062 7063 7040 7082 7086
refl 7035
law 7088
subst 7061 7034 7040 7087 7089
subst 7039 7041 6987 7060 7090
refl 7036
law 7092
subst 7038 7035 6987 7091 7093
+ 1 6810
= 6811 7095
+ 6779 7035
refl 7097
law 7098
subst 7096 6779 6821 6902 7099
subst 6819 7036 6988 7094 7100
subst 6819 6988 6824 7033 7101
subst 6819 6824 6825 6985 7102
subst 6813 100 17 6818 7103
subst 6801 6802 114 6808 7104
mp 6795 6796 7105
intro 7106
mp 6790 779 7107
intro 7108
gen 7109
mp 103 779 7110
intro 7111
dne 7112
mp 6784 779 7113
intro 7114
gen 7115
mp 118 779 7116
intro 7117
dne 7118
intro 7119
intro 7120
gen 7121
gen 7122
gen 7123
gen 7124
mp 145 6778 7125
intro 7126
+ 473 99
+ 7128 1
= 7129 120
imp 7130 76
all 7131
imp 7132 76
+ 439 114
+ 7134 1
= 7135 7128
imp 7136 76
all 7137
imp 7138 76
+ 7128 8
= 7140 120
spec 7137 8 779
+ 7134 18
= 7143 3502
+ 6803 1
= 7143 7145
= 7143 1
+ 99 473
+ 5 7148
+ 1 7149
+ 6802 100
+ 6803 5739
= 1 7152
= 7152 1
+ 6829 3502
+ 6831 6742
= 7156 1
+ 1 7148
+ 5 7158
spec 32 7148 6717
+ 473 3502
+ 5 7161
+ 439 6742
+ 17 7163
= 7164 25
= 7163 1
+ 1 7128
+ 5 7134
= 7168 8
spec 6977 99 6978
refl 7167
law 7171
subst 7169 7128 7148 7170 7172
+ 439 8
+ 5 446
= 7174 7175
+ 417 8
+ 5 808
= 7177 7178
all 7179
spec 34 473 779
spec 7180 1 7181
spec 7176 99 7182
subst 7166 7167 7158 7173 7183
refl 7162
law 7185
subst 7165 7161 7158 7184 7186
+ 6831 1
+ 17 446
= 7188 7189
spec 6728 473 6729
spec 7190 3502 7191
subst 7157 7162 7159 7187 7192
subst 7157 7159 7150 7160 7193
+ 6829 100
+ 6831 5739
= 7196 7188
refl 7195
law 7198
subst 7197 100 3502 6287 7199
+ 1 5739
= 7152 7201
refl 7151
law 7203
subst 7202 6802 6829 6979 7204
subst 7154 7195 7155 7200 7205
subst 7154 7155 7150 7194 7206
subst 7153 7151 7150 7207 7204
+ 7148 13
+ 114 439
+ 5 17
+ 7210 7211
= 7212 1
+ 1 6829
+ 99 7214
+ 5 6831
+ 114 7216
= 7217 1
+ 99 6829
+ 1 7219
+ 114 6831
+ 5 7221
= 7222 8
+ 114 25
= 7224 6725
spec 6297 5 6298
spec 7225 473 7226
refl 7220
law 7228
subst 7223 7219 7149 7227 7229
+ 114 8
= 7231 6752
spec 6297 1 6298
spec 7232 6829 7233
subst 7218 7220 7150 7230 7234
+ 473 13
+ 99 7236
+ 439 7211
+ 114 7238
= 7239 115
= 7238 1
+ 1 6802
+ 5 6803
= 7243 8
refl 7242
law 7245
subst 7244 6802 6829 6979 7246
spec 7176 5 7182
subst 7241 7242 7214 7247 7248
refl 7237
law 7250
subst 7240 7236 7214 7249 7251
+ 7210 1
+ 114 446
= 7253 7254
+ 6802 1
= 7256 6294
all 7257
spec 23 99 779
spec 7258 473 7259
spec 7255 13 7260
subst 7213 7237 7215 7252 7261
subst 7213 7215 7150 7235 7262
+ 7148 8
+ 7210 18
= 7265 7253
refl 7264
law 7267
subst 7266 8 13 6535 7268
+ 1 18
= 7143 7270
refl 7140
law 7272
subst 7271 7128 7148 7170 7273
subst 7147 7264 7209 7269 7274
subst 7147 7209 7150 7263 7275
subst 7147 7150 7151 7208 7276
subst 7146 100 17 6818 7277
subst 7144 6802 114 6808 7278
mp 7141 7142 7279
intro 7280
mp 7139 779 7281
intro 7282
gen 7283
mp 103 779 7284
intro 7285
dne 7286
mp 7133 779 7287
intro 7288
gen 7289
mp 118 779 7290
intro 7291
dne 7292
intro 7293
intro 7294
gen 7295
gen 7296
gen 7297
gen 7298
mp 132 7127 7299
intro 7300
= 7231 17
spec 481 8 779
+ 473 18
= 7304 1
= 7304 13
= 1 6698
refl 5739
law 7308
subst 7307 5739 99 779 7309
subst 1481 99 5739 7310 2676
+ 1 6742
+ 6698 5
= 1 7313
= 7313 1
+ 17 473
+ 7316 5
= 7317 1
+ 5 3501
spec 32 114 6717
+ 17 6802
= 7321 25
= 479 3505
spec 15 114 779
spec 7323 1 7324
refl 6752
law 7326
subst 7322 115 3501 7325 7327
+ 7316 1
+ 17 479
= 7329 7330
spec 6728 114 6729
spec 7331 1 7332
subst 7318 6752 7319 7328 7333
subst 7318 7319 7312 7320 7334
= 7313 13
spec 7323 5 7324
refl 5740
law 7338
subst 7336 5739 6742 7337 7339
subst 7315 6751 7312 7335 7340
subst 7314 5740 7312 7341 7339
+ 114 13
+ 473 7211
= 7344 1
+ 5 6698
= 7346 8
refl 7201
law 7348
subst 7347 5739 6742 7337 7349
all 7176
spec 34 114 779
spec 7351 1 7352
spec 6296 5 7353
subst 7345 7201 7312 7350 7354
= 7304 479
refl 7231
law 7357
subst 7356 8 13 6535 7358
subst 7305 7343 7312 7355 7359
subst 7305 7312 5740 7342 7360
subst 7306 5739 99 7311 7361
subst 7305 100 17 6818 7362
mp 7302 7303 7363
intro 7364
mp 483 779 7365
intro 7366
gen 7367
mp 103 779 7368
intro 7369
dne 7370
mp 392 779 7371
intro 7372
gen 7373
mp 103 779 7374
intro 7375
dne 7376
intro 7377
intro 7378
gen 7379
gen 7380
gen 7381
mp 113 7301 7382
intro 7383
= 5797 1
spec 93 0 779
= 5799 1
subst 7387 5 1 779 5803
mp 7385 7386 7388
intro 7389
intro 7390
gen 7391
gen 7392
mp 98 7384 7393
intro 7394
= 5770 180
spec 87 230 779
subst 220 180 231 5850 4127
subst 5837 231 180 7398 5833
mp 7396 7397 7399
intro 7400
gen 7401
mp 90 7395 7402
intro 7403
spec 82 1 779
spec 3 1 779
mp 3 7405 7406
intro 7407
gen 7408
mp 85 7404 7409
intro 7410
= 5838 1
spec 77 0 779
mp 7412 7413 5842
intro 7414
gen 7415
mp 80 7411 7416
intro 7417
+ 99 17
* 7419 5
= 7420 1
* 1 18
* 5 7419
= 7423 1
+ 6936 57
+ 6791 6837
= 7426 1
+ 63 57
+ 135 6837
+ 135 1
= 7429 7430
spec 59 1 779
spec 58 5 7432
refl 7428
law 7434
subst 7431 57 52 7433 7435
+ 1 6837
= 7426 7437
spec 58 17 7432
refl 7425
law 7440
subst 7438 6936 63 7439 7441
subst 7427 7428 70 7436 7442
* 5 100
+ 6791 52
= 7444 7445
spec 67 1 779
spec 66 17 7447
spec 7446 5 7448
subst 7424 7425 70 7443 7449
* 7419 1
* 1 7419
= 7451 7452
spec 59 18 779
spec 7453 1 7454
subst 7421 7422 70 7450 7455
gen 7456
gen 7457
gen 7458
mp 74 7418 7459
intro 7460
* 17 6506
* 17 180
+ 62 7463
= 7462 7464
imp 65 7465
all 7466
* 5 5838
* 5 0
+ 52 7469
= 7468 7470
ind 65
* 17 5797
= 7473 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 7477 7478
* 17 0
= 1 7480
mul0 5
law 7482
refl 7469
law 7484
subst 7481 7469 0 7483 7485
refl 7476
law 7487
subst 7479 0 7469 7486 7488
= 1 7477
add0 52
law 7491
subst 7490 7476 52 7492 7488
subst 7475 7476 7470 7489 7493
= 7473 63
refl 7468
law 7496
subst 7495 5838 1 5842 7497
subst 7474 52 7470 7494 7498
mp 7471 7472 7499
* 99 6519
= 7501 1
* 17 9
s 18
* 99 7504
= 7505 1
+ 61 17
* 99 18
+ 7508 99
= 7509 1
+ 64 17
* 99 17
+ 7512 135
+ 7513 99
= 7514 1
+ 63 17
+ 62 7516
+ 135 99
+ 7512 7518
+ 7512 1
= 7519 7520
* 99 6
= 1 7522
mulS 17 1
law 7524
refl 7463
law 7526
subst 7523 7463 7516 7525 7527
refl 7517
law 7529
subst 7521 7516 7463 7528 7530
+ 7513 1
+ 7512 7430
= 7532 7533
* 114 99
+ 7535 5
+ 7536 1
+ 7535 8
= 7537 7538
all 7539
spec 23 62 779
spec 7540 63 7541
spec 7534 17 7542
subst 7515 7517 7464 7531 7543
= 7509 3502
refl 7507
law 7546
subst 7545 61 64 779 7547
subst 7510 7511 7464 7544 7548
mulS 17 8
law 7550
subst 7506 7507 7464 7549 7551
= 7501 6944
addS 5 1
law 7554
refl 7462
law 7556
subst 7553 6506 9 7555 7557
subst 7502 7503 7464 7552 7558
intro 7559
gen 7560
mp 7467 7500 7561
gen 7562
gen 7563
mp 68 7461 7564
intro 7565
* 5 180
= 7567 5873
imp 58 7568
all 7569
* 1 0
= 7571 48
ind 58
= 7469 1
* 0 5
= 1 7575
spec 49 1 779
refl 48
law 7578
subst 7576 48 0 7577 7579
mul0 1
law 7581
subst 7574 0 48 7580 7582
mp 7572 7573 7583
* 17 6
= 7585 1
+ 52 5
+ 62 17
= 7588 1
+ 57 5
* 6 17
= 1 7591
spec 55 1 779
spec 54 5 7593
refl 5873
law 7595
subst 7592 5873 7590 7594 7596
= 7588 42
refl 7587
law 7599
subst 7598 52 57 779 7600
subst 7589 7590 5873 7597 7601
mulS 5 1
law 7603
subst 7586 7587 5873 7602 7604
intro 7605
gen 7606
mp 7570 7584 7607
gen 7608
mp 60 7566 7609
intro 7610
* 6 180
+ 7567 180
= 7612 7613
imp 54 7614
all 7615
+ 7571 0
= 6010 7617
ind 54
= 6014 1
+ 7469 0
= 1 7621
add0 7571
law 7623
refl 7617
law 7625
subst 7622 7617 7571 7624 7626
= 1 7469
refl 7571
law 7629
subst 7628 7571 0 7582 7630
subst 4202 7571 7617 7627 7631
subst 7620 0 7617 7632 6018
mp 7618 7619 7633
* 155 6
= 7635 1
* 155 5
+ 7637 155
= 7638 1
+ 53 6
+ 62 5
+ 7641 155
= 7642 1
+ 53 5
s 7644
+ 7641 17
s 7646
= 7647 1
+ 7587 1
s 7649
+ 7588 5
s 7651
= 7652 1
+ 7587 180
+ 7588 6
= 7655 6508
= 1 7585
refl 7567
law 7658
subst 7657 7567 7587 7604 7659
refl 7654
law 7661
subst 7656 7587 7567 7660 7662
= 1 7655
addS 7587 1
law 7665
subst 7664 7654 7650 7666 7662
subst 7653 7654 7613 7663 7667
= 7647 180
+ 7641 1
+ 7478 5
= 7670 7671
+ 7512 5
+ 7673 1
+ 7520 5
= 7674 7675
all 7676
spec 29 52 779
spec 7677 1 7678
spec 7672 5 7679
refl 7645
law 7681
subst 7669 7644 7649 7680 7682
subst 7648 7650 7613 7668 7683
addS 53 5
law 7685
subst 7643 7645 7613 7684 7686
= 7638 6511
subst 7688 51 53 779 6142
subst 7639 7640 7613 7687 7689
mulS 6 1
law 7691
subst 7636 6140 7613 7690 7692
intro 7693
gen 7694
mp 7616 7634 7695
gen 7696
mp 56 7611 7697
intro 7698
* 0 180
= 7700 0
imp 49 7701
all 7702
* 0 0
= 7704 0
ind 49
mul0 0
law 7707
mp 7705 7706 7708
* 0 6
= 7710 1
+ 48 0
+ 7575 0
= 7713 1
add0 48
law 7715
subst 7714 48 0 779 7716
mulS 0 1
law 7718
subst 7711 7712 0 7717 7719
intro 7720
gen 7721
mp 7703 7709 7722
mp 50 7699 7723
intro 7724
= 100 25
imp 7726 1994
= 115 8
imp 7728 2271
all 7729
spec 40 17 779
spec 7730 5 7731
spec 7727 1 7732
= 122 1
= 6598 1
spec 14 5 5832
subst 7735 13 8 7736 779
subst 7734 42 8 7737 6641
mp 36 7733 7738
intro 7739
gen 7740
gen 7741
gen 7742
mp 47 7725 7743
intro 7744
+ 17 180
= 7746 6506
imp 7747 37
imp 38 7748
all 7749
= 5797 5838
imp 7751 91
ind 38
subst 7387 5838 1 5842 779
subst 1468 5797 1 7754 6526
intro 7755
mp 7752 7753 7756
= 6593 9
inj 25 8
law 7759
+ 99 6
= 7761 1
subst 7762 6506 9 7555 779
= 1 7761
addS 17 1
law 7765
refl 7746
law 7767
subst 7764 7746 6593 7766 7768
subst 6596 7746 9 7763 7769
mp 7758 7760 7770
mp 36 779 7771
intro 7772
intro 7773
gen 7774
mp 7750 7757 7775
gen 7776
gen 7777
mp 41 7745 7778
intro 7779
+ 99 18
= 7781 1
+ 7419 5
= 7783 1
+ 7211 1
+ 17 99
+ 7786 1
+ 17 100
= 7787 7788
spec 6728 17 6729
spec 7789 1 7790
= 7783 13
spec 6609 5 6610
refl 19
law 7794
subst 7792 18 7211 7793 7795
subst 7784 7785 31 7791 7796
= 1 7783
+ 7419 1
+ 99 25
= 7799 7800
= 5740 7231
all 7802
spec 23 17 779
spec 7803 5 7804
spec 7801 1 7805
subst 7798 19 20 7806 7795
subst 7782 19 31 7797 7807
gen 7808
gen 7809
gen 7810
mp 35 7780 7811
intro 7812
+ 17 13
+ 122 17
= 1 7815
spec 7803 1 7804
spec 6727 5 7817
refl 26
law 7819
subst 7816 26 7814 7818 7820
= 7781 100
refl 20
law 7823
subst 7822 8 13 6535 7824
subst 7782 7814 26 7821 7825
subst 7784 20 26 7826 7806
gen 7827
gen 7828
gen 7829
mp 30 7813 7830
intro 7831
+ 18 180
+ 17 6506
= 7833 7834
imp 21 7835
all 7836
+ 8 0
+ 5 5838
= 7838 7839
ind 21
+ 18 0
= 7842 1
= 18 25
= 1 5797
refl 5838
law 7846
subst 7845 5838 1 5842 7847
refl 8
law 7849
subst 7844 1 5838 7848 7850
add0 8
law 7852
subst 7843 8 7839 7851 7853
mp 7840 7841 7854
+ 7419 6
= 7856 1
s 19
s 7783
= 7859 1
s 20
s 7781
= 7862 1
+ 17 9
+ 99 7504
= 7865 100
= 1 6519
subst 7867 6506 9 7555 6566
refl 7864
law 7869
subst 7866 9 6506 7868 7870
= 1 7865
addS 17 8
law 7873
subst 7872 7864 7861 7874 7870
subst 7863 7864 7834 7871 7875
= 7859 180
refl 7858
law 7878
subst 7877 19 20 779 7879
subst 7860 7861 7834 7876 7880
addS 18 1
law 7882
subst 7857 7858 7834 7881 7883
intro 7884
gen 7885
mp 7837 7855 7886
gen 7887
gen 7888
mp 24 7832 7889
intro 7890
+ 180 5
= 6506 7892
imp 14 7893
all 7894
= 5838 2
ind 14
+ 0 5
= 1 7898
refl 2
law 7900
subst 7899 2 1 7406 7901
subst 7385 1 2 7902 5842
mp 7896 7897 7903
= 7504 1
s 13
+ 6 17
= 1 7907
spec 11 1 779
spec 10 5 7909
refl 7892
law 7911
subst 7908 7892 7906 7910 7912
= 7504 180
refl 9
law 7915
subst 7914 8 13 779 7916
subst 7905 7906 7892 7913 7917
subst 6520 9 7892 7918 7555
intro 7919
gen 7920
mp 7895 7904 7921
gen 7922
mp 16 7891 7923
intro 7924
+ 6 180
s 6506
= 7926 7927
imp 10 7928
all 7929
+ 180 0
= 7931 5839
ind 10
+ 6 0
= 7934 1
subst 363 1 5838 7848 4127
add0 180
law 7937
subst 7935 180 5839 7936 7938
mp 7932 7933 7939
+ 155 6
= 7941 1
s 7
s 6521
= 7944 1
s 9
s 7504
= 7947 180
refl 7946
law 7949
subst 7948 9 6506 7868 7950
= 7944 180
refl 7943
law 7953
subst 7952 7 9 779 7954
subst 7945 7946 7927 7951 7955
addS 6 1
law 7957
subst 7942 7943 7927 7956 7958
intro 7959
gen 7960
mp 7930 7940 7961
gen 7962
mp 12 7925 7963
intro 7964
+ 0 180
= 7966 180
imp 3 7967
all 7968
+ 0 0
= 7970 0
ind 3
add0 0
law 7973
mp 7971 7972 7974
+ 0 6
= 7976 1
s 2
s 7898
= 7979 180
refl 7978
law 7981
subst 7980 2 1 779 7982
addS 0 1
law 7984
subst 7977 7978 180 7983 7985
intro 7986
gen 7987
mp 7969 7975 7988
mp 4 7965 7989"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 1 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n4) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n5) → False)) → False) → (n9 = n7)) → ((((∀ n11 : Nat, (((n5 + n11) = n7) → False)) → False) → (n9 = (Nat.succ n7))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (n10 = n8)) → ((((∀ n11 : Nat, (((n6 + n11) = n8) → False)) → False) → (n10 = (Nat.succ n8))) → False)) → False))))))))) → False)) → False) → ((((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n4)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n4)) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ n4)) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False) → (((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False)) → (((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False) → (((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n4)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n4)) → False)) → False))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ n4)) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (n7 = n8)))))))) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → ((∃ n7 : Nat, ((n6 + n7) = n4)) → ((((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((((∃ n11 : Nat, (((Nat.succ n7) + n11) = n5)) → (n9 = n7)) ∧ ((∃ n11 : Nat, ((n5 + n11) = n7)) → (n9 = (Nat.succ n7)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (n10 = n8)) ∧ ((∃ n11 : Nat, ((n6 + n11) = n8)) → (n10 = (Nat.succ n8))))))))))))) → ((((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n4))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n4))))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ n4))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (n7 = n8))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (n7 = n8)))))))))) ∧ (((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (n7 = n8))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n4))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n4))))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ n4))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (n7 = n8))))))))))))))))))))) :=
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
