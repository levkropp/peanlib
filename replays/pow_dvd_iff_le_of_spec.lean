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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n2
= 11 0
imp 12 7
v n1
* 1 14
s 15
= 4 16
imp 17 7
all 18
imp 19 7
* 3 16
+ 21 1
= 11 22
imp 23 7
all 24
imp 25 7
imp 26 7
imp 20 27
imp 28 7
s 11
+ 30 3
v n7
= 31 32
imp 33 7
all 34
imp 35 7
s 14
+ 37 3
v n3
* 30 39
s 40
= 38 41
imp 42 7
all 43
imp 44 7
v n4
* 3 41
+ 47 14
= 46 48
imp 49 7
all 50
imp 51 7
imp 52 7
imp 45 53
imp 54 7
v n10
* 14 56
s 57
+ 58 3
s 30
* 60 39
s 61
= 59 62
imp 63 7
all 64
imp 65 7
* 3 62
+ 67 57
= 46 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 66 73
imp 74 7
imp 55 75
imp 36 76
all 77
all 78
s 39
+ 80 3
s 5
* 82 14
s 83
= 81 84
imp 85 7
all 86
imp 87 7
* 3 84
+ 89 39
= 11 90
imp 91 7
all 92
imp 93 7
imp 94 7
imp 88 95
imp 96 7
imp 97 7
imp 79 98
imp 99 7
imp 100 7
imp 29 101
imp 102 7
imp 103 7
all 104
imp 105 7
imp 106 7
all 107
imp 108 7
* 3 14
= 110 39
imp 109 111
all 112
* 5 3
= 114 14
imp 115 7
all 116
imp 117 7
imp 118 7
v n9
= 31 120
imp 121 7
all 122
imp 123 7
imp 124 76
all 125
all 126
s 32
* 128 14
s 129
= 81 130
imp 131 7
all 132
imp 133 7
* 3 130
+ 135 39
= 11 136
imp 137 7
all 138
imp 139 7
imp 140 7
imp 134 141
imp 142 7
imp 143 7
imp 127 144
imp 145 7
imp 146 7
imp 29 147
imp 148 7
imp 149 7
all 150
imp 151 7
imp 152 7
all 153
imp 154 7
* 14 3
= 156 46
imp 157 7
all 158
imp 159 7
imp 155 160
all 161
+ 46 3
= 163 11
imp 164 7
all 165
imp 166 7
imp 162 167
imp 167 162
imp 169 7
imp 168 170
imp 171 7
imp 119 172
imp 113 173
imp 13 174
imp 10 175
all 176
all 177
all 178
all 179
all 180"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 128 17
imp 1230 89
all 1231
imp 1232 89
= 169 795
imp 1234 89
all 1235
imp 1236 89
v n10
* 5 1238
s 1239
+ 1240 1
= 1241 273
imp 1242 89
all 1243
imp 1244 89
+ 278 1239
= 127 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
imp 266 1253
imp 1237 1254
all 1255
all 1256
s 591
* 1258 5
s 1259
= 737 1260
imp 1261 89
all 1262
imp 1263 89
* 1 1260
+ 1265 112
= 17 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1264 1271
imp 1272 89
imp 1273 89
imp 1257 1274
imp 1275 89
imp 1276 89
imp 247 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 569
all 1286
imp 1233 1287
imp 1287 1233
hyp
imp 996 1254
all 1291
all 1292
imp 1293 1031
imp 1294 89
imp 1295 89
imp 247 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
v n11
* 5 1307
s 1308
+ 1309 1
= 1310 273
imp 1311 89
all 1312
imp 1313 89
+ 278 1308
= 127 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1314 1320
imp 1321 89
imp 266 1322
imp 755 1323
all 1324
all 1325
imp 1326 849
imp 1327 89
imp 1328 89
imp 247 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
spec 907 127 1290
spec 1340 5 1341
= 169 1238
imp 1343 89
all 1344
imp 1345 89
imp 1346 1323
all 1347
all 1348
s 762
* 1350 5
s 1351
= 737 1352
imp 1353 89
all 1354
imp 1355 89
* 1 1352
+ 1357 112
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1356 1363
imp 1364 89
imp 1365 89
imp 1349 1366
imp 1367 89
imp 1368 89
imp 247 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
v n12
* 5 1380
s 1381
+ 1382 1
= 1383 273
imp 1384 89
all 1385
imp 1386 89
+ 278 1381
= 127 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1387 1393
imp 1394 89
imp 266 1395
imp 755 1396
all 1397
all 1398
imp 1399 849
imp 1400 89
imp 1401 89
imp 247 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
spec 907 267 1290
spec 1413 127 1414
* 5 17
= 1416 127
* 17 591
* 1418 1
= 1419 267
imp 1420 89
all 1421
imp 1422 89
* 591 1
= 1424 112
imp 1425 89
all 1426
imp 1427 89
* 17 112
= 1419 1429
imp 1430 89
all 1431
imp 1432 89
= 5 0
imp 1434 89
* 112 762
* 1436 1
= 1437 148
imp 1438 89
all 1439
imp 1440 89
* 762 1
= 1442 5
imp 1443 89
all 1444
imp 1445 89
imp 1441 1446
imp 1219 1447
= 112 0
imp 1449 89
* 146 1
* 127 5
= 1451 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 912
imp 1450 1457
all 1458
spec 1228 5 1290
spec 1459 584 1460
spec 1448 17 1461
= 127 0
= 267 1
= 1043 0
= 1 17
refl 5
law 1467
subst 1466 5 0 1290 1468
spec 49 17 1290
subst 1465 0 5 1469 1470
= 1 1429
refl 1416
law 1473
subst 1472 1416 127 1290 1474
subst 1464 1416 0 1471 1475
mp 1463 1290 1476
intro 1477
mp 1435 1462 1478
= 1437 5
imp 1480 89
all 1481
imp 1482 89
subst 1483 127 1416 1475 1290
mp 1433 1479 1484
mp 1428 1290 1485
intro 1486
= 1419 5
imp 1488 89
all 1489
imp 1490 89
= 1437 17
imp 1492 89
all 1493
imp 1494 89
imp 912 1483
imp 1495 1496
* 127 795
* 1498 1
= 1499 17
imp 1500 89
all 1501
imp 1502 89
= 1499 5
imp 1504 89
all 1505
imp 1506 89
imp 912 1507
imp 1503 1508
all 1509
spec 920 922 1290
spec 1510 1 1511
spec 1497 127 1512
= 169 1350
imp 1514 89
all 1515
imp 1516 89
imp 1517 1323
all 1518
all 1519
s 1498
+ 1521 1
s 861
* 1523 5
s 1524
= 1522 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 1498
= 17 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1538 89
imp 1520 1539
imp 1540 89
imp 1541 89
imp 247 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
= 634 584
imp 1551 89
all 1552
imp 1553 89
+ 635 1
= 1555 591
imp 1556 89
all 1557
imp 1558 89
s 795
= 169 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 1396
all 1565
all 1566
* 267 1238
s 1568
+ 1569 1
s 1258
* 1571 5
s 1572
= 1570 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 1568
= 17 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
imp 1586 89
imp 1567 1587
imp 1588 89
imp 1589 89
imp 247 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
= 169 1307
imp 1599 89
all 1600
imp 1601 89
imp 1602 1396
all 1603
all 1604
* 1560 5
s 1606
= 737 1607
imp 1608 89
all 1609
imp 1610 89
* 1 1607
+ 1612 112
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1611 1618
imp 1619 89
imp 1620 89
imp 1605 1621
imp 1622 89
imp 1623 89
imp 247 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 1483
imp 1598 1633
imp 1559 1634
+ 861 1
= 1636 762
imp 1637 89
all 1638
imp 1639 89
s 1238
= 169 1641
imp 1642 89
all 1643
imp 1644 89
v n13
* 5 1646
s 1647
+ 1648 1
= 1649 273
imp 1650 89
all 1651
imp 1652 89
+ 278 1647
= 127 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 266 1661
imp 1645 1662
all 1663
all 1664
s 1350
* 1666 5
s 1667
= 634 1668
imp 1669 89
all 1670
imp 1671 89
* 1 1668
+ 1673 127
= 17 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1672 1679
imp 1680 89
imp 1681 89
imp 1665 1682
imp 1683 89
imp 1684 89
imp 247 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
= 169 1380
imp 1694 89
all 1695
imp 1696 89
imp 1697 1662
all 1698
all 1699
* 1641 5
s 1701
= 737 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 112
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
imp 1715 89
imp 1700 1716
imp 1717 89
imp 1718 89
imp 247 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 912
imp 1693 1728
imp 1640 1729
all 1730
+ 1258 1
= 1732 112
imp 1733 89
all 1734
imp 1735 89
s 1307
= 169 1737
imp 1738 89
all 1739
imp 1740 89
v n14
* 5 1742
s 1743
+ 1744 1
= 1745 273
imp 1746 89
all 1747
imp 1748 89
+ 278 1743
= 127 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
imp 266 1757
imp 1741 1758
all 1759
all 1760
s 1560
* 1762 5
s 1763
= 634 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 127
= 17 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
imp 1777 89
imp 1761 1778
imp 1779 89
imp 1780 89
imp 247 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 996 1758
all 1790
all 1791
imp 1792 1031
imp 1793 89
imp 1794 89
imp 247 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 912
imp 1789 1804
imp 1736 1805
all 1806
all 1807
v n15
* 5 1809
s 1810
+ 1811 1
= 1812 273
imp 1813 89
all 1814
imp 1815 89
+ 278 1810
= 127 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1816 1822
imp 1823 89
imp 266 1824
imp 1165 1825
all 1826
all 1827
imp 1828 1184
imp 1829 89
imp 1830 89
imp 247 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 996 1825
all 1840
all 1841
imp 1842 1031
imp 1843 89
imp 1844 89
imp 247 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 912
imp 1839 1854
imp 132 1855
all 1856
all 1857
all 1858
spec 1216 584 1290
spec 1859 371 1860
spec 1808 267 1861
spec 1731 922 1862
spec 1635 1 1863
+ 584 1
= 1865 127
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
+ 591 1
= 1871 5
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
= 7 591
imp 1877 89
all 1878
imp 1879 89
imp 1876 1880
spec 631 267 1290
spec 1881 112 1882
mp 1870 1883 1290
mp 1554 1864 1884
imp 1165 1323
all 1886
all 1887
imp 1888 1184
imp 1889 89
imp 1890 89
imp 247 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1237 1396
all 1900
all 1901
imp 1902 1274
imp 1903 89
imp 1904 89
imp 247 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
* 112 1238
s 1914
+ 1915 1
= 1916 1573
imp 1917 89
all 1918
imp 1919 89
+ 1578 1914
= 17 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 1928 89
imp 1567 1929
imp 1930 89
imp 1931 89
imp 247 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1913 1940
imp 755 1662
all 1942
all 1943
imp 1944 849
imp 1945 89
imp 1946 89
imp 247 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 865 1662
all 1956
all 1957
* 112 1307
s 1959
+ 1960 1
= 1961 874
imp 1962 89
all 1963
imp 1964 89
+ 879 1959
= 17 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1965 1971
imp 1972 89
imp 1973 89
imp 1958 1974
imp 1975 89
imp 1976 89
imp 247 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1955 1985
all 1986
spec 902 584 1290
spec 1987 112 1988
spec 1941 5 1989
mp 1899 1990 1290
mp 1550 1885 1991
mp 1377 1992 1290
mp 1491 1513 1993
= 59 584
imp 1995 89
all 1996
imp 1997 89
imp 1632 1998
spec 1999 1 1290
mp 1377 2000 1290
mp 440 1994 2001
mp 1423 1487 2002
intro 2003
= 1043 267
imp 1913 2005
spec 2006 5 1290
mp 1899 2007 1290
mp 1417 2004 2008
mp 89 1290 2009
intro 2010
gen 2011
mp 1379 1415 2012
intro 2013
dne 2014
mp 89 1290 2015
intro 2016
gen 2017
mp 1306 1342 2018
intro 2019
dne 2020
intro 2021
dne 2022
intro 2023
mp 1289 1290 2024
= 737 1170
imp 2026 89
all 2027
imp 2028 89
+ 1175 112
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2029 2035
imp 2036 89
imp 2037 89
imp 1888 2038
imp 2039 89
imp 2040 89
imp 247 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
spec 1413 17 1414
= 70 267
imp 2053 89
all 2054
imp 2055 89
* 127 1
= 2057 17
imp 2058 89
all 2059
imp 2060 89
= 2057 5
imp 2062 89
all 2063
imp 2064 89
imp 912 2065
imp 2061 2066
all 2067
spec 920 5 1290
spec 2068 1 2069
spec 918 127 2070
= 634 1352
imp 2072 89
all 2073
imp 2074 89
+ 1357 127
= 17 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 2083 89
imp 1349 2084
imp 2085 89
imp 2086 89
imp 247 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
= 1871 267
imp 2096 89
all 2097
imp 2098 89
= 1555 1607
imp 2100 89
all 2101
imp 2102 89
+ 1612 267
= 17 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2103 2109
imp 2110 89
imp 2111 89
imp 1605 2112
imp 2113 89
imp 2114 89
imp 247 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 1913 916
imp 2123 2124
imp 2099 2125
+ 762 1
= 2127 584
imp 2128 89
all 2129
imp 2130 89
= 634 1702
imp 2132 89
all 2133
imp 2134 89
+ 1707 127
= 17 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 2143 89
imp 1700 2144
imp 2145 89
imp 2146 89
imp 247 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 1346 1662
all 2156
all 2157
imp 2158 1366
imp 2159 89
imp 2160 89
imp 247 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 912
imp 2155 2170
imp 2131 2171
all 2172
+ 795 1
= 2174 112
imp 2175 89
all 2176
imp 2177 89
= 169 1646
imp 2179 89
all 2180
imp 2181 89
imp 2182 1758
all 2183
all 2184
* 1737 5
s 2186
= 634 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 127
= 17 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
imp 2200 89
imp 2185 2201
imp 2202 89
imp 2203 89
imp 247 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 1804
imp 2178 2213
all 2214
all 2215
spec 1859 267 1860
spec 2216 112 2217
spec 2173 5 2218
spec 2126 1 2219
mp 1869 2220 1290
mp 2095 2221 1290
mp 2049 2222 1290
mp 912 2071 2223
* 1 17
= 2225 127
spec 438 17 1290
spec 2006 1 1290
mp 2049 2228 1290
mp 2226 2227 2229
intro 2230
mp 440 2224 2231
mp 2056 1290 2232
intro 2233
gen 2234
mp 2051 2052 2235
intro 2236
dne 2237
intro 2238
gen 2239
intro 2240
mp 1288 2025 2241
intro 2242
intro 2243
intro 2244
intro 2245
intro 2246
gen 2247
gen 2248
gen 2249
gen 2250
gen 2251
intro 2252
spec 328 1 1290
= 127 193
imp 2255 89
all 2256
spec 198 112 1290
mp 1450 2258 1290
= 148 17
* 148 193
= 2261 220
* 146 193
* 112 193
= 2263 2264
= 146 112
imp 2265 2266
* 1123 193
= 2268 221
= 1123 5
imp 2269 2270
all 2271
spec 229 148 1290
spec 2272 17 2273
spec 2267 1 2274
= 1451 326
* 146 267
= 2277 1
* 127 112
* 2279 5
* 17 127
* 267 127
* 2282 17
= 2283 1
* 267 1
* 1 267
= 2285 2286
spec 66 127 1290
spec 2287 17 2288
subst 2284 146 2281 2289 1290
* 112 127
* 5 2291
= 1 2283
* 2291 5
* 127 267
* 2295 17
= 2296 1
* 5 127
* 112 2298
* 17 267
* 127 2300
= 2301 1
* 5 112
* 2303 127
* 2281 1
* 17 2057
= 2305 2306
* 148 1
* 112 59
= 2308 2309
all 2310
spec 86 5 1290
spec 2311 112 2312
spec 2307 127 2313
* 148 127
= 2277 2286
* 1 127
= 2057 2317
spec 66 112 1290
spec 2318 5 2319
refl 2315
law 2321
subst 2316 148 2303 2320 2322
= 1 2277
* 127 70
= 1451 2325
* 267 5
* 2327 1
* 267 59
= 2328 2329
all 2330
spec 86 112 1290
spec 2331 5 2332
spec 2326 127 2333
subst 2324 2315 2299 2334 2322
subst 2302 2315 2304 2323 2335
subst 2302 2304 2292 2314 2336
* 112 1452
* 267 17
* 127 2339
= 2340 2057
spec 2287 5 2288
refl 2338
law 2343
subst 2341 1452 2298 2342 2344
* 2295 1
* 127 2285
= 2346 2347
spec 2331 127 2332
spec 2348 5 2349
subst 2297 2338 2299 2345 2350
subst 2297 2299 2292 2337 2351
= 2283 2225
spec 2287 112 2288
refl 2280
law 2355
subst 2353 2279 2291 2354 2356
subst 2284 2294 2292 2352 2357
subst 2293 2280 2292 2358 2356
subst 2278 2304 2292 2314 2323
subst 2278 2292 2280 2359 2360
subst 2278 2280 2281 2290 2361
subst 2276 127 193 1290 2362
mp 2262 2275 2363
mp 2260 1290 2364
intro 2365
gen 2366
mp 2257 2259 2367
intro 2368
dne 2369
mp 909 2254 2370
intro 2371
mp 330 1290 2372
intro 2373
gen 2374
mp 1223 1290 2375
intro 2376
dne 2377
intro 2378
intro 2379
gen 2380
gen 2381
gen 2382
mp 1229 2253 2383
intro 2384
spec 1413 1 1414
= 2057 112
imp 2387 89
all 2388
imp 2389 89
= 2285 5
imp 2391 89
all 2392
imp 2393 89
imp 1237 1323
all 2395
all 2396
= 1555 1260
imp 2398 89
all 2399
imp 2400 89
+ 1265 267
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2408 89
imp 2409 89
imp 2397 2410
imp 2411 89
imp 2412 89
imp 247 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
* 584 112
s 2422
+ 2423 1
= 2424 1260
imp 2425 89
all 2426
imp 2427 89
+ 1265 2422
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2428 2434
imp 2435 89
imp 2436 89
imp 2397 2437
imp 2438 89
imp 2439 89
imp 247 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 1346 1396
all 2449
all 2450
* 591 127
s 2452
+ 2453 1
= 2454 1352
imp 2455 89
all 2456
imp 2457 89
+ 1357 2452
= 17 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2458 2464
imp 2465 89
imp 2466 89
imp 2451 2467
imp 2468 89
imp 2469 89
imp 247 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2451 1366
imp 2479 89
imp 2480 89
imp 247 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
= 1452 1
imp 2489 2490
imp 2478 2491
imp 1602 1662
all 2493
all 2494
= 634 1607
imp 2496 89
all 2497
imp 2498 89
+ 1612 127
= 17 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2499 2505
imp 2506 89
imp 2507 89
imp 2495 2508
imp 2509 89
imp 2510 89
imp 247 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2495 1621
imp 2520 89
imp 2521 89
imp 247 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 104
imp 2519 2531
all 2532
imp 1792 1067
imp 2534 89
imp 2535 89
imp 247 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 1803 104
imp 2544 2545
all 2546
all 2547
spec 1083 584 1290
spec 2548 127 2549
spec 2533 326 2550
spec 2492 17 2551
imp 583 1396
all 2553
all 2554
* 371 5
s 2556
= 2454 2557
imp 2558 89
all 2559
imp 2560 89
* 1 2557
+ 2562 2452
= 17 2563
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
imp 2561 2568
imp 2569 89
imp 2570 89
imp 2555 2571
imp 2572 89
imp 2573 89
imp 247 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 996 1396
all 2583
all 2584
imp 2585 1031
imp 2586 89
imp 2587 89
imp 247 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
+ 1307 591
= 169 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 1396
all 2602
all 2603
* 591 112
s 2605
+ 2606 1
+ 795 267
s 2608
* 2609 5
s 2610
= 2607 2611
imp 2612 89
all 2613
imp 2614 89
* 1 2611
+ 2616 2605
= 17 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2615 2622
imp 2623 89
imp 2624 89
imp 2604 2625
imp 2626 89
imp 2627 89
imp 247 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2596 2636
+ 1380 584
= 169 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 1662
all 2643
all 2644
* 762 112
s 2646
+ 2647 1
+ 1238 127
s 2649
* 2650 5
s 2651
= 2648 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 2646
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 89
imp 2645 2666
imp 2667 89
imp 2668 89
imp 247 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 1955 2677
all 2678
= 1636 1352
imp 2680 89
all 2681
imp 2682 89
+ 1357 584
= 17 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 2691 89
imp 1349 2692
imp 2693 89
imp 2694 89
imp 247 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 755 1758
all 2704
all 2705
imp 2706 849
imp 2707 89
imp 2708 89
imp 247 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
+ 1646 584
= 169 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 1758
all 2723
all 2724
+ 1307 127
s 2726
* 2727 5
s 2728
= 1125 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 1123
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
imp 2742 89
imp 2725 2743
imp 2744 89
imp 2745 89
imp 247 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2717 2754
all 2755
all 2756
imp 1632 2757
imp 755 1825
all 2759
all 2760
imp 2761 849
imp 2762 89
imp 2763 89
imp 247 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 1119 1825
all 2773
all 2774
imp 2775 1143
imp 2776 89
imp 2777 89
imp 247 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2772 2786
all 2787
all 2788
imp 1955 2789
all 2790
spec 1160 584 1290
spec 2791 267 2792
spec 2758 112 2793
mp 2703 2794 1290
spec 2679 5 2795
spec 2637 1 2796
mp 1337 2797 1290
subst 2582 547 127 1290 2798
mp 2448 2552 2799
mp 2421 2800 1290
= 326 326
= 2057 1452
imp 2803 89
spec 2804 1 1290
refl 326
law 2806
mp 2802 2805 2807
intro 2808
subst 2394 326 17 2801 2809
mp 2390 1290 2810
intro 2811
gen 2812
mp 1339 2386 2813
intro 2814
dne 2815
mp 330 1290 2816
intro 2817
gen 2818
mp 131 1290 2819
intro 2820
dne 2821
intro 2822
intro 2823
intro 2824
gen 2825
gen 2826
gen 2827
gen 2828
gen 2829
mp 1217 2385 2830
intro 2831
imp 865 1100
all 2833
all 2834
imp 2835 981
imp 2836 89
imp 2837 89
imp 247 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
+ 762 861
= 169 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 1100
all 2852
all 2853
+ 584 633
s 2855
* 2856 5
s 2857
= 1125 2858
imp 2859 89
all 2860
imp 2861 89
* 1 2858
+ 2863 1123
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2862 2869
imp 2870 89
imp 2871 89
imp 2854 2872
imp 2873 89
imp 2874 89
imp 247 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2846 2883
all 2884
imp 1156 2885
all 2886
imp 251 1012
all 2888
all 2889
imp 2890 953
imp 2891 89
imp 2892 89
imp 247 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
+ 591 0
= 169 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 1012
all 2907
all 2908
s 2279
+ 2910 1
+ 267 0
s 2912
* 2913 5
s 2914
= 2911 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 2279
= 17 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
imp 2928 89
imp 2909 2929
imp 2930 89
imp 2931 89
imp 247 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2901 2940
all 2941
ind 1156
+ 762 0
= 169 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 1100
all 2949
all 2950
+ 584 0
s 2952
* 2953 5
s 2954
= 737 2955
imp 2956 89
all 2957
imp 2958 89
* 1 2955
+ 2960 112
= 17 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2959 2966
imp 2967 89
imp 2968 89
imp 2951 2969
imp 2970 89
imp 2971 89
imp 247 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
= 1 69
= 70 17
= 1 5
imp 251 1100
all 2984
all 2985
imp 2986 953
imp 2987 89
imp 2988 89
imp 247 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 965
spec 967 112 1290
spec 2998 1 2999
mp 2901 3000 1290
refl 1
law 3002
subst 2983 1 51 3001 3003
spec 53 5 1290
subst 2982 51 1 3004 3005
refl 59
law 3007
subst 2981 59 5 3006 3008
imp 583 1100
all 3010
all 3011
= 1555 2557
imp 3013 89
all 3014
imp 3015 89
+ 2562 267
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3016 3022
imp 3023 89
imp 3024 89
imp 3012 3025
imp 3026 89
imp 3027 89
imp 247 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
+ 17 0
+ 112 0
= 1 3038
add0 17
law 3040
refl 3037
law 3042
subst 3039 3037 17 3041 3043
subst 3036 17 3037 3044 1290
subst 2980 5 59 3009 3045
intro 3046
gen 3047
mp 2942 2943 3048
= 5 2286
imp 3050 89
imp 1304 3051
imp 3052 89
imp 3053 89
all 3054
= 169 1258
imp 3056 89
all 3057
imp 3058 89
imp 3059 1254
all 3060
all 3061
s 635
* 3063 5
s 3064
= 737 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 112
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
imp 3062 3079
imp 3080 89
imp 3081 89
imp 247 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
* 1 584
= 5 3091
imp 3092 89
imp 2049 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3090 3098
imp 865 1323
all 3100
all 3101
imp 3102 981
imp 3103 89
imp 3104 89
imp 247 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
* 1 591
= 5 3114
imp 3115 89
imp 2596 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3113 3121
all 3122
spec 1053 127 1290
spec 3123 5 3124
spec 3099 1 3125
mp 2846 3126 1290
+ 795 1258
= 169 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 1254
all 3133
all 3134
* 584 127
s 3136
+ 3137 1
+ 591 635
s 3139
* 3140 5
s 3141
= 3138 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 3136
= 17 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
imp 3155 89
imp 3135 3156
imp 3157 89
imp 3158 89
imp 247 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
+ 1238 1350
= 169 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 1323
all 3173
all 3174
s 2847
* 3176 5
s 3177
= 737 3178
imp 3179 89
all 3180
imp 3181 89
* 1 3178
+ 3183 112
= 17 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3182 3189
imp 3190 89
imp 3191 89
imp 3175 3192
imp 3193 89
imp 3194 89
imp 247 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
* 326 267
* 1452 584
= 3205 1
* 112 2286
* 127 922
= 3208 2057
subst 1466 5 2286 1290 1468
refl 3207
law 3211
subst 3209 2286 5 3210 3212
* 1 869
= 1 3208
= 3208 1
* 1043 267
* 2298 1
* 5 2057
= 3218 3219
spec 86 1 1290
spec 85 112 3221
spec 3220 267 3222
= 3205 3091
spec 2318 1 2319
refl 3204
law 3226
subst 3224 326 1043 3225 3227
= 1 3205
* 1452 1
* 127 59
= 3230 3231
spec 2331 1 2332
spec 3232 267 3233
subst 3229 3204 3207 3234 3227
subst 3216 3204 3217 3228 3235
subst 3216 3217 3214 3223 3236
subst 3215 3207 3214 3237 3212
subst 3206 3217 3214 3223 3228
subst 3206 3214 3207 3238 3239
subst 3206 3207 148 3213 3240
imp 583 1323
all 3242
all 3243
* 2452 795
s 3245
+ 3246 1
= 3247 2557
imp 3248 89
all 3249
imp 3250 89
+ 2562 3245
= 17 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3251 3257
imp 3258 89
imp 3259 89
imp 3244 3260
imp 3261 89
imp 3262 89
imp 247 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
s 133
+ 127 168
+ 267 112
s 3274
= 3275 1
+ 17 127
+ 51 3277
+ 267 371
= 1 3279
= 3279 1
+ 51 17
+ 127 3282
+ 51 112
+ 267 3284
= 3285 1
+ 51 133
+ 51 3274
= 3288 304
+ 267 1
+ 1 267
= 3290 3291
spec 15 127 1290
spec 3292 17 3293
refl 3287
law 3295
subst 3289 133 3277 3294 3296
+ 267 304
+ 51 3290
= 3298 3299
+ 584 8
+ 5 1865
= 3301 3302
all 3303
spec 34 127 1290
spec 3304 51 3305
spec 3300 17 3306
subst 3286 3287 3278 3297 3307
= 3279 3290
= 371 1
+ 17 51
+ 1 112
= 113 3312
spec 15 17 1290
spec 3313 51 3314
+ 112 51
= 1 3316
= 3316 1
s 3037
s 3038
= 3320 193
refl 3319
law 3322
subst 3321 3037 17 3041 3323
addS 17 0
law 3325
subst 3318 3319 168 3324 3326
refl 3311
law 3328
subst 3317 3311 168 3327 3329
subst 3310 3311 3282 3315 3330
refl 3273
law 3332
subst 3309 168 3282 3331 3333
subst 3281 3283 3278 3308 3334
subst 3280 3273 3278 3335 3333
+ 3277 51
+ 112 267
+ 3338 51
= 3339 1
+ 51 127
+ 17 3341
+ 112 304
+ 51 113
= 3343 3344
+ 127 8
+ 5 128
= 3346 3347
all 3348
spec 34 17 1290
spec 3349 51 3350
spec 3345 127 3351
+ 127 51
+ 17 3353
+ 267 51
+ 112 3355
= 3356 113
spec 3292 51 3293
refl 3354
law 3359
subst 3357 3353 3341 3358 3360
+ 3338 1
+ 112 3290
= 3362 3363
+ 127 5
+ 3365 1
= 3366 3346
all 3367
spec 23 17 1290
spec 3368 127 3369
spec 3364 51 3370
subst 3340 3354 3342 3361 3371
subst 3340 3342 3278 3352 3372
s 3277
= 1 3339
+ 3277 0
s 3376
+ 3338 0
s 3378
= 3379 193
add0 3277
law 3381
refl 3377
law 3383
subst 3380 3376 3277 3382 3384
addS 3277 0
law 3386
subst 3340 3377 3374 3385 3387
refl 3337
law 3389
subst 3375 3337 3374 3388 3390
= 3275 193
refl 3272
law 3393
subst 3392 133 3277 3294 3394
subst 3276 3374 3337 3391 3395
subst 3276 3337 3278 3373 3396
subst 3276 3278 3273 3336 3397
+ 795 591
= 169 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 1254
all 3404
all 3405
+ 591 267
s 3407
* 3408 5
s 3409
= 2424 3410
imp 3411 89
all 3412
imp 3413 89
* 1 3410
+ 3415 2422
= 17 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3414 3421
imp 3422 89
imp 3423 89
imp 3406 3424
imp 3425 89
imp 3426 89
imp 247 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
+ 1238 762
= 169 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 1323
all 3441
all 3442
s 1115
* 3444 5
s 3445
= 737 3446
imp 3447 89
all 3448
imp 3449 89
* 1 3446
+ 3451 112
= 17 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3450 3457
imp 3458 89
imp 3459 89
imp 3443 3460
imp 3461 89
imp 3462 89
imp 247 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
s 3436
= 169 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 1323
all 3477
all 3478
* 112 795
s 3480
+ 3481 1
s 3444
* 3483 5
s 3484
= 3482 3485
imp 3486 89
all 3487
imp 3488 89
* 1 3485
+ 3490 3480
= 17 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3489 3496
imp 3497 89
imp 3498 89
imp 3479 3499
imp 3500 89
imp 3501 89
imp 247 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3471 3510
imp 865 1396
all 3512
all 3513
= 1916 874
imp 3515 89
all 3516
imp 3517 89
+ 879 1914
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 3526 89
imp 3514 3527
imp 3528 89
imp 3529 89
imp 247 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 1410 3538
all 3539
spec 902 267 1290
spec 3540 133 3541
spec 3511 326 3542
= 2607 3446
imp 3544 89
all 3545
imp 3546 89
+ 3451 2605
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3547 3553
imp 3554 89
imp 3555 89
imp 3443 3556
imp 3557 89
imp 3558 89
imp 247 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 2049 3567
spec 3568 1 1290
mp 1304 3569 1290
mp 3435 3543 3570
subst 3271 3272 3273 3398 3571
subst 3203 3204 148 3241 3572
intro 3573
mp 3050 1290 1290
intro 3575
intro 3576
mp 3052 1290 3577
intro 3578
dne 3579
mp 3050 3574 3580
intro 3581
mp 1304 1290 1290
intro 3583
intro 3584
mp 3052 1290 3585
intro 3586
dne 3587
mp 1304 3582 3588
intro 3589
mp 3053 3590 1290
mp 3167 1290 3591
intro 3592
gen 3593
mp 3055 3127 3594
intro 3595
dne 3596
intro 3597
gen 3598
intro 3599
gen 3600
mp 2887 3049 3601
intro 3602
gen 3603
gen 3604
gen 3605
mp 1161 2832 3606
intro 3607
imp 3059 1012
all 3609
all 3610
= 634 3065
imp 3612 89
all 3613
imp 3614 89
+ 3070 127
= 17 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
imp 3623 89
imp 3611 3624
imp 3625 89
imp 3626 89
imp 247 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3611 3079
imp 3636 89
imp 3637 89
imp 247 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 104
imp 3635 3647
all 3648
all 3649
imp 1082 3650
all 3651
imp 251 845
all 3653
all 3654
= 634 234
imp 3656 89
all 3657
imp 3658 89
+ 239 127
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
imp 3667 89
imp 3655 3668
imp 3669 89
imp 3670 89
imp 247 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3655 953
imp 3680 89
imp 3681 89
imp 247 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 104
imp 3679 3691
all 3692
all 3693
ind 1082
= 17 1
imp 2901 965
spec 967 17 1290
spec 3697 1 3698
mp 3690 3699 1290
subst 2983 1 51 3700 3003
spec 3697 5 3698
mp 3679 3702 1290
subst 3696 51 1 3701 3703
intro 3704
intro 3705
gen 3706
gen 3707
mp 3694 3695 3708
imp 1168 2038
imp 3710 89
imp 3711 89
imp 247 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 17 2317
imp 3721 89
imp 3720 3722
imp 3723 89
imp 3724 89
all 3725
imp 1517 1100
all 3727
all 3728
= 737 1525
imp 3730 89
all 3731
imp 3732 89
+ 1530 112
= 17 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3741 89
imp 3729 3742
imp 3743 89
imp 3744 89
imp 247 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 1285 3051
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3753 3758
imp 865 1254
all 3760
all 3761
imp 3762 981
imp 3763 89
imp 3764 89
imp 247 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 996 1323
all 3774
all 3775
imp 3776 1031
imp 3777 89
imp 3778 89
imp 247 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 3093
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3773 3792
all 3793
spec 1053 112 1290
spec 3794 17 3795
spec 3759 5 3796
mp 3635 3797 1290
= 17 2286
imp 3799 89
imp 1285 3800
imp 3801 89
imp 3802 89
all 3803
= 634 1525
imp 3805 89
all 3806
imp 3807 89
+ 1530 127
= 17 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3808 3814
imp 3815 89
imp 3816 89
imp 3729 3817
imp 3818 89
imp 3819 89
imp 247 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 1564 1254
all 3829
all 3830
= 737 1573
imp 3832 89
all 3833
imp 3834 89
+ 1578 112
= 17 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
imp 3843 89
imp 3831 3844
imp 3845 89
imp 3846 89
imp 247 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 1377 3093
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3855 3860
spec 3123 112 3124
spec 3861 5 3862
mp 3828 3863 1290
= 112 17
= 127 1
* 17 584
= 3867 1
= 1 112
mp 3799 1290 1290
intro 3870
intro 3871
mp 3801 1290 3872
intro 3873
dne 3874
refl 17
law 3876
subst 3869 17 2286 3875 3877
= 3867 3091
= 634 1260
imp 3880 89
all 3881
imp 3882 89
+ 1265 127
= 17 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3883 3889
imp 3890 89
imp 3891 89
imp 1257 3892
imp 3893 89
imp 3894 89
imp 247 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
= 1555 1352
imp 3904 89
all 3905
imp 3906 89
+ 1357 267
= 17 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3907 3913
imp 3914 89
imp 3915 89
imp 1349 3916
imp 3917 89
imp 3918 89
imp 247 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 1377 3696
imp 3927 3928
imp 1605 2508
imp 3930 89
imp 3931 89
imp 247 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 1632 104
imp 3940 3941
all 3942
spec 3943 5 1290
spec 3929 1 3944
= 112 268
imp 3946 89
imp 3903 3947
mp 3903 1290 1290
intro 3949
intro 3950
mp 3948 1290 3951
intro 3952
dne 3953
mp 3903 3945 3954
mp 1285 1290 1290
intro 3956
intro 3957
mp 3801 1290 3958
intro 3959
dne 3960
mp 1285 3955 3961
refl 268
law 3963
subst 3879 5 1 3962 3964
subst 3868 2286 17 3878 3965
mp 3946 1290 1290
intro 3967
intro 3968
mp 3948 1290 3969
intro 3970
dne 3971
subst 3866 268 17 3966 3972
mp 3865 1290 3973
intro 3974
gen 3975
mp 3804 3864 3976
intro 3977
dne 3978
mp 37 1290 3979
intro 3980
gen 3981
mp 3726 3798 3982
intro 3983
dne 3984
intro 3985
intro 3986
gen 3987
gen 3988
intro 3989
gen 3990
mp 3652 3709 3991
gen 3992
mp 1084 3608 3993
intro 3994
imp 3726 89
= 112 2286
imp 3997 89
imp 1285 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
* 635 17
s 4004
= 7 4005
imp 4006 89
all 4007
imp 4008 89
* 1 4005
+ 4010 5
= 112 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4009 4016
imp 4017 89
imp 4018 89
all 4019
= 267 259
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 257 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
all 4030
spec 408 5 1290
spec 4031 1 4032
spec 406 112 4033
= 127 3091
imp 4035 89
imp 1377 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
spec 4039 1 1290
= 127 240
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 238 4047
imp 4048 89
= 584 259
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 257 4054
imp 4055 89
= 584 1092
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 1091 4061
imp 4062 89
imp 4056 4063
imp 1165 4064
all 4065
all 4066
= 169 1170
imp 4068 89
all 4069
imp 4070 89
+ 1175 17
= 127 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
imp 4079 89
imp 4067 4080
imp 4081 89
imp 4082 89
imp 4049 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
spec 1283 17 1290
* 51 17
s 4090
= 232 4091
imp 4092 89
all 4093
imp 4094 89
* 1 4091
+ 4096 51
= 112 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4095 4102
imp 4103 89
* 271 127
s 4105
= 999 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 997
= 267 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 819 4119
imp 996 4120
all 4121
all 4122
imp 4123 4019
imp 4124 89
imp 4125 89
imp 4104 4126
imp 4127 89
spec 4086 5 1290
mp 4104 1290 1290
= 737 1350
imp 4131 89
all 4132
imp 4133 89
= 7 456
imp 4135 89
all 4136
imp 4137 89
* 1 456
+ 4139 5
= 584 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
s 371
* 4148 267
s 4149
= 1087 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 1085
= 584 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
imp 4147 4163
imp 4134 4164
* 271 584
s 4166
= 1241 4167
imp 4168 89
all 4169
imp 4170 89
* 1 4167
+ 4172 1239
= 591 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4171 4178
imp 4179 89
imp 600 4180
imp 1564 4181
all 4182
spec 4183 5 1290
spec 4165 1 4184
= 1871 1258
imp 4186 89
all 4187
imp 4188 89
= 737 762
imp 4190 89
all 4191
imp 4192 89
= 2127 5
imp 4194 89
all 4195
imp 4196 89
= 737 5
imp 4198 89
all 4199
imp 4200 89
imp 4197 4201
imp 4193 4202
= 634 17
imp 4204 89
all 4205
imp 4206 89
= 634 5
imp 4208 89
all 4209
imp 4210 89
imp 108 4211
imp 4207 4212
all 4213
spec 125 6 1290
spec 4214 584 4215
spec 4203 861 4216
mp 996 4217 1290
spec 102 584 1290
mp 4189 4218 4219
mp 3059 4185 4220
mp 819 4221 1290
intro 4222
intro 4223
gen 4224
gen 4225
mp 4123 1290 4226
mp 4018 4227 1290
intro 4228
mp 4125 4130 4229
intro 4230
mp 4128 4129 4231
intro 4232
mp 4088 4089 4233
intro 4234
mp 1285 1290 4235
* 3063 17
s 4237
= 924 4238
imp 4239 89
all 4240
imp 4241 89
* 1 4238
+ 4243 922
= 112 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4242 4249
imp 4250 89
= 634 4238
imp 4252 89
all 4253
imp 4254 89
+ 4243 127
= 112 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4255 4261
imp 4262 89
* 1523 112
s 4264
= 1555 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 267
= 127 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
= 7 4265
imp 4279 89
all 4280
imp 4281 89
+ 4270 5
= 127 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4282 4288
imp 4289 89
imp 4290 3866
imp 4278 4291
* 1571 127
s 4293
= 169 4294
imp 4295 89
all 4296
imp 4297 89
* 1 4294
+ 4299 17
= 267 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4298 4305
imp 4306 89
= 7 4294
imp 4308 89
all 4309
imp 4310 89
+ 4299 5
= 267 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 4319 104
imp 4307 4320
all 4321
= 169 456
imp 4323 89
all 4324
imp 4325 89
+ 4139 17
= 584 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4147 104
imp 4334 4335
all 4336
all 4337
= 591 534
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 532 4343
imp 4344 89
= 591 689
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 688 4350
imp 4351 89
imp 4352 104
imp 4345 4353
all 4354
all 4355
all 4356
spec 702 17 1290
spec 4357 5 4358
spec 4338 633 4359
spec 4322 112 4360
spec 4292 2286 4361
mp 4263 4362 1290
= 1555 635
imp 4364 89
all 4365
imp 4366 89
= 1636 861
imp 4368 89
all 4369
imp 4370 89
* 861 112
s 4372
= 7 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 5
= 127 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
= 832 4265
imp 4387 89
all 4388
imp 4389 89
+ 4270 830
= 127 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4390 4396
imp 4397 89
imp 4386 4398
imp 4371 4399
imp 3059 4120
all 4401
spec 4402 127 1290
spec 4400 1 4403
spec 92 633 1290
mp 4367 4404 4405
mp 4018 4406 1290
mp 4251 4363 4407
mp 3997 4236 4408
intro 4409
mp 4000 4042 4410
intro 4411
mp 4041 1290 4412
intro 4413
gen 4414
mp 4020 4034 4415
intro 4416
dne 4417
intro 4418
mp 980 1290 1290
intro 4420
intro 4421
mp 982 1290 4422
intro 4423
dne 4424
mp 980 4419 4425
intro 4426
mp 868 1290 1290
intro 4428
intro 4429
mp 982 1290 4430
intro 4431
dne 4432
mp 868 4427 4433
intro 4434
mp 983 1290 1290
intro 4436
intro 4437
mp 985 1290 4438
intro 4439
dne 4440
mp 983 4435 4441
intro 4442
mp 247 1290 1290
intro 4444
intro 4445
mp 985 1290 4446
intro 4447
dne 4448
mp 247 4443 4449
intro 4450
mp 986 4451 1290
mp 4003 1290 4452
intro 4453
gen 4454
mp 988 1290 4455
intro 4456
dne 4457
mp 3996 1290 4458
intro 4459
gen 4460
mp 991 1290 4461
intro 4462
dne 4463
intro 4464
gen 4465
gen 4466
gen 4467
mp 1054 3995 4468
intro 4469
= 5 51
= 17 51
= 634 4091
imp 4473 89
all 4474
imp 4475 89
+ 4096 127
= 112 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4476 4482
imp 4483 89
= 7 4091
imp 4485 89
all 4486
imp 4487 89
+ 4096 5
= 112 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
= 112 1
imp 4496 4497
imp 4484 4498
* 51 112
s 4500
= 169 4501
imp 4502 89
all 4503
imp 4504 89
* 1 4501
+ 4506 17
= 127 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4505 4512
imp 4513 89
= 7 4501
imp 4515 89
all 4516
imp 4517 89
+ 4506 5
= 127 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4518 4524
imp 4525 89
imp 4526 104
imp 4514 4527
all 4528
= 584 534
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 532 4534
imp 4535 89
= 584 689
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 688 4541
imp 4542 89
imp 4543 104
imp 4536 4544
all 4545
all 4546
all 4547
spec 702 5 1290
spec 4548 1 4549
spec 700 0 4550
spec 4529 17 4551
spec 4499 51 4552
mp 952 4553 1290
mp 247 4554 1290
intro 4555
mp 952 1290 1290
intro 4557
intro 4558
mp 954 1290 4559
intro 4560
dne 4561
mp 952 4556 4562
intro 4563
mp 940 1290 1290
intro 4565
intro 4566
mp 954 1290 4567
intro 4568
dne 4569
mp 940 4564 4570
intro 4571
mp 955 1290 1290
intro 4573
intro 4574
mp 957 1290 4575
intro 4576
dne 4577
mp 955 4572 4578
intro 4579
mp 957 1290 4446
intro 4581
dne 4582
mp 247 4580 4583
intro 4584
mp 958 4585 1290
mp 4472 1290 4586
intro 4587
gen 4588
mp 960 1290 4589
intro 4590
dne 4591
mp 4471 1290 4592
intro 4593
gen 4594
mp 963 1290 4595
intro 4596
dne 4597
intro 4598
gen 4599
gen 4600
mp 968 4470 4601
intro 4602
= 2285 112
imp 4604 89
all 4605
imp 4606 89
= 3231 17
spec 4605 59 1290
* 267 69
= 4610 1
* 2339 5
= 4612 1
= 4612 64
refl 3230
law 4615
subst 4614 1452 112 1290 4616
subst 4613 326 17 1290 4617
= 1 4612
* 2339 1
* 267 70
= 4620 4621
* 584 5
* 4623 1
* 584 59
= 4624 4625
all 4626
spec 86 127 1290
spec 4627 5 4628
spec 4622 1 4629
subst 4619 3230 3231 4630 4616
subst 4611 3230 17 4618 4631
mp 4608 4609 4632
intro 4633
mp 4607 1290 4634
intro 4635
gen 4636
mp 329 1290 4637
intro 4638
dne 4639
mp 2061 1290 4640
intro 4641
gen 4642
mp 329 1290 4643
intro 4644
dne 4645
intro 4646
intro 4647
gen 4648
gen 4649
gen 4650
mp 921 4603 4651
intro 4652
imp 992 89
all 4654
imp 4655 89
imp 906 4656
all 4657
imp 964 89
all 4659
imp 4660 89
ind 906
spec 4659 51 1290
spec 302 1 1290
mp 302 4663 4664
intro 4665
mp 4661 4662 4666
imp 3646 89
all 4668
imp 4669 89
spec 4668 2225 1290
* 112 584
s 4672
+ 4673 1
= 4674 3065
imp 4675 89
all 4676
imp 4677 89
+ 3070 4672
= 17 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4678 4684
imp 4685 89
imp 4686 89
imp 3611 4687
imp 4688 89
imp 4689 89
imp 247 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 1042 4698
* 112 591
s 4700
+ 4701 1
= 4702 874
imp 4703 89
all 4704
imp 4705 89
+ 879 4700
= 17 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
imp 4714 89
imp 2835 4715
imp 4716 89
imp 4717 89
imp 247 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 1114 4726
all 4727
spec 902 17 1290
spec 4728 5 4729
spec 4699 1 4730
mp 860 4731 1290
mp 899 4671 4732
intro 4733
mp 4670 1290 4734
intro 4735
gen 4736
mp 905 1290 4737
intro 4738
dne 4739
intro 4740
gen 4741
mp 4658 4667 4742
gen 4743
mp 908 4653 4744
intro 4745
* 127 584
s 4747
+ 4748 1
= 4749 3065
imp 4750 89
all 4751
imp 4752 89
+ 3070 4747
= 17 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4753 4759
imp 4760 89
imp 4761 89
imp 3611 4762
imp 4763 89
imp 4764 89
imp 247 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
* 267 591
s 4774
+ 4775 1
= 4776 1525
imp 4777 89
all 4778
imp 4779 89
+ 1530 4774
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
imp 3729 4789
imp 4790 89
imp 4791 89
imp 247 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
= 7 453
imp 4801 89
all 4802
imp 4803 89
* 1 453
+ 4805 5
= 584 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4804 4811
imp 4812 89
imp 4813 266
imp 1517 4814
all 4815
all 4816
imp 4817 89
imp 4788 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 600 266
imp 1564 4826
all 4827
all 4828
imp 4829 89
imp 3843 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
= 795 764
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 761 4843
imp 4844 89
imp 4845 266
imp 755 4846
all 4847
all 4848
imp 4849 89
imp 751 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
all 4858
all 4859
spec 787 5 1290
spec 4860 1 4861
spec 785 371 4862
spec 4838 2281 4863
* 584 762
s 4865
+ 4866 1
= 4867 1573
imp 4868 89
all 4869
imp 4870 89
+ 1578 4865
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
imp 4879 89
imp 3831 4880
imp 4881 89
imp 4882 89
imp 247 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 1645 1323
all 4892
all 4893
* 591 795
s 4895
+ 4896 1
= 4897 1668
imp 4898 89
all 4899
imp 4900 89
+ 1673 4895
= 17 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4901 4907
imp 4908 89
imp 4909 89
imp 4894 4910
imp 4911 89
imp 4912 89
imp 247 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
= 112 240
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 238 4926
imp 4927 89
= 267 1246
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 1245 4933
imp 4934 89
imp 4027 4935
imp 1564 4936
all 4937
all 4938
= 112 4872
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4871 4944
imp 4945 89
imp 4946 89
imp 4939 4947
imp 4948 89
imp 4949 89
imp 4928 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
spec 4919 5 1290
spec 4953 1 1290
= 232 4501
imp 4958 89
all 4959
imp 4960 89
+ 4506 51
= 127 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
= 304 861
imp 4970 89
all 4971
imp 4972 89
= 304 1258
imp 4974 89
all 4975
imp 4976 89
* 51 127
s 4978
= 7 4979
imp 4980 89
all 4981
imp 4982 89
* 1 4979
+ 4984 5
= 267 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4983 4990
imp 4991 89
imp 4992 4496
imp 4977 4993
spec 4816 0 1290
spec 4994 51 4995
spec 308 267 1290
mp 4973 4996 4997
mp 4969 4998 1290
mp 247 1290 4999
= 5 591
imp 5001 89
* 271 267
s 5003
= 1087 5004
imp 5005 89
all 5006
imp 5007 89
* 1 5004
+ 5009 1085
= 584 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5008 5015
imp 5016 89
+ 271 1
= 5018 1350
imp 5019 89
all 5020
imp 5021 89
+ 4148 1
= 5023 1560
imp 5024 89
all 5025
imp 5026 89
* 4148 584
s 5028
= 7 5029
imp 5030 89
all 5031
imp 5032 89
* 1 5029
+ 5034 5
= 591 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5033 5040
imp 5041 89
* 4148 127
s 5043
= 7 5044
imp 5045 89
all 5046
imp 5047 89
* 1 5044
+ 5049 5
= 267 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5048 5055
imp 5056 89
imp 5042 5057
imp 5027 5058
* 1 762
imp 771 4813
imp 1645 5061
all 5062
spec 5063 6 1290
spec 5059 5060 5064
= 5023 6
imp 5066 89
all 5067
imp 5068 89
imp 4201 5069
spec 175 6 1290
spec 5070 591 5071
mp 1165 5072 1290
mp 5022 5065 5073
= 737 795
imp 5075 89
all 5076
imp 5077 89
* 371 584
s 5079
= 7 5080
imp 5081 89
all 5082
imp 5083 89
* 1 5080
+ 5085 5
= 591 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5084 5091
imp 5092 89
= 1241 5029
imp 5094 89
all 5095
imp 5096 89
+ 5034 1239
= 591 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5097 5103
imp 5104 89
imp 5093 5105
imp 5078 5106
* 271 591
s 5108
= 1310 5109
imp 5110 89
all 5111
imp 5112 89
* 1 5109
+ 5114 1308
= 762 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5113 5120
imp 5121 89
imp 771 5122
imp 1346 5123
all 5124
spec 5125 5 1290
spec 5107 1 5126
mp 1165 5127 1290
all 5063
imp 1741 805
all 5130
all 5131
= 737 1560
imp 5133 89
all 5134
imp 5135 89
imp 696 5093
imp 5136 5137
imp 5132 5138
s 1380
= 169 5140
imp 5141 89
all 5142
imp 5143 89
* 168 795
s 5145
= 7 5146
imp 5147 89
all 5148
imp 5149 89
* 1 5146
+ 5151 5
= 1238 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5150 5157
imp 5158 89
imp 5159 771
imp 5144 5160
all 5161
all 5162
imp 4813 771
imp 1645 5164
imp 5163 5165
all 5166
* 168 1238
s 5168
= 7 5169
imp 5170 89
all 5171
imp 5172 89
* 1 5169
+ 5174 5
= 1307 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5173 5180
imp 5181 89
imp 5182 804
imp 583 5183
all 5184
all 5185
imp 600 804
imp 812 5187
imp 5186 5188
all 5189
all 5190
* 168 1307
s 5192
= 7 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 5
= 1380 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
= 1238 593
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 590 5211
imp 5212 89
imp 5206 5213
imp 583 5214
all 5215
all 5216
= 762 715
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 713 5222
imp 5223 89
imp 5224 5159
imp 812 5225
imp 5217 5226
all 5227
all 5228
all 5229
* 168 1380
s 5231
= 7 5232
imp 5233 89
all 5234
imp 5235 89
* 1 5232
+ 5237 5
= 1646 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5236 5243
imp 5244 89
imp 5245 600
imp 583 5246
all 5247
all 5248
imp 819 5182
imp 812 5250
imp 5249 5251
all 5252
all 5253
all 5254
all 5255
= 1742 797
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 794 5261
imp 5262 89
imp 5263 600
imp 583 5264
all 5265
all 5266
= 1380 593
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 590 5272
imp 5273 89
imp 819 5274
imp 812 5275
imp 5267 5276
all 5277
all 5278
all 5279
all 5280
all 5281
spec 828 267 1290
spec 5282 127 5283
spec 5256 112 5284
spec 5230 17 5285
spec 5191 1258 5286
spec 5167 5 5287
spec 5139 1 5288
mp 5129 5289 1290
mp 1517 5290 1290
mp 266 5291 1290
mp 4813 5128 5292
mp 5017 5074 5293
intro 5294
= 25 762
imp 5296 89
all 5297
imp 5298 89
imp 3696 89
imp 5300 4201
imp 121 5301
spec 210 5 1290
spec 5302 591 5303
= 737 6
imp 5305 89
all 5306
imp 5307 89
imp 5308 121
spec 340 5 1290
spec 5309 591 5310
mp 1517 5311 1290
mp 5299 5304 5312
mp 5002 5313 1290
mp 1165 5295 5314
mp 1099 1290 5315
intro 5316
* 17 1238
s 5318
+ 5319 1
s 6
* 5321 127
s 5322
= 5320 5323
imp 5324 89
all 5325
imp 5326 89
* 1 5323
+ 5328 5318
= 267 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5327 5334
imp 5335 89
subst 1466 5 591 1290 1468
* 1762 127
s 5338
= 1241 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 1239
= 267 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
* 1350 112
s 5353
= 7 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 5
= 127 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
= 1732 5354
imp 5368 89
all 5369
imp 5370 89
+ 5359 591
= 127 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
+ 1350 1
* 1560 127
s 5381
= 5380 5382
imp 5383 89
all 5384
imp 5385 89
* 1 5382
+ 5387 762
= 267 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5386 5393
imp 5394 89
= 7 5382
imp 5396 89
all 5397
imp 5398 89
+ 5387 5
= 267 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5399 5405
imp 5406 89
= 591 1
imp 5407 5408
imp 5395 5409
* 1641 267
s 5411
= 169 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 17
= 584 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
= 7 5412
imp 5426 89
all 5427
imp 5428 89
+ 5417 5
= 584 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 104
imp 5425 5438
all 5439
= 169 5080
imp 5441 89
all 5442
imp 5443 89
+ 5085 17
= 591 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5093 104
imp 5452 5453
all 5454
all 5455
= 762 534
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 532 5461
imp 5462 89
= 762 689
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 688 5468
imp 5469 89
imp 5470 104
imp 5463 5471
all 5472
all 5473
all 5474
spec 702 112 1290
spec 5475 17 5476
spec 5456 591 5477
spec 5440 584 5478
spec 5410 1 5479
* 1350 267
s 5481
= 1732 5482
imp 5483 89
all 5484
imp 5485 89
* 1 5482
+ 5487 591
= 584 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5486 5493
imp 5494 89
= 5380 1350
imp 5496 89
all 5497
imp 5498 89
+ 1560 1
= 5500 1560
imp 5501 89
all 5502
imp 5503 89
* 1560 584
s 5505
= 7 5506
imp 5507 89
all 5508
imp 5509 89
* 1 5506
+ 5511 5
= 591 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5510 5517
imp 5518 89
imp 5519 5407
imp 5504 5520
spec 5063 591 1290
spec 5521 584 5522
spec 92 1258 1290
mp 5499 5523 5524
mp 5495 5525 1290
mp 5379 5480 5526
= 169 497
imp 5528 89
all 5529
imp 5530 89
* 1 497
+ 5532 17
= 267 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5531 5538
imp 5539 89
subst 5540 5 591 1290 1290
mp 5367 5527 5541
subst 5352 584 1 5542 1290
subst 5336 591 5 5337 5543
mp 1099 1290 5544
intro 5545
mp 5002 5317 5546
intro 5547
dne 5548
intro 5549
intro 5550
gen 5551
gen 5552
mp 3729 1290 5553
mp 4788 5554 1290
intro 5555
mp 4791 5000 5556
intro 5557
mp 4794 4957 5558
intro 5559
mp 4955 4956 5560
intro 5561
intro 5562
mp 4817 1290 1290
intro 5564
intro 5565
mp 4819 1290 5566
intro 5567
dne 5568
mp 4817 5563 5569
intro 5570
mp 4788 1290 1290
intro 5572
intro 5573
mp 4819 1290 5574
intro 5575
dne 5576
mp 4788 5571 5577
intro 5578
mp 4820 5579 1290
mp 4921 1290 5580
intro 5581
gen 5582
mp 4822 1290 5583
intro 5584
dne 5585
mp 4891 1290 5586
intro 5587
gen 5588
mp 4825 4864 5589
intro 5590
dne 5591
intro 5592
mp 751 1290 1290
intro 5594
intro 5595
mp 850 1290 5596
intro 5597
dne 5598
mp 751 5593 5599
intro 5600
mp 848 1290 1290
intro 5602
intro 5603
mp 850 1290 5604
intro 5605
dne 5606
mp 848 5601 5607
intro 5608
mp 851 1290 1290
intro 5610
intro 5611
mp 853 1290 5612
intro 5613
dne 5614
mp 851 5609 5615
intro 5616
mp 853 1290 4446
intro 5618
dne 5619
mp 247 5617 5620
intro 5621
mp 854 5622 1290
mp 4800 1290 5623
intro 5624
gen 5625
mp 856 1290 5626
intro 5627
dne 5628
mp 4773 1290 5629
intro 5630
gen 5631
mp 859 1290 5632
intro 5633
dne 5634
intro 5635
gen 5636
gen 5637
gen 5638
mp 903 4746 5639
intro 5640
* 371 591
s 5642
= 7 5643
imp 5644 89
all 5645
imp 5646 89
* 1 5643
+ 5648 5
= 762 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5647 5654
imp 5655 89
imp 5656 89
all 5657
imp 804 89
all 5659
imp 5660 89
= 1238 259
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 257 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
all 5671
spec 408 584 1290
spec 5672 267 5673
spec 5661 5 5674
= 169 5643
imp 5676 89
all 5677
imp 5678 89
+ 5648 17
= 762 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
* 633 762
s 5688
= 7 5689
imp 5690 89
all 5691
imp 5692 89
* 1 5689
+ 5694 5
= 795 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 5693 5700
imp 5701 89
* 633 584
s 5703
= 169 5704
imp 5705 89
all 5706
imp 5707 89
* 1 5704
+ 5709 17
= 591 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5708 5715
imp 5716 89
= 7 5704
imp 5718 89
all 5719
imp 5720 89
+ 5709 5
= 591 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5721 5727
imp 5728 89
imp 5729 104
imp 5717 5730
* 635 591
s 5732
= 169 5733
imp 5734 89
all 5735
imp 5736 89
* 1 5733
+ 5738 17
= 762 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5737 5744
imp 5745 89
= 7 5733
imp 5747 89
all 5748
imp 5749 89
+ 5738 5
= 762 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5750 5756
imp 5757 89
imp 5758 104
imp 5746 5759
all 5760
* 371 762
s 5762
= 169 5763
imp 5764 89
all 5765
imp 5766 89
* 1 5763
+ 5768 17
= 795 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
= 7 5763
imp 5777 89
all 5778
imp 5779 89
+ 5768 5
= 795 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5780 5786
imp 5787 89
imp 5788 104
imp 5776 5789
all 5790
all 5791
= 1238 534
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 532 5797
imp 5798 89
= 1238 689
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 688 5804
imp 5805 89
imp 5806 104
imp 5799 5807
all 5808
all 5809
all 5810
spec 702 267 1290
spec 5811 127 5812
spec 5792 17 5813
spec 5761 1 5814
spec 5731 5 5815
= 737 127
imp 5817 89
all 5818
imp 5819 89
= 634 267
imp 5821 89
all 5822
imp 5823 89
imp 5702 5729
imp 5824 5825
imp 755 5160
all 5827
spec 5828 17 1290
spec 5826 1 5829
mp 5820 5830 1290
mp 5656 5831 1290
mp 4147 5816 5832
mp 4334 5833 1290
subst 5702 1 5 5834 1290
mp 5687 1290 5835
intro 5836
gen 5837
mp 5658 5675 5838
intro 5839
dne 5840
intro 5841
intro 5842
intro 5843
gen 5844
gen 5845
gen 5846
gen 5847
gen 5848
gen 5849
gen 5850
mp 829 5641 5851
intro 5852
imp 436 356
imp 317 5854
all 5855
+ 267 17
+ 5857 1
= 5858 5
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
imp 5865 89
imp 317 5866
imp 5867 89
imp 5868 89
all 5869
+ 584 112
+ 5871 1
= 5872 5
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 359 5877
imp 5878 89
imp 5879 89
imp 317 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
spec 369 113 1290
spec 5885 5 5886
imp 804 266
imp 996 5888
all 5889
all 5890
imp 5891 89
imp 1066 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 771 722
imp 755 5901
all 5902
all 5903
imp 5904 89
all 5905
= 3290 5
imp 5907 89
all 5908
imp 5909 89
= 8 267
imp 5911 89
all 5912
imp 5913 89
imp 5914 356
imp 317 5915
all 5916
= 1865 5
imp 5918 89
all 5919
imp 5920 89
imp 804 722
imp 996 5922
all 5923
all 5924
imp 5925 89
all 5926
imp 5927 89
imp 5921 5928
imp 5917 5929
imp 317 5930
imp 5159 722
imp 583 5932
all 5933
all 5934
imp 5935 89
all 5936
imp 5937 89
imp 1875 5938
imp 359 5939
imp 317 5940
all 5941
= 1307 593
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 590 5947
imp 5948 89
imp 5949 722
imp 583 5950
all 5951
all 5952
imp 5953 89
all 5954
imp 5955 89
imp 4197 5956
imp 359 5957
imp 317 5958
all 5959
all 5960
spec 735 127 1290
spec 5961 112 5962
spec 5942 17 5963
spec 5931 1 5964
mp 317 5965 1290
mp 5856 5966 1290
= 3290 5857
imp 5968 89
all 5969
imp 5970 89
= 1865 5871
imp 5972 89
all 5973
imp 5974 89
imp 5876 5921
imp 5975 5976
= 1871 17
imp 5978 89
all 5979
imp 5980 89
imp 108 1875
imp 5981 5982
all 5983
spec 125 127 1290
spec 5984 3365 5985
spec 5977 1 5986
= 3365 3365
spec 5969 5 1290
refl 3365
law 5990
mp 5988 5989 5991
intro 5992
mp 5971 5987 5993
mp 5862 5994 1290
mp 5910 5967 5995
= 1555 1170
imp 5997 89
all 5998
imp 5999 89
+ 1175 267
= 17 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 6000 6006
imp 6007 89
imp 5159 266
imp 1165 6009
all 6010
all 6011
imp 6012 89
imp 6008 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
* 635 112
s 6022
= 634 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 127
= 5 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
= 127 4806
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 4804 6041
imp 6042 89
= 112 4806
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 4804 6048
imp 6049 89
imp 6043 6050
imp 996 6051
all 6052
all 6053
imp 6054 89
imp 6036 6055
imp 6056 89
imp 6057 89
all 6058
imp 5914 488
imp 317 6060
all 6061
= 8 584
imp 6063 89
all 6064
imp 6065 89
imp 6066 569
imp 317 6067
all 6068
* 861 127
s 6070
= 169 6071
imp 6072 89
all 6073
imp 6074 89
* 1 6071
+ 6076 17
= 5 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6075 6082
imp 6083 89
= 267 593
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 590 6089
imp 6090 89
imp 6091 607
imp 1165 6092
all 6093
all 6094
imp 6095 89
imp 6084 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 352 6101
imp 6069 6102
imp 565 6103
imp 352 440
imp 317 6105
all 6106
= 5 4327
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 4326 6112
imp 6113 89
= 584 764
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 761 6119
imp 6120 89
= 112 764
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 761 6126
imp 6127 89
imp 6121 6128
imp 583 6129
all 6130
all 6131
imp 6132 89
imp 6114 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 436 6138
imp 6107 6139
imp 432 6140
all 6141
spec 623 1 1290
spec 622 5 6143
spec 6142 112 6144
spec 6104 17 6145
mp 313 6146 1290
mp 6062 6147 1290
= 5872 17
imp 6149 89
all 6150
imp 6151 89
= 113 5871
imp 6153 89
all 6154
imp 6155 89
+ 591 127
= 128 6157
imp 6158 89
all 6159
imp 6160 89
+ 6157 1
= 6162 5
imp 6163 89
all 6164
imp 6165 89
imp 6166 707
imp 6161 6167
= 3290 17
imp 6169 89
all 6170
imp 6171 89
imp 108 5910
imp 6172 6173
all 6174
spec 125 17 1290
spec 6175 5857 6176
spec 6168 5 6177
+ 17 267
= 6179 5857
spec 6154 267 1290
spec 3313 267 3314
mp 6180 6181 6182
intro 6183
mp 6156 6178 6184
mp 6152 6185 1290
mp 117 6148 6186
= 1636 1260
imp 6188 89
all 6189
imp 6190 89
+ 1265 584
= 17 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6191 6197
imp 6198 89
imp 5182 266
imp 1237 6200
all 6201
all 6202
imp 6203 89
imp 6199 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
spec 6210 1 1290
imp 804 6050
imp 996 6214
all 6215
all 6216
imp 6217 89
imp 6036 6218
imp 6219 89
spec 6016 17 1290
mp 6036 1290 1290
= 267 5086
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 5084 6227
imp 6228 89
= 127 5086
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 5084 6234
imp 6235 89
imp 6229 6236
imp 4193 6237
= 267 764
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 761 6243
imp 6244 89
imp 6121 6245
imp 1237 6246
all 6247
spec 6248 5 1290
spec 6238 1 6249
mp 996 6250 1290
* 371 795
s 6252
= 7 6253
imp 6254 89
all 6255
imp 6256 89
* 1 6253
+ 6258 5
= 1238 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6257 6264
imp 6265 89
imp 6266 6229
imp 4193 6267
imp 5182 6121
imp 1237 6269
all 6270
spec 6271 5 1290
spec 6268 1 6272
mp 996 6273 1290
mp 804 6274 1290
mp 6043 6251 6275
intro 6276
intro 6277
gen 6278
gen 6279
mp 6217 6222 6280
intro 6281
mp 6220 6221 6282
intro 6283
mp 6018 6213 6284
intro 6285
intro 6286
mp 6054 1290 1290
intro 6288
intro 6289
mp 6056 1290 6290
intro 6291
dne 6292
mp 6054 6287 6293
intro 6294
intro 6222
intro 6296
mp 6056 1290 6297
intro 6298
dne 6299
mp 6036 6295 6300
intro 6301
mp 6057 6302 1290
mp 6212 1290 6303
intro 6304
gen 6305
mp 6059 6187 6306
intro 6307
dne 6308
mp 6021 1290 6309
intro 6310
gen 6311
mp 5906 5996 6312
intro 6313
dne 6314
intro 6315
mp 5862 1290 1290
intro 6317
intro 6318
mp 5864 1290 6319
intro 6320
dne 6321
mp 5862 6316 6322
intro 6323
mp 5856 1290 1290
intro 6325
intro 6326
mp 5864 1290 6327
intro 6328
dne 6329
mp 5856 6324 6330
intro 6331
mp 5865 1290 1290
intro 6333
intro 6334
mp 5867 1290 6335
intro 6336
dne 6337
mp 5865 6332 6338
intro 6339
mp 317 1290 1290
intro 6341
intro 6342
mp 5867 1290 6343
intro 6344
dne 6345
mp 317 6340 6346
intro 6347
mp 5868 6348 1290
mp 5900 1290 6349
intro 6350
gen 6351
mp 5870 5887 6352
intro 6353
dne 6354
gen 6355
gen 6356
gen 6357
gen 6358
mp 788 5853 6359
intro 6360
= 169 127
imp 6362 89
all 6363
imp 6364 89
imp 771 6050
imp 6365 6366
all 6367
all 6368
imp 6369 89
all 6370
imp 6371 89
imp 352 6372
all 6373
= 25 17
imp 6375 89
all 6376
imp 6377 89
spec 6373 5 1290
spec 92 5 1290
mp 6378 6379 6380
intro 6381
= 169 633
imp 6383 89
all 6384
imp 6385 89
imp 6386 6366
all 6387
all 6388
imp 6389 89
all 6390
imp 6391 89
imp 495 6392
imp 6373 6393
all 6394
= 2 17
imp 6396 89
all 6397
imp 6398 89
imp 251 723
all 6400
all 6401
imp 6402 89
all 6403
imp 6404 89
imp 6399 6405
ind 6373
= 0 259
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 257 6412
imp 6413 89
imp 4813 6414
imp 251 6415
all 6416
all 6417
spec 6403 0 1290
= 169 17
imp 6420 89
all 6421
imp 6422 89
spec 181 5 1290
= 737 0
imp 6425 89
all 6426
imp 6427 89
imp 97 4201
imp 6428 6429
spec 4214 0 4215
spec 6430 5 6431
mp 251 6432 1290
spec 97 5 1290
mp 6399 6433 6434
mp 6423 6424 6435
intro 6436
dne 6437
intro 6438
intro 6439
gen 6440
gen 6441
mp 6418 6419 6442
intro 6443
intro 6444
mp 6406 6407 6445
mp 352 1290 1290
= 169 635
imp 6448 89
all 6449
imp 6450 89
imp 804 607
imp 6451 6452
all 6453
all 6454
imp 6455 89
all 6456
imp 6457 89
imp 5093 89
all 6459
imp 771 89
all 6461
imp 6462 89
= 795 259
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 257 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
all 6473
spec 408 267 1290
spec 6474 127 6475
spec 6463 5 6476
imp 5159 6128
imp 865 6478
all 6479
all 6480
imp 6481 89
all 6482
imp 6483 89
* 633 267
s 6485
= 169 6486
imp 6487 89
all 6488
imp 6489 89
* 1 6486
+ 6491 17
= 5 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6490 6497
imp 6498 89
imp 6245 6128
imp 755 6500
all 6501
all 6502
imp 6503 89
imp 6499 6504
imp 6505 89
imp 6506 89
all 6507
= 304 267
imp 6509 89
all 6510
imp 6511 89
imp 5914 1998
imp 317 6513
all 6514
* 635 584
s 6516
= 169 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 17
= 5 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
= 584 797
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 794 6535
imp 6536 89
= 112 797
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 794 6542
imp 6543 89
imp 6537 6544
imp 996 6545
all 6546
all 6547
imp 6548 89
imp 6530 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 5914 6554
imp 6515 6555
imp 6512 6556
= 304 584
imp 6558 89
all 6559
imp 6560 89
= 59 591
imp 6562 89
all 6563
imp 6564 89
imp 352 6565
imp 317 6566
all 6567
= 5 5680
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 5679 6573
imp 6574 89
= 591 5152
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 5150 6580
imp 6581 89
= 112 5152
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 5150 6587
imp 6588 89
imp 6582 6589
imp 583 6590
all 6591
all 6592
imp 6593 89
imp 6575 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6066 6599
imp 6568 6600
imp 6561 6601
all 6602
= 762 593
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 590 6608
imp 6609 89
imp 6610 607
imp 583 6611
all 6612
all 6613
imp 6614 89
imp 579 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 352 6620
imp 572 6621
imp 565 6622
all 6623
all 6624
spec 623 5 1290
spec 6625 112 6626
spec 6603 17 6627
spec 6557 1 6628
mp 432 6629 1290
= 8 591
imp 6631 89
all 6632
imp 6633 89
imp 6634 1998
imp 317 6635
spec 6636 1 1290
mp 317 6637 1290
= 128 584
imp 6639 89
all 6640
imp 6641 89
= 25 267
imp 6643 89
all 6644
imp 6645 89
imp 5910 108
imp 6646 6647
spec 125 1 1290
spec 124 112 6649
spec 6648 267 6650
mp 436 6651 1290
mp 6642 6652 1290
mp 6066 6638 6653
intro 6654
intro 6655
gen 6656
mp 443 6630 6657
= 1871 127
imp 6659 89
all 6660
imp 6661 89
imp 4197 108
imp 5299 6663
spec 124 584 6649
spec 6664 112 6665
* 633 591
s 6667
= 7 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 5
= 762 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
= 8 762
imp 6682 89
all 6683
imp 6684 89
imp 6681 6685
= 8 795
imp 6687 89
all 6688
imp 6689 89
imp 804 6690
all 6691
= 8 1238
imp 6693 89
all 6694
imp 6695 89
imp 5668 6696
all 6697
all 6698
spec 628 584 1290
spec 6699 267 6700
spec 6692 17 6701
spec 6686 1 6702
mp 5093 6703 1290
mp 6634 6666 6704
mp 6662 6705 1290
mp 436 6658 6706
imp 5182 6544
imp 3059 6708
all 6709
all 6710
imp 6711 89
all 6712
imp 6713 89
spec 6712 1 1290
= 5 267
imp 6716 89
= 737 591
imp 6718 89
all 6719
imp 6720 89
= 584 5781
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 5780 6726
imp 6727 89
= 127 5781
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 5780 6733
imp 6734 89
imp 6728 6735
imp 6721 6736
= 267 5152
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 5150 6742
imp 6743 89
imp 6582 6744
imp 1165 6745
all 6746
spec 6747 5 1290
spec 6737 1 6748
mp 755 6749 1290
* 371 1238
s 6751
= 7 6752
imp 6753 89
all 6754
imp 6755 89
* 1 6752
+ 6757 5
= 1307 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6756 6763
imp 6764 89
imp 6765 6728
imp 6721 6766
imp 5206 6582
imp 1165 6768
all 6769
spec 6770 5 1290
spec 6767 1 6771
mp 755 6772 1290
mp 5159 6773 1290
mp 6245 6750 6774
intro 6775
= 25 584
imp 6777 89
all 6778
imp 6779 89
spec 5302 267 5303
spec 5309 267 5310
mp 865 6782 1290
mp 6780 6781 6783
mp 6717 6784 1290
mp 755 6776 6785
mp 6128 1290 6786
intro 6787
* 6 762
s 6789
= 169 6790
imp 6791 89
all 6792
imp 6793 89
* 1 6790
+ 6795 17
= 127 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6794 6801
imp 6802 89
subst 1466 5 267 1290 1468
* 861 795
s 6805
= 7 6806
imp 6807 89
all 6808
imp 6809 89
* 1 6806
+ 6811 5
= 1238 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6810 6817
imp 6818 89
* 1258 762
s 6820
= 7 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 5
= 127 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
= 634 6806
imp 6835 89
all 6836
imp 6837 89
+ 6811 127
= 1238 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6838 6844
imp 6845 89
* 1258 1238
s 6847
= 1555 6848
imp 6849 89
all 6850
imp 6851 89
* 1 6848
+ 6853 267
= 1307 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6852 6859
imp 6860 89
= 7 6848
imp 6862 89
all 6863
imp 6864 89
+ 6853 5
= 1307 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6873 3866
imp 6861 6874
* 1350 1307
s 6876
= 169 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 17
= 1380 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
= 7 6877
imp 6891 89
all 6892
imp 6893 89
+ 6882 5
= 1380 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6894 6900
imp 6901 89
imp 6902 104
imp 6890 6903
all 6904
* 371 1380
s 6906
= 169 6907
imp 6908 89
all 6909
imp 6910 89
* 1 6907
+ 6912 17
= 1646 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6911 6918
imp 6919 89
= 7 6907
imp 6921 89
all 6922
imp 6923 89
+ 6912 5
= 1646 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6924 6930
imp 6931 89
imp 6932 104
imp 6920 6933
all 6934
all 6935
= 1742 534
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 532 6941
imp 6942 89
= 1742 689
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 688 6948
imp 6949 89
imp 6950 104
imp 6943 6951
all 6952
all 6953
all 6954
spec 702 795 1290
spec 6955 762 6956
spec 6936 267 6957
spec 6905 112 6958
spec 6875 1 6959
mp 6846 6960 1290
mp 6819 6961 1290
subst 6834 112 1 6962 1290
intro 6963
* 6 1238
s 6965
= 169 6966
imp 6967 89
all 6968
imp 6969 89
* 1 6966
+ 6971 17
= 1307 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
= 1 584
refl 267
law 6981
subst 6980 267 5 6804 6982
subst 6979 5 267 6983 1290
mp 6819 6964 6984
subst 6803 267 5 6804 6985
mp 6128 1290 6986
intro 6987
mp 6717 6788 6988
intro 6989
dne 6990
intro 6991
intro 6992
gen 6993
gen 6994
mp 6481 6715 6995
intro 6996
intro 6997
mp 6503 1290 1290
intro 6999
intro 7000
mp 6505 1290 7001
intro 7002
dne 7003
mp 6503 6998 7004
intro 7005
mp 6499 1290 1290
intro 7007
intro 7008
mp 6505 1290 7009
intro 7010
dne 7011
mp 6499 7006 7012
intro 7013
mp 6506 7014 1290
mp 6714 1290 7015
intro 7016
gen 7017
mp 6508 6707 7018
intro 7019
dne 7020
mp 6484 1290 7021
intro 7022
gen 7023
mp 6460 6477 7024
intro 7025
dne 7026
mp 6458 1290 7027
intro 7028
gen 7029
mp 6371 6447 7030
intro 7031
dne 7032
intro 7033
= 25 168
imp 7035 89
all 7036
imp 7037 89
imp 186 108
imp 7038 7039
spec 124 193 6649
spec 7040 17 7041
spec 102 1 1290
mp 102 7042 7043
mp 495 7044 1290
mp 352 7034 7045
intro 7046
intro 7047
gen 7048
mp 6395 6446 7049
mp 6374 6382 7050
intro 7051
intro 7052
intro 7053
gen 7054
gen 7055
gen 7056
gen 7057
mp 736 6361 7058
intro 7059
+ 542 5
= 7061 267
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 688 7066
imp 7067 89
+ 542 17
= 7069 267
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 532 7074
imp 7075 89
= 737 6486
imp 7077 89
all 7078
imp 7079 89
* 6486 1
+ 7081 112
= 7082 584
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7080 7087
imp 7088 89
= 7 6486
imp 7090 89
all 7091
imp 7092 89
+ 7081 5
= 7094 584
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7093 7099
imp 7100 89
imp 7101 3696
imp 7089 7102
* 6517 1
+ 7104 17
= 7105 591
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 6521 7110
imp 7111 89
= 7 6517
imp 7113 89
all 7114
imp 7115 89
+ 7104 5
= 7117 591
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7116 7122
imp 7123 89
imp 7124 104
imp 7112 7125
all 7126
= 659 762
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 658 7132
imp 7133 89
= 377 762
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 375 7139
imp 7140 89
imp 7141 104
imp 7134 7142
all 7143
all 7144
spec 678 127 1290
spec 7145 252 7146
spec 7127 5 7147
spec 7103 1 7148
+ 6491 5
= 584 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7093 7155
imp 7156 89
imp 7157 7101
* 586 1
+ 7159 5
= 7160 591
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 590 7165
imp 7166 89
imp 600 7167
all 7168
= 762 259
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 257 7174
imp 7175 89
= 391 762
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 257 7181
imp 7182 89
imp 7176 7183
all 7184
all 7185
spec 683 127 1290
spec 7186 112 7187
spec 7169 17 7188
spec 7158 5 7189
mp 541 7190 1290
mp 7076 7149 7191
spec 7158 1 7189
mp 696 7193 1290
mp 7068 7192 7194
intro 7195
intro 7196
gen 7197
gen 7198
gen 7199
gen 7200
gen 7201
mp 703 7060 7202
intro 7203
mp 257 1290 1290
intro 7205
intro 7206
mp 265 1290 7207
intro 7208
dne 7209
mp 257 1290 7210
mp 263 1290 1290
intro 7212
intro 7213
mp 265 1290 7214
intro 7215
dne 7216
spec 7071 1 1290
* 500 5
+ 7219 17
= 7220 1
= 1 267
refl 127
law 7223
subst 7222 127 259 1290 7224
= 7220 42
= 542 533
spec 66 253 1290
spec 7227 1 7228
refl 391
law 7230
subst 7226 390 258 7229 7231
subst 7221 259 127 7225 7232
mp 392 7218 7233
intro 7234
mp 7073 1290 7235
intro 7236
gen 7237
mp 262 7217 7238
intro 7239
dne 7240
mp 395 7211 7241
intro 7242
intro 7243
gen 7244
gen 7245
gen 7246
gen 7247
mp 684 7204 7248
intro 7249
imp 645 89
all 7251
+ 640 17
= 641 7253
+ 1 127
= 7255 3312
= 127 112
imp 7256 7257
= 3291 13
= 267 5
imp 7259 7260
all 7261
spec 46 112 1290
spec 7262 17 7263
spec 7258 640 7264
+ 4004 127
= 7266 1
= 584 1
* 635 1
+ 7269 112
+ 4004 112
= 7270 7271
imp 352 3696
imp 121 7273
spec 214 5 1290
spec 7274 1 7275
= 737 635
imp 7277 89
all 7278
imp 7279 89
= 634 861
imp 7281 89
all 7282
imp 7283 89
+ 1016 112
= 7285 584
+ 7269 127
= 7287 584
imp 7288 204
imp 7286 7289
imp 7284 7290
= 1555 1258
imp 7292 89
all 7293
imp 7294 89
+ 1169 127
= 7296 591
* 861 1
+ 7298 267
= 7299 591
imp 7300 204
imp 7297 7301
imp 7295 7302
all 7303
= 1636 1350
imp 7305 89
all 7306
imp 7307 89
+ 1259 267
= 7309 762
* 1258 1
+ 7311 17
= 7312 762
imp 7313 204
imp 7310 7314
imp 7308 7315
all 7316
all 7317
= 634 1560
imp 7319 89
all 7320
imp 7321 89
+ 1351 112
= 7323 795
* 1350 1
+ 7325 17
= 7326 795
imp 7327 204
imp 7324 7328
imp 7322 7329
all 7330
all 7331
all 7332
= 641 1238
= 644 1238
imp 7335 204
imp 7334 7336
imp 639 7337
all 7338
all 7339
all 7340
all 7341
spec 653 267 1290
spec 7342 127 7343
spec 7333 17 7344
spec 7318 112 7345
spec 7304 1 7346
spec 7291 5 7347
mp 7280 7348 1290
mp 645 7349 1290
mp 642 7350 1290
mp 108 7276 7351
= 1555 861
imp 7353 89
all 7354
imp 7355 89
= 7266 584
= 7270 584
imp 7358 352
imp 7357 7359
imp 7356 7360
= 1636 1258
imp 7362 89
all 7363
imp 7364 89
+ 1169 267
= 7366 591
+ 7298 127
= 7368 591
imp 7369 204
imp 7367 7370
imp 7365 7371
all 7372
= 1732 1350
imp 7374 89
all 7375
imp 7376 89
+ 1259 584
= 7378 762
imp 7379 7314
imp 7377 7380
all 7381
all 7382
spec 7333 112 7344
spec 7383 17 7384
spec 7373 5 7385
spec 7361 1 7386
mp 639 7387 1290
mp 642 7388 1290
mp 645 7389 1290
mp 204 7352 7390
subst 1466 5 1 7391 1468
subst 2983 1 5 7392 3003
refl 7253
law 7394
subst 7272 5 1 7393 7395
= 1 7285
refl 644
law 7398
subst 7397 644 267 1290 7399
subst 7268 644 7253 7396 7400
subst 7267 267 7253 7401 1290
mp 7254 7265 7402
mp 3865 1290 7403
intro 7404
gen 7405
mp 7252 1290 7406
intro 7407
dne 7408
mp 37 1290 7409
intro 7410
gen 7411
mp 662 1290 7412
intro 7413
dne 7414
intro 7415
mp 670 1290 1290
intro 7417
intro 7418
mp 672 1290 7419
intro 7420
dne 7421
mp 670 7416 7422
intro 7423
mp 375 1290 1290
intro 7425
intro 7426
mp 672 1290 7427
intro 7428
dne 7429
mp 375 7424 7430
intro 7431
mp 673 7432 1290
intro 7433
mp 663 1290 1290
intro 7435
intro 7436
mp 665 1290 7437
intro 7438
dne 7439
mp 663 7434 7440
intro 7441
mp 658 1290 1290
intro 7443
intro 7444
mp 665 1290 7445
intro 7446
dne 7447
mp 658 7442 7448
intro 7449
mp 666 7450 1290
intro 7451
intro 7452
gen 7453
gen 7454
gen 7455
gen 7456
mp 679 7250 7457
intro 7458
s 7266
+ 7460 1
= 7461 7266
imp 7462 89
all 7463
imp 7464 89
spec 181 641 1290
+ 7285 1
= 7467 7266
imp 7468 89
all 7469
imp 7470 89
= 7461 7285
imp 7472 89
all 7473
imp 7474 89
+ 4372 267
s 7476
+ 7477 1
* 861 17
+ 7479 127
= 7478 7480
imp 7481 89
all 7482
imp 7483 89
+ 7480 1
= 7485 5
imp 7486 89
all 7487
imp 7488 89
= 7478 5
imp 7490 89
all 7491
imp 7492 89
imp 7489 7493
imp 7484 7494
* 1258 127
+ 7496 584
s 7497
+ 7498 1
= 7499 17
imp 7500 89
all 7501
imp 7502 89
= 7499 5
imp 7504 89
all 7505
imp 7506 89
imp 108 7507
imp 7503 7508
all 7509
s 641
spec 125 7511 1290
spec 7510 644 7512
spec 7495 641 7513
+ 4004 635
+ 7515 1
= 7516 7285
imp 7517 89
all 7518
imp 7519 89
= 7461 7515
imp 7521 89
all 7522
imp 7523 89
+ 4372 861
= 7478 7525
imp 7526 89
all 7527
imp 7528 89
+ 7525 1
= 7530 5
imp 7531 89
all 7532
imp 7533 89
imp 7534 7493
imp 7529 7535
+ 640 633
spec 7510 7537 7512
spec 7536 644 7538
+ 4004 633
+ 7540 1
= 7541 7515
imp 7542 89
all 7543
imp 7544 89
= 7461 7540
imp 7546 89
all 7547
imp 7548 89
+ 4372 635
= 7478 7550
imp 7551 89
all 7552
imp 7553 89
+ 7550 1
= 7555 5
imp 7556 89
all 7557
imp 7558 89
imp 7559 7493
imp 7554 7560
+ 640 371
spec 7510 7562 7512
spec 7561 7537 7563
= 7511 7562
= 7460 1
imp 7566 7493
spec 110 7511 1290
spec 7567 7562 7568
= 1 7540
addS 640 112
law 7571
refl 7562
law 7573
subst 7570 7562 7511 7572 7574
mp 7565 7569 7575
mp 7549 7564 7576
+ 4004 1
= 7578 4004
imp 7579 89
all 7580
imp 7581 89
+ 4372 1
= 7583 4372
imp 7584 89
all 7585
imp 7586 89
= 1555 5
imp 7588 89
all 7589
imp 7590 89
+ 4372 5
= 7555 7592
imp 7593 89
all 7594
imp 7595 89
imp 7591 7596
imp 7587 7597
+ 7496 1
= 7599 7496
imp 7600 89
all 7601
imp 7602 89
+ 7496 17
+ 7604 1
+ 7496 5
= 7605 7606
imp 7607 89
all 7608
imp 7609 89
imp 108 7610
imp 7603 7611
all 7612
+ 5481 1
= 7614 112
imp 7615 89
all 7616
imp 7617 89
+ 5481 17
+ 7619 1
= 7620 135
imp 7621 89
all 7622
imp 7623 89
imp 108 7624
imp 7618 7625
all 7626
all 7627
spec 144 640 1290
spec 7628 640 7629
spec 7613 371 7630
spec 7598 633 7631
spec 92 640 1290
mp 7582 7632 7633
mp 639 7634 1290
mp 7545 7577 7635
mp 7524 7539 7636
+ 1016 1
= 7638 7285
imp 7639 89
all 7640
imp 7641 89
= 7516 1016
imp 7643 89
all 7644
imp 7645 89
= 7530 7479
imp 7647 89
all 7648
imp 7649 89
+ 7479 1
= 7651 5
imp 7652 89
all 7653
imp 7654 89
imp 7655 7534
imp 7650 7656
+ 7496 1258
+ 7658 1
= 7659 17
imp 7660 89
all 7661
imp 7662 89
= 7659 5
imp 7664 89
all 7665
imp 7666 89
imp 108 7667
imp 7663 7668
all 7669
spec 125 7537 1290
spec 7670 643 7671
spec 7657 644 7672
* 635 168
+ 7674 1
= 7675 1016
imp 7676 89
all 7677
imp 7678 89
= 7516 7674
imp 7680 89
all 7681
imp 7682 89
* 861 371
= 7530 7684
imp 7685 89
all 7686
imp 7687 89
+ 7684 1
= 7689 5
imp 7690 89
all 7691
imp 7692 89
imp 7693 7534
imp 7688 7694
* 633 6
spec 7670 7696 7671
spec 7695 643 7697
= 7537 7696
= 7515 1
imp 7700 7534
spec 110 7537 1290
spec 7701 7696 7702
= 1 7674
mulS 633 5
law 7705
refl 7696
law 7707
subst 7704 7696 7537 7706 7708
mp 7699 7703 7709
mp 7683 7698 7710
= 7689 1169
imp 7712 89
all 7713
imp 7714 89
imp 4201 7715
imp 4371 7716
= 1732 1258
imp 7718 89
all 7719
imp 7720 89
* 1258 17
+ 7722 1
= 7723 1259
imp 7724 89
all 7725
imp 7726 89
imp 108 7727
imp 7721 7728
all 7729
= 5380 112
imp 7731 89
all 7732
imp 7733 89
* 1350 17
+ 7735 1
= 7736 148
imp 7737 89
all 7738
imp 7739 89
imp 108 7740
imp 7734 7741
all 7742
all 7743
spec 157 633 1290
spec 7744 633 7745
spec 7730 6 7746
spec 7717 1 7747
mp 4367 7748 4405
mp 186 7749 1290
mp 7679 7711 7750
mp 7646 7673 7751
= 644 644
spec 7640 17 1290
mp 7753 7754 7399
intro 7755
mp 7642 7752 7756
mp 7520 7637 7757
mp 7475 7514 7758
= 644 641
= 7285 1
imp 7761 7489
spec 110 644 1290
spec 7762 641 7763
= 1 7266
refl 641
law 7766
subst 7765 641 267 1290 7767
subst 7761 267 641 7768 1290
mp 7760 7764 7769
mp 7471 7759 7770
mp 7465 7466 7771
intro 7772
imp 204 89
spec 631 1 1290
spec 630 5 7775
mp 7774 7776 1290
mp 186 7773 7777
intro 7778
dne 7779
intro 7780
intro 7781
intro 7782
gen 7783
gen 7784
gen 7785
gen 7786
gen 7787
gen 7788
mp 654 7459 7789
intro 7790
imp 2983 89
spec 210 1 1290
spec 209 5 7793
imp 360 352
spec 206 5 1290
spec 7795 1 7796
mp 200 7797 1290
mp 204 7794 7798
imp 3696 121
spec 110 5 1290
spec 7800 1 7801
subst 2983 1 5 1290 3003
mp 104 7802 7803
mp 108 1290 7804
intro 7805
mp 7792 7799 7806
intro 7807
gen 7808
gen 7809
mp 632 7791 7810
intro 7811
+ 5 258
= 7813 127
spec 6644 258 1290
* 5 500
+ 17 7816
= 7817 1
= 25 42
spec 15 5 1290
spec 7819 258 7820
subst 7818 259 127 7225 7821
mp 7814 7815 7822
intro 7823
mp 6646 1290 7824
intro 7825
gen 7826
mp 262 7217 7827
intro 7828
dne 7829
intro 7830
gen 7831
gen 7832
gen 7833
gen 7834
mp 629 7812 7835
intro 7836
= 7 127
imp 7838 89
all 7839
imp 7840 89
* 6 267
s 7842
* 7843 1
* 6486 17
s 7845
= 7844 7846
imp 7847 89
all 7848
imp 7849 89
imp 7841 7850
all 7851
imp 7852 89
all 7853
imp 204 440
imp 317 7855
all 7856
* 6 584
s 7858
* 7859 1
* 5080 17
s 7861
= 7860 7862
imp 7863 89
all 7864
imp 7865 89
imp 495 7866
all 7867
imp 7868 89
all 7869
imp 7870 89
imp 7857 7871
imp 432 7872
spec 514 17 1290
spec 7873 5 7874
mp 565 7875 1290
mp 572 7876 1290
+ 6491 112
= 5 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7080 7883
imp 7884 89
imp 771 6128
imp 755 7886
all 7887
all 7888
imp 7889 89
imp 7885 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
s 7219
* 499 267
+ 7897 17
* 7896 7898
+ 267 7899
= 7900 534
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 532 7905
imp 7906 89
* 6517 112
s 7908
* 6516 591
+ 7910 127
* 7909 7911
+ 591 7912
= 7913 593
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 590 7918
imp 7919 89
imp 600 7920
imp 583 7921
all 7922
all 7923
imp 7924 89
imp 7907 7925
imp 7926 89
s 390
* 252 127
+ 7929 5
* 7928 7930
+ 127 7931
spec 7893 7932 1290
= 25 499
imp 7934 89
all 7935
imp 7936 89
imp 121 5308
spec 175 5 1290
spec 7938 252 7939
= 128 499
imp 7941 89
all 7942
imp 7943 89
= 25 127
imp 7945 89
all 7946
imp 7947 89
= 113 267
imp 7949 89
all 7950
imp 7951 89
imp 5910 121
imp 7952 7953
imp 108 707
imp 1233 7955
all 7956
spec 125 5 1290
spec 7957 112 7958
spec 7954 252 7959
mp 7948 7960 1290
+ 4978 1
= 7962 499
imp 7963 89
all 7964
imp 7965 89
= 128 4978
imp 7967 89
all 7968
imp 7969 89
* 51 267
= 3290 7971
imp 7972 89
all 7973
imp 7974 89
+ 7971 1
= 7976 5
imp 7977 89
all 7978
imp 7979 89
imp 7980 5910
imp 7975 7981
= 1865 17
imp 7983 89
all 7984
imp 7985 89
imp 108 5921
imp 7986 7987
all 7988
spec 125 112 1290
spec 7989 4500 7990
spec 7982 252 7991
= 112 4500
imp 3866 5910
spec 110 112 1290
spec 7994 4500 7995
= 1 4978
spec 56 112 1290
refl 4500
law 7999
subst 7997 4500 112 7998 8000
mp 7993 7996 8001
mp 7970 7992 8002
= 128 127
imp 8004 89
all 8005
imp 8006 89
= 304 371
imp 8008 89
all 8009
imp 8010 89
= 304 633
imp 8012 89
all 8013
imp 8014 89
= 7976 640
imp 8016 89
all 8017
imp 8018 89
imp 5910 8019
imp 8015 8020
= 304 635
imp 8022 89
all 8023
imp 8024 89
+ 4090 1
= 8026 1016
imp 8027 89
all 8028
imp 8029 89
imp 108 8030
imp 8025 8031
all 8032
= 8026 148
imp 8034 89
all 8035
imp 8036 89
imp 108 8037
imp 565 8038
all 8039
all 8040
spec 157 51 1290
spec 8041 168 8042
spec 8033 112 8043
spec 8021 112 8044
spec 308 17 1290
mp 8011 8045 8046
spec 92 112 1290
mp 8007 8047 8048
mp 7966 8003 8049
mp 7944 7961 8050
mp 7937 7940 8051
mp 532 1290 8052
* 1 7930
+ 8054 127
* 8055 253
+ 8056 5
= 7932 8057
spec 7902 8055 1290
s 542
* 8060 7898
+ 267 8061
* 1 7898
+ 8063 267
* 8064 500
+ 8065 17
= 8062 8066
s 7081
* 6485 584
+ 8069 5
* 8068 8070
+ 584 8071
* 1 8070
+ 8073 584
* 8074 6486
+ 8075 5
= 8072 8076
all 8077
s 7104
* 6516 17
+ 8080 5
* 8079 8081
+ 17 8082
* 1 8081
+ 8084 17
* 8085 6517
+ 8086 5
= 8083 8087
all 8088
all 8089
spec 527 252 1290
spec 8090 127 8091
spec 8078 5 8092
spec 8067 1 8093
mp 8058 8059 8094
intro 8095
mp 7904 8053 8096
intro 8097
mp 7907 1290 8098
= 7159 7912
imp 8100 89
all 8101
imp 8102 89
* 5643 1
= 8104 5
imp 8105 89
all 8106
imp 8107 89
+ 762 5
= 8109 5680
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 5679 8114
imp 8115 89
imp 8108 8116
imp 5687 8117
+ 8069 112
* 7846 8119
= 169 5689
imp 8121 89
all 8122
imp 8123 89
+ 5694 17
= 795 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
* 5689 1
= 8133 5
imp 8134 89
all 8135
imp 8136 89
+ 795 5
= 8138 8125
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8124 8143
imp 8144 89
imp 8137 8145
imp 8132 8146
all 8147
= 169 6253
imp 8149 89
all 8150
imp 8151 89
+ 6258 17
= 1238 8153
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 8152 8158
imp 8159 89
* 6253 1
= 8161 5
imp 8162 89
all 8163
imp 8164 89
+ 1238 5
= 8166 8153
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8152 8171
imp 8172 89
imp 8165 8173
imp 8160 8174
all 8175
all 8176
= 1307 534
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 532 8182
imp 8183 89
+ 1307 5
= 8185 534
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 532 8190
imp 8191 89
imp 546 8192
imp 8184 8193
all 8194
all 8195
all 8196
spec 560 584 1290
spec 8197 267 8198
spec 8177 5 8199
spec 8148 1 8200
spec 8118 8120 8201
mp 600 8202 1290
= 7159 7909
imp 8204 89
all 8205
imp 8206 89
* 861 591
s 8208
* 8209 127
s 8210
= 8104 8211
imp 8212 89
all 8213
imp 8214 89
* 8211 5
= 8104 8216
imp 8217 89
all 8218
imp 8219 89
imp 8215 8220
= 8133 17
imp 8222 89
all 8223
imp 8224 89
= 8133 69
imp 8226 89
all 8227
imp 8228 89
imp 8225 8229
all 8230
spec 337 7843 1290
spec 8231 7846 8232
spec 8221 8119 8233
= 7 584
imp 8235 89
all 8236
imp 8237 89
* 6 591
s 8239
* 8240 1
= 8241 8211
imp 8242 89
all 8243
imp 8244 89
imp 8238 8245
spec 8246 5 1290
mp 583 8247 1290
mp 8207 8234 8248
mp 8103 8203 8249
intro 8250
intro 8251
gen 8252
gen 8253
mp 7924 8099 8254
intro 8255
mp 7927 7933 8256
intro 8257
mp 7895 1290 8258
intro 8259
gen 8260
mp 7854 7877 8261
intro 8262
dne 8263
intro 8264
intro 8265
intro 8266
gen 8267
gen 8268
gen 8269
gen 8270
mp 624 7837 8271
intro 8272
mp 532 1290 1290
intro 8274
intro 8275
mp 540 1290 8276
intro 8277
dne 8278
mp 532 1290 8279
mp 538 1290 1290
intro 8281
intro 8282
mp 540 1290 8283
intro 8284
dne 8285
+ 584 17
= 8287 7878
imp 8288 89
all 8289
imp 8290 89
= 7081 17
imp 8292 89
all 8293
+ 591 112
+ 6522 127
= 8295 8296
imp 8297 89
all 8298
imp 8299 89
* 8 6486
+ 8301 112
= 8287 8302
spec 8298 8 1290
* 18 6517
+ 8305 127
= 3312 8306
* 5 6486
+ 8308 112
= 1 591
refl 584
law 8311
subst 8310 584 8309 1290 8312
* 17 6517
+ 8314 127
+ 8315 1
= 8316 8306
* 6517 5
= 1 8318
refl 7081
law 8320
subst 8319 7081 17 1290 8321
subst 3869 17 7081 8322 3877
+ 8315 8318
= 8324 1
* 1 2295
* 5 2295
+ 268 112
+ 8327 8328
+ 5 8329
+ 2286 8330
+ 8326 8331
+ 1 8332
= 1 8306
= 8306 1
+ 8327 268
+ 5 8336
+ 2286 8337
+ 8326 8338
+ 1 8339
+ 8340 112
* 267 584
* 5 8342
* 17 8342
+ 8344 3867
+ 17 8345
+ 922 8346
+ 8343 8347
+ 5 8348
+ 8349 127
= 8350 1
+ 8339 112
+ 1 8352
+ 8348 127
+ 5 8354
= 8355 8
= 8354 1
+ 8338 112
+ 8326 8358
+ 8347 127
+ 8343 8360
+ 8343 1
= 8361 8362
= 8360 1
+ 8337 112
+ 2286 8365
+ 8346 127
+ 922 8367
+ 922 1
= 8368 8369
= 8367 1
+ 8336 112
+ 5 8372
+ 8345 127
+ 17 8374
= 8375 25
+ 8345 1
+ 3867 1
+ 8344 8378
= 8377 8379
* 584 591
* 112 8381
+ 8382 5
+ 8383 1
+ 8382 8
= 8384 8385
all 8386
spec 23 8327 1290
spec 8387 268 8388
spec 8380 112 8389
refl 8373
law 8391
subst 8376 8372 8329 8390 8392
+ 8346 1
+ 17 8377
= 8394 8395
+ 112 8
= 159 8397
all 8398
spec 23 5 1290
spec 8399 8336 8400
spec 8396 112 8401
subst 8371 8373 8330 8393 8402
refl 8366
law 8404
subst 8370 8365 8330 8403 8405
+ 8347 1
+ 922 8394
= 8407 8408
+ 1418 5
+ 8410 1
+ 1418 8
= 8411 8412
all 8413
spec 23 2286 1290
spec 8414 8337 8415
spec 8409 112 8416
subst 8364 8366 8331 8406 8417
refl 8359
law 8419
subst 8363 8358 8331 8418 8420
+ 8348 1
+ 8343 8407
= 8422 8423
* 17 8381
+ 8425 5
+ 8426 1
+ 8425 8
= 8427 8428
all 8429
spec 23 8326 1290
spec 8430 8338 8431
spec 8424 112 8432
subst 8357 8359 8332 8421 8433
refl 8353
law 8435
subst 8356 8352 8332 8434 8436
+ 8349 1
+ 5 8422
= 8438 8439
spec 23 1 1290
spec 22 8339 8441
spec 8440 112 8442
subst 8351 8353 8333 8437 8443
= 8306 7255
= 8305 1
+ 2295 267
+ 51 8447
* 13 8448
+ 5 17
+ 8342 584
+ 51 8451
* 8450 8452
= 8453 1
+ 8326 2286
+ 1 8455
+ 8456 8337
+ 8343 922
+ 5 8458
+ 8459 8346
= 8460 1
+ 8455 8337
+ 1 8462
+ 8458 8346
+ 5 8464
= 8465 8
+ 8458 1
+ 8343 8369
= 8467 8468
spec 8430 2286 8431
spec 8469 8337 8470
refl 8463
law 8472
subst 8466 8462 8339 8471 8473
+ 8459 1
+ 5 8467
= 8475 8476
spec 22 8455 8441
spec 8477 8337 8478
subst 8461 8463 8340 8474 8479
* 1 8448
* 5 8448
+ 8481 8482
* 5 8452
* 17 8452
+ 8484 8485
= 8486 1
+ 8456 8482
+ 8459 8485
= 8489 8475
= 8485 1
* 5 51
* 5 8447
+ 8492 8493
* 17 51
* 17 8451
+ 8495 8496
= 8497 1
+ 5 8493
+ 17 8496
= 8500 25
+ 8342 1
* 17 8502
+ 8344 70
= 8503 8504
* 112 8
+ 148 326
= 8506 8507
all 8508
spec 74 5 1290
spec 8509 2295 8510
spec 8505 267 8511
refl 8499
law 8513
subst 8501 8493 8336 8512 8514
+ 1 8496
= 8497 8516
refl 8494
law 8518
subst 8517 8492 5 3005 8519
subst 8498 8499 8337 8515 8520
* 17 304
+ 8495 70
= 8522 8523
spec 8509 51 8510
spec 8524 8447 8525
subst 8491 8494 8337 8521 8526
refl 8488
law 8528
subst 8490 8482 8337 8527 8529
+ 1 8485
= 8486 8531
= 8484 1
* 1 8447
+ 52 8534
* 5 8451
+ 8492 8536
= 8537 1
+ 1 8534
+ 5 8536
= 8540 8
* 5 8502
+ 8343 59
= 8542 8543
spec 74 1 1290
spec 73 2295 8545
spec 8544 267 8546
refl 8539
law 8548
subst 8541 8534 8455 8547 8549
+ 1 8536
= 8537 8551
spec 53 1 1290
refl 8535
law 8554
subst 8552 52 1 8553 8555
subst 8538 8539 8456 8550 8556
* 5 304
+ 8492 59
= 8558 8559
spec 73 51 8545
spec 8560 8447 8561
subst 8533 8535 8456 8557 8562
refl 8483
law 8564
subst 8532 8481 8456 8563 8565
subst 8487 8488 8457 8530 8566
* 8450 1
+ 59 70
= 8568 8569
spec 80 1 1290
spec 79 5 8571
spec 8570 8448 8572
subst 8454 8483 8457 8567 8573
subst 8454 8457 8340 8480 8574
* 13 6486
* 8450 6517
= 8577 8568
= 6517 1
+ 8447 51
+ 8451 51
= 8581 1
+ 51 267
+ 2295 8583
+ 8342 304
+ 51 8502
= 8585 8586
+ 8381 8
+ 8381 1
+ 5 8589
= 8588 8590
all 8591
spec 34 2295 1290
spec 8592 51 8593
spec 8587 267 8594
+ 2295 3355
+ 584 51
+ 8342 8597
= 8598 8502
+ 1 584
= 1865 8600
spec 15 267 1290
spec 8601 51 8602
refl 8596
law 8604
subst 8599 3355 8583 8603 8605
+ 8451 1
+ 8342 1865
= 8607 8608
+ 8381 5
+ 8610 1
= 8611 8588
all 8612
spec 23 2295 1290
spec 8613 267 8614
spec 8609 51 8615
subst 8582 8596 8584 8606 8616
subst 8582 8584 8448 8595 8617
s 8447
= 1 8581
+ 8447 0
s 8621
+ 8451 0
s 8623
= 8624 193
add0 8447
law 8626
refl 8622
law 8628
subst 8625 8621 8447 8627 8629
addS 8447 0
law 8631
subst 8582 8622 8619 8630 8632
refl 8580
law 8634
subst 8620 8580 8619 8633 8635
= 6517 193
= 6516 1
* 3341 267
* 8583 584
= 8640 1
+ 267 2295
spec 8601 2295 8602
+ 7971 2295
* 51 584
+ 8645 8342
+ 1 8342
= 8646 8647
spec 56 267 1290
refl 8644
law 8650
subst 8648 7971 267 8649 8651
* 8583 1
+ 55 2285
= 8653 8654
+ 51 5
* 8656 1
+ 55 59
= 8657 8658
all 8659
spec 80 51 1290
spec 8660 127 8661
spec 8655 267 8662
subst 8641 8644 8642 8652 8663
subst 8641 8642 8447 8643 8664
= 6516 3091
= 635 1
= 1 3355
= 3355 1
+ 127 0
s 8670
= 2913 193
add0 127
law 8673
refl 8671
law 8675
subst 8672 8670 127 8674 8676
addS 127 0
law 8678
subst 8669 8671 633 8677 8679
refl 3353
law 8681
subst 8668 3353 633 8680 8682
subst 8667 3353 3341 3358 8683
refl 6485
law 8685
subst 8666 633 3341 8684 8686
subst 8638 8639 8447 8665 8687
refl 6486
law 8689
subst 8637 6485 8447 8688 8690
subst 8579 8619 8580 8636 8691
subst 8579 8580 8448 8618 8692
refl 8576
law 8694
subst 8578 6486 8448 8693 8695
= 8305 6522
spec 7819 1 7820
refl 8301
law 8699
subst 8697 8 13 8698 8700
subst 8446 8576 8449 8696 8701
subst 8446 8449 8340 8575 8702
refl 8302
law 8704
subst 8445 8301 8340 8703 8705
subst 8335 8341 8333 8444 8706
subst 8334 8302 8333 8707 8705
+ 8330 8456
+ 3867 127
+ 8344 8710
+ 17 8711
+ 8712 8459
= 8713 1
+ 2286 8329
+ 8326 8715
+ 1 8716
+ 5 8717
+ 922 8711
+ 8343 8719
+ 5 8720
+ 17 8721
= 8722 1
+ 5 8716
+ 1 8724
+ 17 8720
+ 5 8726
= 8727 8
= 8726 1
+ 5 8715
+ 8326 8730
+ 17 8719
+ 8343 8732
= 8733 8362
+ 17 8369
+ 922 25
= 8735 8736
+ 5 113
= 8397 8738
all 8739
spec 34 5 1290
spec 8740 2286 8741
spec 8737 8329 8742
refl 8731
law 8744
subst 8734 8730 8331 8743 8745
+ 17 8362
+ 8343 25
= 8747 8748
spec 8740 8326 8741
spec 8749 8715 8750
subst 8729 8731 8332 8746 8751
refl 8725
law 8753
subst 8728 8724 8332 8752 8754
spec 8740 1 8741
spec 32 8716 8756
subst 8723 8725 8333 8755 8757
+ 8329 8456
+ 5 8759
+ 8711 8459
+ 17 8761
= 8762 25
= 8761 1
+ 2286 8328
+ 8326 8765
+ 1 8766
+ 8327 8767
+ 922 8710
+ 8343 8769
+ 5 8770
+ 8344 8771
= 8772 1
+ 8327 8766
+ 1 8774
+ 8344 8770
+ 5 8776
= 8777 8
= 8776 1
+ 8327 8765
+ 8326 8780
+ 8344 8769
+ 8343 8782
= 8783 8362
+ 8344 8369
+ 8344 1
+ 922 8786
= 8785 8787
+ 8382 1
+ 5 8789
= 8385 8790
all 8791
spec 34 8327 1290
spec 8792 2286 8793
spec 8788 8328 8794
refl 8781
law 8796
subst 8784 8780 8715 8795 8797
+ 8344 8362
+ 8343 8786
= 8799 8800
spec 8792 8326 8793
spec 8801 8765 8802
subst 8779 8781 8716 8798 8803
refl 8775
law 8805
subst 8778 8774 8716 8804 8806
+ 8344 8
+ 5 8786
= 8808 8809
spec 8792 1 8793
spec 8810 8766 8811
subst 8773 8775 8717 8807 8812
+ 8328 8456
+ 8327 8814
+ 8710 8459
+ 8344 8816
= 8817 8786
= 8816 1
+ 2286 112
+ 8326 8820
+ 1 8821
+ 268 8822
+ 922 127
+ 8343 8824
+ 5 8825
+ 3867 8826
= 8827 1
+ 268 8821
+ 1 8829
+ 3867 8825
+ 5 8831
= 8832 8
= 8831 1
+ 268 8820
+ 8326 8835
+ 3867 8824
+ 8343 8837
= 8838 8362
+ 3867 8369
+ 922 8378
= 8840 8841
+ 4700 8
+ 4700 1
+ 5 8844
= 8843 8845
all 8846
spec 34 268 1290
spec 8847 2286 8848
spec 8842 112 8849
refl 8836
law 8851
subst 8839 8835 8765 8850 8852
+ 3867 8362
+ 8343 8378
= 8854 8855
spec 8847 8326 8848
spec 8856 8820 8857
subst 8834 8836 8766 8853 8858
refl 8830
law 8860
subst 8833 8829 8766 8859 8861
+ 3867 8
+ 5 8378
= 8863 8864
spec 8847 1 8848
spec 8865 8821 8866
subst 8828 8830 8767 8862 8867
+ 112 8456
+ 268 8869
+ 127 8459
+ 3867 8871
= 8872 8378
= 8871 1
+ 112 8455
+ 1 8875
+ 127 8458
+ 5 8877
= 8878 8
= 8877 1
+ 112 2286
+ 8326 8881
+ 127 922
+ 8343 8883
= 8884 8362
= 128 7255
spec 15 112 1290
spec 8886 2286 8887
refl 8882
law 8889
subst 8885 8881 8820 8888 8890
+ 127 8362
+ 8343 128
= 8892 8893
+ 267 8
+ 5 3290
= 8895 8896
all 8897
spec 34 112 1290
spec 8898 8326 8899
spec 8894 2286 8900
subst 8880 8882 8821 8891 8901
refl 8876
law 8903
subst 8879 8875 8821 8902 8904
spec 8898 1 8899
spec 3348 8455 8906
subst 8874 8876 8822 8905 8907
refl 8870
law 8909
subst 8873 8869 8822 8908 8910
+ 8710 1
+ 3867 128
= 8912 8913
+ 4700 5
+ 8915 1
= 8916 8843
all 8917
spec 23 268 1290
spec 8918 112 8919
spec 8914 8456 8920
subst 8819 8870 8823 8911 8921
subst 8819 8823 8767 8868 8922
refl 8815
law 8924
subst 8818 8814 8767 8923 8925
+ 8711 1
+ 8344 8912
= 8927 8928
spec 8387 8328 8388
spec 8929 8456 8930
subst 8764 8815 8768 8926 8931
subst 8764 8768 8717 8813 8932
refl 8760
law 8934
subst 8763 8759 8717 8933 8935
+ 8712 1
+ 17 8927
= 8937 8938
spec 8399 8329 8400
spec 8939 8456 8940
subst 8714 8760 8718 8936 8941
subst 8714 8718 8333 8758 8942
+ 8330 7081
+ 8712 8318
= 8945 8937
= 8318 1
* 8448 1
* 8452 5
= 8949 1
* 8447 1
+ 55 8951
* 8451 5
+ 233 8953
= 8954 1
+ 1 8951
+ 5 8953
= 8957 8
= 8953 1
+ 2346 2285
* 8342 5
+ 8961 4623
= 8962 1
+ 8326 2285
+ 8343 4623
= 8965 8362
* 584 1
= 8967 3091
spec 66 267 1290
spec 8968 1 8969
refl 8964
law 8971
subst 8966 2285 2286 8970 8972
+ 1 4623
= 8962 8974
= 8961 1
* 127 2286
* 267 922
= 8978 1
* 2317 267
* 268 1
* 5 2285
= 8981 8982
spec 85 127 3221
spec 8983 267 8984
* 2057 267
* 2327 584
= 8987 3091
spec 2287 1 2288
refl 8986
law 8990
subst 8988 2057 2317 8989 8991
= 1 8987
spec 4627 1 4628
spec 2330 267 8994
subst 8993 8986 8977 8995 8991
subst 8979 8986 8980 8992 8996
subst 8979 8980 8326 8985 8997
* 267 4623
= 8999 2285
refl 2347
law 9001
subst 9000 2285 2286 8970 9002
* 8342 1
* 267 8967
= 9004 9005
spec 4627 267 4628
spec 9006 1 9007
subst 8976 2347 8977 9003 9008
subst 8976 8977 8326 8998 9009
refl 8960
law 9011
subst 8975 2346 8326 9010 9012
subst 8963 8964 8455 8973 9013
* 8451 1
+ 9004 8967
= 9015 9016
* 8610 1
* 8381 1
+ 9019 59
= 9018 9020
all 9021
spec 80 2295 1290
spec 9022 267 9023
spec 9017 1 9024
subst 8959 8960 8455 9014 9025
refl 8956
law 9027
subst 8958 8951 8455 9026 9028
+ 1 8953
= 8954 9030
spec 56 1 1290
refl 8952
law 9033
subst 9031 55 1 9032 9034
subst 8955 8956 8456 9029 9035
* 8452 1
+ 55 9015
= 9037 9038
spec 8660 8447 8661
spec 9039 1 9040
subst 8950 8952 8456 9036 9041
= 8318 64
subst 9043 6486 8448 8693 8321
subst 8947 8948 8456 9042 9044
refl 8944
law 9046
subst 8946 7081 8456 9045 9047
+ 1 8318
= 8324 9049
= 8315 1
= 8315 7255
= 8314 1
= 8314 70
refl 8308
law 9055
subst 9054 6486 8448 8693 9056
subst 9053 8482 8337 8527 9057
refl 8309
law 9059
subst 9052 8308 8337 9058 9060
subst 9051 8365 8330 8403 9061
+ 8309 7081
refl 9063
law 9064
subst 9050 8309 8330 9062 9065
subst 8325 8944 8709 9048 9066
subst 8325 8709 8333 8943 9067
subst 8325 8333 8302 8708 9068
subst 8317 7081 17 8323 9069
subst 8307 8309 584 8313 9070
mp 8303 8304 9071
intro 9072
mp 8300 1290 9073
intro 9074
gen 9075
mp 8294 1290 9076
intro 9077
dne 9078
mp 8291 1290 9079
intro 9080
gen 9081
mp 537 8286 9082
intro 9083
dne 9084
mp 551 8280 9085
intro 9086
intro 9087
intro 9088
gen 9089
gen 9090
gen 9091
gen 9092
gen 9093
mp 561 8273 9094
intro 9095
+ 2279 17
* 738 9097
+ 112 9098
= 9099 1
* 1 2303
* 1 1429
* 112 112
* 17 9103
* 1 9104
+ 17 1429
+ 5 9106
+ 9105 9107
+ 9102 9108
+ 9101 9109
+ 64 9110
* 5 9097
+ 9112 112
* 9113 633
+ 9114 17
= 1 9115
= 9115 1
+ 9105 9106
+ 9102 9118
+ 9101 9119
+ 64 9120
+ 9121 5
* 5 2281
* 127 127
* 112 9124
* 5 9125
+ 112 2291
+ 9126 9127
+ 2292 9128
+ 9123 9129
+ 1416 9130
+ 9131 17
= 9132 1
+ 9120 5
+ 64 9134
+ 9130 17
+ 1416 9136
+ 1416 1
= 9137 9138
= 9136 1
+ 9119 5
+ 9101 9141
+ 9129 17
+ 9123 9143
+ 9123 1
= 9144 9145
= 9143 1
+ 9118 5
+ 9102 9148
+ 9128 17
+ 2292 9150
+ 2292 1
= 9151 9152
= 9150 1
+ 9106 5
+ 9105 9155
+ 9127 17
+ 9126 9157
+ 9126 1
= 9158 9159
= 9157 1
+ 5 1429
+ 17 9162
+ 112 25
+ 17 113
= 9164 9165
spec 3349 5 3350
spec 9166 1429 9167
+ 1429 5
+ 17 9169
+ 2291 17
+ 112 9171
= 9172 113
+ 2291 1
+ 1 2291
= 9174 9175
spec 15 1429 1290
spec 9176 5 9177
refl 9170
law 9179
subst 9173 9169 9162 9178 9180
+ 9127 1
+ 112 9174
= 9182 9183
spec 3368 1429 3369
spec 9184 5 9185
subst 9161 9170 9163 9181 9186
subst 9161 9163 9107 9168 9187
refl 9156
law 9189
subst 9160 9155 9107 9188 9190
+ 9128 1
+ 9126 9182
= 9192 9193
* 267 267
* 127 9195
* 17 9196
+ 9197 5
+ 9198 1
+ 9197 8
= 9199 9200
all 9201
spec 23 9105 1290
spec 9202 9106 9203
spec 9194 5 9204
subst 9154 9156 9108 9191 9205
refl 9149
law 9207
subst 9153 9148 9108 9206 9208
+ 9129 1
+ 2292 9192
= 9210 9211
* 17 2295
+ 9213 5
+ 9214 1
+ 9213 8
= 9215 9216
all 9217
spec 23 9102 1290
spec 9218 9118 9219
spec 9212 5 9220
subst 9147 9149 9109 9209 9221
refl 9142
law 9223
subst 9146 9141 9109 9222 9224
+ 9130 1
+ 9123 9210
= 9226 9227
* 17 869
+ 9229 5
+ 9230 1
+ 9229 8
= 9231 9232
all 9233
spec 23 9101 1290
spec 9234 9119 9235
spec 9228 5 9236
subst 9140 9142 9110 9225 9237
refl 9135
law 9239
subst 9139 9134 9110 9238 9240
+ 9131 1
+ 1416 9226
= 9242 9243
+ 9169 1
+ 1429 8
= 9245 9246
all 9247
spec 23 64 1290
spec 9248 9120 9249
spec 9244 5 9250
subst 9133 9135 9111 9241 9251
= 9115 42
= 9114 1
+ 9102 17
+ 64 9255
* 9256 3284
+ 2292 112
+ 1416 9258
* 9259 3341
= 9260 1
+ 64 9101
+ 9262 9119
+ 1416 9123
+ 9264 1
+ 1416 9145
= 9265 9266
spec 9248 9101 9249
spec 9267 9119 9268
* 64 3284
* 9255 3284
+ 9270 9271
* 1416 3341
* 9258 3341
+ 9273 9274
= 9275 1
+ 9262 9271
+ 9264 9274
= 9278 9265
= 9274 1
+ 9102 9105
+ 9281 9106
+ 2292 9126
+ 9283 1
+ 2292 9159
= 9284 9285
spec 9218 9105 9219
spec 9286 9106 9287
* 9102 3284
* 17 3284
+ 9289 9290
* 2292 3341
* 112 3341
+ 9292 9293
= 9294 1
+ 9281 9290
+ 9283 9293
= 9297 9284
= 9293 1
+ 8495 1429
* 112 51
+ 9301 2291
= 9302 9175
spec 53 17 1290
refl 9300
law 9305
subst 9303 8495 17 9304 9306
* 112 304
+ 9301 326
= 9308 9309
* 127 8
+ 1452 2057
= 9311 9312
all 9313
spec 74 17 1290
spec 9314 51 9315
spec 9310 112 9316
subst 9299 9300 9106 9307 9317
refl 9296
law 9319
subst 9298 9290 9106 9318 9320
+ 1 9293
= 9294 9322
= 9292 1
* 9102 51
* 9102 112
+ 9325 9326
* 2292 51
* 2292 127
+ 9328 9329
= 9330 1
+ 9102 9326
+ 2292 9329
= 9333 9152
= 9329 1
* 1429 112
* 1 9336
* 2291 127
* 5 9338
= 9339 59
* 2291 1
* 112 2057
= 9341 9342
all 3232
spec 86 17 1290
spec 9344 112 9345
spec 9343 112 9346
refl 9337
law 9348
subst 9340 9336 9104 9347 9349
* 2292 1
* 5 9341
= 9351 9352
spec 85 1429 3221
spec 9353 112 9354
subst 9335 9337 9105 9350 9355
refl 9332
law 9357
subst 9334 9326 9105 9356 9358
+ 1 9329
= 9330 9360
spec 53 9102 1290
refl 9327
law 9363
subst 9361 9325 9102 9362 9364
subst 9331 9332 9281 9359 9365
* 2292 304
+ 9328 9351
= 9367 9368
* 9213 8
* 9213 5
* 9213 1
+ 9371 9372
= 9370 9373
all 9374
spec 74 9102 1290
spec 9375 51 9376
spec 9369 112 9377
subst 9324 9327 9281 9366 9378
refl 9291
law 9380
subst 9323 9289 9281 9379 9381
subst 9295 9296 9282 9321 9382
* 9258 1
+ 9351 326
= 9384 9385
* 9214 1
+ 9372 59
= 9387 9388
all 9389
spec 80 9102 1290
spec 9390 17 9391
spec 9386 3284 9392
subst 9280 9291 9282 9383 9393
subst 9280 9282 9119 9288 9394
refl 9277
law 9396
subst 9279 9271 9119 9395 9397
+ 1 9274
= 9275 9399
= 9273 1
* 64 51
* 64 112
+ 9402 9403
* 1416 51
* 1416 127
+ 9405 9406
= 9407 1
+ 64 9403
+ 1416 9406
= 9410 9138
* 1416 1
* 5 70
= 9412 9413
spec 85 5 3221
spec 9414 112 9415
refl 9409
law 9417
subst 9411 9403 9101 9416 9418
+ 1 9406
= 9407 9420
spec 53 64 1290
refl 9404
law 9423
subst 9421 9402 64 9422 9424
subst 9408 9409 9262 9419 9425
* 1416 304
+ 9405 9412
= 9427 9428
* 1429 8
* 1429 5
* 1429 1
+ 9431 9432
= 9430 9433
all 9434
spec 74 64 1290
spec 9435 51 9436
spec 9429 112 9437
subst 9401 9404 9262 9426 9438
refl 9272
law 9440
subst 9400 9270 9262 9439 9441
subst 9276 9277 9263 9398 9442
* 9259 1
+ 9412 9384
= 9444 9445
* 9169 1
+ 9432 59
= 9447 9448
all 9449
spec 80 64 1290
spec 9450 9255 9451
spec 9446 3284 9452
subst 9261 9272 9263 9443 9453
subst 9261 9263 9121 9269 9454
* 9256 371
* 9259 633
= 9457 9444
= 633 1
spec 8886 51 8887
= 1 3353
= 3353 1
= 8671 193
add0 112
law 9464
refl 3320
law 9466
subst 9463 3038 112 9465 9467
addS 112 0
law 9469
subst 9462 3320 371 9468 9470
refl 3316
law 9472
subst 9461 3316 371 9471 9473
subst 9459 3316 3284 9460 9474
refl 9456
law 9476
subst 9458 371 3284 9475 9477
* 1 633
= 9114 9479
= 9113 1
+ 64 9102
+ 9482 17
+ 1416 2292
+ 9484 1
+ 1416 9152
= 9485 9486
spec 9248 9102 9249
spec 9487 17 9488
= 9113 3312
= 9112 1
* 1 9162
* 5 25
+ 1416 59
= 9493 9494
spec 73 5 8545
spec 9495 1429 9496
= 9112 59
= 9097 1
= 9097 42
spec 2318 17 2319
refl 517
law 9502
subst 9500 421 1429 9501 9503
subst 9499 9169 9162 9178 9504
refl 520
law 9506
subst 9498 517 9162 9505 9507
subst 9491 9492 9482 9497 9508
refl 521
law 9510
subst 9490 520 9482 9509 9511
subst 9481 9483 9256 9489 9512
refl 522
law 9514
subst 9480 521 9256 9513 9515
subst 9254 9456 9257 9478 9516
subst 9254 9257 9121 9455 9517
refl 523
law 9519
subst 9253 522 9121 9518 9520
subst 9117 9122 9111 9252 9521
subst 9116 523 9111 9522 9520
+ 9105 9162
+ 9102 9524
+ 9101 9525
+ 64 9526
+ 17 9527
+ 17 2291
+ 9126 9529
+ 2292 9530
+ 9123 9531
+ 1416 9532
+ 112 9533
= 9534 1
+ 17 9526
+ 64 9536
+ 112 9532
+ 1416 9538
= 9539 9138
= 9538 1
+ 17 9525
+ 9101 9542
+ 112 9531
+ 9123 9544
= 9545 9145
= 9544 1
+ 17 9524
+ 9102 9548
+ 112 9530
+ 2292 9550
= 9551 9152
= 9550 1
+ 9105 9163
+ 112 9529
+ 9126 9555
= 9556 9159
refl 9554
law 9558
subst 9557 9163 9107 9168 9559
+ 112 9159
+ 9126 113
= 9561 9562
spec 3349 9105 3350
spec 9563 9162 9564
subst 9553 9554 9108 9560 9565
refl 9549
law 9567
subst 9552 9548 9108 9566 9568
+ 112 9152
+ 2292 113
= 9570 9571
spec 3349 9102 3350
spec 9572 9524 9573
subst 9547 9549 9109 9569 9574
refl 9543
law 9576
subst 9546 9542 9109 9575 9577
+ 112 9145
+ 9123 113
= 9579 9580
spec 3349 9101 3350
spec 9581 9525 9582
subst 9541 9543 9110 9578 9583
refl 9537
law 9585
subst 9540 9536 9110 9584 9586
+ 112 9138
+ 1416 113
= 9588 9589
spec 3349 64 3350
spec 9590 9526 9591
subst 9535 9537 9111 9587 9592
= 9099 113
= 9098 1
+ 1 1043
+ 51 9596
* 9597 9162
+ 5 2298
+ 51 9599
* 9600 9529
= 9601 1
+ 9101 9281
+ 64 9603
+ 9162 9604
+ 9123 9283
+ 1416 9606
+ 9529 9607
= 9608 1
+ 9105 1429
+ 9102 9610
+ 9101 9611
+ 64 9612
+ 5 9613
+ 9126 2291
+ 2292 9615
+ 9123 9616
+ 1416 9617
+ 17 9618
= 9619 1
+ 5 9612
+ 64 9621
+ 17 9617
+ 1416 9623
= 9624 9138
= 9623 1
+ 5 9611
+ 9101 9627
+ 17 9616
+ 9123 9629
= 9630 9145
= 9629 1
+ 5 9610
+ 9102 9633
+ 17 9615
+ 2292 9635
= 9636 9152
+ 17 9159
+ 9126 25
= 9638 9639
spec 8740 9105 8741
spec 9640 1429 9641
refl 9634
law 9643
subst 9637 9633 9524 9642 9644
+ 17 9152
+ 2292 25
= 9646 9647
spec 8740 9102 8741
spec 9648 9610 9649
subst 9632 9634 9525 9645 9650
refl 9628
law 9652
subst 9631 9627 9525 9651 9653
+ 17 9145
+ 9123 25
= 9655 9656
spec 8740 9101 8741
spec 9657 9611 9658
subst 9626 9628 9526 9654 9659
refl 9622
law 9661
subst 9625 9621 9526 9660 9662
+ 17 9138
+ 1416 25
= 9664 9665
spec 8740 64 8741
spec 9666 9612 9667
subst 9620 9622 9527 9663 9668
+ 1429 9604
+ 5 9670
+ 2291 9607
+ 17 9672
= 9673 25
= 9672 1
+ 1429 9603
+ 64 9676
+ 2291 9606
+ 1416 9678
= 9679 9138
= 9678 1
+ 1429 9281
+ 9101 9682
+ 2291 9283
+ 9123 9684
= 9685 9145
= 9684 1
+ 1429 9105
+ 9102 9688
+ 2291 9126
+ 2292 9690
= 9691 9152
spec 9176 9105 9177
refl 9689
law 9694
subst 9692 9688 9610 9693 9695
+ 2291 9152
+ 2292 9174
= 9697 9698
+ 2295 8
+ 2295 1
+ 5 9701
= 9700 9702
all 9703
spec 34 1429 1290
spec 9704 9102 9705
spec 9699 9105 9706
subst 9687 9689 9611 9696 9707
refl 9683
law 9709
subst 9686 9682 9611 9708 9710
+ 2291 9145
+ 9123 9174
= 9712 9713
spec 9704 9101 9705
spec 9714 9281 9715
subst 9681 9683 9612 9711 9716
refl 9677
law 9718
subst 9680 9676 9612 9717 9719
+ 2291 9138
+ 1416 9174
= 9721 9722
spec 9704 64 9705
spec 9723 9603 9724
subst 9675 9677 9613 9720 9725
refl 9671
law 9727
subst 9674 9670 9613 9726 9728
+ 9529 1
+ 17 9174
= 9730 9731
spec 8399 1429 8400
spec 9732 9604 9733
subst 9609 9671 9614 9729 9734
subst 9609 9614 9527 9669 9735
* 51 9162
* 9596 9162
+ 9737 9738
* 51 9529
* 9599 9529
+ 9740 9741
= 9742 1
+ 9162 9738
+ 9529 9741
= 9745 9730
= 9741 1
+ 9101 9105
+ 9482 9748
+ 9123 9126
+ 9484 9750
= 9751 1
+ 9102 9748
+ 64 9753
+ 2292 9750
+ 1416 9755
= 9756 9138
+ 2292 9145
+ 9123 9152
= 9758 9759
+ 9213 1
+ 5 9761
= 9216 9762
all 9763
spec 34 9102 1290
spec 9764 9101 9765
spec 9760 9105 9766
refl 9754
law 9768
subst 9757 9753 9603 9767 9769
spec 9487 9748 9488
subst 9752 9754 9604 9770 9771
* 1043 9162
+ 9492 9773
* 5 9529
* 2298 9529
+ 9775 9776
= 9777 1
+ 9482 9773
+ 9484 9776
= 9780 9485
= 9776 1
* 1043 5
* 1043 1429
+ 9783 9784
* 2298 17
* 2298 2291
+ 9786 9787
= 9788 1
+ 9101 9784
+ 9123 9787
= 9791 9145
= 9787 1
* 112 1429
* 1 9794
* 127 2291
* 5 9796
= 9797 59
= 9796 1
* 421 112
* 2279 127
= 9801 2317
refl 9800
law 9803
subst 9802 421 1429 9501 9804
= 1 9801
* 2279 1
* 127 326
= 9807 9808
spec 2331 17 2332
spec 9809 112 9810
subst 9806 9800 9794 9811 9804
subst 9799 9800 9336 9805 9812
subst 9799 9336 9104 9347 9813
refl 9795
law 9815
subst 9798 9794 9104 9814 9816
spec 3220 1429 3222
subst 9793 9795 9105 9817 9818
refl 9790
law 9820
subst 9792 9784 9105 9819 9821
+ 1 9787
= 9788 9823
= 9786 1
* 1 148
* 5 146
= 9827 59
refl 9826
law 9829
subst 9828 148 2303 2320 9830
spec 3220 5 3222
subst 9825 9826 9101 9831 9832
refl 9785
law 9834
subst 9824 9783 9101 9833 9835
subst 9789 9790 9748 9822 9836
* 2298 25
+ 9786 3218
= 9838 9839
* 2300 8
* 2300 5
* 2300 1
+ 9842 9843
= 9841 9844
all 9845
spec 74 1043 1290
spec 9846 5 9847
spec 9840 1429 9848
subst 9782 9785 9748 9837 9849
refl 9779
law 9851
subst 9781 9773 9748 9850 9852
+ 1 9776
= 9777 9854
refl 9774
law 9856
subst 9855 9492 9482 9497 9857
subst 9778 9779 9749 9853 9858
* 9599 1
+ 59 3218
= 9860 9861
spec 79 1043 8571
spec 9862 9162 9863
subst 9747 9774 9749 9859 9864
subst 9747 9749 9604 9772 9865
refl 9744
law 9867
subst 9746 9738 9604 9866 9868
+ 1 9741
= 9742 9870
= 9740 1
* 51 1429
+ 233 9873
* 51 2291
+ 4090 9875
= 9876 1
+ 5 9873
+ 17 9875
= 9879 25
spec 56 1429 1290
refl 9878
law 9882
subst 9880 9873 1429 9881 9883
+ 1 9875
= 9876 9885
spec 56 5 1290
refl 9874
law 9888
subst 9886 233 5 9887 9889
subst 9877 9878 9162 9884 9890
* 51 25
+ 4090 55
= 9892 9893
* 51 8
+ 233 55
= 9895 9896
all 9897
spec 74 51 1290
spec 9898 5 9899
spec 9894 1429 9900
subst 9872 9874 9162 9891 9901
refl 9739
law 9903
subst 9871 9737 9162 9902 9904
subst 9743 9744 9605 9869 9905
* 9600 1
+ 55 9860
= 9907 9908
spec 8660 9596 8661
spec 9909 9162 9910
subst 9602 9739 9605 9906 9911
subst 9602 9605 9527 9736 9912
* 9597 517
* 9600 9097
= 9915 9907
refl 9914
law 9917
subst 9916 517 9162 9505 9918
* 1 9097
= 9098 9920
= 738 1
+ 9596 51
+ 9599 51
= 9924 1
+ 51 1043
+ 1 9926
+ 5 304
+ 51 8
= 9928 9929
spec 34 1 1290
spec 33 51 9931
spec 9930 1043 9932
+ 1043 51
+ 1 9934
+ 2298 51
+ 5 9936
= 9937 8
+ 2298 1
+ 1 2298
= 9939 9940
spec 15 1043 1290
spec 9941 51 9942
refl 9935
law 9944
subst 9938 9934 9926 9943 9945
+ 9599 1
+ 5 9939
= 9947 9948
spec 22 1043 8441
spec 9949 51 9950
subst 9925 9935 9927 9946 9951
subst 9925 9927 9597 9933 9952
s 9596
= 1 9924
+ 9596 0
s 9956
+ 9599 0
s 9958
= 9959 193
add0 9596
law 9961
refl 9957
law 9963
subst 9960 9956 9596 9962 9964
addS 9596 0
law 9966
subst 9925 9957 9954 9965 9967
refl 9923
law 9969
subst 9955 9923 9954 9968 9970
= 738 193
= 640 1
* 3284 1
* 3341 5
= 9975 1
+ 55 326
+ 233 1452
= 9978 1
+ 1 326
+ 5 1452
= 9981 8
refl 9980
law 9983
subst 9982 326 1043 3225 9984
+ 1 1452
= 9978 9986
refl 9977
law 9988
subst 9987 55 1 9032 9989
subst 9979 9980 9596 9985 9990
* 3341 1
+ 55 2057
= 9992 9993
spec 8660 112 8661
spec 9994 1 9995
subst 9976 9977 9596 9991 9996
= 640 64
refl 376
law 9999
subst 9998 371 3284 9475 10000
subst 9973 9974 9596 9997 10001
refl 516
law 10003
subst 9972 376 9596 10002 10004
subst 9922 9954 9923 9971 10005
subst 9922 9923 9597 9953 10006
refl 518
law 10008
subst 9921 516 9597 10007 10009
subst 9595 9914 9598 9919 10010
subst 9595 9598 9527 9913 10011
refl 519
law 10013
subst 9594 518 9527 10012 10014
subst 9100 9528 9111 9593 10015
subst 9100 9111 523 9523 10016
gen 10017
gen 10018
gen 10019
gen 10020
mp 528 9096 10021
intro 10022
imp 495 7850
all 10024
imp 10025 89
all 10026
imp 10027 89
imp 204 10028
all 10029
spec 10029 1 1290
spec 92 1 1290
mp 92 10031 10032
intro 10033
imp 375 7850
all 10035
imp 10036 89
all 10037
imp 10038 89
imp 451 10039
imp 10029 10040
all 10041
= 7 0
imp 10043 89
all 10044
imp 10045 89
imp 10046 506
all 10047
imp 10048 89
all 10049
imp 10050 89
imp 97 10051
ind 10029
* 6 112
s 10054
* 10055 1
* 253 0
s 10057
= 10056 10058
imp 10059 89
all 10060
imp 10061 89
imp 10046 10062
all 10063
spec 10049 0 1290
spec 181 1 1290
imp 97 186
imp 251 10067
= 737 17
imp 10069 89
all 10070
imp 10071 89
imp 108 4201
imp 10072 10073
all 10074
spec 125 193 1290
spec 10075 0 10076
spec 10068 1 10077
mp 10046 10078 1290
spec 97 1 1290
mp 97 10079 10080
mp 180 10066 10081
intro 10082
dne 10083
intro 10084
gen 10085
mp 10064 10065 10086
intro 10087
intro 10088
mp 10052 10053 10089
spec 7040 5 7041
mp 102 10091 7043
mp 451 10092 1290
mp 204 1290 10093
= 7 633
imp 10095 89
all 10096
imp 10097 89
* 6517 17
s 10099
= 7860 10100
imp 10101 89
all 10102
imp 10103 89
imp 10098 10104
all 10105
imp 10106 89
all 10107
imp 10108 89
* 456 5
= 10110 8068
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
= 113 112
imp 10117 89
all 10118
imp 10119 89
* 586 5
= 10121 8079
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 7841 10128
imp 8007 10129
imp 6515 10130
imp 6512 10131
imp 6066 6565
imp 317 10133
all 10134
* 757 5
s 8104
= 10136 10137
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 451 10144
imp 6646 10145
imp 10135 10146
imp 6561 10147
all 10148
= 304 591
imp 10150 89
all 10151
imp 10152 89
= 59 762
imp 10154 89
all 10155
imp 10156 89
imp 436 10157
imp 317 10158
all 10159
* 790 5
* 5763 1
s 10162
= 10161 10163
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 451 10170
imp 447 10171
imp 10160 10172
imp 10153 10173
all 10174
all 10175
spec 472 112 1290
spec 10176 17 10177
spec 10149 17 10178
spec 10132 5 10179
mp 432 10180 1290
mp 443 10181 1290
spec 92 17 1290
mp 10120 10182 10183
mp 812 10184 1290
= 7 635
imp 10186 89
all 10187
imp 10188 89
* 8209 17
s 10190
= 8241 10191
imp 10192 89
all 10193
imp 10194 89
imp 10189 10195
all 10196
imp 10197 89
all 10198
imp 10199 89
= 7 861
imp 10201 89
all 10202
imp 10203 89
* 6790 1
* 6821 17
s 10206
= 10205 10207
imp 10208 89
all 10209
imp 10210 89
imp 10204 10211
all 10212
imp 10213 89
all 10214
imp 10215 89
* 127 10191
+ 10217 17
* 8209 10218
s 10219
= 8241 10220
imp 10221 89
all 10222
imp 10223 89
imp 10189 10224
all 10225
* 17 8068
+ 10227 1
spec 10214 10228 1290
* 790 1
= 10230 5
imp 10231 89
all 10232
imp 10233 89
s 8318
* 7909 10235
* 112 10235
+ 10237 5
* 6517 10238
s 10239
= 1 10220
* 8209 1
s 10242
* 127 10243
+ 10244 1
* 8209 10245
s 10246
* 8211 10243
= 10247 10248
* 6821 1
s 10250
* 5 10251
+ 10252 1
* 6821 10253
s 10254
* 6821 5
s 10256
* 10257 10251
= 10255 10258
all 10259
spec 483 6517 1290
spec 10260 112 10261
spec 10249 5 10262
refl 10240
law 10264
subst 10241 10240 10236 10263 10265
= 1 127
imp 10267 89
* 8211 10191
= 8241 10269
imp 10270 89
all 10271
imp 10272 89
* 6821 267
s 10274
= 10230 10275
imp 10276 89
all 10277
imp 10278 89
* 10275 5
= 10230 10280
imp 10281 89
all 10282
imp 10283 89
imp 10279 10284
= 8161 17
imp 10286 89
all 10287
imp 10288 89
= 8161 69
imp 10290 89
all 10291
imp 10292 89
imp 10289 10293
all 10294
* 193 584
s 10296
spec 337 10297 1290
spec 10295 7909 10298
spec 10285 10235 10299
= 7 267
imp 10301 89
all 10302
imp 10303 89
= 10205 10275
imp 10305 89
all 10306
imp 10307 89
imp 8238 10308
spec 10309 1 1290
spec 209 127 7793
spec 340 1 1290
spec 339 127 10312
mp 10189 10313 1290
mp 5914 10311 10314
mp 10268 10315 1290
mp 10304 10310 10316
mp 8245 10300 10317
mp 10273 1290 10318
intro 10319
* 6821 112
s 10321
* 10275 10322
= 10205 10323
imp 10324 89
all 10325
imp 10326 89
subst 2983 1 127 1290 3003
* 861 762
s 10329
* 10330 1
= 10331 5
imp 10332 89
all 10333
imp 10334 89
* 10235 7909
= 1 10269
* 8211 1
* 1 8211
= 10338 10339
spec 66 7909 1290
spec 10340 10235 10341
refl 10236
law 10343
subst 10337 10236 10336 10342 10344
* 5733 1
= 10346 10191
imp 10347 89
all 10348
imp 10349 89
= 10331 10322
imp 10351 89
all 10352
imp 10353 89
* 10322 5
= 10331 10355
imp 10356 89
all 10357
imp 10358 89
imp 10354 10359
* 1258 795
s 10361
* 10362 1
= 10363 17
imp 10364 89
all 10365
imp 10366 89
= 10363 69
imp 10368 89
all 10369
imp 10370 89
imp 10367 10371
all 10372
spec 337 5704 1290
spec 10373 10235 10374
spec 10360 7909 10375
* 5704 17
= 10377 10235
spec 10348 17 1290
mp 10378 10379 1290
intro 10380
mp 10350 10376 10381
subst 10335 10336 10236 10345 10382
subst 10327 127 1 10328 10383
mp 10273 1290 10384
intro 10385
mp 10268 10320 10386
intro 10387
dne 10388
subst 10234 10236 10240 10266 10389
intro 10390
gen 10391
mp 10226 10229 10392
intro 10393
mp 10216 1290 10394
intro 10395
gen 10396
mp 10113 1290 10397
intro 10398
dne 10399
mp 10200 1290 10400
intro 10401
gen 10402
mp 10116 10185 10403
intro 10404
dne 10405
mp 10109 1290 10406
intro 10407
gen 10408
mp 10027 10094 10409
intro 10410
dne 10411
intro 10412
intro 10413
gen 10414
mp 10042 10090 10415
mp 10030 10034 10416
intro 10417
intro 10418
gen 10419
gen 10420
mp 515 10023 10421
intro 10422
s 148
* 17 10424
+ 10425 5
* 112 10426
s 10427
= 10428 1
* 17 17
* 5 10430
* 1 10431
+ 2225 1416
+ 10432 10433
+ 51 10434
s 421
* 10436 10424
= 1 10437
= 10437 1
+ 51 1416
+ 51 2225
* 10440 10441
+ 51 1429
+ 51 2303
* 10443 10444
= 10445 1
+ 10432 1416
+ 10441 10447
* 5 9104
+ 10449 1429
+ 10444 10450
= 10451 1
+ 2225 10447
+ 51 10453
+ 2303 10450
+ 51 10455
= 10456 304
+ 10449 1
+ 2303 10458
+ 2303 1
+ 10449 10460
= 10459 10461
+ 2281 8
+ 2281 1
+ 5 10464
= 10463 10465
all 10466
spec 34 2225 1290
spec 10467 10432 10468
spec 10462 1416 10469
refl 10454
law 10471
subst 10457 10453 10434 10470 10472
+ 10444 1
+ 51 10460
= 10474 10475
+ 8656 1
= 10477 9929
all 10478
spec 23 51 1290
spec 10479 2225 10480
spec 10476 10447 10481
subst 10452 10454 10435 10473 10482
* 51 10441
* 1416 10441
+ 10484 10485
* 51 10444
* 1429 10444
+ 10487 10488
= 10489 1
+ 10441 10485
+ 10444 10488
= 10492 10474
= 10488 1
+ 1416 10432
+ 1429 1
+ 1 1429
= 10496 10497
spec 15 1416 1290
spec 10498 10432 10499
* 1416 2225
+ 9405 10501
* 1429 51
* 1429 2303
+ 10503 10504
= 10505 1
+ 1416 10501
+ 1429 10504
= 10508 10496
= 10504 1
* 1 10430
* 5 10511
* 5 9103
* 17 10513
= 10514 1
* 64 10430
spec 9414 10430 9415
* 59 10430
* 69 9103
* 1 9103
= 10519 10520
= 70 2225
spec 66 5 1290
spec 10522 1 10523
refl 10518
law 10525
subst 10521 59 64 10524 10526
= 1 10519
spec 2311 1 2312
spec 84 10430 10529
subst 10528 10518 10512 10530 10526
subst 10515 10518 10516 10527 10531
subst 10515 10516 10432 10517 10532
* 17 2225
* 5 10534
* 112 2303
* 17 10536
= 10537 70
= 10536 1
* 2225 17
* 2303 1
* 5 326
= 10541 10542
spec 85 17 3221
spec 10543 17 10544
* 70 17
* 148 112
= 10547 1043
= 326 1043
spec 66 17 1290
spec 10549 1 10550
refl 10546
law 10552
subst 10548 70 2225 10551 10553
= 1 10547
spec 9344 1 9345
spec 2310 17 10556
subst 10555 10546 10534 10557 10553
subst 10539 10546 10540 10554 10558
subst 10539 10540 10511 10545 10559
refl 10535
law 10561
subst 10538 10534 10511 10560 10562
* 17 326
= 9432 10564
spec 2311 17 2312
spec 10565 2225 10566
subst 10510 10535 10512 10563 10567
subst 10510 10512 10432 10533 10568
refl 10507
law 10570
subst 10509 10501 10432 10569 10571
+ 1 10504
= 10505 10573
spec 53 1416 1290
refl 10502
law 10576
subst 10574 9405 1416 10575 10577
subst 10506 10507 10495 10572 10578
* 1429 304
+ 10503 9432
= 10580 10581
* 2291 8
+ 2294 9341
= 10583 10584
all 10585
spec 74 1416 1290
spec 10586 51 10587
spec 10582 2225 10588
subst 10494 10502 10495 10579 10589
subst 10494 10495 10447 10500 10590
refl 10491
law 10592
subst 10493 10485 10447 10591 10593
+ 1 10488
= 10489 10595
= 10487 1
* 51 51
* 51 2225
+ 10598 10599
* 51 2303
+ 10598 10601
= 10602 1
+ 51 10599
+ 51 10601
= 10605 304
spec 56 2225 1290
refl 10604
law 10608
subst 10606 10599 2225 10607 10609
+ 1 10601
= 10602 10611
spec 56 51 1290
refl 10600
law 10614
subst 10612 10598 51 10613 10615
subst 10603 10604 10441 10610 10616
* 51 304
+ 10598 55
= 10618 10619
spec 9898 51 9899
spec 10620 2225 10621
subst 10597 10600 10441 10617 10622
refl 10486
law 10624
subst 10596 10484 10441 10623 10625
subst 10490 10491 10448 10594 10626
* 10443 1
+ 55 9432
= 10628 10629
spec 8660 1416 8661
spec 10630 10441 10631
subst 10446 10486 10448 10627 10632
subst 10446 10448 10435 10483 10633
* 10440 474
* 10443 10424
= 10636 10628
= 10424 1
+ 2225 51
+ 1 2303
= 10460 10640
spec 15 2225 1290
spec 10641 51 10642
s 2225
+ 2303 51
= 1 10645
= 10645 1
+ 2225 0
s 10648
+ 2303 0
s 10650
= 10651 193
add0 2225
law 10653
refl 10649
law 10655
subst 10652 10648 2225 10654 10656
addS 2225 0
law 10658
subst 10647 10649 10644 10657 10659
refl 10639
law 10661
subst 10646 10639 10644 10660 10662
= 10424 193
refl 474
law 10665
subst 10664 70 2225 10551 10666
subst 10638 10644 10639 10663 10667
subst 10638 10639 10441 10643 10668
refl 10635
law 10670
subst 10637 474 10441 10669 10671
* 1 10424
= 10437 10673
= 10436 1
+ 1416 51
spec 10498 51 10499
s 1416
+ 1429 51
= 1 10679
= 10679 1
+ 1416 0
s 10682
+ 1429 0
s 10684
= 10685 193
add0 1416
law 10687
refl 10683
law 10689
subst 10686 10682 1416 10688 10690
addS 1416 0
law 10692
subst 10681 10683 10678 10691 10693
refl 10676
law 10695
subst 10680 10676 10678 10694 10696
= 10436 193
spec 10549 5 10550
refl 479
law 10700
subst 10698 69 1416 10699 10701
subst 10675 10678 10676 10697 10702
subst 10675 10676 10440 10677 10703
refl 480
law 10705
subst 10674 479 10440 10704 10706
subst 10439 10635 10442 10672 10707
subst 10439 10442 10435 10634 10708
subst 10438 480 10435 10709 10706
+ 10434 51
+ 2303 1429
+ 10449 10712
+ 10713 51
= 10714 1
+ 51 10433
+ 10432 10716
+ 10449 304
+ 51 10458
= 10718 10719
* 17 9125
+ 10721 8
+ 10721 1
+ 5 10723
= 10722 10724
all 10725
spec 34 10432 1290
spec 10726 51 10727
spec 10720 10433 10728
+ 10433 51
+ 10432 10730
+ 10712 51
+ 10449 10732
= 10733 10458
= 10732 1
+ 2225 10440
+ 2303 304
= 10737 10475
spec 10467 51 10468
spec 10738 1416 10739
+ 2225 10676
+ 2303 10679
= 10742 10460
refl 10741
law 10744
subst 10743 10676 10440 10677 10745
+ 10712 1
+ 2303 10496
= 10747 10748
+ 2281 5
+ 10750 1
= 10751 10463
all 10752
spec 23 2225 1290
spec 10753 1416 10754
spec 10749 51 10755
subst 10735 10741 10736 10746 10756
subst 10735 10736 10716 10740 10757
refl 10731
law 10759
subst 10734 10730 10716 10758 10760
+ 10713 1
+ 10449 10747
= 10762 10763
+ 10721 5
+ 10765 1
= 10766 10722
all 10767
spec 23 10432 1290
spec 10768 10433 10769
spec 10764 51 10770
subst 10715 10731 10717 10761 10771
subst 10715 10717 10435 10729 10772
s 10434
= 1 10714
+ 10434 0
s 10776
+ 10713 0
s 10778
= 10779 193
add0 10434
law 10781
refl 10777
law 10783
subst 10780 10776 10434 10782 10784
addS 10434 0
law 10786
subst 10715 10777 10774 10785 10787
refl 10711
law 10789
subst 10775 10711 10774 10788 10790
= 10428 193
= 10427 1
* 1 1416
+ 10794 5
+ 1 10795
* 17 10796
* 5 1429
+ 10798 17
+ 5 10799
* 112 10800
= 10801 1
* 17 10795
+ 70 10803
* 112 10799
+ 148 10805
= 10806 1
+ 2225 10803
+ 2303 10805
= 10809 10460
= 10805 1
* 17 10794
+ 10812 69
* 112 10798
+ 10814 421
= 10815 1
+ 10432 69
+ 10449 421
= 10818 10458
refl 10817
law 10820
subst 10819 69 1416 10699 10821
+ 1 421
= 10815 10823
= 10814 1
* 17 1416
* 1 10826
* 5 9794
= 10828 59
= 9794 1
* 1416 17
spec 10565 17 10566
* 69 17
= 9800 1043
refl 10833
law 10835
subst 10834 69 1416 10699 10836
= 1 9800
* 112 70
= 1220 10839
spec 9344 5 9345
spec 10840 17 10841
subst 10838 10833 10826 10842 10836
subst 10830 10833 10831 10837 10843
subst 10830 10831 10431 10832 10844
refl 10827
law 10846
subst 10829 10826 10431 10845 10847
* 2225 1416
spec 10543 1416 10544
* 70 1416
* 148 1429
= 10852 9102
refl 10851
law 10854
subst 10853 70 2225 10551 10855
= 1 10852
spec 2310 1416 10556
subst 10857 10851 10812 10858 10855
subst 10825 10851 10849 10856 10859
subst 10825 10849 10827 10850 10860
subst 10825 10827 10432 10848 10861
refl 10813
law 10863
subst 10824 10812 10432 10862 10864
subst 10816 10817 10447 10822 10865
+ 10798 1
* 112 10867
+ 10814 326
= 10868 10869
spec 9314 10794 9315
spec 10870 5 10871
subst 10811 10813 10447 10866 10872
refl 10808
law 10874
subst 10810 10803 10447 10873 10875
+ 1 10805
= 10806 10877
refl 10804
law 10879
subst 10878 70 2225 10551 10880
subst 10807 10808 10453 10876 10881
spec 9314 1 9315
spec 8508 10795 10883
subst 10802 10804 10453 10882 10884
subst 10802 10453 10434 10470 10885
= 10427 326
= 10426 1
+ 10795 1
+ 10799 5
= 10890 1
+ 10794 13
+ 10798 8
+ 5 10867
= 10893 10894
* 17 2291
+ 10896 8
+ 10896 1
+ 5 10898
= 10897 10899
all 10900
spec 34 10794 1290
spec 10901 1 10902
spec 10895 5 10903
+ 10794 8
+ 10798 18
= 10906 10867
refl 10905
law 10908
subst 10907 8 13 8698 10909
+ 10799 1
+ 10798 25
= 10911 10912
+ 10896 5
+ 10914 1
= 10915 10897
all 10916
spec 23 10794 1290
spec 10917 5 10918
spec 10913 1 10919
subst 10891 10905 10892 10910 10920
subst 10891 10892 10796 10904 10921
= 10426 13
= 10425 1
* 5 10441
* 17 10444
= 10926 1
+ 5 10794
spec 7819 10794 7820
* 5 2225
+ 8492 10930
* 17 2303
+ 8495 10932
= 10933 1
+ 5 10930
+ 17 10932
= 10936 25
= 10932 1
* 64 17
spec 9414 17 9415
* 59 17
* 69 112
= 10942 1043
refl 10941
law 10944
subst 10943 59 64 10524 10945
= 1 10942
spec 84 17 10529
subst 10947 10941 10930 10948 10945
subst 10938 10941 10939 10946 10949
subst 10938 10939 10794 10940 10950
refl 10935
law 10952
subst 10937 10930 10794 10951 10953
+ 1 10932
= 10933 10955
refl 10931
law 10957
subst 10956 8492 5 3005 10958
subst 10934 10935 10928 10954 10959
spec 8524 2225 8525
subst 10927 10931 10928 10960 10961
subst 10927 10928 10795 10929 10962
= 10425 70
refl 475
law 10965
subst 10964 474 10441 10669 10966
subst 10924 10925 10795 10963 10967
refl 476
law 10969
subst 10923 475 10795 10968 10970
subst 10888 10889 10796 10922 10971
refl 477
law 10973
subst 10887 476 10796 10972 10974
subst 10793 10797 10434 10886 10975
refl 478
law 10977
subst 10792 477 10434 10976 10978
subst 10429 10774 10711 10791 10979
subst 10429 10711 10435 10773 10980
subst 10429 10435 480 10710 10981
gen 10982
gen 10983
gen 10984
mp 484 10423 10985
intro 10986
* 5080 5
* 5704 1
s 10989
= 10988 10990
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
= 58 267
imp 10998 89
all 10999
spec 6514 193 1290
spec 308 1 1290
mp 308 11001 11002
= 113 127
imp 11004 89
all 11005
imp 11006 89
imp 707 186
imp 6365 11008
spec 10075 17 10076
spec 11009 112 11010
+ 193 5
= 11012 17
spec 493 5 1290
+ 6 17
= 11015 1
+ 51 13
+ 168 5
= 1 11018
= 11018 1
+ 3282 5
= 11021 1
+ 51 18
= 11023 304
refl 9929
law 11025
subst 11024 8 13 8698 11026
+ 3282 1
+ 51 25
= 11028 11029
spec 10479 5 10480
spec 11030 1 11031
subst 11022 9929 11017 11027 11032
= 11018 13
= 168 1
+ 5 51
spec 7819 51 7820
= 1 3311
= 3311 1
+ 5 0
s 11040
= 3319 193
add0 5
law 11043
refl 11041
law 11045
subst 11042 11040 5 11044 11046
addS 5 0
law 11048
subst 11039 11041 6 11047 11049
refl 11036
law 11051
subst 11038 11036 6 11050 11052
subst 11035 11036 8656 11037 11053
refl 7
law 11055
subst 11034 6 8656 11054 11056
subst 11020 10477 11017 11033 11057
subst 11019 7 11017 11058 11056
+ 304 5
spec 10479 1 10480
spec 10478 5 11061
= 11015 42
= 6 1
+ 1 51
spec 15 1 1290
spec 14 51 11066
= 1 11036
= 11036 1
+ 1 0
s 11070
= 11041 193
add0 1
law 11073
refl 11071
law 11075
subst 11072 11070 1 11074 11076
addS 1 0
law 11078
subst 11069 11071 193 11077 11079
refl 11065
law 11081
subst 11068 11065 193 11080 11082
subst 11064 11065 304 11067 11083
refl 11012
law 11085
subst 11063 193 304 11084 11086
subst 11016 11060 11017 11062 11087
subst 11016 11017 7 11059 11088
subst 11016 7 17 1290 11089
mp 11013 11014 11090
intro 11091
mp 495 11011 11092
mp 11007 11093 1290
mp 7841 11003 11094
* 6668 5
s 10346
= 11096 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
* 5080 1
* 5079 5079
* 5079 11106
s 11107
= 11105 11108
imp 11109 89
all 11110
= 304 5079
imp 11112 89
all 11113
imp 11114 89
spec 419 452 1290
= 304 640
imp 11117 89
all 11118
imp 11119 89
imp 317 11120
imp 8015 11121
spec 324 168 1290
spec 11122 267 11123
mp 8011 11124 8046
mp 6561 11125 1290
mp 11115 11116 11126
* 635 762
s 11128
* 11129 5
s 10331
= 11130 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
* 633 17
* 633 6667
* 11139 11140
+ 11141 5
* 6668 11142
= 11143 11097
imp 11144 89
all 11145
imp 11146 89
* 371 5079
* 2556 11148
+ 11149 1
spec 11136 11150 1290
* 5080 11150
* 5704 11149
s 11153
= 11152 11154
spec 11145 11149 1290
= 11143 1
* 5080 11149
+ 11158 11105
* 6668 11141
+ 11160 11096
= 11161 1
+ 11158 11108
* 6667 6667
* 6667 11164
s 11165
+ 11160 11166
= 11167 1
* 585 11149
s 11169
+ 11158 11170
* 5642 11141
s 11172
+ 11160 11173
= 11174 1
+ 5080 585
* 11176 11149
s 11177
+ 6668 5642
* 11179 11141
s 11180
* 1 11141
s 11182
= 11181 11183
= 1 5733
= 5733 1
+ 371 168
* 11187 584
s 11188
+ 633 371
* 11190 591
s 11191
= 11192 1
+ 5079 585
s 11194
= 1 11179
+ 6668 1
+ 6667 1
s 11198
= 11197 11199
spec 11 5079 1290
spec 11200 585 11201
refl 11176
law 11203
subst 11196 11176 11195 11202 11204
= 11192 193
* 11190 1
+ 643 376
= 11207 11208
+ 635 5
* 11210 1
+ 7269 59
= 11211 11212
all 11213
spec 80 371 1290
spec 11214 168 11215
spec 11209 584 11216
refl 11189
law 11218
subst 11206 11188 11194 11217 11219
subst 11193 11195 11176 11205 11220
s 3114
= 5733 11222
+ 371 17
s 11224
= 1 11190
addS 371 17
law 11227
refl 11187
law 11229
subst 11226 11187 11225 11228 11230
= 635 193
+ 633 112
= 1 11233
refl 11224
law 11235
subst 11234 11224 127 1290 11236
refl 633
law 11238
subst 11232 127 11224 11237 11239
subst 8667 11225 11187 11231 11240
refl 5704
law 11242
subst 11223 633 11187 11241 11243
subst 11186 11189 11176 11221 11244
subst 11185 5704 11176 11245 11243
refl 11178
law 11247
subst 11184 11176 5704 11246 11248
+ 11158 11169
s 11250
+ 11160 11172
s 11252
= 11253 193
= 1 11180
* 11179 1
* 6668 1
* 5642 1
+ 11257 11258
= 11256 11259
+ 11129 5
* 11261 1
* 11129 1
+ 11263 59
= 11262 11264
all 11265
spec 80 5080 1290
spec 11266 585 11267
spec 11260 11149 11268
refl 11177
law 11270
subst 11255 11177 11250 11269 11271
refl 11251
law 11273
subst 11254 11250 11177 11272 11274
addS 11158 11169
law 11276
subst 11175 11251 11178 11275 11277
subst 11175 11178 11154 11249 11278
+ 11160 193
= 11167 11280
= 1 11172
= 11172 1
* 168 2556
* 584 11148
* 11284 11285
* 591 11140
* 1 11287
= 11288 11165
* 371 11139
= 1 11290
= 11290 1
* 168 5
* 371 11293
* 371 17
* 633 11295
= 11296 643
refl 11294
law 11298
subst 11297 11293 584 1290 11299
+ 10798 2303
+ 1416 11301
+ 5 11302
= 1 11296
= 11296 1
+ 5 1416
* 3284 11306
* 3341 9106
= 11308 1
+ 11306 11301
+ 9106 1
+ 17 10496
= 11311 11312
spec 8399 1416 8400
spec 11313 11301 11314
* 51 11306
* 112 11306
+ 11316 11317
* 51 9106
* 127 9106
+ 11319 11320
= 11321 1
+ 11306 11317
+ 9106 11320
= 11324 11311
= 11320 1
+ 2303 10798
+ 1 2281
= 10464 11328
spec 15 2303 1290
spec 11329 10798 11330
* 112 1416
+ 148 11332
* 127 1429
+ 146 11334
= 11335 1
+ 2303 11332
+ 2281 11334
= 11338 10464
= 11334 1
* 5 421
* 17 2279
= 11342 70
refl 11341
law 11344
subst 11343 421 1429 9501 11345
* 2303 17
spec 2307 17 2313
* 148 17
* 146 112
= 11350 1043
refl 11349
law 11352
subst 11351 148 2303 2320 11353
= 1 11350
spec 2326 17 2333
subst 11355 11349 11332 11356 11353
subst 11340 11349 11347 11354 11357
subst 11340 11347 11341 11348 11358
subst 11340 11341 10798 11346 11359
refl 11337
law 11361
subst 11339 11332 10798 11360 11362
+ 1 11334
= 11335 11364
refl 11333
law 11366
subst 11365 148 2303 2320 11367
subst 11336 11337 11327 11363 11368
* 127 25
+ 146 2057
= 11370 11371
* 267 8
+ 2327 2285
= 11373 11374
all 11375
spec 74 112 1290
spec 11376 5 11377
spec 11372 1416 11378
subst 11326 11333 11327 11369 11379
subst 11326 11327 11301 11331 11380
refl 11323
law 11382
subst 11325 11317 11301 11381 11383
+ 1 11320
= 11321 11385
= 11319 1
* 51 1416
+ 233 11388
+ 4090 9873
= 11390 1
+ 5 11388
+ 17 9873
= 11393 25
spec 56 1416 1290
refl 11392
law 11396
subst 11394 11388 1416 11395 11397
+ 1 9873
= 11390 11399
refl 11389
law 11401
subst 11400 233 5 9887 11402
subst 11391 11392 11306 11398 11403
spec 9894 1416 9900
subst 11387 11389 11306 11404 11405
refl 11318
law 11407
subst 11386 11316 11306 11406 11408
subst 11322 11323 11310 11384 11409
spec 9994 11306 9995
subst 11309 11318 11310 11410 11411
subst 11309 11310 11303 11315 11412
* 3284 11293
* 3341 11295
= 11415 9992
= 11295 1
* 3282 5
* 3284 17
= 11419 1
+ 233 69
+ 4090 421
= 11422 1
+ 5 69
+ 17 421
= 11425 25
refl 11424
law 11427
subst 11426 69 1416 10699 11428
= 11422 10823
refl 11421
law 11431
subst 11430 233 5 9887 11432
subst 11423 11424 11306 11429 11433
= 9974 9977
spec 8660 17 8661
spec 11435 5 11436
subst 11420 11421 11306 11434 11437
= 11295 2225
refl 11293
law 11440
subst 11439 168 3282 3331 11441
subst 11417 11418 11306 11438 11442
refl 11414
law 11444
subst 11416 11293 11306 11443 11445
* 1 11295
= 11296 11447
subst 11448 371 3284 9475 11299
subst 11305 11414 11307 11446 11449
subst 11305 11307 11303 11413 11450
subst 11304 11294 11303 11451 11299
+ 5 2303
* 3282 11453
+ 17 2281
* 3284 11455
= 11456 1
+ 1416 10798
+ 11453 11458
+ 1429 10896
+ 11455 11460
= 11461 1
+ 2303 11458
+ 5 11463
+ 2281 11460
+ 17 11465
= 11466 25
= 11465 1
+ 1416 11327
+ 2281 10896
+ 1429 11470
= 11471 10496
refl 11469
law 11473
subst 11472 11327 11301 11331 11474
+ 2281 10496
+ 1429 10464
= 11476 11477
+ 869 8
+ 869 1
+ 5 11480
= 11479 11481
all 11482
spec 34 2303 1290
spec 11483 1416 11484
spec 11478 10798 11485
subst 11468 11469 11302 11475 11486
refl 11464
law 11488
subst 11467 11463 11302 11487 11489
+ 11455 1
+ 17 10464
= 11491 11492
spec 8399 2303 8400
spec 11493 11458 11494
subst 11462 11464 11303 11490 11495
* 51 11453
* 17 11453
+ 11497 11498
* 51 11455
* 112 11455
+ 11500 11501
= 11502 1
+ 11453 11498
+ 11455 11501
= 11505 11491
= 11501 1
+ 69 10932
* 112 2281
+ 421 11509
= 11510 1
+ 1416 10932
+ 1429 11509
= 11513 10496
= 11509 1
* 1416 112
spec 10565 112 10566
* 421 127
= 11518 2317
refl 10942
law 11520
subst 11519 69 1416 10699 11521
= 1 11518
spec 10840 112 10841
subst 11523 10942 10932 11524 11521
subst 11515 10942 11516 11522 11525
subst 11515 11516 10798 11517 11526
refl 11512
law 11528
subst 11514 10932 10798 11527 11529
+ 1 11509
= 11510 11531
refl 11508
law 11533
subst 11532 69 1416 10699 11534
subst 11511 11512 11458 11530 11535
* 112 25
+ 421 326
= 11537 11538
spec 9314 5 9315
spec 11539 2303 11540
subst 11507 11508 11458 11536 11541
refl 11504
law 11543
subst 11506 11498 11458 11542 11544
+ 1 11501
= 11502 11546
= 11500 1
+ 233 10601
* 51 2281
+ 4090 11550
= 11551 1
+ 5 10601
+ 17 11550
= 11554 25
spec 56 2303 1290
refl 11553
law 11557
subst 11555 10601 2303 11556 11558
+ 1 11550
= 11551 11560
refl 11549
law 11562
subst 11561 233 5 9887 11563
subst 11552 11553 11453 11559 11564
spec 9894 2303 9900
subst 11548 11549 11453 11565 11566
refl 11499
law 11568
subst 11547 11497 11453 11567 11569
subst 11503 11504 11459 11545 11570
spec 11435 11453 11436
subst 11457 11499 11459 11571 11572
subst 11457 11459 11303 11496 11573
* 3282 2556
* 3284 11139
= 11576 9974
= 11139 1
* 3284 5
* 3341 17
= 11580 1
+ 233 148
+ 4090 146
= 11583 1
+ 5 148
+ 17 146
= 11586 25
refl 11585
law 11588
subst 11587 148 2303 2320 11589
+ 1 146
= 11583 11591
refl 11582
law 11593
subst 11592 233 5 9887 11594
subst 11584 11585 11453 11590 11595
spec 9994 5 9995
subst 11581 11582 11453 11596 11597
= 11139 2225
refl 2556
law 11600
subst 11599 371 3284 9475 11601
subst 11578 11579 11453 11598 11602
refl 11575
law 11604
subst 11577 2556 11453 11603 11605
* 1 11139
= 11290 11607
refl 11284
law 11609
subst 11608 168 3282 3331 11610
subst 11292 11575 11454 11606 11611
subst 11292 11454 11303 11574 11612
subst 11292 11303 11294 11452 11613
subst 11292 11294 5079 11300 11614
subst 11291 11284 5079 11615 11610
* 6667 1
= 11617 11165
= 1 11287
= 11287 1
* 584 371
* 11621 5079
* 591 633
* 11623 6667
* 1 6667
= 11624 11625
= 1424 3114
spec 66 584 1290
spec 11627 371 11628
refl 11622
law 11630
subst 11626 11621 5079 11629 11631
= 1 11624
* 11623 1
* 591 643
= 11634 11635
* 762 5
* 11637 1
* 762 59
= 11638 11639
all 11640
spec 86 584 1290
spec 11641 371 11642
spec 11636 5079 11643
subst 11633 11622 11285 11644 11631
subst 11620 11622 11106 11632 11645
refl 11285
law 11647
subst 11619 11285 11106 11646 11648
refl 11107
law 11650
subst 11618 11106 11285 11649 11651
subst 11289 5079 11284 11616 11652
* 11139 1
* 5642 11654
* 11290 1424
= 11655 11656
* 5688 59
* 640 1442
= 11658 11659
all 11660
* 4004 59
* 1016 70
= 11662 11663
all 11664
all 11665
spec 427 168 1290
spec 11666 584 11667
spec 11661 2556 11668
spec 11657 11148 11669
subst 11283 11286 11107 11653 11670
refl 11169
law 11672
subst 11282 11169 11107 11671 11673
refl 11163
law 11675
subst 11281 11107 11169 11674 11676
subst 11168 11171 11154 11279 11677
+ 11160 1
= 11161 11679
refl 11159
law 11681
subst 11680 11105 11108 1290 11682
subst 11162 11163 11154 11678 11683
+ 11141 1
* 6668 11685
+ 11160 11257
= 11686 11687
* 11129 8
+ 11130 11263
= 11689 11690
all 11691
spec 74 5080 1290
spec 11692 11149 11693
spec 11688 1 11694
subst 11157 11159 11154 11684 11695
mp 11155 11156 11696
intro 11697
mp 11147 11151 11698
intro 11699
mp 11138 1290 11700
intro 11701
gen 11702
mp 11111 11127 11703
intro 11704
dne 11705
mp 11104 1290 11706
intro 11707
gen 11708
mp 11000 11095 11709
intro 11710
dne 11711
mp 10997 1290 11712
intro 11713
gen 11714
mp 450 1290 11715
intro 11716
dne 11717
intro 11718
intro 11719
intro 11720
intro 11721
gen 11722
gen 11723
gen 11724
gen 11725
mp 473 10987 11726
intro 11727
* 2279 69
= 11729 1
* 112 83
* 112 69
* 127 11732
= 11733 1
* 112 9413
* 146 148
= 1 11736
spec 2326 70 2333
refl 423
law 11739
subst 11737 423 11735 11738 11740
= 11733 2057
= 11732 1
* 17 148
= 1 11744
= 11744 1
= 11744 70
refl 9413
law 11748
subst 11747 70 2225 10551 11749
subst 11746 10930 10794 10951 11750
subst 11745 9413 10794 11751 11749
* 17 64
= 11332 1
* 1 69
= 11341 59
refl 11755
law 11757
subst 11756 69 1416 10699 11758
* 2225 5
spec 10543 5 10544
* 70 5
= 11349 2225
refl 11762
law 11764
subst 11763 70 2225 10551 11765
= 1 11349
spec 2310 5 10556
subst 11767 11762 11753 11768 11765
subst 11754 11762 11760 11766 11769
subst 11754 11760 11755 11761 11770
subst 11754 11755 10794 11759 11771
= 11732 326
refl 83
law 11774
subst 11773 59 64 10524 11775
subst 11743 11753 10794 11772 11776
subst 11743 10794 9413 11752 11777
refl 11731
law 11779
subst 11742 83 9413 11778 11780
subst 11734 11735 423 11741 11781
spec 9809 59 9810
subst 11730 11731 423 11782 11783
gen 11784
gen 11785
gen 11786
gen 11787
mp 428 11728 11788
intro 11789
spec 410 1 1290
mp 317 11791 1290
* 168 1
* 17 10430
s 11794
= 11793 11795
imp 11796 89
all 11797
imp 11798 89
s 59
* 6 11800
= 11801 414
spec 11797 11800 1290
s 64
* 193 11804
* 1 1
* 1 11806
s 11807
= 11805 11808
subst 1466 5 193 1290 1468
* 6 5
s 11811
* 5321 11812
= 11813 1
+ 11806 11807
+ 11806 11815
+ 11806 11816
+ 1 11817
+ 1 11818
+ 1 11819
+ 51 11820
+ 51 11821
* 193 193
* 193 11823
s 11824
* 6 6
* 6 11826
s 11827
= 1 11828
= 11828 1
+ 11821 51
+ 412 413
+ 412 11832
+ 412 11833
+ 5 11834
+ 5 11835
+ 5 11836
+ 51 11837
+ 11838 51
= 11839 1
+ 11820 51
+ 51 11841
+ 11837 51
+ 51 11843
= 11844 304
= 11843 1
+ 51 11819
+ 1 11847
spec 9930 11819 9932
+ 11819 51
+ 1 11850
+ 11836 51
+ 5 11852
= 11853 8
= 11852 1
+ 51 11818
+ 1 11856
spec 9930 11818 9932
+ 11818 51
+ 1 11859
+ 11835 51
+ 5 11861
= 11862 8
= 11861 1
+ 51 11817
+ 1 11865
spec 9930 11817 9932
+ 11817 51
+ 1 11868
+ 11834 51
+ 5 11870
= 11871 8
= 11870 1
+ 51 11816
+ 11806 11874
+ 412 304
+ 412 1
+ 51 11877
= 11876 11878
+ 10430 8
+ 10430 1
+ 5 11881
= 11880 11882
all 11883
spec 34 11806 1290
spec 11884 51 11885
spec 11879 11816 11886
+ 11816 51
+ 11806 11888
+ 11833 51
+ 412 11890
= 11891 11877
= 11890 1
+ 51 11815
+ 11806 11894
spec 11879 11815 11886
+ 11815 51
+ 11806 11897
+ 11832 51
+ 412 11899
= 11900 11877
= 11899 1
+ 51 11807
+ 11806 11903
spec 11879 11807 11886
+ 11807 51
+ 11806 11906
+ 413 51
+ 412 11908
= 11909 11877
+ 413 1
+ 1 413
= 11911 11912
spec 15 11807 1290
spec 11913 51 11914
refl 11907
law 11916
subst 11910 11906 11903 11915 11917
+ 11832 1
+ 412 11911
= 11919 11920
+ 10430 5
+ 11922 1
= 11923 11880
all 11924
spec 23 11806 1290
spec 11925 11807 11926
spec 11921 51 11927
subst 11902 11907 11904 11918 11928
subst 11902 11904 11894 11905 11929
refl 11898
law 11931
subst 11901 11897 11894 11930 11932
+ 11833 1
+ 412 11919
= 11934 11935
spec 11925 11815 11926
spec 11936 51 11937
subst 11893 11898 11895 11933 11938
subst 11893 11895 11874 11896 11939
refl 11889
law 11941
subst 11892 11888 11874 11940 11942
+ 11834 1
+ 412 11934
= 11944 11945
spec 11925 11816 11926
spec 11946 51 11947
subst 11873 11889 11875 11943 11948
subst 11873 11875 11865 11887 11949
refl 11869
law 11951
subst 11872 11868 11865 11950 11952
+ 11835 1
+ 5 11944
= 11954 11955
spec 22 11817 8441
spec 11956 51 11957
subst 11864 11869 11866 11953 11958
subst 11864 11866 11856 11867 11959
refl 11860
law 11961
subst 11863 11859 11856 11960 11962
+ 11836 1
+ 5 11954
= 11964 11965
spec 22 11818 8441
spec 11966 51 11967
subst 11855 11860 11857 11963 11968
subst 11855 11857 11847 11858 11969
refl 11851
law 11971
subst 11854 11850 11847 11970 11972
+ 11837 1
+ 5 11964
= 11974 11975
spec 22 11819 8441
spec 11976 51 11977
subst 11846 11851 11848 11973 11978
subst 11846 11848 11821 11849 11979
refl 11842
law 11981
subst 11845 11841 11821 11980 11982
+ 11838 1
+ 51 11974
= 11984 11985
spec 10479 11820 10480
spec 11986 51 11987
subst 11840 11842 11822 11983 11988
s 11821
= 1 11839
+ 11821 0
s 11992
+ 11838 0
s 11994
= 11995 193
add0 11821
law 11997
refl 11993
law 11999
subst 11996 11992 11821 11998 12000
addS 11821 0
law 12002
subst 11840 11993 11990 12001 12003
refl 11831
law 12005
subst 11991 11831 11990 12004 12006
= 11828 193
= 11827 1
+ 1 11806
+ 1 12010
+ 51 12011
* 304 12012
+ 5 412
+ 5 12014
+ 51 12015
* 8656 12016
= 12017 1
+ 1 11816
+ 12012 12019
+ 5 11833
+ 12016 12021
= 12022 1
+ 12011 12019
+ 51 12024
+ 12015 12021
+ 51 12026
= 12027 304
= 12026 1
+ 12010 12019
+ 1 12030
+ 12014 12021
+ 5 12032
= 12033 8
= 12032 1
+ 11806 12019
+ 1 12036
+ 412 12021
+ 5 12038
= 12039 8
+ 412 8
+ 5 11877
= 12041 12042
spec 11884 1 11885
spec 12043 11816 12044
refl 12037
law 12046
subst 12040 12036 11818 12045 12047
+ 12014 1
= 12049 12042
spec 22 11806 8441
spec 12050 12019 12051
subst 12035 12037 11819 12048 12052
refl 12031
law 12054
subst 12034 12030 11819 12053 12055
+ 12015 1
+ 5 12049
= 12057 12058
spec 22 12010 8441
spec 12059 12019 12060
subst 12029 12031 11820 12056 12061
refl 12025
law 12063
subst 12028 12024 11820 12062 12064
+ 12016 1
+ 51 12057
= 12066 12067
spec 10479 12011 10480
spec 12068 12019 12069
subst 12023 12025 11821 12065 12070
* 51 12012
* 1 12012
+ 12072 12073
* 51 12016
* 5 12016
+ 12075 12076
= 12077 1
+ 12012 12073
+ 12016 12076
= 12080 12066
= 12076 1
* 1 12011
+ 52 12083
* 5 12015
+ 8492 12085
= 12086 1
+ 1 12083
+ 5 12085
= 12089 8
= 12085 1
* 1 12010
+ 11806 12092
* 5 12014
+ 412 12094
= 12095 11877
* 5 8
+ 412 59
= 12097 12098
spec 73 1 8545
spec 12099 11806 12100
refl 12093
law 12102
subst 12096 12092 11815 12101 12103
spec 12099 12010 12100
subst 12091 12093 11816 12104 12105
refl 12088
law 12107
subst 12090 12083 11816 12106 12108
+ 1 12085
= 12086 12110
refl 12084
law 12112
subst 12111 52 1 8553 12113
subst 12087 12088 12019 12109 12114
spec 8560 12011 8561
subst 12082 12084 12019 12115 12116
refl 12079
law 12118
subst 12081 12073 12019 12117 12119
+ 1 12076
= 12077 12121
= 12075 1
* 51 12011
+ 10598 12124
* 51 12015
+ 10598 12126
= 12127 1
+ 51 12124
+ 51 12126
= 12130 304
= 12126 1
* 51 12010
+ 55 12133
* 51 12014
+ 233 12135
= 12136 1
+ 1 12133
+ 5 12135
= 12139 8
= 12135 1
* 51 11806
+ 55 12142
* 51 412
+ 233 12144
= 12145 1
+ 1 12142
+ 5 12144
= 12148 8
spec 56 11806 1290
refl 12147
law 12151
subst 12149 12142 11806 12150 12152
+ 1 12144
= 12145 12154
refl 12143
law 12156
subst 12155 55 1 9032 12157
subst 12146 12147 12010 12153 12158
spec 9898 1 9899
spec 9897 11806 12160
subst 12141 12143 12010 12159 12161
refl 12138
law 12163
subst 12140 12133 12010 12162 12164
+ 1 12135
= 12136 12166
refl 12134
law 12168
subst 12167 55 1 9032 12169
subst 12137 12138 12011 12165 12170
spec 9897 12010 12160
subst 12132 12134 12011 12171 12172
refl 12129
law 12174
subst 12131 12124 12011 12173 12175
+ 1 12126
= 12127 12177
refl 12125
law 12179
subst 12178 10598 51 10613 12180
subst 12128 12129 12012 12176 12181
spec 10620 12011 10621
subst 12123 12125 12012 12182 12183
refl 12074
law 12185
subst 12122 12072 12012 12184 12186
subst 12078 12079 12020 12120 12187
spec 8660 1 8661
spec 8659 12012 12189
subst 12018 12074 12020 12188 12190
subst 12018 12020 11821 12071 12191
* 304 11823
* 8656 11826
= 12194 8657
= 11826 1
* 304 304
* 8656 8656
= 12198 1
+ 304 12010
spec 10478 12010 11061
* 1 304
+ 10618 12202
* 51 8656
* 5 8656
+ 12204 12205
= 12206 1
+ 304 12202
+ 8656 12205
= 12209 10477
= 12205 1
+ 52 11806
+ 8492 412
+ 1 412
= 12213 12214
refl 12212
law 12216
subst 12215 52 1 8553 12217
spec 8560 1 8561
subst 12211 12212 12010 12218 12219
refl 12208
law 12221
subst 12210 12202 12010 12220 12222
+ 1 12205
= 12206 12224
= 12204 1
+ 10598 233
= 12227 1
+ 51 55
+ 51 233
= 12230 304
refl 12229
law 12232
subst 12231 55 1 9032 12233
+ 1 233
= 12227 12235
refl 10619
law 12237
subst 12236 10598 51 10613 12238
subst 12228 12229 304 12234 12239
spec 10620 1 10621
subst 12226 10619 304 12240 12241
refl 12203
law 12243
subst 12225 10618 304 12242 12244
subst 12207 12208 12200 12223 12245
spec 8659 304 12189
subst 12199 12203 12200 12246 12247
subst 12199 12200 12012 12201 12248
* 304 193
* 8656 6
= 12251 8657
refl 12250
law 12253
subst 12252 193 304 11084 12254
* 1 6
= 11826 12256
refl 11823
law 12258
subst 12257 193 304 11084 12259
subst 12196 12250 12197 12255 12260
subst 12196 12197 12012 12249 12261
refl 12193
law 12263
subst 12195 11823 12012 12262 12264
* 1 11826
= 11827 12266
refl 11824
law 12268
subst 12267 193 304 11084 12269
subst 12009 12193 12013 12265 12270
subst 12009 12013 11821 12192 12271
refl 11825
law 12273
subst 12008 11824 11821 12272 12274
subst 11830 11990 11831 12007 12275
subst 11830 11831 11822 11989 12276
subst 11829 11825 11822 12277 12274
+ 51 304
+ 51 12010
* 12279 12280
+ 51 8656
+ 51 12014
* 12282 12283
= 12284 1
+ 1 12019
+ 51 12286
+ 12280 12287
+ 5 12021
+ 51 12289
+ 12283 12290
= 12291 1
+ 12010 12287
+ 51 12293
+ 12014 12290
+ 51 12295
= 12296 304
= 12295 1
+ 11806 12287
+ 1 12299
+ 412 12290
+ 5 12301
= 12302 8
= 12301 1
+ 11806 12286
+ 51 12305
+ 412 12289
+ 51 12307
= 12308 304
= 12307 1
spec 12043 12019 12044
subst 12310 12037 11819 12048 12311
refl 12306
law 12313
subst 12309 12305 11819 12312 12314
spec 11879 12286 11886
subst 12304 12306 11847 12315 12316
refl 12300
law 12318
subst 12303 12299 11847 12317 12319
spec 12050 12287 12051
subst 12298 12300 11848 12320 12321
subst 12298 11848 11821 11849 12322
refl 12294
law 12324
subst 12297 12293 11821 12323 12325
+ 12283 1
+ 51 12049
= 12327 12328
spec 10479 12010 10480
spec 12329 12287 12330
subst 12292 12294 11822 12326 12331
* 51 12280
* 304 12280
+ 12333 12334
* 51 12283
* 8656 12283
+ 12336 12337
= 12338 1
+ 12280 12334
+ 12283 12337
= 12341 12327
= 12337 1
+ 1 11815
+ 12280 12344
+ 5 11832
+ 12283 12346
= 12347 1
+ 12010 12344
+ 51 12349
+ 12014 12346
+ 51 12351
= 12352 304
= 12351 1
+ 11806 12344
+ 1 12355
+ 412 12346
+ 5 12357
= 12358 8
spec 12043 11815 12044
refl 12356
law 12361
subst 12359 12355 12019 12360 12362
spec 12050 12344 12051
subst 12354 12356 12286 12363 12364
refl 12350
law 12366
subst 12353 12349 12286 12365 12367
spec 12329 12344 12330
subst 12348 12350 12287 12368 12369
* 1 12280
+ 12333 12371
* 5 12283
+ 12336 12373
= 12374 1
+ 12280 12371
+ 12283 12373
= 12377 12327
= 12373 1
+ 52 12092
+ 8492 12094
= 12381 1
+ 1 12092
+ 5 12094
= 12384 8
refl 12383
law 12386
subst 12385 12092 11815 12101 12387
+ 1 12094
= 12381 12389
refl 12380
law 12391
subst 12390 52 1 8553 12392
subst 12382 12383 12344 12388 12393
spec 8560 12010 8561
subst 12379 12380 12344 12394 12395
refl 12376
law 12397
subst 12378 12371 12344 12396 12398
+ 1 12373
= 12374 12400
= 12336 1
+ 10598 12133
+ 10598 12135
= 12404 1
+ 51 12133
+ 51 12135
= 12407 304
refl 12406
law 12409
subst 12408 12133 12010 12162 12410
= 12404 12166
refl 12403
law 12413
subst 12412 10598 51 10613 12414
subst 12405 12406 12280 12411 12415
spec 10620 12010 10621
subst 12402 12403 12280 12416 12417
refl 12372
law 12419
subst 12401 12333 12280 12418 12420
subst 12375 12376 12345 12399 12421
spec 8659 12280 12189
subst 12343 12372 12345 12422 12423
subst 12343 12345 12287 12370 12424
refl 12340
law 12426
subst 12342 12334 12287 12425 12427
+ 1 12337
= 12338 12429
refl 12335
law 12431
subst 12430 12333 12280 12418 12432
subst 12339 12340 12288 12428 12433
* 12282 1
+ 55 8657
= 12435 12436
spec 8660 304 8661
spec 12437 12280 12438
subst 12285 12335 12288 12434 12439
subst 12285 12288 11822 12332 12440
* 193 1
s 12442
* 12279 12443
* 12282 11812
= 12445 12435
= 11812 1
+ 12010 51
+ 12014 51
= 12449 1
+ 51 11806
+ 1 12451
spec 9930 11806 9932
+ 11806 51
+ 1 12454
+ 412 51
+ 5 12456
= 12457 8
= 11877 12214
spec 15 11806 1290
spec 12459 51 12460
refl 12455
law 12462
subst 12458 12454 12451 12461 12463
spec 12050 51 12051
subst 12450 12455 12452 12464 12465
subst 12450 12452 12280 12453 12466
s 12010
= 1 12449
+ 12010 0
s 12470
+ 12014 0
s 12472
= 12473 193
add0 12010
law 12475
refl 12471
law 12477
subst 12474 12470 12010 12476 12478
addS 12010 0
law 12480
subst 12450 12471 12468 12479 12481
refl 12448
law 12483
subst 12469 12448 12468 12482 12484
= 11812 193
= 11811 1
* 304 1
* 8656 5
= 12489 1
+ 55 11806
+ 233 412
= 12492 12214
refl 12491
law 12494
subst 12493 55 1 9032 12495
spec 8659 1 12189
subst 12490 12491 12010 12496 12497
= 11811 64
refl 12442
law 12500
subst 12499 193 304 11084 12501
subst 12487 12488 12010 12498 12502
refl 12443
law 12504
subst 12486 12442 12010 12503 12505
subst 12447 12468 12448 12485 12506
subst 12447 12448 12280 12467 12507
refl 12444
law 12509
subst 12446 12443 12280 12508 12510
* 1 11812
= 11813 12512
s 193
= 5321 1
+ 304 51
+ 8656 51
= 12517 1
+ 51 11065
+ 51 11036
= 12520 304
refl 12519
law 12522
subst 12521 11065 304 11067 12523
spec 10478 51 11061
subst 12518 12519 12279 12524 12525
s 304
= 1 12517
+ 304 0
s 12529
+ 8656 0
s 12531
= 12532 193
add0 304
law 12534
refl 12530
law 12536
subst 12533 12529 304 12535 12537
addS 304 0
law 12539
subst 12518 12530 12527 12538 12540
refl 12516
law 12542
subst 12528 12516 12527 12541 12543
= 5321 193
refl 12514
law 12546
subst 12545 193 304 11084 12547
subst 12515 12527 12516 12544 12548
subst 12515 12516 12279 12526 12549
* 12514 12443
refl 12551
law 12552
subst 12513 12514 12279 12550 12553
subst 11814 12444 12281 12511 12554
subst 11814 12281 11822 12441 12555
subst 11814 11822 11825 12278 12556
subst 11809 193 5 11810 12557
mp 11802 11803 12558
intro 12559
mp 11799 1290 12560
intro 12561
gen 12562
mp 196 11792 12563
intro 12564
dne 12565
intro 12566
gen 12567
mp 420 11790 12568
intro 12569
spec 198 1 1290
= 0 1
imp 12572 89
imp 317 12573
spec 189 0 1290
spec 12574 1 12575
mp 317 12576 1290
subst 2983 1 0 1290 3003
mp 12572 12577 12578
intro 12579
mp 192 12571 12580
intro 12581
gen 12582
mp 411 12570 12583
intro 12584
imp 398 89
all 12586
= 7061 17
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 688 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
* 193 5
spec 388 12598 1290
spec 12597 17 12599
imp 696 89
all 12601
imp 12602 89
spec 12601 1 1290
imp 7068 696
* 453 1
+ 12606 5
= 12607 584
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 4804 12612
imp 12613 89
imp 12614 4813
all 12615
= 391 591
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 257 12621
imp 12622 89
= 591 259
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 257 12628
imp 12629 89
imp 12623 12630
all 12631
all 12632
spec 402 112 1290
spec 12633 17 12634
spec 12616 5 12635
spec 12605 1 12636
mp 398 12637 1290
mp 266 12604 12638
intro 12639
mp 12603 1290 12640
intro 12641
gen 12642
mp 12587 12600 12643
intro 12644
dne 12645
gen 12646
gen 12647
gen 12648
mp 409 12585 12649
intro 12650
mp 397 1290 7207
intro 12652
dne 12653
mp 257 1290 12654
mp 395 1290 1290
intro 12656
intro 12657
mp 397 1290 12658
intro 12659
dne 12660
spec 536 1 1290
= 1 7220
subst 12663 391 127 1290 7231
subst 1464 391 259 7232 12664
mp 260 12662 12665
intro 12666
mp 538 1290 12667
intro 12668
gen 12669
mp 394 12661 12670
intro 12671
dne 12672
mp 263 12655 12673
intro 12674
intro 12675
gen 12676
gen 12677
gen 12678
gen 12679
mp 403 12651 12680
intro 12681
= 377 168
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 375 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 387 12692
all 12693
= 7 168
imp 12695 89
all 12696
imp 12697 89
+ 11793 5
= 12699 0
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 12698 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
ind 387
+ 58 0
= 12711 0
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
imp 308 12716
imp 12717 89
spec 12707 0 1290
mp 308 1290 11002
* 193 0
+ 12721 0
= 12722 0
spec 12713 0 1290
* 6 0
+ 12725 0
= 12726 1
mul0 193
law 12728
add0 12721
law 12730
subst 12727 12721 0 12729 12731
mp 12723 12724 12732
intro 12733
mp 12715 12720 12734
intro 12735
mp 12718 12719 12736
intro 12737
mp 12709 12710 12738
+ 643 5
= 12740 371
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 10098 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
mp 381 1290 1290
intro 12751
intro 12752
mp 383 1290 12753
intro 12754
dne 12755
+ 7269 5
= 12757 633
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 10189 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
= 6 371
imp 12768 89
= 5018 633
imp 12770 89
all 12771
imp 12772 89
+ 643 168
= 12774 371
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
imp 12773 12779
imp 12780 89
spec 12765 6 1290
imp 11035 89
= 5023 5
imp 12784 89
all 12785
imp 12786 89
imp 12783 12787
imp 4201 12788
spec 210 6 1290
spec 12789 371 12790
mp 6386 12791 1290
mp 12769 12792 1290
mp 12773 1290 12793
+ 376 6
= 12795 168
spec 12776 1 1290
+ 640 168
= 12798 1
s 377
s 7253
= 12801 193
refl 12800
law 12803
subst 12802 377 17 1290 12804
addS 376 5
law 12806
subst 12799 12800 168 12805 12807
mp 12796 12797 12808
intro 12809
mp 12778 12794 12810
intro 12811
mp 12781 12782 12812
intro 12813
mp 12767 1290 12814
intro 12815
+ 643 0
= 12817 371
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
imp 8015 12822
imp 12823 89
spec 12765 0 1290
spec 308 112 1290
mp 8015 1290 12826
* 371 193
+ 12828 0
= 12829 168
spec 12819 193 1290
+ 7696 0
= 12832 1
+ 376 371
= 7537 1
+ 64 1
+ 64 168
= 12836 12837
= 1 633
= 1 168
refl 6
law 12841
subst 12840 6 371 1290 12842
refl 371
law 12844
subst 12839 371 6 12843 12845
+ 58 6
refl 12847
law 12848
subst 12838 6 371 12846 12849
subst 12835 12795 168 12808 12850
mulS 371 1
law 12852
add0 12828
law 12854
subst 12833 12828 12834 12853 12855
subst 12833 12834 168 12851 12856
mp 12830 12831 12857
intro 12858
mp 12821 12827 12859
intro 12860
mp 12824 12825 12861
intro 12862
mp 12767 1290 12863
intro 12864
mp 12769 12816 12865
intro 12866
dne 12867
mp 12767 1290 12868
intro 12869
gen 12870
mp 380 12756 12871
intro 12872
dne 12873
intro 12874
mp 383 1290 7427
intro 12876
dne 12877
mp 375 12875 12878
mp 12750 1290 12879
intro 12880
gen 12881
mp 386 1290 12882
intro 12883
dne 12884
intro 12885
gen 12886
mp 12694 12739 12887
gen 12888
mp 389 12682 12889
intro 12890
= 8 371
imp 12892 89
all 12893
imp 12894 89
imp 12895 356
imp 317 12896
all 12897
imp 12898 360
imp 12899 89
imp 12900 89
imp 317 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 368 12906
all 12907
imp 216 89
all 12909
imp 12910 89
imp 12911 356
imp 317 12912
all 12913
imp 12914 200
imp 12915 89
imp 12916 89
imp 317 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
ind 368
= 59 168
imp 12924 89
all 12925
imp 12926 89
imp 12911 12927
imp 317 12928
all 12929
imp 102 89
imp 12930 12931
imp 12932 89
imp 12933 89
imp 308 12934
imp 12935 89
spec 12920 193 1290
= 304 0
imp 12938 89
all 12939
imp 12940 89
spec 181 0 1290
imp 108 317
imp 313 12943
all 12944
spec 125 51 1290
spec 12945 1 12946
spec 12944 0 12947
mp 317 12948 1290
mp 12911 12949 1290
mp 12941 12942 12950
intro 12951
dne 12952
intro 12953
intro 12954
gen 12955
mp 12930 1290 12956
mp 102 12957 7043
intro 12958
mp 12933 12720 12959
intro 12960
mp 12936 12937 12961
intro 12962
mp 12922 12923 12963
= 8 633
imp 12965 89
all 12966
imp 12967 89
imp 12968 356
imp 317 12969
all 12970
imp 707 89
imp 12971 12972
imp 12973 89
imp 12974 89
imp 317 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
* 5 168
= 304 12981
imp 12982 89
all 12983
imp 12984 89
* 17 371
= 59 12986
imp 12987 89
all 12988
imp 12989 89
imp 12895 12990
imp 317 12991
all 12992
= 113 12981
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 12993 12998
imp 12999 89
imp 13000 89
imp 12985 13001
imp 13002 89
spec 12978 12256 1290
= 304 168
imp 13005 89
all 13006
imp 13007 89
spec 324 1 1290
spec 323 6 13009
mp 317 13010 1290
spec 308 5 1290
mp 13008 13011 13012
mp 12985 1290 13013
imp 12840 89
= 70 112
imp 13016 89
all 13017
imp 13018 89
= 70 148
imp 13020 89
all 13021
imp 13022 89
imp 13019 13023
spec 337 1 1290
spec 336 5 13025
spec 13024 168 13026
imp 436 488
imp 317 13028
spec 13029 1 1290
mp 317 13030 1290
spec 339 17 10312
spec 209 168 7793
mp 12895 13033 1290
mp 13015 13034 1290
mp 375 13032 13035
mp 352 13031 13036
mp 356 13027 13037
mp 12990 1290 13038
intro 13039
= 64 12981
spec 12988 5 1290
= 2225 12986
subst 2983 1 168 1290 3003
* 1 371
= 376 13045
spec 66 168 1290
spec 13046 5 13047
subst 13043 168 1 13044 13048
mp 13041 13042 13049
intro 13050
mp 12990 1290 13051
intro 13052
mp 13015 13040 13053
intro 13054
dne 13055
intro 13056
intro 13057
gen 13058
mp 12993 1290 13059
= 8 12981
imp 13061 89
all 13062
imp 13063 89
spec 6175 1 6176
spec 7956 12256 13065
mp 121 13066 1290
spec 347 1 1290
spec 346 6 13068
mp 13008 13069 13012
mp 13064 13067 13070
mp 12997 13060 13071
intro 13072
mp 13000 13014 13073
intro 13074
mp 13003 13004 13075
intro 13076
intro 13077
mp 121 1290 1290
intro 13079
intro 13080
mp 361 1290 13081
intro 13082
dne 13083
mp 121 13078 13084
intro 13085
mp 359 1290 1290
intro 13087
intro 13088
mp 361 1290 13089
intro 13090
dne 13091
mp 359 13086 13092
intro 13093
mp 362 1290 1290
intro 13095
intro 13096
mp 364 1290 13097
intro 13098
dne 13099
mp 362 13094 13100
intro 13101
mp 364 1290 6343
intro 13103
dne 13104
mp 317 13102 13105
intro 13106
mp 365 13107 1290
mp 12980 1290 13108
intro 13109
gen 13110
mp 367 1290 13111
intro 13112
dne 13113
intro 13114
gen 13115
mp 12908 12964 13116
gen 13117
mp 370 12891 13118
intro 13119
+ 8495 1
= 13121 69
imp 13122 89
all 13123
imp 13124 89
= 25 8495
imp 13126 89
all 13127
imp 13128 89
= 113 9301
imp 13130 89
all 13131
imp 13132 89
+ 9301 1
= 13134 5
imp 13135 89
all 13136
imp 13137 89
imp 13138 121
imp 13133 13139
spec 7957 8492 7958
spec 13140 59 13141
= 5 8492
spec 7800 8492 7801
= 1 8495
refl 8492
law 13146
subst 13145 8492 5 3005 13147
mp 13143 13144 13148
mp 13129 13142 13149
= 13134 148
imp 13151 89
all 13152
imp 13153 89
imp 317 13154
imp 10120 13155
= 147 1452
imp 13157 89
all 13158
imp 13159 89
imp 108 13160
imp 8007 13161
all 13162
= 3290 112
imp 13164 89
all 13165
imp 13166 89
+ 2339 1
= 13168 148
imp 13169 89
all 13170
imp 13171 89
imp 108 13172
imp 13167 13173
all 13174
all 13175
spec 157 5 1290
spec 13176 5 13177
spec 13163 51 13178
spec 13156 1 13179
mp 6378 13180 6380
mp 317 13181 1290
mp 13125 13150 13182
intro 13183
gen 13184
gen 13185
mp 348 13120 13186
intro 13187
+ 3311 1
= 13189 11036
imp 13190 89
all 13191
imp 13192 89
= 3366 18
imp 13194 89
all 13195
imp 13196 89
imp 13197 1233
all 13198
spec 166 5 1290
spec 13199 1 13200
spec 164 51 13201
= 169 11036
imp 13203 89
all 13204
imp 13205 89
= 13189 168
imp 13207 89
all 13208
imp 13209 89
+ 3316 1
= 13211 371
imp 13212 89
all 13213
imp 13214 89
= 13211 5
imp 13216 89
all 13217
imp 13218 89
imp 4201 13219
imp 13215 13220
+ 3353 1
= 13222 17
imp 13223 89
all 13224
imp 13225 89
= 13222 5
imp 13227 89
all 13228
imp 13229 89
imp 108 13230
imp 13226 13231
all 13232
spec 125 11036 1290
spec 13233 6 13234
spec 13221 11065 13235
= 11036 6
imp 11039 13219
spec 110 11036 1290
spec 13238 6 13239
subst 12840 6 8656 11054 12842
subst 11039 8656 6 13241 11037
mp 13237 13240 13242
mp 13210 13236 13243
= 7 11036
imp 13245 89
all 13246
imp 13247 89
= 737 168
imp 13249 89
all 13250
imp 13251 89
imp 186 4201
imp 13252 13253
spec 4214 193 4215
spec 13254 11065 13255
mp 173 13256 1290
= 193 11065
imp 11064 186
spec 110 193 1290
spec 13259 11065 13260
subst 11068 11065 304 11067 11082
subst 11064 304 11065 13262 11084
mp 13258 13261 13263
mp 13248 13257 13264
mp 13206 13244 13265
mp 13193 13202 13266
intro 13267
gen 13268
gen 13269
mp 341 13188 13270
intro 13271
= 2057 421
imp 13273 89
all 13274
imp 13275 89
* 112 64
= 13277 69
spec 13274 64 1290
* 127 1416
= 13280 1
* 326 5
* 1452 17
= 13283 2225
refl 13282
law 13285
subst 13284 326 17 1290 13286
= 1 13283
spec 3232 5 3233
subst 13288 13282 13277 13289 13286
subst 13281 13282 69 13287 13290
mp 13278 13279 13291
intro 13292
mp 13276 1290 13293
intro 13294
gen 13295
mp 329 1290 13296
intro 13297
dne 13298
intro 13299
gen 13300
gen 13301
gen 13302
mp 338 13272 13303
intro 13304
+ 10598 1
= 13306 69
imp 13307 89
all 13308
imp 13309 89
= 304 10598
imp 13311 89
all 13312
imp 13313 89
= 13306 5
imp 13315 89
all 13316
imp 13317 89
imp 13318 317
imp 13314 13319
spec 12945 10598 12946
spec 13320 59 13321
= 51 10598
= 51 1
imp 13324 317
spec 110 51 1290
spec 13325 10598 13326
= 1 10598
refl 10598
law 13329
subst 13328 10598 51 10613 13330
mp 13323 13327 13331
mp 13314 13322 13332
= 13306 148
imp 13334 89
all 13335
imp 13336 89
imp 317 13337
imp 565 13338
= 8026 1452
imp 13340 89
all 13341
imp 13342 89
imp 108 13343
imp 432 13344
all 13345
spec 8041 5 8042
spec 13346 51 13347
spec 13339 1 13348
mp 313 13349 1290
mp 317 13350 1290
mp 13310 13333 13351
intro 13352
intro 13353
gen 13354
gen 13355
mp 325 13305 13356
intro 13357
imp 97 308
spec 175 0 1290
spec 13359 1 13360
mp 97 13361 10080
gen 13362
mp 309 13358 13363
intro 13364
= 51 240
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 238 13370
imp 13371 89
= 51 259
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 257 13377
imp 13378 89
s 2298
+ 13380 1
= 13381 273
imp 13382 89
all 13383
imp 13384 89
+ 278 2298
= 51 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13385 13391
imp 13392 89
imp 13379 13393
imp 251 13394
all 13395
all 13396
imp 13372 89
imp 13397 13398
imp 13399 89
imp 13400 89
imp 13372 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
spec 300 51 1290
s 10598
= 232 13408
imp 13409 89
all 13410
imp 13411 89
* 1 13408
+ 13413 51
= 51 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13412 13419
imp 13420 89
* 168 51
s 13422
= 7 13423
imp 13424 89
all 13425
imp 13426 89
* 1 13423
+ 13428 5
= 51 13429
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 13427 13434
imp 13435 89
s 2303
+ 13437 1
* 271 51
s 13439
= 13438 13440
imp 13441 89
all 13442
imp 13443 89
* 1 13440
+ 13445 2303
= 51 13446
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 13444 13451
imp 13452 89
imp 13436 13453
imp 251 13454
all 13455
all 13456
imp 13421 89
imp 13457 13458
imp 13459 89
imp 13460 89
imp 13421 13461
imp 13462 89
spec 13404 51 1290
+ 231 0
= 13465 13408
spec 13410 0 1290
= 13465 1
+ 51 51
= 1 13408
= 13408 1
= 1 13469
= 13469 1
+ 51 0
s 13474
= 13475 193
add0 51
law 13477
refl 13475
law 13479
subst 13476 13474 51 13478 13480
addS 51 0
law 13482
subst 13473 13475 231 13481 13483
refl 13469
law 13485
subst 13472 13469 231 13484 13486
= 13408 193
refl 13408
law 13489
subst 13488 10598 51 10613 13490
subst 13471 231 13469 13487 13491
subst 13470 13408 13469 13492 13490
+ 13469 0
add0 13469
law 13495
= 13465 11070
refl 13465
law 13498
subst 13497 231 13469 13487 13499
subst 13468 13494 13469 13496 13500
subst 13468 13469 13408 13493 13501
mp 13466 13467 13502
intro 13503
mp 13412 1290 13504
* 0 13408
+ 13506 51
= 51 13507
spec 13416 0 1290
= 1 13507
= 13507 1
+ 0 51
spec 3 51 1290
= 13507 11065
= 13506 1
* 0 13469
spec 49 13469 1290
= 13506 48
refl 13506
law 13519
subst 13518 13408 13469 13492 13520
subst 13515 13516 0 13517 13521
refl 13507
law 13523
subst 13514 13506 0 13522 13524
subst 13511 13512 51 13513 13525
subst 13510 13507 51 13526 13524
mp 13508 13509 13527
intro 13528
mp 13418 13505 13529
intro 13530
mp 13421 1290 13531
mp 13457 1290 6442
mp 13421 13533 13531
intro 13534
mp 13460 13532 13535
intro 13536
mp 13463 13464 13537
intro 13538
mp 13406 13407 13539
intro 13540
gen 13541
mp 303 13365 13542
intro 13543
imp 117 89
= 221 220
= 220 2264
= 17 112
imp 13547 13548
imp 11007 13549
= 2264 221
= 112 5
imp 13551 13552
imp 1233 13553
all 13554
spec 226 5 1290
spec 13555 17 13556
spec 13550 1 13557
imp 12972 436
spec 206 17 1290
spec 13559 5 13560
mp 13545 13561 1290
mp 447 13558 13562
* 112 6
= 1 13564
refl 220
law 13566
subst 13565 220 221 1290 13567
mp 13546 13563 13568
subst 1466 5 17 13569 1468
mp 37 1290 13570
intro 13571
= 2264 220
imp 13573 3865
imp 132 13574
* 127 193
= 13576 221
= 127 5
imp 13577 13578
imp 6172 13579
all 13580
spec 226 17 1290
spec 13581 5 13582
spec 13575 1 13583
mp 117 13584 1290
mp 222 13585 1290
mp 37 1290 13586
intro 13587
mp 13545 13572 13588
intro 13589
dne 13590
intro 13591
gen 13592
gen 13593
gen 13594
mp 230 13544 13595
intro 13596
= 12256 0
= 127 128
= 1 8670
refl 3038
law 13601
subst 13600 3038 112 9465 13602
subst 13599 0 1 12578 13603
subst 3866 113 17 1290 13604
intro 13605
= 12836 0
= 9138 0
imp 13608 191
spec 218 64 1290
spec 13609 1 13610
+ 1416 5
= 13612 1
= 1 12981
mulS 1 5
law 13615
refl 12256
law 13617
subst 13614 12256 12836 13616 13618
subst 13613 12256 0 1290 13619
mp 13607 13611 13620
mp 191 13606 13621
intro 13622
+ 13564 12256
+ 13564 0
= 13624 13625
+ 1 12981
= 13627 11070
= 12981 0
imp 13628 13629
+ 1 12986
= 13631 13
= 12986 5
imp 13632 13633
all 13634
spec 46 12256 1290
spec 13635 0 13636
spec 13630 13564 13637
* 127 168
+ 13639 12981
= 13640 1
* 113 6
* 3365 168
= 13643 1
* 17 6
* 112 168
= 13646 1
+ 13639 0
= 1 13648
add0 13564
law 13650
refl 13625
law 13652
subst 13649 13625 13564 13651 13653
= 1 13639
refl 13564
law 13656
subst 13655 13564 13645 1290 13657
subst 13647 13564 13625 13654 13658
* 1 168
= 13643 13660
refl 13642
law 13662
subst 13661 113 17 1290 13663
subst 13644 13645 13625 13659 13664
+ 2303 112
+ 64 13666
+ 1 13667
= 1 13643
* 3312 8656
+ 5 127
* 13671 3282
= 13672 1
+ 1 64
+ 13674 13666
+ 11306 1
+ 5 9138
= 13676 13677
spec 22 64 8441
spec 13678 13666 13679
* 1 8656
* 112 8656
+ 13681 13682
* 5 3282
* 127 3282
+ 13684 13685
= 13686 1
+ 13674 13682
+ 11306 13685
= 13689 13676
= 13685 1
+ 112 2303
spec 8886 2303 8887
+ 9301 148
* 127 51
+ 13695 146
= 13696 1
+ 112 148
+ 127 146
= 13699 128
refl 13698
law 13701
subst 13700 148 2303 2320 13702
= 13696 11591
spec 53 112 1290
refl 13694
law 13706
subst 13704 9301 112 13705 13707
subst 13697 13698 13692 13703 13708
* 127 304
+ 13695 2057
= 13710 13711
spec 11376 51 11377
spec 13712 5 13713
subst 13691 13694 13692 13709 13714
subst 13691 13692 13666 13693 13715
refl 13688
law 13717
subst 13690 13682 13666 13716 13718
+ 1 13685
= 13686 13720
= 13684 1
+ 52 64
+ 8492 1416
+ 1 1416
= 13724 13725
refl 13723
law 13727
subst 13726 52 1 8553 13728
spec 8560 5 8561
subst 13722 13723 13674 13729 13730
refl 13683
law 13732
subst 13721 13681 13674 13731 13733
subst 13687 13688 13675 13719 13734
* 13671 1
+ 59 2057
= 13736 13737
spec 79 112 8571
spec 13738 8656 13739
subst 13673 13683 13675 13735 13740
subst 13673 13675 13668 13680 13741
* 3312 6
* 13671 168
= 13744 13736
refl 13743
law 13746
subst 13745 6 8656 11054 13747
spec 8886 1 8887
subst 13661 113 3312 13749 13663
subst 13644 13743 13670 13748 13750
subst 13644 13670 13668 13742 13751
subst 13669 13642 13668 13752 13663
+ 13666 13674
+ 2281 127
+ 13755 11306
= 13756 1
+ 64 112
+ 1 13758
+ 2303 13759
+ 1416 127
+ 5 13761
+ 2281 13762
= 13763 1
+ 2303 13758
+ 1 13765
+ 2281 13761
+ 5 13767
= 13768 8
+ 2281 9138
+ 1416 10464
= 13770 13771
spec 11483 64 11484
spec 13772 112 13773
refl 13766
law 13775
subst 13769 13765 13667 13774 13776
spec 11483 1 11484
spec 10466 13758 13778
subst 13764 13766 13668 13777 13779
+ 112 13674
+ 2303 13781
+ 127 11306
+ 2281 13783
= 13784 10464
= 13783 1
+ 112 64
+ 1 13787
+ 127 1416
+ 5 13789
= 13790 8
spec 8886 64 8887
refl 13788
law 13793
subst 13791 13787 13758 13792 13794
spec 3348 64 8906
subst 13786 13788 13759 13795 13796
refl 13782
law 13798
subst 13785 13781 13759 13797 13799
+ 13755 1
+ 2281 128
= 13801 13802
+ 869 5
+ 13804 1
= 13805 11479
all 13806
spec 23 2303 1290
spec 13807 112 13808
spec 13803 13674 13809
subst 13757 13782 13760 13800 13810
subst 13757 13760 13668 13780 13811
+ 13666 12256
+ 13755 12981
= 13814 13801
= 12981 1
= 12981 59
subst 13817 6 8656 11054 13618
subst 13816 13681 13674 13731 13818
refl 13813
law 13820
subst 13815 12256 13674 13819 13821
= 13640 13627
= 13639 1
= 13639 2057
subst 13825 6 8656 11054 13657
subst 13824 13682 13666 13716 13826
refl 13624
law 13828
subst 13823 13564 13666 13827 13829
subst 13641 13813 13754 13822 13830
subst 13641 13754 13668 13812 13831
subst 13641 13668 13642 13753 13832
subst 13641 13642 13625 13665 13833
mp 13626 13638 13834
mp 13598 13623 13835
mp 3865 1290 13836
intro 13837
gen 13838
mp 116 1290 13839
intro 13840
dne 13841
intro 13842
intro 13843
gen 13844
gen 13845
gen 13846
mp 227 13597 13847
intro 13848
+ 5 193
= 13850 0
= 193 0
imp 13851 13852
imp 217 13853
all 13854
= 11070 0
= 0 0
imp 13856 13857
ind 217
refl 0
law 13860
intro 13861
mp 13858 13859 13862
= 9 0
nz 8
law 13865
s 18
= 13867 1
+ 17 6
= 1 13869
addS 5 1
law 13871
refl 13850
law 13873
subst 13870 13850 9 13872 13874
subst 13868 13850 0 1290 13875
mp 13864 13866 13876
intro 13877
dne 13878
intro 13879
intro 13880
gen 13881
mp 13855 13863 13882
gen 13883
mp 219 13849 13884
intro 13885
spec 4214 1 4215
spec 10074 5 13887
spec 5302 1 5303
mp 108 13889 1290
mp 187 13890 1290
mp 186 13888 13891
mp 204 13892 1290
mp 6423 6424 13893
intro 13894
dne 13895
intro 13896
intro 13897
gen 13898
gen 13899
mp 215 13886 13900
intro 13901
mp 192 12571 1290
= 634 112
imp 13904 89
all 13905
imp 13906 89
spec 13905 1 1290
+ 633 5
= 13909 1
= 1 133
refl 135
law 13912
subst 13911 135 17 1290 13913
subst 3869 17 135 13914 3877
= 13909 128
+ 51 3312
+ 112 193
+ 127 6
= 1 13919
= 13919 1
+ 127 8656
= 13922 1
+ 51 3365
= 13924 304
refl 3344
law 13926
subst 13925 113 3312 13749 13927
+ 127 304
+ 51 128
= 13929 13930
spec 8898 51 8899
spec 13931 1 13932
subst 13923 3344 13917 13928 13933
= 13919 128
refl 13918
law 13936
subst 13935 193 304 11084 13937
subst 13921 3343 13917 13934 13938
subst 13920 13918 13917 13939 13937
+ 3284 1
+ 3341 5
= 13942 1
+ 3341 1
= 13944 13930
spec 10479 112 10480
spec 13945 1 13946
subst 13943 3344 13917 13928 13947
= 13909 13
refl 737
law 13950
subst 13949 371 3284 9475 13951
subst 13910 13941 13917 13948 13952
subst 13910 13917 13918 13940 13953
subst 13916 193 5 11810 13954
subst 13910 135 17 13915 13955
mp 10069 13908 13956
intro 13957
mp 13907 1290 13958
intro 13959
gen 13960
mp 196 13903 13961
intro 13962
dne 13963
mp 10072 1290 13964
intro 13965
= 112 113
subst 13967 0 1 12578 3044
subst 4497 25 5 1290 13968
mp 37 1290 13969
intro 13970
dne 13971
mp 10072 1290 13972
intro 13973
mp 192 13966 13974
intro 13975
dne 13976
mp 10072 1290 13977
intro 13978
gen 13979
mp 107 1290 13980
intro 13981
dne 13982
intro 13983
intro 13984
gen 13985
gen 13986
mp 211 13902 13987
intro 13988
imp 186 89
= 8 168
imp 13991 89
all 13992
imp 13993 89
imp 13990 13994
all 13995
imp 206 13996
all 13997
imp 97 89
imp 13999 12911
all 14000
ind 206
mp 97 1290 10080
intro 14003
dne 14004
intro 14005
gen 14006
mp 14001 14002 14007
= 25 371
imp 14009 89
all 14010
imp 14011 89
spec 175 1 1290
spec 174 17 14013
spec 13559 1 1290
= 634 6
imp 14016 89
all 14017
imp 14018 89
imp 707 14019
spec 175 17 1290
spec 14020 1 14021
mp 121 14022 1290
subst 4211 193 5 11810 14023
mp 10072 1290 14024
intro 14025
mp 360 14015 14026
mp 352 14014 14027
subst 12968 193 5 11810 14028
mp 14012 1290 14029
intro 14030
gen 14031
mp 196 13903 14032
intro 14033
dne 14034
mp 13994 1290 14035
intro 14036
spec 97 6 1290
subst 12895 0 1 12578 14038
mp 13994 1290 14039
intro 14040
mp 192 14037 14041
intro 14042
dne 14043
intro 14044
gen 14045
intro 14046
gen 14047
mp 13998 14008 14048
mp 207 13989 14049
intro 14050
imp 13852 89
= 6 193
imp 14053 89
all 14054
imp 14055 89
imp 14052 14056
imp 198 14057
all 14058
imp 13857 89
= 0 193
imp 14061 89
all 14062
imp 14063 89
imp 14060 14064
ind 198
mp 13857 1290 13861
intro 14067
dne 14068
intro 14069
mp 14065 14066 14070
= 193 193
spec 14054 1 1290
refl 193
law 14074
mp 14072 14073 14075
intro 14076
intro 14077
intro 14078
gen 14079
mp 14059 14071 14080
mp 199 14051 14081
intro 14082
mp 186 13888 1290
spec 110 1 1290
spec 109 5 14085
subst 1466 5 1 1290 1468
mp 2983 14086 14087
mp 204 14084 14088
mp 6423 6424 14089
intro 14090
intro 14091
gen 14092
gen 14093
mp 190 14083 14094
intro 14095
nz 1
law 14097
= 13850 11040
+ 1 6
= 14100 11070
= 6 0
imp 14101 14102
+ 1 168
= 14104 13
= 168 5
imp 14105 14106
all 14107
spec 46 193 1290
spec 14108 0 14109
spec 14103 5 14110
= 13869 1
= 1 3037
refl 11040
law 14114
subst 14113 11040 5 11044 14115
subst 11020 5 11040 14116 1290
+ 17 8656
= 14118 1
+ 17 304
= 14120 11029
spec 8740 51 8741
spec 14121 1 14122
subst 14119 9929 11017 11027 14123
= 13869 25
subst 14125 193 304 11084 13874
subst 14112 9928 11017 14124 14126
subst 14112 11017 7 11059 14127
subst 14112 7 11040 14117 14128
mp 14099 14111 14129
mp 13852 14098 14130
mp 89 1290 14131
intro 14132
gen 14133
mp 179 1290 14134
intro 14135
dne 14136
intro 14137
gen 14138
mp 182 14096 14139
intro 14140
spec 13250 1 1290
+ 371 5
= 14143 193
= 1 135
refl 25
law 14146
subst 14145 25 5 1290 14147
subst 1466 5 25 14148 1468
= 14143 1
+ 51 42
s 25
s 135
= 1 14153
= 14153 1
+ 42 51
+ 5 112
+ 14157 51
= 14158 1
+ 1 3282
spec 9930 17 9932
+ 1 3311
+ 5 3316
= 14163 8
refl 14162
law 14165
subst 14164 3311 3282 3315 14166
+ 14157 1
= 14168 8738
spec 22 17 8441
spec 14169 51 14170
subst 14159 14162 14160 14167 14171
subst 14159 14160 14151 14161 14172
s 42
= 1 14158
+ 42 0
s 14176
+ 14157 0
s 14178
= 14179 193
add0 42
law 14181
refl 14177
law 14183
subst 14180 14176 42 14182 14184
addS 42 0
law 14186
subst 14159 14177 14174 14185 14187
refl 14156
law 14189
subst 14175 14156 14174 14188 14190
= 14153 193
spec 3313 1 3314
refl 14152
law 14194
subst 14192 25 42 14193 14195
subst 14155 14174 14156 14191 14196
subst 14155 14156 14151 14173 14197
subst 14154 14152 14151 14198 14195
+ 3284 5
= 14200 1
+ 51 135
= 14202 304
refl 11029
law 14204
subst 14203 25 42 14193 14205
= 13941 3344
spec 10479 17 10480
spec 14207 1 14208
subst 14201 11029 14151 14206 14209
= 14143 13
refl 169
law 14212
subst 14211 168 3282 3331 14213
subst 14150 11028 14151 14210 14214
subst 14150 14151 14152 14199 14215
subst 14144 25 5 14149 14216
mp 170 14142 14217
intro 14218
mp 13252 1290 14219
intro 14220
gen 14221
mp 107 1290 14222
intro 14223
dne 14224
intro 14225
gen 14226
gen 14227
mp 176 14141 14228
intro 14229
spec 130 1 1290
+ 113 5
= 14232 18
= 3366 113
= 3365 112
imp 14234 14235
= 5858 8
= 5857 5
imp 14237 14238
all 14239
spec 40 113 1290
spec 14240 17 14241
spec 14236 5 14242
+ 3365 17
= 14244 1
+ 1 14157
+ 133 5
= 1 14247
= 14247 1
+ 3277 5
= 14250 1
+ 5 3312
spec 32 112 8756
+ 17 3365
= 14254 25
refl 8738
law 14256
subst 14255 113 3312 13749 14257
+ 3277 1
+ 17 128
= 14259 14260
spec 8399 112 8400
spec 14261 1 14262
subst 14251 8738 14252 14258 14263
subst 14251 14252 14246 14253 14264
= 14247 13
spec 8886 5 8887
refl 159
law 14268
subst 14266 135 14157 14267 14269
subst 14249 14168 14246 14265 14270
subst 14248 159 14246 14271 14269
+ 3312 5
+ 13671 17
= 14274 1
+ 1 135
+ 5 133
= 14277 8
refl 14276
law 14279
subst 14278 135 14157 14267 14280
+ 13671 1
= 14282 3347
spec 22 112 8441
spec 14283 5 14284
subst 14275 14276 14246 14281 14285
= 14244 42
refl 14232
law 14288
subst 14287 113 3312 13749 14289
subst 14245 14273 14246 14286 14290
subst 14245 14246 159 14272 14291
subst 14245 159 18 1290 14292
mp 14233 14243 14293
mp 114 14231 14294
intro 14295
mp 132 1290 14296
intro 14297
gen 14298
mp 162 1290 14299
intro 14300
dne 14301
intro 14302
gen 14303
gen 14304
gen 14305
mp 167 14230 14306
intro 14307
+ 1123 1
= 14309 146
imp 14310 89
all 14311
imp 14312 89
+ 3136 1
= 14314 1123
imp 14315 89
all 14316
imp 14317 89
+ 2303 2057
+ 1123 14319
= 14320 146
spec 14316 14319 1290
+ 2281 64
+ 3136 14323
= 14324 1043
= 1 8287
refl 547
law 14327
subst 14326 547 127 1290 14328
subst 7222 127 547 14329 7224
* 8287 5
+ 2281 14331
+ 3136 14332
* 8287 1
= 14333 14334
= 1 3365
refl 113
law 14337
subst 14336 113 17 1290 14338
subst 3869 17 113 14339 3877
= 14333 1
+ 2303 869
+ 2286 14342
+ 64 14343
* 547 113
* 8287 3365
= 1 14346
= 14346 1
+ 5 267
* 14349 3312
+ 17 584
* 14351 13671
= 14352 1
+ 64 2303
+ 2286 869
+ 14354 14355
+ 1416 2281
+ 922 4747
+ 14357 14358
= 14359 1
+ 2303 14355
+ 64 14361
+ 2281 14358
+ 1416 14363
= 14364 9138
+ 2281 8369
+ 922 10464
= 14366 14367
spec 11483 2286 11484
spec 14368 869 14369
refl 14362
law 14371
subst 14365 14361 14343 14370 14372
+ 14357 1
= 14374 13771
spec 9248 2303 9249
spec 14375 14355 14376
subst 14360 14362 14344 14373 14377
* 5 3312
* 267 3312
+ 14379 14380
* 17 13671
* 584 13671
+ 14382 14383
= 14384 1
+ 14354 14380
+ 14357 14383
= 14387 14374
= 14383 1
+ 2285 1123
+ 4623 3136
= 14391 1
+ 2286 1123
+ 922 3136
= 14394 8369
spec 8968 112 8969
refl 14393
law 14397
subst 14395 1123 869 14396 14398
+ 1 3136
= 14391 14400
refl 14390
law 14402
subst 14401 2285 2286 8970 14403
subst 14392 14393 14355 14399 14404
* 584 8
+ 4623 8967
= 14406 14407
* 591 8
* 591 5
+ 14410 1424
= 14409 14411
all 14412
spec 74 267 1290
spec 14413 1 14414
spec 14408 112 14415
subst 14389 14390 14355 14405 14416
refl 14386
law 14418
subst 14388 14380 14355 14417 14419
+ 1 14383
= 14384 14421
= 14382 1
+ 59 2303
+ 69 2281
= 14425 11328
refl 14424
law 14427
subst 14426 59 64 10524 14428
spec 8509 1 8510
spec 72 112 14430
subst 14423 14424 14354 14429 14431
refl 14381
law 14433
subst 14422 14379 14354 14432 14434
subst 14385 14386 14356 14420 14435
* 14351 1
+ 70 8967
= 14437 14438
* 135 1
+ 326 59
= 14440 14441
all 14442
spec 80 5 1290
spec 14443 267 14444
spec 14439 3312 14445
subst 14353 14381 14356 14436 14446
subst 14353 14356 14344 14378 14447
* 14349 113
* 14351 3365
= 14450 14437
refl 14449
law 14452
subst 14451 113 3312 13749 14453
* 1 3365
= 14346 14455
spec 8601 5 8602
refl 14345
law 14458
subst 14456 547 14349 14457 14459
subst 14348 14449 14350 14454 14460
subst 14348 14350 14344 14448 14461
subst 14347 14345 14344 14462 14459
+ 2286 2303
+ 64 14464
+ 869 14465
+ 922 2281
+ 1416 14467
+ 4747 14468
= 14469 1
+ 869 14464
+ 64 14471
+ 4747 14467
+ 1416 14473
= 14474 9138
= 14473 1
+ 869 2303
+ 2286 14477
+ 4747 2281
+ 922 14479
= 14480 8369
+ 4747 1
+ 1 4747
= 14482 14483
spec 15 869 1290
spec 14484 2303 14485
refl 14478
law 14487
subst 14481 14477 14342 14486 14488
+ 4747 8369
+ 922 14482
= 14490 14491
+ 4774 8
+ 4774 1
+ 5 14494
= 14493 14495
all 14496
spec 34 869 1290
spec 14497 2286 14498
spec 14492 2303 14499
subst 14476 14478 14343 14489 14500
refl 14472
law 14502
subst 14475 14471 14343 14501 14503
+ 4747 9138
+ 1416 14482
= 14505 14506
spec 14497 64 14498
spec 14507 14464 14508
subst 14470 14472 14344 14504 14509
* 547 1
+ 2303 14511
+ 869 14512
+ 4747 14332
= 14514 14482
= 14332 1
+ 64 2286
+ 2303 14517
+ 1416 922
+ 2281 14519
= 14520 1
+ 2303 2286
+ 64 14522
+ 2281 922
+ 1416 14524
= 14525 9138
spec 11329 2286 11330
refl 14523
law 14528
subst 14526 14522 14464 14527 14529
spec 13772 2286 13773
subst 14521 14523 14465 14530 14531
= 14332 10464
= 14331 1
* 14349 1
* 14351 5
= 14536 1
+ 59 2285
+ 69 4623
= 14539 1
+ 64 2285
+ 1416 4623
= 14542 9138
refl 14541
law 14544
subst 14543 2285 2286 8970 14545
= 14539 8974
refl 14538
law 14548
subst 14547 59 64 10524 14549
subst 14540 14541 14517 14546 14550
spec 14439 1 14445
subst 14537 14538 14517 14551 14552
= 14331 64
refl 14511
law 14555
subst 14554 547 14349 14457 14556
subst 14534 14535 14517 14553 14557
refl 14512
law 14559
subst 14533 14511 14517 14558 14560
subst 14516 14518 14465 14532 14561
refl 14513
law 14563
subst 14515 14512 14465 14562 14564
+ 1 14332
= 14333 14566
+ 1123 14512
refl 14568
law 14569
subst 14567 1123 869 14396 14570
subst 14341 14513 14466 14565 14571
subst 14341 14466 14344 14510 14572
subst 14341 14344 14345 14463 14573
subst 14335 113 17 14340 14574
subst 14325 547 127 14330 14575
mp 14321 14322 14576
intro 14577
mp 14318 1290 14578
intro 14579
gen 14580
mp 116 1290 14581
intro 14582
dne 14583
mp 14313 1290 14584
intro 14585
gen 14586
mp 131 1290 14587
intro 14588
dne 14589
intro 14590
intro 14591
gen 14592
gen 14593
gen 14594
gen 14595
mp 158 14308 14596
intro 14597
+ 3274 1
= 14599 133
imp 14600 89
all 14601
imp 14602 89
+ 1126 1
= 14604 3274
imp 14605 89
all 14606
imp 14607 89
+ 3274 8
= 14609 133
spec 14606 8 1290
+ 1126 18
= 14612 3312
+ 8287 1
= 14612 14614
= 14612 1
+ 5 3338
+ 1 14617
+ 547 113
+ 8287 3365
= 1 14620
= 14620 1
+ 14349 3312
+ 14351 13671
= 14624 1
+ 1 3338
+ 5 14626
spec 32 3338 8756
+ 267 3312
+ 5 14629
+ 584 13671
+ 17 14631
= 14632 25
= 14631 1
+ 1 3274
+ 5 1126
= 14636 8
spec 8601 112 8602
refl 14635
law 14639
subst 14637 3274 3338 14638 14640
+ 591 8
+ 5 1871
= 14642 14643
all 14644
spec 34 267 1290
spec 14645 1 14646
spec 3303 112 14647
subst 14634 14635 14626 14641 14648
refl 14630
law 14650
subst 14633 14629 14626 14649 14651
+ 14351 1
+ 17 1865
= 14653 14654
spec 8399 267 8400
spec 14655 3312 14656
subst 14625 14630 14627 14652 14657
subst 14625 14627 14618 14628 14658
+ 14349 113
+ 14351 3365
= 14661 14653
refl 14660
law 14663
subst 14662 113 3312 13749 14664
+ 1 3365
= 14620 14666
refl 14619
law 14668
subst 14667 547 14349 14457 14669
subst 14622 14660 14623 14665 14670
subst 14622 14623 14618 14659 14671
subst 14621 14619 14618 14672 14669
+ 3338 13
+ 127 584
+ 14675 8450
= 14676 1
+ 1 14349
+ 112 14678
+ 5 14351
+ 127 14680
= 14681 1
+ 112 14349
+ 1 14683
+ 127 14351
+ 5 14685
= 14686 8
+ 127 25
= 14688 14260
spec 8898 5 8899
spec 14689 267 14690
refl 14684
law 14692
subst 14687 14683 14617 14691 14693
spec 3348 14349 8906
subst 14682 14684 14618 14694 14695
+ 267 13
+ 112 14697
+ 584 8450
+ 127 14699
= 14700 128
= 14699 1
+ 1 547
+ 5 8287
= 14704 8
refl 14703
law 14706
subst 14705 547 14349 14457 14707
spec 3303 5 14647
subst 14702 14703 14678 14708 14709
refl 14698
law 14711
subst 14701 14697 14678 14710 14712
+ 14675 1
+ 127 1865
= 14714 14715
+ 547 1
= 14717 8895
all 14718
spec 23 112 1290
spec 14719 267 14720
spec 14716 13 14721
subst 14677 14698 14679 14713 14722
subst 14677 14679 14618 14696 14723
+ 3338 8
+ 14675 18
= 14726 14714
refl 14725
law 14728
subst 14727 8 13 8698 14729
+ 1 18
= 14612 14731
refl 14609
law 14733
subst 14732 3274 3338 14638 14734
subst 14616 14725 14674 14730 14735
subst 14616 14674 14618 14724 14736
subst 14616 14618 14619 14673 14737
subst 14615 113 17 14340 14738
subst 14613 547 127 14330 14739
mp 14610 14611 14740
intro 14741
mp 14608 1290 14742
intro 14743
gen 14744
mp 116 1290 14745
intro 14746
dne 14747
mp 14603 1290 14748
intro 14749
gen 14750
mp 131 1290 14751
intro 14752
dne 14753
intro 14754
intro 14755
gen 14756
gen 14757
gen 14758
gen 14759
mp 145 14598 14760
intro 14761
= 3346 17
spec 13165 8 1290
+ 267 18
= 14765 1
= 14765 13
= 1 5857
subst 14768 3365 112 1290 5991
refl 112
law 14770
subst 10267 112 3365 14769 14771
+ 1 13671
+ 5857 5
= 1 14774
= 14774 1
+ 6179 5
= 14777 1
+ 5 7255
spec 32 127 8756
+ 17 547
= 14781 25
spec 3292 1 3293
refl 3347
law 14784
subst 14782 128 7255 14783 14785
+ 6179 1
+ 17 3290
= 14787 14788
spec 8399 127 8400
spec 14789 1 14790
subst 14778 3347 14779 14786 14791
subst 14778 14779 14773 14780 14792
= 14774 13
spec 3292 5 3293
refl 3366
law 14796
subst 14794 3365 13671 14795 14797
subst 14776 14282 14773 14793 14798
subst 14775 3366 14773 14799 14797
+ 127 13
+ 267 8450
= 14802 1
+ 5 5857
= 14804 8
refl 14666
law 14806
subst 14805 3365 13671 14795 14807
spec 3304 1 3305
spec 8897 5 14809
subst 14803 14666 14773 14808 14810
= 14765 3290
refl 3346
law 14813
subst 14812 8 13 8698 14814
subst 14766 14801 14773 14811 14815
subst 14766 14773 3366 14800 14816
subst 14767 3365 112 14772 14817
subst 14766 113 17 14340 14818
mp 14763 14764 14819
intro 14820
mp 13167 1290 14821
intro 14822
gen 14823
mp 116 1290 14824
intro 14825
dne 14826
mp 1233 1290 14827
intro 14828
gen 14829
mp 116 1290 14830
intro 14831
dne 14832
intro 14833
intro 14834
gen 14835
gen 14836
gen 14837
mp 126 14762 14838
intro 14839
= 11040 1
spec 106 0 1290
= 3037 1
subst 14843 5 1 1290 11044
mp 14841 14842 14844
intro 14845
intro 14846
gen 14847
gen 14848
mp 111 14840 14849
intro 14850
= 11065 193
spec 100 51 1290
= 1 6
subst 14854 193 304 11084 14075
subst 11069 304 193 14855 11067
mp 14852 14853 14856
intro 14857
gen 14858
mp 103 14851 14859
intro 14860
spec 95 1 1290
spec 3 1 1290
mp 3 14862 14863
intro 14864
gen 14865
mp 98 14861 14866
intro 14867
= 11070 1
spec 90 0 1290
mp 14869 14870 11074
intro 14871
gen 14872
mp 93 14868 14873
intro 14874
* 69 193
* 17 221
= 14876 14877
imp 84 14878
all 14879
* 59 0
* 1 0
* 5 14882
= 14881 14883
ind 84
* 69 0
= 14886 1
* 5 0
* 17 0
= 14889 70
= 1 14888
mul0 1
law 14892
refl 14882
law 14894
subst 14891 14882 0 14893 14895
refl 14888
law 14897
subst 14890 0 14882 14896 14898
= 1 14889
mul0 5
law 14901
subst 14900 14888 0 14902 14898
subst 12572 14888 14883 14899 14903
mul0 59
law 14905
subst 14887 0 14883 14904 14906
mp 14884 14885 14907
* 421 6
= 14909 1
+ 82 69
* 421 5
+ 14912 421
= 14913 1
+ 83 69
+ 11732 421
= 14916 1
+ 59 5
* 17 14918
+ 69 17
* 112 14920
= 14921 326
= 1 13645
mulS 5 1
law 14924
refl 221
law 14926
subst 14923 221 14918 14925 14927
refl 14919
law 14929
subst 14922 14918 221 14928 14930
= 1 14921
+ 69 1
* 112 14933
+ 11732 326
= 14934 14935
spec 9314 59 9315
spec 14936 5 14937
subst 14932 14919 14915 14938 14930
subst 14917 14919 14877 14931 14939
= 14913 10823
refl 14911
law 14942
subst 14941 82 83 1290 14943
subst 14914 14915 14877 14940 14944
mulS 69 1
law 14946
subst 14910 14911 14877 14945 14947
intro 14948
gen 14949
mp 14880 14908 14950
gen 14951
gen 14952
mp 87 14875 14953
intro 14954
+ 112 17
* 14956 5
= 14957 1
* 1 18
* 5 14956
= 14960 1
+ 2225 64
+ 2303 1416
= 14963 1
+ 70 64
+ 148 1416
+ 148 1
= 14966 14967
spec 66 1 1290
spec 65 5 14969
refl 14965
law 14971
subst 14968 64 59 14970 14972
= 14963 13725
spec 65 17 14969
refl 14962
law 14976
subst 14974 2225 70 14975 14977
subst 14964 14965 77 14973 14978
* 5 113
+ 2303 59
= 14980 14981
spec 73 17 8545
spec 14982 5 14983
subst 14961 14962 77 14979 14984
* 14956 1
* 1 14956
= 14986 14987
spec 66 18 1290
spec 14988 1 14989
subst 14958 14959 77 14985 14990
gen 14991
gen 14992
gen 14993
mp 81 14955 14994
intro 14995
* 17 13850
+ 69 220
= 14997 14998
imp 72 14999
all 15000
* 5 11070
+ 59 14888
= 15002 15003
ind 72
* 17 11040
= 15006 1
= 69 1
+ 59 0
+ 69 0
= 15010 14933
refl 15009
law 15012
subst 15011 0 14888 14903 15013
= 1 15010
add0 59
law 15016
subst 15015 15009 59 15017 15013
subst 15008 15009 15003 15014 15018
= 15006 70
refl 15002
law 15021
subst 15020 11070 1 11074 15022
subst 15007 59 15003 15019 15023
mp 15004 15005 15024
* 112 13869
= 15026 1
* 17 9
* 112 13867
= 15029 1
+ 68 17
* 112 18
+ 15032 112
= 15033 1
+ 71 17
+ 421 148
+ 15036 112
= 15037 1
+ 70 17
+ 69 15039
+ 148 112
+ 421 15041
+ 421 1
= 15042 15043
mulS 17 1
law 15045
subst 13565 220 15039 15046 13567
refl 15040
law 15048
subst 15044 15039 220 15047 15049
+ 15036 1
+ 421 14967
= 15051 15052
+ 2279 5
+ 15054 1
+ 2279 8
= 15055 15056
all 15057
spec 23 69 1290
spec 15058 70 15059
spec 15053 17 15060
subst 15038 15040 14998 15050 15061
= 15033 3312
refl 15031
law 15064
subst 15063 68 71 1290 15065
subst 15034 15035 14998 15062 15066
mulS 17 8
law 15068
subst 15030 15031 14998 15067 15069
= 15026 326
refl 14997
law 15072
subst 15071 13850 9 13872 15073
subst 15027 15028 14998 15070 15074
intro 15075
gen 15076
mp 15001 15025 15077
gen 15078
gen 15079
mp 75 14996 15080
intro 15081
= 221 12598
imp 65 15083
all 15084
= 14882 48
ind 65
= 14888 1
* 0 5
= 1 15089
spec 49 1 1290
refl 48
law 15092
subst 15090 48 0 15091 15093
subst 15088 0 48 15094 14893
mp 15086 15087 15095
= 13645 1
= 14920 1
+ 64 5
* 6 17
= 1 15100
spec 62 1 1290
spec 61 5 15102
refl 12598
law 15104
subst 15101 12598 15099 15103 15105
= 14920 42
refl 14918
law 15108
subst 15107 59 64 1290 15109
subst 15098 15099 12598 15106 15110
subst 15097 14918 12598 15111 14925
intro 15112
gen 15113
mp 15085 15096 15114
gen 15115
mp 67 15082 15116
intro 15117
* 6 193
+ 221 193
= 15119 15120
imp 61 15121
all 15122
+ 14882 0
= 12721 15124
ind 61
= 12725 1
+ 14888 0
= 1 15128
add0 14882
law 15130
refl 15124
law 15132
subst 15129 15124 14882 15131 15133
subst 12572 14882 15124 15134 14896
subst 15127 0 15124 15135 12729
mp 15125 15126 15136
* 168 6
= 15138 1
+ 11293 168
= 15140 1
+ 60 6
+ 69 5
+ 15143 168
= 15144 1
+ 60 5
s 15146
+ 15143 17
s 15148
= 15149 1
+ 14918 1
s 15151
+ 14920 5
s 15153
= 15154 1
+ 14918 193
+ 14920 6
= 15157 14100
refl 15156
law 15159
subst 15158 14918 221 14928 15160
= 1 15157
addS 14918 1
law 15163
subst 15162 15156 15152 15164 15160
subst 15155 15156 15120 15161 15165
= 15149 193
+ 15143 1
+ 14933 5
= 15168 15169
+ 517 1
+ 15043 5
= 15171 15172
all 15173
spec 29 59 1290
spec 15174 1 15175
spec 15170 5 15176
refl 15147
law 15178
subst 15167 15146 15151 15177 15179
subst 15150 15152 15120 15166 15180
addS 60 5
law 15182
subst 15145 15147 15120 15181 15183
= 15140 14104
subst 15185 58 60 1290 12849
subst 15141 15142 15120 15184 15186
mulS 6 1
law 15188
subst 15139 12847 15120 15187 15189
intro 15190
gen 15191
mp 15123 15137 15192
gen 15193
mp 63 15118 15194
intro 15195
* 51 193
= 15197 193
imp 56 15198
all 15199
* 51 0
= 15201 0
ind 56
mul0 51
law 15204
mp 15202 15203 15205
* 51 6
= 15207 1
+ 55 51
+ 233 51
= 15210 1
+ 55 0
s 15212
+ 233 0
s 15214
= 15215 1
s 55
= 234 193
refl 15217
law 15219
subst 15218 55 1 1290 15220
= 15215 193
add0 55
law 15223
refl 15213
law 15225
subst 15222 15212 55 15224 15226
subst 15216 15217 193 15221 15227
addS 55 0
law 15229
subst 15211 15213 193 15228 15230
mulS 51 1
law 15232
subst 15208 15209 193 15231 15233
intro 15234
gen 15235
mp 15200 15206 15236
mp 57 15196 15237
intro 15238
= 8492 1
+ 14882 1
+ 14888 5
= 15242 1
= 15242 13
refl 15241
law 15245
subst 15244 14882 0 14893 15246
subst 15243 2 1 14863 15247
mulS 1 0
law 15249
subst 15240 15241 1 15248 15250
gen 15251
mp 54 15239 15252
intro 15253
* 0 193
= 15255 0
imp 49 15256
all 15257
* 0 0
= 15259 0
ind 49
mul0 0
law 15262
mp 15260 15261 15263
* 0 6
= 15265 1
+ 48 0
+ 15089 0
= 15268 1
add0 48
law 15270
subst 15269 48 0 1290 15271
mulS 0 1
law 15273
subst 15266 15267 0 15272 15274
intro 15275
gen 15276
mp 15258 15264 15277
mp 50 15254 15278
intro 15279
= 113 25
imp 15281 3865
= 128 8
imp 15283 13578
all 15284
spec 40 17 1290
spec 15285 5 15286
spec 15282 1 15287
= 135 1
= 14157 1
spec 14 5 11066
subst 15290 13 8 15291 1290
subst 15289 42 8 15292 14193
mp 36 15288 15293
intro 15294
gen 15295
gen 15296
gen 15297
mp 47 15280 15298
intro 15299
+ 17 193
= 15301 13850
imp 15302 37
imp 38 15303
all 15304
= 11040 11070
imp 15306 104
ind 38
subst 14843 11070 1 11074 1290
subst 3696 11040 1 15309 14116
intro 15310
mp 15307 15308 15311
= 14152 9
inj 25 8
law 15314
+ 112 6
= 15316 1
subst 15317 13850 9 13872 1290
= 1 15316
addS 17 1
law 15320
refl 15301
law 15322
subst 15319 15301 14152 15321 15323
subst 14155 15301 9 15318 15324
mp 15313 15315 15325
mp 36 1290 15326
intro 15327
intro 15328
gen 15329
mp 15305 15312 15330
gen 15331
gen 15332
mp 41 15300 15333
intro 15334
+ 112 18
= 15336 1
+ 14956 5
= 15338 1
+ 8450 1
+ 17 112
+ 15341 1
= 15342 9165
spec 8399 17 8400
spec 15343 1 15344
= 15338 13
spec 3313 5 3314
refl 19
law 15348
subst 15346 18 8450 15347 15349
subst 15339 15340 31 15345 15350
= 1 15338
+ 14956 1
= 15353 9164
spec 3368 5 3369
spec 15354 1 15355
subst 15352 19 20 15356 15349
subst 15337 19 31 15351 15357
gen 15358
gen 15359
gen 15360
mp 35 15335 15361
intro 15362
+ 17 13
+ 135 17
= 1 15365
spec 3368 1 3369
spec 8398 5 15367
refl 26
law 15369
subst 15366 26 15364 15368 15370
= 15336 113
refl 20
law 15373
subst 15372 8 13 8698 15374
subst 15337 15364 26 15371 15375
subst 15339 20 26 15376 15356
gen 15377
gen 15378
gen 15379
mp 30 15363 15380
intro 15381
+ 18 193
+ 17 13850
= 15383 15384
imp 21 15385
all 15386
+ 8 0
+ 5 11070
= 15388 15389
ind 21
+ 18 0
= 15392 1
= 18 25
= 1 11040
refl 11070
law 15396
subst 15395 11070 1 11074 15397
refl 8
law 15399
subst 15394 1 11070 15398 15400
add0 8
law 15402
subst 15393 8 15389 15401 15403
mp 15390 15391 15404
+ 14956 6
= 15406 1
s 19
s 15338
= 15409 1
s 20
s 15336
= 15412 1
+ 17 9
+ 112 13867
= 15415 113
refl 15414
law 15417
subst 15416 9 13850 13875 15418
= 1 15415
addS 17 8
law 15421
subst 15420 15414 15411 15422 15418
subst 15413 15414 15384 15419 15423
= 15409 193
refl 15408
law 15426
subst 15425 19 20 1290 15427
subst 15410 15411 15384 15424 15428
addS 18 1
law 15430
subst 15407 15408 15384 15429 15431
intro 15432
gen 15433
mp 15387 15405 15434
gen 15435
gen 15436
mp 24 15382 15437
intro 15438
= 13850 11012
imp 14 15440
all 15441
= 11070 2
ind 14
+ 0 5
= 1 15445
refl 2
law 15447
subst 15446 2 1 14863 15448
subst 14841 1 2 15449 11074
mp 15443 15444 15450
s 13
= 1 11015
spec 11 1 1290
spec 10 5 15454
subst 15453 11012 15452 15455 11086
= 13867 193
refl 9
law 15458
subst 15457 8 13 1290 15459
subst 13868 15452 11012 15456 15460
subst 14112 9 11012 15461 13872
intro 15462
gen 15463
mp 15442 15451 15464
gen 15465
mp 16 15439 15466
intro 15467
+ 6 193
s 13850
= 15469 15470
imp 10 15471
all 15472
+ 193 0
= 15474 11071
ind 10
+ 6 0
= 15477 1
subst 14053 1 11070 15398 14075
add0 193
law 15480
subst 15478 193 11071 15479 15481
mp 15475 15476 15482
+ 168 6
= 15484 1
s 7
s 11018
= 15487 1
s 9
s 13867
= 15490 193
refl 15489
law 15492
subst 15491 9 13850 13875 15493
= 15487 193
refl 15486
law 15496
subst 15495 7 9 1290 15497
subst 15488 15489 15470 15494 15498
addS 6 1
law 15500
subst 15485 15486 15470 15499 15501
intro 15502
gen 15503
mp 15473 15483 15504
gen 15505
mp 12 15468 15506
intro 15507
+ 0 193
= 15509 193
imp 3 15510
all 15511
+ 0 0
= 15513 0
ind 3
add0 0
law 15516
mp 15514 15515 15517
+ 0 6
= 15519 1
s 2
s 15445
= 15522 193
refl 15521
law 15524
subst 15523 2 1 1290 15525
addS 0 1
law 15527
subst 15520 15521 193 15526 15528
intro 15529
gen 15530
mp 15512 15518 15531
mp 4 15508 15532"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 * n4) = n2))) → ((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False))) → ((∀ n5 : Nat, (((n1 + n5) = n3) → False)) → False)) → ((((∀ n5 : Nat, (((n1 + n5) = n3) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → ((n5 * n4) = n2))) → (((∃ n5 : Nat, ((n0 * n5) = n4)) → False) → (((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 * n6) = n2)))) → (∃ n5 : Nat, ((n1 + n5) = n3))) ∧ ((∃ n5 : Nat, ((n1 + n5) = n3)) → (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 * n6) = n2))))))))))))))) :=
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
