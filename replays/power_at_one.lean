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
= 24 1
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
v n5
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
* 2 5
s 74
= 73 75
imp 76 9
all 77
imp 78 9
* 3 75
+ 80 31
= 13 81
imp 82 9
all 83
imp 84 9
imp 85 9
imp 79 86
imp 87 9
imp 88 9
imp 71 89
imp 90 9
imp 91 9
imp 22 92
imp 93 9
imp 94 9
all 95
imp 96 9
imp 97 9
all 98
imp 99 9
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
s 51
+ 758 1
* 51 5
s 760
= 759 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 51
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
* 5 519
s 775
+ 776 1
s 168
* 778 112
s 779
= 777 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 775
= 127 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
imp 325 793
imp 683 794
all 795
all 796
imp 679 89
imp 797 798
imp 799 89
imp 800 89
imp 774 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
s 512
= 169 810
imp 811 89
all 812
imp 813 89
imp 814 794
all 815
all 816
* 112 364
s 818
+ 819 1
s 561
* 821 5
s 822
= 820 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 818
= 17 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 836 89
imp 817 837
imp 838 89
imp 839 89
imp 774 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 809 848
all 849
all 850
all 851
= 169 0
imp 853 89
all 854
imp 855 89
* 5 364
s 857
+ 858 1
= 859 780
imp 860 89
all 861
imp 862 89
+ 785 857
= 127 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 863 869
imp 870 89
imp 325 871
imp 856 872
all 873
all 874
imp 774 89
imp 875 876
imp 877 89
imp 878 89
imp 774 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
all 887
= 169 51
imp 889 89
all 890
imp 891 89
* 5 512
s 893
+ 894 1
= 895 780
imp 896 89
all 897
imp 898 89
+ 785 893
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
imp 325 907
imp 892 908
all 909
all 910
* 758 5
s 912
= 665 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 112
= 17 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 89
imp 911 927
imp 928 89
imp 929 89
imp 774 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
hyp
spec 56 1 939
imp 856 908
all 941
all 942
= 665 761
imp 944 89
all 945
imp 946 89
+ 766 112
= 17 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 947 953
imp 954 89
imp 955 89
imp 943 956
imp 957 89
imp 958 89
imp 774 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
* 112 127
s 968
+ 969 1
= 970 913
imp 971 89
all 972
imp 973 89
+ 918 968
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 974 980
imp 981 89
imp 982 89
imp 911 983
imp 984 89
imp 985 89
imp 774 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 967 994
spec 851 1 939
spec 850 0 996
spec 995 51 997
spec 887 1 939
mp 887 998 999
subst 938 55 1 940 1000
gen 1001
intro 1002
= 51 767
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 765 1008
imp 1009 89
= 51 318
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 307 1015
imp 1016 89
* 5 127
s 1018
+ 1019 1
= 1020 780
imp 1021 89
all 1022
imp 1023 89
+ 785 1018
= 51 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1024 1030
imp 1031 89
imp 1017 1032
imp 856 1033
all 1034
all 1035
imp 1010 89
imp 1036 1037
imp 1038 89
imp 1039 89
imp 1010 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
spec 885 51 939
* 51 51
s 1047
= 759 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 51
= 51 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
* 168 51
s 1062
= 7 1063
imp 1064 89
all 1065
imp 1066 89
* 1 1063
+ 1068 5
= 51 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1067 1074
imp 1075 89
* 5 112
s 1077
+ 1078 1
* 778 51
s 1080
= 1079 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 1077
= 51 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
imp 1076 1094
imp 856 1095
all 1096
all 1097
imp 1061 89
imp 1098 1099
imp 1100 89
imp 1101 89
imp 1061 1102
imp 1103 89
spec 1043 51 939
+ 758 0
= 1106 1048
spec 1050 0 939
= 1106 1
+ 51 51
= 1 1048
= 1048 1
= 1 1110
= 1110 1
+ 51 0
s 1115
= 1116 193
add0 51
law 1118
refl 1116
law 1120
subst 1117 1115 51 1119 1121
addS 51 0
law 1123
subst 1114 1116 758 1122 1124
refl 1110
law 1126
subst 1113 1110 758 1125 1127
= 1048 193
spec 56 51 939
refl 1048
law 1131
subst 1129 1047 51 1130 1132
subst 1112 758 1110 1128 1133
subst 1111 1048 1110 1134 1132
+ 1110 0
add0 1110
law 1137
+ 1 0
= 1106 1139
refl 1106
law 1141
subst 1140 758 1110 1128 1142
subst 1109 1136 1110 1138 1143
subst 1109 1110 1048 1135 1144
mp 1107 1108 1145
intro 1146
mp 1052 939 1147
* 0 1048
+ 1149 51
= 51 1150
spec 1056 0 939
= 1 1150
= 1150 1
+ 0 51
spec 3 51 939
+ 1 51
= 1150 1157
= 1149 1
* 0 1110
spec 49 1110 939
= 1149 48
refl 1149
law 1163
subst 1162 1048 1110 1134 1164
subst 1159 1160 0 1161 1165
refl 1150
law 1167
subst 1158 1149 0 1166 1168
subst 1154 1155 51 1156 1169
subst 1153 1150 51 1170 1168
mp 1151 1152 1171
intro 1172
mp 1058 1148 1173
intro 1174
mp 1061 939 1175
= 169 17
imp 1177 89
all 1178
imp 1179 89
spec 181 5 939
= 2 17
imp 1182 89
all 1183
imp 1184 89
= 665 0
imp 1186 89
all 1187
imp 1188 89
= 665 5
imp 1190 89
all 1191
imp 1192 89
imp 97 1193
imp 1189 1194
= 562 17
imp 1196 89
all 1197
imp 1198 89
= 562 5
imp 1200 89
all 1201
imp 1202 89
imp 108 1203
imp 1199 1204
all 1205
spec 125 6 939
spec 1206 0 1207
spec 1195 5 1208
mp 856 1209 939
spec 97 5 939
mp 1185 1210 1211
mp 1180 1181 1212
intro 1213
dne 1214
intro 1215
intro 1216
gen 1217
gen 1218
mp 1098 939 1219
mp 1061 1220 1175
intro 1221
mp 1101 1176 1222
intro 1223
mp 1104 1105 1224
intro 1225
mp 1045 1046 1226
intro 1227
gen 1228
mp 888 1003 1229
intro 1230
s 519
= 169 1232
imp 1233 89
all 1234
imp 1235 89
* 5 690
s 1237
+ 1238 1
= 1239 780
imp 1240 89
all 1241
imp 1242 89
+ 785 1237
= 127 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1243 1249
imp 1250 89
imp 325 1251
imp 1236 1252
all 1253
all 1254
* 127 512
s 1256
+ 1257 1
s 563
* 1259 5
s 1260
= 1258 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 1256
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1255 1275
imp 1276 89
imp 1277 89
imp 774 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
s 690
= 169 1287
imp 1288 89
all 1289
imp 1290 89
* 5 723
s 1292
+ 1293 1
= 1294 780
imp 1295 89
all 1296
imp 1297 89
+ 785 1292
= 127 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1298 1304
imp 1305 89
imp 325 1306
imp 1291 1307
all 1308
all 1309
* 364 519
s 1311
+ 1312 1
s 810
* 1314 5
s 1315
= 1313 1316
imp 1317 89
all 1318
imp 1319 89
* 1 1316
+ 1321 1311
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1320 1327
imp 1328 89
imp 1329 89
imp 1310 1330
imp 1331 89
imp 1332 89
imp 774 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 7 381
imp 1342 89
all 1343
imp 1344 89
* 1 381
+ 1346 5
= 512 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1345 1352
imp 1353 89
imp 1354 325
imp 1291 1355
all 1356
all 1357
imp 1358 89
imp 1329 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
s 1232
* 1367 5
s 1368
= 665 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 112
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
s 723
= 169 1383
imp 1384 89
all 1385
imp 1386 89
imp 528 325
imp 1387 1388
all 1389
all 1390
imp 1391 89
imp 1382 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
* 17 127
= 723 692
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 689 1406
imp 1407 89
imp 1408 325
imp 683 1409
all 1410
all 1411
imp 1412 89
imp 679 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
all 1421
all 1422
spec 715 5 939
spec 1423 1 1424
spec 713 283 1425
spec 1400 1401 1426
v n10
* 5 1428
s 1429
+ 1430 1
= 1431 780
imp 1432 89
all 1433
imp 1434 89
+ 785 1429
= 127 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 325 1443
imp 1387 1444
all 1445
all 1446
* 512 690
s 1448
+ 1449 1
= 1450 1369
imp 1451 89
all 1452
imp 1453 89
+ 1374 1448
= 17 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1454 1460
imp 1461 89
imp 1462 89
imp 1447 1463
imp 1464 89
imp 1465 89
imp 774 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
s 1428
= 169 1475
imp 1476 89
all 1477
imp 1478 89
v n11
* 5 1480
s 1481
+ 1482 1
= 1483 780
imp 1484 89
all 1485
imp 1486 89
+ 785 1481
= 127 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
imp 325 1495
imp 1479 1496
all 1497
all 1498
* 519 723
s 1500
+ 1501 1
s 1287
* 1503 5
s 1504
= 1502 1505
imp 1506 89
all 1507
imp 1508 89
* 1 1505
+ 1510 1500
= 17 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1509 1516
imp 1517 89
imp 1518 89
imp 1499 1519
imp 1520 89
imp 1521 89
imp 774 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
= 112 767
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 765 1535
imp 1536 89
= 364 318
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 307 1542
imp 1543 89
= 364 1436
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1435 1549
imp 1550 89
imp 1544 1551
imp 1387 1552
all 1553
all 1554
= 112 1455
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1454 1560
imp 1561 89
imp 1562 89
imp 1555 1563
imp 1564 89
imp 1565 89
imp 1537 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
spec 1528 5 939
spec 1569 1 939
* 51 112
s 1574
= 759 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 51
= 127 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1579 1586
imp 1587 89
= 216 810
imp 1589 89
all 1590
imp 1591 89
= 216 1232
imp 1593 89
all 1594
imp 1595 89
* 51 127
s 1597
= 7 1598
imp 1599 89
all 1600
imp 1601 89
* 1 1598
+ 1603 5
= 364 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1602 1609
imp 1610 89
* 51 17
s 1612
= 7 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 5
= 112 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1611 1626
imp 1596 1627
spec 1357 0 939
spec 1628 51 1629
spec 220 364 939
mp 1592 1630 1631
mp 1588 1632 939
mp 774 939 1633
= 5 519
imp 1635 89
= 169 690
imp 1637 89
all 1638
imp 1639 89
* 778 364
s 1641
= 1294 1642
imp 1643 89
all 1644
imp 1645 89
* 1 1642
+ 1647 1292
= 512 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1646 1653
imp 1654 89
+ 778 1
= 1656 1287
imp 1657 89
all 1658
imp 1659 89
s 283
+ 1661 1
= 1662 1383
imp 1663 89
all 1664
imp 1665 89
* 1661 512
s 1667
= 7 1668
imp 1669 89
all 1670
imp 1671 89
* 1 1668
+ 1673 5
= 519 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1672 1679
imp 1680 89
* 1661 127
s 1682
= 7 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 5
= 364 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1681 1696
imp 1666 1697
* 1 690
imp 699 1354
imp 1479 1700
all 1701
spec 1702 6 939
spec 1698 1699 1703
= 1662 6
imp 1705 89
all 1706
imp 1707 89
imp 1193 1708
spec 175 6 939
spec 1709 519 1710
mp 1640 1711 939
mp 1660 1704 1712
= 665 723
imp 1714 89
all 1715
imp 1716 89
* 283 512
s 1718
= 7 1719
imp 1720 89
all 1721
imp 1722 89
* 1 1719
+ 1724 5
= 519 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1723 1730
imp 1731 89
= 1431 1668
imp 1733 89
all 1734
imp 1735 89
+ 1673 1429
= 519 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1736 1742
imp 1743 89
imp 1732 1744
imp 1717 1745
= 169 1428
imp 1747 89
all 1748
imp 1749 89
* 778 519
s 1751
= 1483 1752
imp 1753 89
all 1754
imp 1755 89
* 1 1752
+ 1757 1481
= 690 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1756 1763
imp 1764 89
imp 699 1765
imp 1750 1766
all 1767
spec 1768 5 939
spec 1746 1 1769
mp 1640 1770 939
all 1702
s 1480
= 169 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 733
all 1778
all 1779
= 665 1383
imp 1781 89
all 1782
imp 1783 89
imp 624 1732
imp 1784 1785
imp 1780 1786
v n12
s 1788
= 169 1789
imp 1790 89
all 1791
imp 1792 89
* 168 723
s 1794
= 7 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 5
= 1428 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
imp 1808 699
imp 1793 1809
all 1810
all 1811
imp 1354 699
imp 1479 1813
imp 1812 1814
all 1815
* 168 1428
s 1817
= 7 1818
imp 1819 89
all 1820
imp 1821 89
* 1 1818
+ 1823 5
= 1480 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1822 1829
imp 1830 89
imp 1831 732
imp 511 1832
all 1833
all 1834
imp 528 732
imp 740 1836
imp 1835 1837
all 1838
all 1839
* 168 1480
s 1841
= 7 1842
imp 1843 89
all 1844
imp 1845 89
* 1 1842
+ 1847 5
= 1788 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1846 1853
imp 1854 89
= 1428 521
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 518 1860
imp 1861 89
imp 1855 1862
imp 511 1863
all 1864
all 1865
= 690 643
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 641 1871
imp 1872 89
imp 1873 1808
imp 740 1874
imp 1866 1875
all 1876
all 1877
all 1878
* 168 1788
s 1880
= 7 1881
imp 1882 89
all 1883
imp 1884 89
v n13
* 1 1881
+ 1887 5
= 1886 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1885 1893
imp 1894 89
imp 1895 528
imp 511 1896
all 1897
all 1898
imp 747 1831
imp 740 1900
imp 1899 1901
all 1902
all 1903
all 1904
all 1905
v n14
= 1907 725
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 722 1912
imp 1913 89
imp 1914 528
imp 511 1915
all 1916
all 1917
= 1788 521
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 518 1923
imp 1924 89
imp 747 1925
imp 740 1926
imp 1918 1927
all 1928
all 1929
all 1930
all 1931
all 1932
spec 756 364 939
spec 1933 127 1934
spec 1906 112 1935
spec 1879 17 1936
spec 1840 1232 1937
spec 1816 5 1938
spec 1787 1 1939
mp 1772 1940 939
mp 1291 1941 939
mp 325 1942 939
mp 1354 1771 1943
mp 1655 1713 1944
intro 1945
= 25 690
imp 1947 89
all 1948
imp 1949 89
= 17 1
imp 1951 89
imp 1952 1193
imp 121 1953
spec 210 5 939
spec 1954 519 1955
= 665 6
imp 1957 89
all 1958
imp 1959 89
imp 1960 121
spec 252 5 939
spec 1961 519 1962
mp 1291 1963 939
mp 1950 1956 1964
mp 1636 1965 939
mp 1640 1946 1966
mp 1306 939 1967
intro 1968
* 17 1428
s 1970
+ 1971 1
s 6
* 1973 127
s 1974
= 1972 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 1970
= 364 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
= 1 17
refl 5
law 1990
subst 1989 5 519 939 1991
s 1383
* 1993 127
s 1994
= 1431 1995
imp 1996 89
all 1997
imp 1998 89
* 1 1995
+ 2000 1429
= 364 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 1999 2006
imp 2007 89
* 1287 112
s 2009
= 7 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 5
= 127 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
+ 1232 1
= 2024 2010
imp 2025 89
all 2026
imp 2027 89
+ 2015 519
= 127 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2028 2034
imp 2035 89
+ 1287 1
* 1383 127
s 2038
= 2037 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 690
= 364 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
= 7 2039
imp 2053 89
all 2054
imp 2055 89
+ 2044 5
= 364 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
= 519 1
imp 2064 2065
imp 2052 2066
* 1475 364
s 2068
= 169 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 17
= 512 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
= 7 2069
imp 2083 89
all 2084
imp 2085 89
+ 2074 5
= 512 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 2094 104
imp 2082 2095
all 2096
= 169 1719
imp 2098 89
all 2099
imp 2100 89
+ 1724 17
= 519 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2101 2107
imp 2108 89
imp 1732 104
imp 2109 2110
all 2111
all 2112
= 690 462
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 460 2118
imp 2119 89
= 690 617
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 616 2125
imp 2126 89
imp 2127 104
imp 2120 2128
all 2129
all 2130
all 2131
spec 630 112 939
spec 2132 17 2133
spec 2113 519 2134
spec 2097 512 2135
spec 2067 1 2136
* 1287 364
s 2138
= 2024 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 519
= 512 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
= 2037 1287
imp 2153 89
all 2154
imp 2155 89
+ 1383 1
= 2157 1383
imp 2158 89
all 2159
imp 2160 89
* 1383 512
s 2162
= 7 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 5
= 519 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
imp 2176 2064
imp 2161 2177
spec 1702 519 939
spec 2178 512 2179
spec 92 1232 939
mp 2156 2180 2181
mp 2152 2182 939
mp 2036 2137 2183
= 169 425
imp 2185 89
all 2186
imp 2187 89
* 1 425
+ 2189 17
= 364 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
subst 2197 5 519 939 939
mp 2023 2184 2198
subst 2008 512 1 2199 939
subst 1988 519 5 1992 2200
mp 1306 939 2201
intro 2202
mp 1636 1969 2203
intro 2204
dne 2205
intro 2206
intro 2207
gen 2208
gen 2209
mp 1310 939 2210
mp 1329 2211 939
intro 2212
mp 1332 1634 2213
intro 2214
mp 1335 1573 2215
intro 2216
mp 1571 1572 2217
intro 2218
intro 2219
mp 1358 939 939
intro 2221
intro 2222
mp 1360 939 2223
intro 2224
dne 2225
mp 1358 2220 2226
intro 2227
mp 1329 939 939
intro 2229
intro 2230
mp 1360 939 2231
intro 2232
dne 2233
mp 1329 2228 2234
intro 2235
mp 1361 2236 939
mp 1530 939 2237
intro 2238
gen 2239
mp 1363 939 2240
intro 2241
dne 2242
mp 1474 939 2243
intro 2244
gen 2245
mp 1366 1427 2246
intro 2247
dne 2248
intro 2249
mp 679 939 939
intro 2251
intro 2252
mp 799 939 2253
intro 2254
dne 2255
mp 679 2250 2256
intro 2257
mp 797 939 939
intro 2259
intro 2260
mp 799 939 2261
intro 2262
dne 2263
mp 797 2258 2264
intro 2265
mp 800 939 939
intro 2267
intro 2268
mp 802 939 2269
intro 2270
dne 2271
mp 800 2266 2272
intro 2273
mp 774 939 939
intro 2275
intro 2276
mp 802 939 2277
intro 2278
dne 2279
mp 774 2274 2280
intro 2281
mp 803 2282 939
mp 1341 939 2283
intro 2284
gen 2285
mp 805 939 2286
intro 2287
dne 2288
mp 1286 939 2289
intro 2290
gen 2291
mp 808 939 2292
intro 2293
dne 2294
intro 2295
gen 2296
gen 2297
gen 2298
mp 852 1231 2299
intro 2300
* 283 519
s 2302
= 7 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 5
= 690 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
imp 2316 89
all 2317
imp 732 89
all 2319
imp 2320 89
= 1428 318
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 307 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
all 2331
spec 335 512 939
spec 2332 364 2333
spec 2321 5 2334
= 169 2303
imp 2336 89
all 2337
imp 2338 89
+ 2308 17
= 690 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2339 2345
imp 2346 89
* 561 690
s 2348
= 7 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 5
= 723 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
= 169 384
imp 2363 89
all 2364
imp 2365 89
* 1 384
+ 2367 17
= 512 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
= 7 384
imp 2376 89
all 2377
imp 2378 89
+ 2367 5
= 512 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
* 561 512
s 2388
= 169 2389
imp 2390 89
all 2391
imp 2392 89
* 1 2389
+ 2394 17
= 519 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2393 2400
imp 2401 89
= 7 2389
imp 2403 89
all 2404
imp 2405 89
+ 2394 5
= 519 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2406 2412
imp 2413 89
imp 2414 104
imp 2402 2415
* 563 519
s 2417
= 169 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 17
= 690 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
= 7 2418
imp 2432 89
all 2433
imp 2434 89
+ 2423 5
= 690 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
imp 2443 104
imp 2431 2444
all 2445
* 283 690
s 2447
= 169 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 17
= 723 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
= 7 2448
imp 2462 89
all 2463
imp 2464 89
+ 2453 5
= 723 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 2473 104
imp 2461 2474
all 2475
all 2476
= 1428 462
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 460 2482
imp 2483 89
= 1428 617
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 616 2489
imp 2490 89
imp 2491 104
imp 2484 2492
all 2493
all 2494
all 2495
spec 630 364 939
spec 2496 127 2497
spec 2477 17 2498
spec 2446 1 2499
spec 2416 5 2500
= 665 127
imp 2502 89
all 2503
imp 2504 89
= 562 364
imp 2506 89
all 2507
imp 2508 89
imp 2362 2414
imp 2509 2510
imp 683 1809
all 2512
spec 2513 17 939
spec 2511 1 2514
mp 2505 2515 939
mp 2316 2516 939
mp 2387 2501 2517
mp 2375 2518 939
subst 2362 1 5 2519 939
mp 2347 939 2520
intro 2521
gen 2522
mp 2318 2335 2523
intro 2524
dne 2525
intro 2526
intro 2527
intro 2528
gen 2529
gen 2530
gen 2531
gen 2532
gen 2533
gen 2534
gen 2535
mp 757 2301 2536
intro 2537
imp 363 268
imp 229 2539
all 2540
+ 364 17
+ 2542 1
= 2543 5
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
imp 2550 89
imp 229 2551
imp 2552 89
imp 2553 89
all 2554
+ 512 112
+ 2556 1
= 2557 5
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 271 2562
imp 2563 89
imp 2564 89
imp 229 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
spec 281 113 939
spec 2570 5 2571
* 563 5
s 2573
= 562 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 127
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
= 169 519
imp 2588 89
all 2589
imp 2590 89
imp 732 325
imp 2591 2592
all 2593
all 2594
imp 2595 89
imp 2587 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 699 650
imp 683 2605
all 2606
all 2607
imp 2608 89
all 2609
+ 364 1
= 2611 5
imp 2612 89
all 2613
imp 2614 89
= 8 364
imp 2616 89
all 2617
imp 2618 89
imp 2619 268
imp 229 2620
all 2621
+ 512 1
= 2623 5
imp 2624 89
all 2625
imp 2626 89
imp 732 650
imp 2591 2628
all 2629
all 2630
imp 2631 89
all 2632
imp 2633 89
imp 2627 2634
imp 2622 2635
imp 229 2636
+ 519 1
= 2638 5
imp 2639 89
all 2640
imp 2641 89
imp 1808 650
imp 511 2643
all 2644
all 2645
imp 2646 89
all 2647
imp 2648 89
imp 2642 2649
imp 271 2650
imp 229 2651
all 2652
+ 690 1
= 2654 5
imp 2655 89
all 2656
imp 2657 89
= 1480 521
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 518 2663
imp 2664 89
imp 2665 650
imp 511 2666
all 2667
all 2668
imp 2669 89
all 2670
imp 2671 89
imp 2658 2672
imp 271 2673
imp 229 2674
all 2675
all 2676
spec 663 127 939
spec 2677 112 2678
spec 2653 17 2679
spec 2637 1 2680
mp 229 2681 939
mp 2541 2682 939
= 2611 2542
imp 2684 89
all 2685
imp 2686 89
= 2623 2556
imp 2688 89
all 2689
imp 2690 89
imp 2561 2627
imp 2691 2692
= 2638 17
imp 2694 89
all 2695
imp 2696 89
imp 108 2642
imp 2697 2698
all 2699
+ 127 5
spec 125 127 939
spec 2700 2701 2702
spec 2693 1 2703
= 2701 2701
spec 2685 5 939
refl 2701
law 2707
mp 2705 2706 2708
intro 2709
mp 2687 2704 2710
mp 2547 2711 939
mp 2615 2683 2712
+ 563 1
* 810 5
s 2715
= 2714 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 364
= 17 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
imp 1808 325
imp 1640 2730
all 2731
all 2732
imp 2733 89
imp 2729 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
* 563 112
s 2743
= 562 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 127
= 5 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
= 127 1347
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 1345 2762
imp 2763 89
= 112 1347
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 1345 2769
imp 2770 89
imp 2764 2771
imp 2591 2772
all 2773
all 2774
imp 2775 89
imp 2757 2776
imp 2777 89
imp 2778 89
all 2779
imp 2619 416
imp 229 2781
all 2782
= 8 512
imp 2784 89
all 2785
imp 2786 89
imp 2787 497
imp 229 2788
all 2789
* 810 127
s 2791
= 169 2792
imp 2793 89
all 2794
imp 2795 89
* 1 2792
+ 2797 17
= 5 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2796 2803
imp 2804 89
= 364 521
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 518 2810
imp 2811 89
imp 2812 535
imp 1640 2813
all 2814
all 2815
imp 2816 89
imp 2805 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 264 2822
imp 2790 2823
imp 493 2824
imp 264 368
imp 229 2826
all 2827
= 5 2368
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2366 2833
imp 2834 89
= 512 692
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 689 2840
imp 2841 89
= 112 692
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 689 2847
imp 2848 89
imp 2842 2849
imp 511 2850
all 2851
all 2852
imp 2853 89
imp 2835 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 363 2859
imp 2828 2860
imp 359 2861
all 2862
spec 551 1 939
spec 550 5 2864
spec 2863 112 2865
spec 2825 17 2866
mp 225 2867 939
mp 2783 2868 939
= 2557 17
imp 2870 89
all 2871
imp 2872 89
= 113 2556
imp 2874 89
all 2875
imp 2876 89
+ 519 127
= 128 2878
imp 2879 89
all 2880
imp 2881 89
+ 2878 1
= 2883 5
imp 2884 89
all 2885
imp 2886 89
imp 2887 635
imp 2882 2888
= 2611 17
imp 2890 89
all 2891
imp 2892 89
imp 108 2615
imp 2893 2894
all 2895
spec 125 17 939
spec 2896 2542 2897
spec 2889 5 2898
+ 17 364
= 2900 2542
spec 2875 364 939
+ 1 112
= 113 2903
spec 15 17 939
spec 2904 364 2905
mp 2901 2902 2906
intro 2907
mp 2877 2899 2908
mp 2873 2909 939
mp 117 2869 2910
+ 810 1
* 1232 5
s 2913
= 2912 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 512
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
= 169 723
imp 2928 89
all 2929
imp 2930 89
imp 1831 325
imp 2931 2932
all 2933
all 2934
imp 2935 89
imp 2927 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
spec 2942 1 939
imp 732 2771
imp 2591 2946
all 2947
all 2948
imp 2949 89
imp 2757 2950
imp 2951 89
spec 2737 17 939
mp 2757 939 939
= 665 690
imp 2955 89
all 2956
imp 2957 89
= 364 1725
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 1723 2963
imp 2964 89
= 127 1725
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 1723 2970
imp 2971 89
imp 2965 2972
imp 2958 2973
= 364 692
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 689 2979
imp 2980 89
imp 2842 2981
imp 2931 2982
all 2983
spec 2984 5 939
spec 2974 1 2985
mp 2591 2986 939
* 283 723
s 2988
= 7 2989
imp 2990 89
all 2991
imp 2992 89
* 1 2989
+ 2994 5
= 1428 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2993 3000
imp 3001 89
imp 3002 2965
imp 2958 3003
imp 1831 2842
imp 2931 3005
all 3006
spec 3007 5 939
spec 3004 1 3008
mp 2591 3009 939
mp 732 3010 939
mp 2764 2987 3011
intro 3012
intro 3013
gen 3014
gen 3015
mp 2949 2954 3016
intro 3017
mp 2952 2953 3018
intro 3019
mp 2739 2945 3020
intro 3021
intro 3022
mp 2775 939 939
intro 3024
intro 3025
mp 2777 939 3026
intro 3027
dne 3028
mp 2775 3023 3029
intro 3030
intro 2954
intro 3032
mp 2777 939 3033
intro 3034
dne 3035
mp 2757 3031 3036
intro 3037
mp 2778 3038 939
mp 2944 939 3039
intro 3040
gen 3041
mp 2780 2911 3042
intro 3043
dne 3044
mp 2742 939 3045
intro 3046
gen 3047
mp 2610 2713 3048
intro 3049
dne 3050
intro 3051
mp 2547 939 939
intro 3053
intro 3054
mp 2549 939 3055
intro 3056
dne 3057
mp 2547 3052 3058
intro 3059
mp 2541 939 939
intro 3061
intro 3062
mp 2549 939 3063
intro 3064
dne 3065
mp 2541 3060 3066
intro 3067
mp 2550 939 939
intro 3069
intro 3070
mp 2552 939 3071
intro 3072
dne 3073
mp 2550 3068 3074
intro 3075
mp 229 939 939
intro 3077
intro 3078
mp 2552 939 3079
intro 3080
dne 3081
mp 229 3076 3082
intro 3083
mp 2553 3084 939
mp 2604 939 3085
intro 3086
gen 3087
mp 2555 2572 3088
intro 3089
dne 3090
gen 3091
gen 3092
gen 3093
gen 3094
mp 716 2538 3095
intro 3096
= 169 127
imp 3098 89
all 3099
imp 3100 89
imp 699 2771
imp 3101 3102
all 3103
all 3104
imp 3105 89
all 3106
imp 3107 89
imp 264 3108
all 3109
= 25 17
imp 3111 89
all 3112
imp 3113 89
spec 3109 5 939
spec 92 5 939
mp 3114 3115 3116
intro 3117
= 169 561
imp 3119 89
all 3120
imp 3121 89
imp 3122 3102
all 3123
all 3124
imp 3125 89
all 3126
imp 3127 89
imp 423 3128
imp 3109 3129
all 3130
imp 856 651
all 3132
all 3133
imp 3134 89
all 3135
imp 3136 89
imp 1185 3137
ind 3109
= 0 318
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 307 3144
imp 3145 89
imp 1354 3146
imp 856 3147
all 3148
all 3149
spec 3135 0 939
mp 3150 3151 1219
intro 3152
intro 3153
mp 3138 3139 3154
mp 264 939 939
= 169 563
imp 3157 89
all 3158
imp 3159 89
imp 732 535
imp 3160 3161
all 3162
all 3163
imp 3164 89
all 3165
imp 3166 89
imp 1732 89
all 3168
imp 699 89
all 3170
imp 3171 89
= 723 318
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 307 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
all 3182
spec 335 364 939
spec 3183 127 3184
spec 3172 5 3185
imp 1808 2849
imp 814 3187
all 3188
all 3189
imp 3190 89
all 3191
imp 3192 89
* 561 364
s 3194
= 169 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 17
= 5 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
imp 2981 2849
imp 683 3209
all 3210
all 3211
imp 3212 89
imp 3208 3213
imp 3214 89
imp 3215 89
all 3216
= 216 364
imp 3218 89
all 3219
imp 3220 89
= 59 512
imp 3222 89
all 3223
imp 3224 89
imp 2619 3225
imp 229 3226
all 3227
* 563 512
s 3229
= 169 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 17
= 5 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
= 512 725
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 722 3248
imp 3249 89
= 112 725
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 722 3255
imp 3256 89
imp 3250 3257
imp 2591 3258
all 3259
all 3260
imp 3261 89
imp 3243 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 2619 3267
imp 3228 3268
imp 3221 3269
= 216 512
imp 3271 89
all 3272
imp 3273 89
= 59 519
imp 3275 89
all 3276
imp 3277 89
imp 264 3278
imp 229 3279
all 3280
= 5 2340
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 2339 3286
imp 3287 89
= 519 1801
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 1799 3293
imp 3294 89
= 112 1801
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 1799 3300
imp 3301 89
imp 3295 3302
imp 511 3303
all 3304
all 3305
imp 3306 89
imp 3288 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 2787 3312
imp 3281 3313
imp 3274 3314
all 3315
= 690 521
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 518 3321
imp 3322 89
imp 3323 535
imp 511 3324
all 3325
all 3326
imp 3327 89
imp 507 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 264 3333
imp 500 3334
imp 493 3335
all 3336
all 3337
spec 551 5 939
spec 3338 112 3339
spec 3316 17 3340
spec 3270 1 3341
mp 359 3342 939
= 8 519
imp 3344 89
all 3345
imp 3346 89
imp 3347 3225
imp 229 3348
spec 3349 1 939
mp 229 3350 939
= 128 512
imp 3352 89
all 3353
imp 3354 89
= 25 364
imp 3356 89
all 3357
imp 3358 89
imp 2615 108
imp 3359 3360
spec 125 1 939
spec 124 112 3362
spec 3361 364 3363
mp 363 3364 939
mp 3355 3365 939
mp 2787 3351 3366
intro 3367
intro 3368
gen 3369
mp 371 3343 3370
= 2638 127
imp 3372 89
all 3373
imp 3374 89
imp 2658 108
imp 1950 3376
spec 124 512 3362
spec 3377 112 3378
* 561 519
s 3380
= 7 3381
imp 3382 89
all 3383
imp 3384 89
* 1 3381
+ 3386 5
= 690 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3385 3392
imp 3393 89
= 8 690
imp 3395 89
all 3396
imp 3397 89
imp 3394 3398
= 8 723
imp 3400 89
all 3401
imp 3402 89
imp 732 3403
all 3404
= 8 1428
imp 3406 89
all 3407
imp 3408 89
imp 2328 3409
all 3410
all 3411
spec 556 512 939
spec 3412 364 3413
spec 3405 17 3414
spec 3399 1 3415
mp 1732 3416 939
mp 3347 3379 3417
mp 3375 3418 939
mp 363 3371 3419
imp 1831 3257
imp 1236 3421
all 3422
all 3423
imp 3424 89
all 3425
imp 3426 89
spec 3425 1 939
= 5 364
imp 3429 89
= 665 519
imp 3431 89
all 3432
imp 3433 89
= 512 2466
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 2465 3439
imp 3440 89
= 127 2466
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 2465 3446
imp 3447 89
imp 3441 3448
imp 3434 3449
= 364 1801
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 1799 3455
imp 3456 89
imp 3295 3457
imp 1640 3458
all 3459
spec 3460 5 939
spec 3450 1 3461
mp 683 3462 939
* 283 1428
s 3464
= 7 3465
imp 3466 89
all 3467
imp 3468 89
* 1 3465
+ 3470 5
= 1480 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3469 3476
imp 3477 89
imp 3478 3441
imp 3434 3479
imp 1855 3295
imp 1640 3481
all 3482
spec 3483 5 939
spec 3480 1 3484
mp 683 3485 939
mp 1808 3486 939
mp 2981 3463 3487
intro 3488
= 25 512
imp 3490 89
all 3491
imp 3492 89
spec 1954 364 1955
spec 1961 364 1962
mp 814 3495 939
mp 3493 3494 3496
mp 3430 3497 939
mp 683 3489 3498
mp 2849 939 3499
intro 3500
* 6 690
s 3502
= 169 3503
imp 3504 89
all 3505
imp 3506 89
* 1 3503
+ 3508 17
= 127 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3507 3514
imp 3515 89
subst 1989 5 364 939 1991
* 810 723
s 3518
= 7 3519
imp 3520 89
all 3521
imp 3522 89
* 1 3519
+ 3524 5
= 1428 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
* 1232 690
s 3533
= 7 3534
imp 3535 89
all 3536
imp 3537 89
* 1 3534
+ 3539 5
= 127 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3538 3545
imp 3546 89
= 562 3519
imp 3548 89
all 3549
imp 3550 89
+ 3524 127
= 1428 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3551 3557
imp 3558 89
* 1232 1428
s 3560
= 2714 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 364
= 1480 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
= 7 3561
imp 3575 89
all 3576
imp 3577 89
+ 3566 5
= 1480 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3578 3584
imp 3585 89
= 127 1
imp 3586 3587
imp 3574 3588
* 1287 1480
s 3590
= 169 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 17
= 1788 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
= 7 3591
imp 3605 89
all 3606
imp 3607 89
+ 3596 5
= 1788 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3608 3614
imp 3615 89
imp 3616 104
imp 3604 3617
all 3618
* 283 1788
s 3620
= 169 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 17
= 1886 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
= 7 3621
imp 3635 89
all 3636
imp 3637 89
+ 3626 5
= 1886 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3638 3644
imp 3645 89
imp 3646 104
imp 3634 3647
all 3648
all 3649
= 1907 462
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 460 3655
imp 3656 89
= 1907 617
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 616 3662
imp 3663 89
imp 3664 104
imp 3657 3665
all 3666
all 3667
all 3668
spec 630 723 939
spec 3669 690 3670
spec 3650 364 3671
spec 3619 112 3672
spec 3589 1 3673
mp 3559 3674 939
mp 3532 3675 939
subst 3547 112 1 3676 939
intro 3677
* 6 1428
s 3679
= 169 3680
imp 3681 89
all 3682
imp 3683 89
* 1 3680
+ 3685 17
= 1480 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3684 3691
imp 3692 89
= 1 512
refl 364
law 3695
subst 3694 364 5 3517 3696
subst 3693 5 364 3697 939
mp 3532 3678 3698
subst 3516 364 5 3517 3699
mp 2849 939 3700
intro 3701
mp 3430 3501 3702
intro 3703
dne 3704
intro 3705
intro 3706
gen 3707
gen 3708
mp 3190 3428 3709
intro 3710
intro 3711
mp 3212 939 939
intro 3713
intro 3714
mp 3214 939 3715
intro 3716
dne 3717
mp 3212 3712 3718
intro 3719
mp 3208 939 939
intro 3721
intro 3722
mp 3214 939 3723
intro 3724
dne 3725
mp 3208 3720 3726
intro 3727
mp 3215 3728 939
mp 3427 939 3729
intro 3730
gen 3731
mp 3217 3420 3732
intro 3733
dne 3734
mp 3193 939 3735
intro 3736
gen 3737
mp 3169 3186 3738
intro 3739
dne 3740
mp 3167 939 3741
intro 3742
gen 3743
mp 3107 3156 3744
intro 3745
dne 3746
intro 3747
= 25 168
imp 3749 89
all 3750
imp 3751 89
imp 186 108
imp 3752 3753
spec 124 193 3362
spec 3754 17 3755
spec 102 1 939
mp 102 3756 3757
mp 423 3758 939
mp 264 3748 3759
intro 3760
intro 3761
gen 3762
mp 3131 3155 3763
mp 3110 3118 3764
intro 3765
intro 3766
intro 3767
gen 3768
gen 3769
gen 3770
gen 3771
mp 664 3097 3772
intro 3773
+ 470 5
= 3775 364
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 616 3780
imp 3781 89
+ 470 17
= 3783 364
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 460 3788
imp 3789 89
= 665 3195
imp 3791 89
all 3792
imp 3793 89
* 3195 1
+ 3795 112
= 3796 512
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3794 3801
imp 3802 89
= 7 3195
imp 3804 89
all 3805
imp 3806 89
+ 3795 5
= 3808 512
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3807 3813
imp 3814 89
imp 3815 1951
imp 3803 3816
* 3230 1
+ 3818 17
= 3819 519
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3234 3824
imp 3825 89
= 7 3230
imp 3827 89
all 3828
imp 3829 89
+ 3818 5
= 3831 519
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
imp 3838 104
imp 3826 3839
all 3840
= 587 690
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 586 3846
imp 3847 89
= 289 690
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 287 3853
imp 3854 89
imp 3855 104
imp 3848 3856
all 3857
all 3858
spec 606 127 939
spec 3859 302 3860
spec 3841 5 3861
spec 3817 1 3862
+ 3200 5
= 512 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3807 3869
imp 3870 89
imp 3871 3815
* 514 1
+ 3873 5
= 3874 519
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 518 3879
imp 3880 89
imp 528 3881
all 3882
= 690 318
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 307 3888
imp 3889 89
= 309 690
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 307 3895
imp 3896 89
imp 3890 3897
all 3898
all 3899
spec 611 127 939
spec 3900 112 3901
spec 3883 17 3902
spec 3872 5 3903
mp 469 3904 939
mp 3790 3863 3905
spec 3872 1 3903
mp 624 3907 939
mp 3782 3906 3908
intro 3909
intro 3910
gen 3911
gen 3912
gen 3913
gen 3914
gen 3915
mp 631 3774 3916
intro 3917
mp 307 939 939
intro 3919
intro 3920
mp 324 939 3921
intro 3922
dne 3923
mp 307 939 3924
mp 322 939 939
intro 3926
intro 3927
mp 324 939 3928
intro 3929
dne 3930
spec 3785 1 939
* 428 5
+ 3933 17
= 3934 1
= 1 364
refl 127
law 3937
subst 3936 127 318 939 3938
= 3934 42
= 470 461
spec 66 303 939
spec 3941 1 3942
refl 309
law 3944
subst 3940 308 317 3943 3945
subst 3935 318 127 3939 3946
mp 310 3932 3947
intro 3948
mp 3787 939 3949
intro 3950
gen 3951
mp 321 3931 3952
intro 3953
dne 3954
mp 313 3925 3955
intro 3956
intro 3957
gen 3958
gen 3959
gen 3960
gen 3961
mp 612 3918 3962
intro 3963
imp 573 89
all 3965
= 112 17
+ 568 17
= 569 3968
+ 1 127
= 3970 2903
= 127 112
imp 3971 3972
+ 1 364
= 3974 13
= 364 5
imp 3975 3976
all 3977
spec 46 112 939
spec 3978 17 3979
spec 3973 568 3980
* 563 17
+ 3982 127
= 3983 1
= 512 1
* 563 1
+ 3986 112
+ 3982 112
= 3987 3988
= 1 5
imp 264 1951
imp 121 3991
spec 214 5 939
spec 3992 1 3993
= 665 563
imp 3995 89
all 3996
imp 3997 89
= 562 810
imp 3999 89
all 4000
imp 4001 89
+ 2573 112
= 4003 512
+ 3986 127
= 4005 512
imp 4006 204
imp 4004 4007
imp 4002 4008
= 2714 1232
imp 4010 89
all 4011
imp 4012 89
+ 2715 127
= 4014 519
* 810 1
+ 4016 364
= 4017 519
imp 4018 204
imp 4015 4019
imp 4013 4020
all 4021
= 2912 1287
imp 4023 89
all 4024
imp 4025 89
+ 2913 364
= 4027 690
* 1232 1
+ 4029 17
= 4030 690
imp 4031 204
imp 4028 4032
imp 4026 4033
all 4034
all 4035
= 562 1383
imp 4037 89
all 4038
imp 4039 89
* 1287 5
+ 4041 112
= 4042 723
* 1287 1
+ 4044 17
= 4045 723
imp 4046 204
imp 4043 4047
imp 4040 4048
all 4049
all 4050
all 4051
= 569 1428
= 572 1428
imp 4054 204
imp 4053 4055
imp 567 4056
all 4057
all 4058
all 4059
all 4060
spec 581 364 939
spec 4061 127 4062
spec 4052 17 4063
spec 4036 112 4064
spec 4022 1 4065
spec 4009 5 4066
mp 3998 4067 939
mp 573 4068 939
mp 570 4069 939
mp 108 3994 4070
= 2714 810
imp 4072 89
all 4073
imp 4074 89
= 3983 512
= 3987 512
imp 4077 264
imp 4076 4078
imp 4075 4079
= 2912 1232
imp 4081 89
all 4082
imp 4083 89
+ 2715 364
= 4085 519
+ 4016 127
= 4087 519
imp 4088 204
imp 4086 4089
imp 4084 4090
all 4091
= 2024 1287
imp 4093 89
all 4094
imp 4095 89
+ 2913 512
= 4097 690
imp 4098 4032
imp 4096 4099
all 4100
all 4101
spec 4052 112 4063
spec 4102 17 4103
spec 4092 5 4104
spec 4080 1 4105
mp 567 4106 939
mp 570 4107 939
mp 573 4108 939
mp 204 4071 4109
subst 1989 5 1 4110 1991
refl 1
law 4112
subst 3990 1 5 4111 4113
refl 3968
law 4115
subst 3989 5 1 4114 4116
= 1 4003
refl 572
law 4119
subst 4118 572 364 939 4120
subst 3985 572 3968 4117 4121
subst 3984 364 3968 4122 939
mp 3969 3981 4123
mp 3967 939 4124
intro 4125
gen 4126
mp 3966 939 4127
intro 4128
dne 4129
mp 37 939 4130
intro 4131
gen 4132
mp 590 939 4133
intro 4134
dne 4135
intro 4136
mp 598 939 939
intro 4138
intro 4139
mp 600 939 4140
intro 4141
dne 4142
mp 598 4137 4143
intro 4144
mp 287 939 939
intro 4146
intro 4147
mp 600 939 4148
intro 4149
dne 4150
mp 287 4145 4151
intro 4152
mp 601 4153 939
intro 4154
mp 591 939 939
intro 4156
intro 4157
mp 593 939 4158
intro 4159
dne 4160
mp 591 4155 4161
intro 4162
mp 586 939 939
intro 4164
intro 4165
mp 593 939 4166
intro 4167
dne 4168
mp 586 4163 4169
intro 4170
mp 594 4171 939
intro 4172
intro 4173
gen 4174
gen 4175
gen 4176
gen 4177
mp 607 3964 4178
intro 4179
s 3983
+ 4181 1
= 4182 3983
imp 4183 89
all 4184
imp 4185 89
spec 181 569 939
+ 4003 1
= 4188 3983
imp 4189 89
all 4190
imp 4191 89
= 4182 4003
imp 4193 89
all 4194
imp 4195 89
* 810 112
+ 4197 364
s 4198
+ 4199 1
* 810 17
+ 4201 127
= 4200 4202
imp 4203 89
all 4204
imp 4205 89
+ 4202 1
= 4207 5
imp 4208 89
all 4209
imp 4210 89
= 4200 5
imp 4212 89
all 4213
imp 4214 89
imp 4211 4215
imp 4206 4216
* 1232 127
+ 4218 512
s 4219
+ 4220 1
= 4221 17
imp 4222 89
all 4223
imp 4224 89
= 4221 5
imp 4226 89
all 4227
imp 4228 89
imp 108 4229
imp 4225 4230
all 4231
s 569
spec 125 4233 939
spec 4232 572 4234
spec 4217 569 4235
+ 3982 563
+ 4237 1
= 4238 4003
imp 4239 89
all 4240
imp 4241 89
= 4182 4237
imp 4243 89
all 4244
imp 4245 89
+ 4197 810
= 4200 4247
imp 4248 89
all 4249
imp 4250 89
+ 4247 1
= 4252 5
imp 4253 89
all 4254
imp 4255 89
imp 4256 4215
imp 4251 4257
+ 568 561
spec 4232 4259 4234
spec 4258 572 4260
+ 3982 561
+ 4262 1
= 4263 4237
imp 4264 89
all 4265
imp 4266 89
= 4182 4262
imp 4268 89
all 4269
imp 4270 89
+ 4197 563
= 4200 4272
imp 4273 89
all 4274
imp 4275 89
+ 4272 1
= 4277 5
imp 4278 89
all 4279
imp 4280 89
imp 4281 4215
imp 4276 4282
+ 568 283
spec 4232 4284 4234
spec 4283 4259 4285
= 4233 4284
= 4181 1
imp 4288 4215
spec 110 4233 939
spec 4289 4284 4290
= 1 4262
addS 568 112
law 4293
refl 4284
law 4295
subst 4292 4284 4233 4294 4296
mp 4287 4291 4297
mp 4271 4286 4298
+ 3982 1
= 4300 3982
imp 4301 89
all 4302
imp 4303 89
+ 4197 1
= 4305 4197
imp 4306 89
all 4307
imp 4308 89
= 2714 5
imp 4310 89
all 4311
imp 4312 89
+ 4197 5
= 4277 4314
imp 4315 89
all 4316
imp 4317 89
imp 4313 4318
imp 4309 4319
+ 4218 1
= 4321 4218
imp 4322 89
all 4323
imp 4324 89
+ 4218 17
+ 4326 1
+ 4218 5
= 4327 4328
imp 4329 89
all 4330
imp 4331 89
imp 108 4332
imp 4325 4333
all 4334
+ 2138 1
= 4336 112
imp 4337 89
all 4338
imp 4339 89
+ 2138 17
+ 4341 1
= 4342 135
imp 4343 89
all 4344
imp 4345 89
imp 108 4346
imp 4340 4347
all 4348
all 4349
spec 144 568 939
spec 4350 568 4351
spec 4335 283 4352
spec 4320 561 4353
spec 92 568 939
mp 4304 4354 4355
mp 567 4356 939
mp 4267 4299 4357
mp 4246 4261 4358
+ 2573 1
= 4360 4003
imp 4361 89
all 4362
imp 4363 89
= 4238 2573
imp 4365 89
all 4366
imp 4367 89
= 4252 4201
imp 4369 89
all 4370
imp 4371 89
+ 4201 1
= 4373 5
imp 4374 89
all 4375
imp 4376 89
imp 4377 4256
imp 4372 4378
+ 4218 1232
+ 4380 1
= 4381 17
imp 4382 89
all 4383
imp 4384 89
= 4381 5
imp 4386 89
all 4387
imp 4388 89
imp 108 4389
imp 4385 4390
all 4391
spec 125 4259 939
spec 4392 571 4393
spec 4379 572 4394
* 563 168
+ 4396 1
= 4397 2573
imp 4398 89
all 4399
imp 4400 89
= 4238 4396
imp 4402 89
all 4403
imp 4404 89
* 810 283
= 4252 4406
imp 4407 89
all 4408
imp 4409 89
+ 4406 1
= 4411 5
imp 4412 89
all 4413
imp 4414 89
imp 4415 4256
imp 4410 4416
* 561 6
spec 4392 4418 4393
spec 4417 571 4419
= 4259 4418
= 4237 1
imp 4422 4256
spec 110 4259 939
spec 4423 4418 4424
= 1 4396
mulS 561 5
law 4427
refl 4418
law 4429
subst 4426 4418 4259 4428 4430
mp 4421 4425 4431
mp 4405 4420 4432
= 2714 563
imp 4434 89
all 4435
imp 4436 89
= 2912 810
imp 4438 89
all 4439
imp 4440 89
= 4411 2715
imp 4442 89
all 4443
imp 4444 89
imp 1193 4445
imp 4441 4446
= 2024 1232
imp 4448 89
all 4449
imp 4450 89
* 1232 17
+ 4452 1
= 4453 2913
imp 4454 89
all 4455
imp 4456 89
imp 108 4457
imp 4451 4458
all 4459
= 2037 112
imp 4461 89
all 4462
imp 4463 89
* 1287 17
+ 4465 1
= 4466 148
imp 4467 89
all 4468
imp 4469 89
imp 108 4470
imp 4464 4471
all 4472
all 4473
spec 157 561 939
spec 4474 561 4475
spec 4460 6 4476
spec 4447 1 4477
spec 92 561 939
mp 4437 4478 4479
mp 186 4480 939
mp 4401 4433 4481
mp 4368 4395 4482
= 572 572
spec 4362 17 939
mp 4484 4485 4120
intro 4486
mp 4364 4483 4487
mp 4242 4359 4488
mp 4196 4236 4489
= 572 569
= 4003 1
imp 4492 4211
spec 110 572 939
spec 4493 569 4494
= 1 3983
refl 569
law 4497
subst 4496 569 364 939 4498
subst 4492 364 569 4499 939
mp 4491 4495 4500
mp 4192 4490 4501
mp 4186 4187 4502
intro 4503
imp 204 89
spec 559 1 939
spec 558 5 4506
mp 4505 4507 939
mp 186 4504 4508
intro 4509
dne 4510
intro 4511
intro 4512
intro 4513
gen 4514
gen 4515
gen 4516
gen 4517
gen 4518
gen 4519
mp 582 4180 4520
intro 4521
imp 3990 89
spec 210 1 939
spec 209 5 4524
imp 272 264
spec 206 5 939
spec 4526 1 4527
mp 200 4528 939
mp 204 4525 4529
imp 1951 121
spec 110 5 939
spec 4531 1 4532
subst 3990 1 5 939 4113
mp 104 4533 4534
mp 108 939 4535
intro 4536
mp 4523 4530 4537
intro 4538
gen 4539
gen 4540
mp 560 4522 4541
intro 4542
+ 5 317
= 4544 127
spec 3357 317 939
* 5 428
+ 17 4547
= 4548 1
= 25 42
spec 15 5 939
spec 4550 317 4551
subst 4549 318 127 3939 4552
mp 4545 4546 4553
intro 4554
mp 3359 939 4555
intro 4556
gen 4557
mp 321 3931 4558
intro 4559
dne 4560
intro 4561
gen 4562
gen 4563
gen 4564
gen 4565
mp 557 4543 4566
intro 4567
= 7 127
imp 4569 89
all 4570
imp 4571 89
* 6 364
s 4573
* 4574 1
* 3195 17
s 4576
= 4575 4577
imp 4578 89
all 4579
imp 4580 89
imp 4572 4581
all 4582
imp 4583 89
all 4584
imp 204 368
imp 229 4586
all 4587
* 6 512
s 4589
* 4590 1
* 1719 17
s 4592
= 4591 4593
imp 4594 89
all 4595
imp 4596 89
imp 423 4597
all 4598
imp 4599 89
all 4600
imp 4601 89
imp 4588 4602
imp 359 4603
spec 442 17 939
spec 4604 5 4605
mp 493 4606 939
mp 500 4607 939
+ 3200 112
= 5 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 3794 4614
imp 4615 89
imp 699 2849
imp 683 4617
all 4618
all 4619
imp 4620 89
imp 4616 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
s 3933
* 427 364
+ 4628 17
* 4627 4629
+ 364 4630
= 4631 462
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 460 4636
imp 4637 89
* 3230 112
s 4639
* 3229 519
+ 4641 127
* 4640 4642
+ 519 4643
= 4644 521
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 518 4649
imp 4650 89
imp 528 4651
imp 511 4652
all 4653
all 4654
imp 4655 89
imp 4638 4656
imp 4657 89
s 308
* 302 127
+ 4660 5
* 4659 4661
+ 127 4662
spec 4624 4663 939
= 25 427
imp 4665 89
all 4666
imp 4667 89
imp 121 1960
spec 175 5 939
spec 4669 302 4670
= 128 427
imp 4672 89
all 4673
imp 4674 89
= 25 127
imp 4676 89
all 4677
imp 4678 89
= 113 364
imp 4680 89
all 4681
imp 4682 89
imp 2615 121
imp 4683 4684
= 128 17
imp 4686 89
all 4687
imp 4688 89
imp 108 635
imp 4689 4690
all 4691
spec 125 5 939
spec 4692 112 4693
spec 4685 302 4694
mp 4679 4695 939
+ 1597 1
= 4697 427
imp 4698 89
all 4699
imp 4700 89
= 128 1597
imp 4702 89
all 4703
imp 4704 89
* 51 364
= 2611 4706
imp 4707 89
all 4708
imp 4709 89
+ 4706 1
= 4711 5
imp 4712 89
all 4713
imp 4714 89
imp 4715 2615
imp 4710 4716
= 2623 17
imp 4718 89
all 4719
imp 4720 89
imp 108 2627
imp 4721 4722
all 4723
spec 125 112 939
spec 4724 1574 4725
spec 4717 302 4726
= 112 1574
imp 3587 2615
spec 110 112 939
spec 4729 1574 4730
= 1 1597
spec 56 112 939
refl 1574
law 4734
subst 4732 1574 112 4733 4735
mp 4728 4731 4736
mp 4705 4727 4737
= 128 127
imp 4739 89
all 4740
imp 4741 89
= 216 283
imp 4743 89
all 4744
imp 4745 89
= 216 561
imp 4747 89
all 4748
imp 4749 89
= 4711 568
imp 4751 89
all 4752
imp 4753 89
imp 2615 4754
imp 4750 4755
= 216 563
imp 4757 89
all 4758
imp 4759 89
+ 1612 1
= 4761 2573
imp 4762 89
all 4763
imp 4764 89
imp 108 4765
imp 4760 4766
all 4767
= 4761 148
imp 4769 89
all 4770
imp 4771 89
imp 108 4772
imp 493 4773
all 4774
all 4775
spec 157 51 939
spec 4776 168 4777
spec 4768 112 4778
spec 4756 112 4779
spec 220 17 939
mp 4746 4780 4781
spec 92 112 939
mp 4742 4782 4783
mp 4701 4738 4784
mp 4675 4696 4785
mp 4668 4671 4786
mp 460 939 4787
* 1 4661
+ 4789 127
* 4790 303
+ 4791 5
= 4663 4792
spec 4633 4790 939
s 470
* 4795 4629
+ 364 4796
* 1 4629
+ 4798 364
* 4799 428
+ 4800 17
= 4797 4801
s 3795
* 3194 512
+ 4804 5
* 4803 4805
+ 512 4806
* 1 4805
+ 4808 512
* 4809 3195
+ 4810 5
= 4807 4811
all 4812
s 3818
* 3229 17
+ 4815 5
* 4814 4816
+ 17 4817
* 1 4816
+ 4819 17
* 4820 3230
+ 4821 5
= 4818 4822
all 4823
all 4824
spec 455 302 939
spec 4825 127 4826
spec 4813 5 4827
spec 4802 1 4828
mp 4793 4794 4829
intro 4830
mp 4635 4788 4831
intro 4832
mp 4638 939 4833
= 3873 4643
imp 4835 89
all 4836
imp 4837 89
* 2303 1
= 4839 5
imp 4840 89
all 4841
imp 4842 89
+ 690 5
= 4844 2340
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 2339 4849
imp 4850 89
imp 4843 4851
imp 2347 4852
+ 4804 112
* 4577 4854
= 169 2349
imp 4856 89
all 4857
imp 4858 89
+ 2354 17
= 723 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
* 2349 1
= 4868 5
imp 4869 89
all 4870
imp 4871 89
+ 723 5
= 4873 4860
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4859 4878
imp 4879 89
imp 4872 4880
imp 4867 4881
all 4882
= 169 2989
imp 4884 89
all 4885
imp 4886 89
+ 2994 17
= 1428 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
* 2989 1
= 4896 5
imp 4897 89
all 4898
imp 4899 89
+ 1428 5
= 4901 4888
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4887 4906
imp 4907 89
imp 4900 4908
imp 4895 4909
all 4910
all 4911
= 1480 462
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 460 4917
imp 4918 89
+ 1480 5
= 4920 462
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 460 4925
imp 4926 89
imp 474 4927
imp 4919 4928
all 4929
all 4930
all 4931
spec 488 512 939
spec 4932 364 4933
spec 4912 5 4934
spec 4883 1 4935
spec 4853 4855 4936
mp 528 4937 939
= 3873 4640
imp 4939 89
all 4940
imp 4941 89
* 810 519
s 4943
* 4944 127
s 4945
= 4839 4946
imp 4947 89
all 4948
imp 4949 89
* 4946 5
= 4839 4951
imp 4952 89
all 4953
imp 4954 89
imp 4950 4955
= 4868 17
imp 4957 89
all 4958
imp 4959 89
= 4868 69
imp 4961 89
all 4962
imp 4963 89
imp 4960 4964
all 4965
spec 249 4574 939
spec 4966 4577 4967
spec 4956 4854 4968
= 7 512
imp 4970 89
all 4971
imp 4972 89
* 6 519
s 4974
* 4975 1
= 4976 4946
imp 4977 89
all 4978
imp 4979 89
imp 4973 4980
spec 4981 5 939
mp 511 4982 939
mp 4942 4969 4983
mp 4838 4938 4984
intro 4985
intro 4986
gen 4987
gen 4988
mp 4655 4834 4989
intro 4990
mp 4658 4664 4991
intro 4992
mp 4626 939 4993
intro 4994
gen 4995
mp 4585 4608 4996
intro 4997
dne 4998
intro 4999
intro 5000
intro 5001
gen 5002
gen 5003
gen 5004
gen 5005
mp 552 4568 5006
intro 5007
mp 460 939 939
intro 5009
intro 5010
mp 468 939 5011
intro 5012
dne 5013
mp 460 939 5014
mp 466 939 939
intro 5016
intro 5017
mp 468 939 5018
intro 5019
dne 5020
+ 512 17
= 5022 4609
imp 5023 89
all 5024
imp 5025 89
= 3795 17
imp 5027 89
all 5028
+ 519 112
+ 3235 127
= 5030 5031
imp 5032 89
all 5033
imp 5034 89
* 8 3195
+ 5036 112
= 5022 5037
spec 5033 8 939
* 18 3230
+ 5040 127
= 2903 5041
* 5 3195
+ 5043 112
= 1 519
refl 512
law 5046
subst 5045 512 5044 939 5047
* 17 3230
+ 5049 127
+ 5050 1
= 5051 5041
= 1 112
* 3230 5
= 1 5054
refl 3795
law 5056
subst 5055 3795 17 939 5057
refl 17
law 5059
subst 5053 17 3795 5058 5060
+ 5050 5054
= 5062 1
* 127 364
* 1 5064
* 1 364
* 5 5064
+ 857 112
+ 5067 5068
+ 5 5069
+ 5066 5070
+ 5065 5071
+ 1 5072
= 1 5041
= 5041 1
+ 5067 857
+ 5 5076
+ 5066 5077
+ 5065 5078
+ 1 5079
+ 5080 112
* 364 512
* 5 5082
* 17 5082
* 17 512
+ 5084 5085
+ 17 5086
+ 893 5087
+ 5083 5088
+ 5 5089
+ 5090 127
= 5091 1
+ 5079 112
+ 1 5093
+ 5089 127
+ 5 5095
= 5096 8
= 5095 1
+ 5078 112
+ 5065 5099
+ 5088 127
+ 5083 5101
+ 5083 1
= 5102 5103
= 5101 1
+ 5077 112
+ 5066 5106
+ 5087 127
+ 893 5108
+ 893 1
= 5109 5110
= 5108 1
+ 5076 112
+ 5 5113
+ 5086 127
+ 17 5115
= 5116 25
+ 5086 1
+ 5085 1
+ 5084 5119
= 5118 5120
* 512 519
* 112 5122
+ 5123 5
+ 5124 1
+ 5123 8
= 5125 5126
all 5127
spec 23 5067 939
spec 5128 857 5129
spec 5121 112 5130
refl 5114
law 5132
subst 5117 5113 5069 5131 5133
+ 5087 1
+ 17 5118
= 5135 5136
+ 112 8
= 159 5138
all 5139
spec 23 5 939
spec 5140 5076 5141
spec 5137 112 5142
subst 5112 5114 5070 5134 5143
refl 5107
law 5145
subst 5111 5106 5070 5144 5146
+ 5088 1
+ 893 5135
= 5148 5149
* 17 519
+ 5151 5
+ 5152 1
+ 5151 8
= 5153 5154
all 5155
spec 23 5066 939
spec 5156 5077 5157
spec 5150 112 5158
subst 5105 5107 5071 5147 5159
refl 5100
law 5161
subst 5104 5099 5071 5160 5162
+ 5089 1
+ 5083 5148
= 5164 5165
* 17 5122
+ 5167 5
+ 5168 1
+ 5167 8
= 5169 5170
all 5171
spec 23 5065 939
spec 5172 5078 5173
spec 5166 112 5174
subst 5098 5100 5072 5163 5175
refl 5094
law 5177
subst 5097 5093 5072 5176 5178
+ 5090 1
+ 5 5164
= 5180 5181
spec 23 1 939
spec 22 5079 5183
spec 5182 112 5184
subst 5092 5094 5073 5179 5185
= 5041 3970
= 5040 1
+ 5064 364
+ 51 5189
* 13 5190
+ 5 17
+ 5082 512
+ 51 5193
* 5192 5194
= 5195 1
+ 5065 5066
+ 1 5197
+ 5198 5077
+ 5083 893
+ 5 5200
+ 5201 5087
= 5202 1
+ 5197 5077
+ 1 5204
+ 5200 5087
+ 5 5206
= 5207 8
+ 5200 1
+ 5083 5110
= 5209 5210
spec 5172 5066 5173
spec 5211 5077 5212
refl 5205
law 5214
subst 5208 5204 5079 5213 5215
+ 5201 1
+ 5 5209
= 5217 5218
spec 22 5197 5183
spec 5219 5077 5220
subst 5203 5205 5080 5216 5221
* 1 5190
* 5 5190
+ 5223 5224
* 5 5194
* 17 5194
+ 5226 5227
= 5228 1
+ 5198 5224
+ 5201 5227
= 5231 5217
= 5227 1
* 5 51
* 5 5189
+ 5234 5235
* 17 51
* 17 5193
+ 5237 5238
= 5239 1
+ 5 5235
+ 17 5238
= 5242 25
+ 5082 1
* 17 5244
+ 5084 70
= 5245 5246
* 112 8
+ 148 238
= 5248 5249
all 5250
spec 74 5 939
spec 5251 5064 5252
spec 5247 364 5253
refl 5241
law 5255
subst 5243 5235 5076 5254 5256
+ 1 5238
= 5239 5258
spec 53 5 939
refl 5236
law 5261
subst 5259 5234 5 5260 5262
subst 5240 5241 5077 5257 5263
* 17 216
+ 5237 70
= 5265 5266
spec 5251 51 5252
spec 5267 5189 5268
subst 5233 5236 5077 5264 5269
refl 5230
law 5271
subst 5232 5224 5077 5270 5272
+ 1 5227
= 5228 5274
= 5226 1
* 1 5189
+ 52 5277
* 5 5193
+ 5234 5279
= 5280 1
+ 1 5277
+ 5 5279
= 5283 8
* 5 5244
+ 5083 59
= 5285 5286
spec 74 1 939
spec 73 5064 5288
spec 5287 364 5289
refl 5282
law 5291
subst 5284 5277 5197 5290 5292
+ 1 5279
= 5280 5294
spec 53 1 939
refl 5278
law 5297
subst 5295 52 1 5296 5298
subst 5281 5282 5198 5293 5299
* 5 216
+ 5234 59
= 5301 5302
spec 73 51 5288
spec 5303 5189 5304
subst 5276 5278 5198 5300 5305
refl 5225
law 5307
subst 5275 5223 5198 5306 5308
subst 5229 5230 5199 5273 5309
* 5192 1
+ 59 70
= 5311 5312
spec 80 1 939
spec 79 5 5314
spec 5313 5190 5315
subst 5196 5225 5199 5310 5316
subst 5196 5199 5080 5222 5317
* 13 3195
* 5192 3230
= 5320 5311
= 3230 1
+ 5189 51
+ 5193 51
= 5324 1
+ 51 364
+ 5064 5326
+ 5082 216
+ 51 5244
= 5328 5329
+ 5122 8
+ 5122 1
+ 5 5332
= 5331 5333
all 5334
spec 34 5064 939
spec 5335 51 5336
spec 5330 364 5337
+ 364 51
+ 5064 5339
+ 512 51
+ 5082 5341
= 5342 5244
+ 1 512
= 2623 5344
spec 15 364 939
spec 5345 51 5346
refl 5340
law 5348
subst 5343 5339 5326 5347 5349
+ 5193 1
+ 5082 2623
= 5351 5352
+ 5122 5
+ 5354 1
= 5355 5331
all 5356
spec 23 5064 939
spec 5357 364 5358
spec 5353 51 5359
subst 5325 5340 5327 5350 5360
subst 5325 5327 5190 5338 5361
s 5189
= 1 5324
+ 5189 0
s 5365
+ 5193 0
s 5367
= 5368 193
add0 5189
law 5370
refl 5366
law 5372
subst 5369 5365 5189 5371 5373
addS 5189 0
law 5375
subst 5325 5366 5363 5374 5376
refl 5323
law 5378
subst 5364 5323 5363 5377 5379
= 3230 193
= 3229 1
+ 51 127
* 5383 364
* 5326 512
= 5385 1
+ 364 5064
spec 5345 5064 5346
+ 4706 5064
* 51 512
+ 5390 5082
+ 1 5082
= 5391 5392
spec 56 364 939
refl 5389
law 5395
subst 5393 4706 364 5394 5396
* 5326 1
* 364 1
+ 55 5399
= 5398 5400
+ 51 5
* 5402 1
+ 55 59
= 5403 5404
all 5405
spec 80 51 939
spec 5406 127 5407
spec 5401 364 5408
subst 5386 5389 5387 5397 5409
subst 5386 5387 5189 5388 5410
* 1 512
= 3229 5412
= 563 1
+ 127 51
= 2611 3974
spec 15 127 939
spec 5416 51 5417
= 1 5339
= 5339 1
+ 127 0
s 5421
+ 364 0
s 5423
= 5424 193
add0 127
law 5426
refl 5422
law 5428
subst 5425 5421 127 5427 5429
addS 127 0
law 5431
subst 5420 5422 561 5430 5432
refl 5415
law 5434
subst 5419 5415 561 5433 5435
subst 5414 5415 5383 5418 5436
refl 3194
law 5438
subst 5413 561 5383 5437 5439
subst 5382 5384 5189 5411 5440
refl 3195
law 5442
subst 5381 3194 5189 5441 5443
subst 5322 5363 5323 5380 5444
subst 5322 5323 5190 5362 5445
refl 5319
law 5447
subst 5321 3195 5190 5446 5448
= 5040 3235
spec 4550 1 4551
refl 5036
law 5452
subst 5450 8 13 5451 5453
subst 5188 5319 5191 5449 5454
subst 5188 5191 5080 5318 5455
refl 5037
law 5457
subst 5187 5036 5080 5456 5458
subst 5075 5081 5073 5186 5459
subst 5074 5037 5073 5460 5458
+ 5070 5198
+ 5085 127
+ 5084 5463
+ 17 5464
+ 5465 5201
= 5466 1
+ 5066 5069
+ 5065 5468
+ 1 5469
+ 5 5470
+ 893 5464
+ 5083 5472
+ 5 5473
+ 17 5474
= 5475 1
+ 5 5469
+ 1 5477
+ 17 5473
+ 5 5479
= 5480 8
= 5479 1
+ 5 5468
+ 5065 5483
+ 17 5472
+ 5083 5485
= 5486 5103
+ 17 5110
+ 893 25
= 5488 5489
+ 5 113
= 5138 5491
all 5492
spec 34 5 939
spec 5493 5066 5494
spec 5490 5069 5495
refl 5484
law 5497
subst 5487 5483 5071 5496 5498
+ 17 5103
+ 5083 25
= 5500 5501
spec 5493 5065 5494
spec 5502 5468 5503
subst 5482 5484 5072 5499 5504
refl 5478
law 5506
subst 5481 5477 5072 5505 5507
spec 5493 1 5494
spec 32 5469 5509
subst 5476 5478 5073 5508 5510
+ 5069 5198
+ 5 5512
+ 5464 5201
+ 17 5514
= 5515 25
= 5514 1
+ 5066 5068
+ 5065 5518
+ 1 5519
+ 5067 5520
+ 893 5463
+ 5083 5522
+ 5 5523
+ 5084 5524
= 5525 1
+ 5067 5519
+ 1 5527
+ 5084 5523
+ 5 5529
= 5530 8
= 5529 1
+ 5067 5518
+ 5065 5533
+ 5084 5522
+ 5083 5535
= 5536 5103
+ 5084 5110
+ 5084 1
+ 893 5539
= 5538 5540
+ 5123 1
+ 5 5542
= 5126 5543
all 5544
spec 34 5067 939
spec 5545 5066 5546
spec 5541 5068 5547
refl 5534
law 5549
subst 5537 5533 5468 5548 5550
+ 5084 5103
+ 5083 5539
= 5552 5553
spec 5545 5065 5546
spec 5554 5518 5555
subst 5532 5534 5469 5551 5556
refl 5528
law 5558
subst 5531 5527 5469 5557 5559
+ 5084 8
+ 5 5539
= 5561 5562
spec 5545 1 5546
spec 5563 5519 5564
subst 5526 5528 5470 5560 5565
+ 5068 5198
+ 5067 5567
+ 5463 5201
+ 5084 5569
= 5570 5539
= 5569 1
+ 5066 112
+ 5065 5573
+ 1 5574
+ 857 5575
+ 893 127
+ 5083 5577
+ 5 5578
+ 5085 5579
= 5580 1
+ 857 5574
+ 1 5582
+ 5085 5578
+ 5 5584
= 5585 8
= 5584 1
+ 857 5573
+ 5065 5588
+ 5085 5577
+ 5083 5590
= 5591 5103
+ 5085 5110
+ 893 5119
= 5593 5594
* 112 519
+ 5596 8
+ 5596 1
+ 5 5598
= 5597 5599
all 5600
spec 34 857 939
spec 5601 5066 5602
spec 5595 112 5603
refl 5589
law 5605
subst 5592 5588 5518 5604 5606
+ 5085 5103
+ 5083 5119
= 5608 5609
spec 5601 5065 5602
spec 5610 5573 5611
subst 5587 5589 5519 5607 5612
refl 5583
law 5614
subst 5586 5582 5519 5613 5615
+ 5085 8
+ 5 5119
= 5617 5618
spec 5601 1 5602
spec 5619 5574 5620
subst 5581 5583 5520 5616 5621
+ 112 5198
+ 857 5623
+ 127 5201
+ 5085 5625
= 5626 5119
= 5625 1
+ 112 5197
+ 1 5629
+ 127 5200
+ 5 5631
= 5632 8
= 5631 1
+ 112 5066
+ 5065 5635
+ 127 893
+ 5083 5637
= 5638 5103
= 128 3970
spec 15 112 939
spec 5640 5066 5641
refl 5636
law 5643
subst 5639 5635 5573 5642 5644
+ 127 5103
+ 5083 128
= 5646 5647
+ 364 8
+ 5 2611
= 5649 5650
all 5651
spec 34 112 939
spec 5652 5065 5653
spec 5648 5066 5654
subst 5634 5636 5574 5645 5655
refl 5630
law 5657
subst 5633 5629 5574 5656 5658
+ 127 8
+ 5 128
= 5660 5661
spec 5652 1 5653
spec 5662 5197 5663
subst 5628 5630 5575 5659 5664
refl 5624
law 5666
subst 5627 5623 5575 5665 5667
+ 5463 1
+ 5085 128
= 5669 5670
+ 5596 5
+ 5672 1
= 5673 5597
all 5674
spec 23 857 939
spec 5675 112 5676
spec 5671 5198 5677
subst 5572 5624 5576 5668 5678
subst 5572 5576 5520 5622 5679
refl 5568
law 5681
subst 5571 5567 5520 5680 5682
+ 5464 1
+ 5084 5669
= 5684 5685
spec 5128 5068 5129
spec 5686 5198 5687
subst 5517 5568 5521 5683 5688
subst 5517 5521 5470 5566 5689
refl 5513
law 5691
subst 5516 5512 5470 5690 5692
+ 5465 1
+ 17 5684
= 5694 5695
spec 5140 5069 5141
spec 5696 5198 5697
subst 5467 5513 5471 5693 5698
subst 5467 5471 5073 5511 5699
+ 5070 3795
+ 5465 5054
= 5702 5694
= 5054 1
* 5190 1
* 5194 5
= 5706 1
* 5189 1
+ 55 5708
* 5193 5
+ 760 5710
= 5711 1
+ 1 5708
+ 5 5710
= 5714 8
= 5710 1
* 5064 1
+ 5717 5399
* 5082 5
* 512 5
+ 5719 5720
= 5721 1
+ 5065 5399
+ 5083 5720
= 5724 5103
* 512 1
= 5726 5412
spec 66 364 939
spec 5727 1 5728
refl 5723
law 5730
subst 5725 5399 5066 5729 5731
+ 1 5720
= 5721 5733
= 5719 1
* 127 5066
* 364 893
= 5737 1
* 1 127
* 5739 364
* 857 1
* 5 5399
= 5741 5742
spec 86 1 939
spec 85 127 5744
spec 5743 364 5745
* 127 1
* 5747 364
* 364 5
* 5749 512
= 5750 5412
= 5399 5066
spec 66 127 939
spec 5752 1 5753
refl 5748
law 5755
subst 5751 5747 5739 5754 5756
= 1 5750
* 5749 1
* 364 59
= 5759 5760
* 5720 1
* 512 59
= 5762 5763
all 5764
spec 86 127 939
spec 5765 1 5766
spec 5761 364 5767
subst 5758 5748 5736 5768 5756
subst 5738 5748 5740 5757 5769
subst 5738 5740 5065 5746 5770
* 127 5399
* 364 5720
= 5773 5399
refl 5772
law 5775
subst 5774 5399 5066 5729 5776
* 5082 1
* 364 5726
= 5778 5779
spec 5765 364 5766
spec 5780 1 5781
subst 5735 5772 5736 5777 5782
subst 5735 5736 5065 5771 5783
refl 5718
law 5785
subst 5734 5717 5065 5784 5786
subst 5722 5723 5197 5732 5787
* 5193 1
+ 5778 5726
= 5789 5790
* 5354 1
* 5122 1
+ 5793 59
= 5792 5794
all 5795
spec 80 5064 939
spec 5796 364 5797
spec 5791 1 5798
subst 5716 5718 5197 5788 5799
refl 5713
law 5801
subst 5715 5708 5197 5800 5802
+ 1 5710
= 5711 5804
refl 5709
law 5806
subst 5805 55 1 940 5807
subst 5712 5713 5198 5803 5808
* 5194 1
+ 55 5789
= 5810 5811
spec 5406 5189 5407
spec 5812 1 5813
subst 5707 5709 5198 5809 5814
= 5054 64
subst 5816 3195 5190 5446 5057
subst 5704 5705 5198 5815 5817
refl 5701
law 5819
subst 5703 3795 5198 5818 5820
+ 1 5054
= 5062 5822
= 5050 1
= 5050 3970
= 5049 1
= 5049 70
refl 5043
law 5828
subst 5827 3195 5190 5446 5829
subst 5826 5224 5077 5270 5830
refl 5044
law 5832
subst 5825 5043 5077 5831 5833
subst 5824 5106 5070 5144 5834
+ 5044 3795
refl 5836
law 5837
subst 5823 5044 5070 5835 5838
subst 5063 5701 5462 5821 5839
subst 5063 5462 5073 5700 5840
subst 5063 5073 5037 5461 5841
subst 5052 3795 17 5061 5842
subst 5042 5044 512 5048 5843
mp 5038 5039 5844
intro 5845
mp 5035 939 5846
intro 5847
gen 5848
mp 5029 939 5849
intro 5850
dne 5851
mp 5026 939 5852
intro 5853
gen 5854
mp 465 5021 5855
intro 5856
dne 5857
mp 479 5015 5858
intro 5859
intro 5860
intro 5861
gen 5862
gen 5863
gen 5864
gen 5865
gen 5866
mp 489 5008 5867
intro 5868
* 127 112
+ 5870 17
* 666 5871
+ 112 5872
= 5873 1
* 1 1077
* 17 112
* 1 5876
* 112 112
* 17 5878
* 1 5879
+ 17 5876
+ 5 5881
+ 5880 5882
+ 5877 5883
+ 5875 5884
+ 64 5885
* 5 5871
+ 5887 112
* 5888 561
+ 5889 17
= 1 5890
= 5890 1
+ 5880 5881
+ 5877 5893
+ 5875 5894
+ 64 5895
+ 5896 5
* 5 17
* 5 1401
* 5 968
* 127 127
* 112 5901
* 5 5902
+ 112 968
+ 5903 5904
+ 5900 5905
+ 5899 5906
+ 5898 5907
+ 5908 17
= 5909 1
+ 5895 5
+ 64 5911
+ 5907 17
+ 5898 5913
+ 5898 1
= 5914 5915
= 5913 1
+ 5894 5
+ 5875 5918
+ 5906 17
+ 5899 5920
+ 5899 1
= 5921 5922
= 5920 1
+ 5893 5
+ 5877 5925
+ 5905 17
+ 5900 5927
+ 5900 1
= 5928 5929
= 5927 1
+ 5881 5
+ 5880 5932
+ 5904 17
+ 5903 5934
+ 5903 1
= 5935 5936
= 5934 1
+ 5 5876
+ 17 5939
+ 112 25
+ 17 113
= 5941 5942
all 5662
spec 34 17 939
spec 5944 5 5945
spec 5943 5876 5946
+ 5876 5
+ 17 5948
+ 968 17
+ 112 5950
= 5951 113
+ 968 1
+ 1 968
= 5953 5954
spec 15 5876 939
spec 5955 5 5956
refl 5949
law 5958
subst 5952 5948 5939 5957 5959
+ 5904 1
+ 112 5953
= 5961 5962
+ 2701 1
= 5964 5660
all 5965
spec 23 17 939
spec 5966 5876 5967
spec 5963 5 5968
subst 5938 5949 5940 5960 5969
subst 5938 5940 5882 5947 5970
refl 5933
law 5972
subst 5937 5932 5882 5971 5973
+ 5905 1
+ 5903 5961
= 5975 5976
* 364 364
* 127 5978
* 17 5979
+ 5980 5
+ 5981 1
+ 5980 8
= 5982 5983
all 5984
spec 23 5880 939
spec 5985 5881 5986
spec 5977 5 5987
subst 5931 5933 5883 5974 5988
refl 5926
law 5990
subst 5930 5925 5883 5989 5991
+ 5906 1
+ 5900 5975
= 5993 5994
* 17 5064
+ 5996 5
+ 5997 1
+ 5996 8
= 5998 5999
all 6000
spec 23 5877 939
spec 6001 5893 6002
spec 5995 5 6003
subst 5924 5926 5884 5992 6004
refl 5919
law 6006
subst 5923 5918 5884 6005 6007
+ 5907 1
+ 5899 5993
= 6009 6010
* 17 818
+ 6012 5
+ 6013 1
+ 6012 8
= 6014 6015
all 6016
spec 23 5875 939
spec 6017 5894 6018
spec 6011 5 6019
subst 5917 5919 5885 6008 6020
refl 5912
law 6022
subst 5916 5911 5885 6021 6023
+ 5908 1
+ 5898 6009
= 6025 6026
+ 5948 1
+ 5876 8
= 6028 6029
all 6030
spec 23 64 939
spec 6031 5895 6032
spec 6027 5 6033
subst 5910 5912 5886 6024 6034
= 5890 42
= 5889 1
+ 5877 17
+ 64 6038
+ 51 112
* 6039 6040
+ 5900 112
+ 5898 6042
* 6043 5383
= 6044 1
+ 64 5875
+ 6046 5894
+ 5898 5899
+ 6048 1
+ 5898 5922
= 6049 6050
spec 6031 5875 6032
spec 6051 5894 6052
* 64 6040
* 6038 6040
+ 6054 6055
* 5898 5383
* 6042 5383
+ 6057 6058
= 6059 1
+ 6046 6055
+ 6048 6058
= 6062 6049
= 6058 1
+ 5877 5880
+ 6065 5881
+ 5900 5903
+ 6067 1
+ 5900 5936
= 6068 6069
spec 6001 5880 6002
spec 6070 5881 6071
* 5877 6040
* 17 6040
+ 6073 6074
* 5900 5383
* 112 5383
+ 6076 6077
= 6078 1
+ 6065 6074
+ 6067 6077
= 6081 6068
= 6077 1
+ 5237 5876
* 112 51
+ 6085 968
= 6086 5954
spec 53 17 939
refl 6084
law 6089
subst 6087 5237 17 6088 6090
* 112 216
+ 6085 238
= 6092 6093
* 127 8
* 127 5
+ 6096 5747
= 6095 6097
all 6098
spec 74 17 939
spec 6099 51 6100
spec 6094 112 6101
subst 6083 6084 5881 6091 6102
refl 6080
law 6104
subst 6082 6074 5881 6103 6105
+ 1 6077
= 6078 6107
= 6076 1
* 5877 51
* 5877 112
+ 6110 6111
* 5900 51
* 5900 127
+ 6113 6114
= 6115 1
+ 5877 6111
+ 5900 6114
= 6118 5929
= 6114 1
* 5876 112
* 1 6121
* 968 127
* 5 6123
= 6124 59
* 968 1
* 112 5747
= 6126 6127
* 6096 1
* 127 59
= 6129 6130
all 6131
spec 86 17 939
spec 6132 112 6133
spec 6128 112 6134
refl 6122
law 6136
subst 6125 6121 5879 6135 6137
* 5900 1
* 5 6126
= 6139 6140
spec 85 5876 5744
spec 6141 112 6142
subst 6120 6122 5880 6138 6143
refl 6117
law 6145
subst 6119 6111 5880 6144 6146
+ 1 6114
= 6115 6148
spec 53 5877 939
refl 6112
law 6151
subst 6149 6110 5877 6150 6152
subst 6116 6117 6065 6147 6153
* 5900 216
+ 6113 6139
= 6155 6156
* 5996 8
* 5996 5
* 5996 1
+ 6159 6160
= 6158 6161
all 6162
spec 74 5877 939
spec 6163 51 6164
spec 6157 112 6165
subst 6109 6112 6065 6154 6166
refl 6075
law 6168
subst 6108 6073 6065 6167 6169
subst 6079 6080 6066 6106 6170
* 6042 1
+ 6139 238
= 6172 6173
* 5997 1
+ 6160 59
= 6175 6176
all 6177
spec 80 5877 939
spec 6178 17 6179
spec 6174 6040 6180
subst 6064 6075 6066 6171 6181
subst 6064 6066 5894 6072 6182
refl 6061
law 6184
subst 6063 6055 5894 6183 6185
+ 1 6058
= 6059 6187
= 6057 1
* 64 51
* 64 112
+ 6190 6191
* 5898 51
* 5898 127
+ 6193 6194
= 6195 1
+ 64 6191
+ 5898 6194
= 6198 5915
* 5898 1
* 5 70
= 6200 6201
spec 85 5 5744
spec 6202 112 6203
refl 6197
law 6205
subst 6199 6191 5875 6204 6206
+ 1 6194
= 6195 6208
spec 53 64 939
refl 6192
law 6211
subst 6209 6190 64 6210 6212
subst 6196 6197 6046 6207 6213
* 5898 216
+ 6193 6200
= 6215 6216
* 5876 8
* 5876 5
* 5876 1
+ 6219 6220
= 6218 6221
all 6222
spec 74 64 939
spec 6223 51 6224
spec 6217 112 6225
subst 6189 6192 6046 6214 6226
refl 6056
law 6228
subst 6188 6054 6046 6227 6229
subst 6060 6061 6047 6186 6230
* 6043 1
+ 6200 6172
= 6232 6233
* 5948 1
+ 6220 59
= 6235 6236
all 6237
spec 80 64 939
spec 6238 6038 6239
spec 6234 6040 6240
subst 6045 6056 6047 6231 6241
subst 6045 6047 5896 6053 6242
* 6039 283
* 6043 561
= 6245 6232
= 561 1
+ 112 51
spec 5640 51 5641
= 1 5415
= 5415 1
+ 112 0
s 6252
= 5422 193
add0 112
law 6255
refl 6253
law 6257
subst 6254 6252 112 6256 6258
addS 112 0
law 6260
subst 6251 6253 283 6259 6261
refl 6248
law 6263
subst 6250 6248 283 6262 6264
subst 6247 6248 6040 6249 6265
refl 6244
law 6267
subst 6246 283 6040 6266 6268
* 1 561
= 5889 6270
= 5888 1
+ 64 5877
+ 6273 17
+ 5898 5900
+ 6275 1
+ 5898 5929
= 6276 6277
spec 6031 5877 6032
spec 6278 17 6279
= 5888 2903
= 5887 1
* 1 5939
* 5 25
+ 5898 59
= 6284 6285
spec 73 5 5288
spec 6286 5876 6287
= 5887 59
= 5871 1
= 5871 42
= 5747 5739
spec 66 112 939
spec 6292 17 6293
refl 445
law 6295
subst 6291 348 5876 6294 6296
subst 6290 5948 5939 5957 6297
refl 448
law 6299
subst 6289 445 5939 6298 6300
subst 6282 6283 6273 6288 6301
refl 449
law 6303
subst 6281 448 6273 6302 6304
subst 6272 6274 6039 6280 6305
refl 450
law 6307
subst 6271 449 6039 6306 6308
subst 6037 6244 6041 6269 6309
subst 6037 6041 5896 6243 6310
refl 451
law 6312
subst 6036 450 5896 6311 6313
subst 5892 5897 5886 6035 6314
subst 5891 451 5886 6315 6313
+ 5880 5939
+ 5877 6317
+ 5875 6318
+ 64 6319
+ 17 6320
+ 17 968
+ 5903 6322
+ 5900 6323
+ 5899 6324
+ 5898 6325
+ 112 6326
= 6327 1
+ 17 6319
+ 64 6329
+ 112 6325
+ 5898 6331
= 6332 5915
= 6331 1
+ 17 6318
+ 5875 6335
+ 112 6324
+ 5899 6337
= 6338 5922
= 6337 1
+ 17 6317
+ 5877 6341
+ 112 6323
+ 5900 6343
= 6344 5929
= 6343 1
+ 5880 5940
+ 112 6322
+ 5903 6348
= 6349 5936
refl 6347
law 6351
subst 6350 5940 5882 5947 6352
+ 112 5936
+ 5903 113
= 6354 6355
spec 5944 5880 5945
spec 6356 5939 6357
subst 6346 6347 5883 6353 6358
refl 6342
law 6360
subst 6345 6341 5883 6359 6361
+ 112 5929
+ 5900 113
= 6363 6364
spec 5944 5877 5945
spec 6365 6317 6366
subst 6340 6342 5884 6362 6367
refl 6336
law 6369
subst 6339 6335 5884 6368 6370
+ 112 5922
+ 5899 113
= 6372 6373
spec 5944 5875 5945
spec 6374 6318 6375
subst 6334 6336 5885 6371 6376
refl 6330
law 6378
subst 6333 6329 5885 6377 6379
+ 112 5915
+ 5898 113
= 6381 6382
spec 5944 64 5945
spec 6383 6319 6384
subst 6328 6330 5886 6380 6385
= 5873 113
= 5872 1
* 1 112
+ 1 6389
+ 51 6390
* 6391 5939
+ 5 1018
+ 51 6393
* 6394 6322
= 6395 1
+ 5875 6065
+ 64 6397
+ 5939 6398
+ 5899 6067
+ 5898 6400
+ 6322 6401
= 6402 1
+ 5880 5876
+ 5877 6404
+ 5875 6405
+ 64 6406
+ 5 6407
+ 5903 968
+ 5900 6409
+ 5899 6410
+ 5898 6411
+ 17 6412
= 6413 1
+ 5 6406
+ 64 6415
+ 17 6411
+ 5898 6417
= 6418 5915
= 6417 1
+ 5 6405
+ 5875 6421
+ 17 6410
+ 5899 6423
= 6424 5922
= 6423 1
+ 5 6404
+ 5877 6427
+ 17 6409
+ 5900 6429
= 6430 5929
+ 17 5936
+ 5903 25
= 6432 6433
spec 5493 5880 5494
spec 6434 5876 6435
refl 6428
law 6437
subst 6431 6427 6317 6436 6438
+ 17 5929
+ 5900 25
= 6440 6441
spec 5493 5877 5494
spec 6442 6404 6443
subst 6426 6428 6318 6439 6444
refl 6422
law 6446
subst 6425 6421 6318 6445 6447
+ 17 5922
+ 5899 25
= 6449 6450
spec 5493 5875 5494
spec 6451 6405 6452
subst 6420 6422 6319 6448 6453
refl 6416
law 6455
subst 6419 6415 6319 6454 6456
+ 17 5915
+ 5898 25
= 6458 6459
spec 5493 64 5494
spec 6460 6406 6461
subst 6414 6416 6320 6457 6462
+ 5876 6398
+ 5 6464
+ 968 6401
+ 17 6466
= 6467 25
= 6466 1
+ 5876 6397
+ 64 6470
+ 968 6400
+ 5898 6472
= 6473 5915
= 6472 1
+ 5876 6065
+ 5875 6476
+ 968 6067
+ 5899 6478
= 6479 5922
= 6478 1
+ 5876 5880
+ 5877 6482
+ 968 5903
+ 5900 6484
= 6485 5929
spec 5955 5880 5956
refl 6483
law 6488
subst 6486 6482 6404 6487 6489
+ 968 5929
+ 5900 5953
= 6491 6492
+ 5064 8
+ 5064 1
+ 5 6495
= 6494 6496
all 6497
spec 34 5876 939
spec 6498 5877 6499
spec 6493 5880 6500
subst 6481 6483 6405 6490 6501
refl 6477
law 6503
subst 6480 6476 6405 6502 6504
+ 968 5922
+ 5899 5953
= 6506 6507
spec 6498 5875 6499
spec 6508 6065 6509
subst 6475 6477 6406 6505 6510
refl 6471
law 6512
subst 6474 6470 6406 6511 6513
+ 968 5915
+ 5898 5953
= 6515 6516
spec 6498 64 6499
spec 6517 6397 6518
subst 6469 6471 6407 6514 6519
refl 6465
law 6521
subst 6468 6464 6407 6520 6522
+ 6322 1
+ 17 5953
= 6524 6525
spec 5140 5876 5141
spec 6526 6398 6527
subst 6403 6465 6408 6523 6528
subst 6403 6408 6320 6463 6529
* 51 5939
* 6390 5939
+ 6531 6532
* 51 6322
* 6393 6322
+ 6534 6535
= 6536 1
+ 5939 6532
+ 6322 6535
= 6539 6524
= 6535 1
+ 5875 5880
+ 6273 6542
+ 5899 5903
+ 6275 6544
= 6545 1
+ 5877 6542
+ 64 6547
+ 5900 6544
+ 5898 6549
= 6550 5915
+ 5900 5922
+ 5899 5929
= 6552 6553
+ 5996 1
+ 5 6555
= 5999 6556
all 6557
spec 34 5877 939
spec 6558 5875 6559
spec 6554 5880 6560
refl 6548
law 6562
subst 6551 6547 6397 6561 6563
spec 6278 6542 6279
subst 6546 6548 6398 6564 6565
* 6389 5939
+ 6283 6567
* 5 6322
* 1018 6322
+ 6569 6570
= 6571 1
+ 6273 6567
+ 6275 6570
= 6574 6276
= 6570 1
* 6389 5
* 6389 5876
+ 6577 6578
* 1018 17
* 1018 968
+ 6580 6581
= 6582 1
+ 5875 6578
+ 5899 6581
= 6585 5922
= 6581 1
* 112 5876
* 1 6588
* 127 968
* 5 6590
= 6591 59
= 6590 1
* 348 112
* 5870 127
= 6595 5739
refl 6594
law 6597
subst 6596 348 5876 6294 6598
= 1 6595
* 5870 1
* 127 238
= 6601 6602
all 5761
spec 86 112 939
spec 6604 17 6605
spec 6603 112 6606
subst 6600 6594 6588 6607 6598
subst 6593 6594 6121 6599 6608
subst 6593 6121 5879 6135 6609
refl 6589
law 6611
subst 6592 6588 5879 6610 6612
* 1018 1
* 5 5747
= 6614 6615
spec 85 112 5744
spec 6616 5876 6617
subst 6587 6589 5880 6613 6618
refl 6584
law 6620
subst 6586 6578 5880 6619 6621
+ 1 6581
= 6582 6623
= 6580 1
* 1 148
* 5 146
= 6627 59
spec 6292 5 6293
refl 6626
law 6630
subst 6628 148 1077 6629 6631
spec 6616 5 6617
subst 6625 6626 5875 6632 6633
refl 6579
law 6635
subst 6624 6577 5875 6634 6636
subst 6583 6584 6542 6622 6637
* 1018 25
+ 6580 6614
= 6639 6640
* 17 364
* 6642 8
* 6642 5
* 6642 1
+ 6644 6645
= 6643 6646
all 6647
spec 74 6389 939
spec 6648 5 6649
spec 6641 5876 6650
subst 6576 6579 6542 6638 6651
refl 6573
law 6653
subst 6575 6567 6542 6652 6654
+ 1 6570
= 6571 6656
refl 6568
law 6658
subst 6657 6283 6273 6288 6659
subst 6572 6573 6543 6655 6660
* 6393 1
+ 59 6614
= 6662 6663
spec 79 6389 5314
spec 6664 5939 6665
subst 6541 6568 6543 6661 6666
subst 6541 6543 6398 6566 6667
refl 6538
law 6669
subst 6540 6532 6398 6668 6670
+ 1 6535
= 6536 6672
= 6534 1
* 51 5876
+ 760 6675
* 51 968
+ 1612 6677
= 6678 1
+ 5 6675
+ 17 6677
= 6681 25
spec 56 5876 939
refl 6680
law 6684
subst 6682 6675 5876 6683 6685
+ 1 6677
= 6678 6687
spec 56 5 939
refl 6676
law 6690
subst 6688 760 5 6689 6691
subst 6679 6680 5939 6686 6692
* 51 25
+ 1612 55
= 6694 6695
* 51 8
+ 760 55
= 6697 6698
all 6699
spec 74 51 939
spec 6700 5 6701
spec 6696 5876 6702
subst 6674 6676 5939 6693 6703
refl 6533
law 6705
subst 6673 6531 5939 6704 6706
subst 6537 6538 6399 6671 6707
* 6394 1
+ 55 6662
= 6709 6710
spec 5406 6390 5407
spec 6711 5939 6712
subst 6396 6533 6399 6708 6713
subst 6396 6399 6320 6530 6714
* 6391 445
* 6394 5871
= 6717 6709
refl 6716
law 6719
subst 6718 445 5939 6298 6720
* 1 5871
= 5872 6722
= 666 1
+ 6390 51
+ 6393 51
= 6726 1
+ 51 6389
+ 1 6728
+ 5 216
+ 51 8
= 6730 6731
spec 34 1 939
spec 33 51 6733
spec 6732 6389 6734
+ 6389 51
+ 1 6736
+ 1018 51
+ 5 6738
= 6739 8
+ 1018 1
+ 1 1018
= 6741 6742
spec 15 6389 939
spec 6743 51 6744
refl 6737
law 6746
subst 6740 6736 6728 6745 6747
+ 6393 1
+ 5 6741
= 6749 6750
spec 22 6389 5183
spec 6751 51 6752
subst 6727 6737 6729 6748 6753
subst 6727 6729 6391 6735 6754
s 6390
= 1 6726
+ 6390 0
s 6758
+ 6393 0
s 6760
= 6761 193
add0 6390
law 6763
refl 6759
law 6765
subst 6762 6758 6390 6764 6766
addS 6390 0
law 6768
subst 6727 6759 6756 6767 6769
refl 6725
law 6771
subst 6757 6725 6756 6770 6772
= 666 193
= 568 1
* 6040 1
* 5383 5
= 6777 1
+ 55 238
+ 760 6096
= 6780 1
+ 1 238
+ 5 6096
= 6783 8
spec 6292 1 6293
refl 6782
law 6786
subst 6784 238 6389 6785 6787
+ 1 6096
= 6780 6789
refl 6779
law 6791
subst 6790 55 1 940 6792
subst 6781 6782 6390 6788 6793
* 5383 1
+ 55 5747
= 6795 6796
spec 5406 112 5407
spec 6797 1 6798
subst 6778 6779 6390 6794 6799
= 568 64
refl 288
law 6802
subst 6801 283 6040 6266 6803
subst 6775 6776 6390 6800 6804
refl 444
law 6806
subst 6774 288 6390 6805 6807
subst 6724 6756 6725 6773 6808
subst 6724 6725 6391 6755 6809
refl 446
law 6811
subst 6723 444 6391 6810 6812
subst 6388 6716 6392 6721 6813
subst 6388 6392 6320 6715 6814
refl 447
law 6816
subst 6387 446 6320 6815 6817
subst 5874 6321 5886 6386 6818
subst 5874 5886 451 6316 6819
gen 6820
gen 6821
gen 6822
gen 6823
mp 456 5869 6824
intro 6825
imp 423 4581
all 6827
imp 6828 89
all 6829
imp 6830 89
imp 204 6831
all 6832
spec 6832 1 939
spec 92 1 939
mp 92 6834 6835
intro 6836
imp 287 4581
all 6838
imp 6839 89
all 6840
imp 6841 89
imp 379 6842
imp 6832 6843
all 6844
= 7 0
imp 6846 89
all 6847
imp 6848 89
imp 6849 434
all 6850
imp 6851 89
all 6852
imp 6853 89
imp 97 6854
ind 6832
* 6 112
s 6857
* 6858 1
* 303 0
s 6860
= 6859 6861
imp 6862 89
all 6863
imp 6864 89
imp 6849 6865
all 6866
spec 6852 0 939
spec 181 1 939
imp 97 186
imp 856 6870
= 665 17
imp 6872 89
all 6873
imp 6874 89
imp 108 1193
imp 6875 6876
all 6877
spec 125 193 939
spec 6878 0 6879
spec 6871 1 6880
mp 6849 6881 939
spec 97 1 939
mp 97 6882 6883
mp 180 6869 6884
intro 6885
dne 6886
intro 6887
gen 6888
mp 6867 6868 6889
intro 6890
intro 6891
mp 6855 6856 6892
spec 3754 5 3755
mp 102 6894 3757
mp 379 6895 939
mp 204 939 6896
= 7 561
imp 6898 89
all 6899
imp 6900 89
* 3230 17
s 6902
= 4591 6903
imp 6904 89
all 6905
imp 6906 89
imp 6901 6907
all 6908
imp 6909 89
all 6910
imp 6911 89
* 384 5
= 6913 4803
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
= 113 112
imp 6920 89
all 6921
imp 6922 89
* 514 5
= 6924 4814
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 4572 6931
imp 4742 6932
imp 3228 6933
imp 3221 6934
imp 2787 3278
imp 229 6936
all 6937
* 685 5
s 4839
= 6939 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 379 6947
imp 3359 6948
imp 6938 6949
imp 3274 6950
all 6951
= 216 519
imp 6953 89
all 6954
imp 6955 89
= 59 690
imp 6957 89
all 6958
imp 6959 89
imp 363 6960
imp 229 6961
all 6962
* 718 5
* 2448 1
s 6965
= 6964 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 379 6973
imp 375 6974
imp 6963 6975
imp 6956 6976
all 6977
all 6978
spec 400 112 939
spec 6979 17 6980
spec 6952 17 6981
spec 6935 5 6982
mp 359 6983 939
mp 371 6984 939
spec 92 17 939
mp 6923 6985 6986
mp 740 6987 939
= 7 563
imp 6989 89
all 6990
imp 6991 89
* 4944 17
s 6993
= 4976 6994
imp 6995 89
all 6996
imp 6997 89
imp 6992 6998
all 6999
imp 7000 89
all 7001
imp 7002 89
= 7 810
imp 7004 89
all 7005
imp 7006 89
* 3503 1
* 3534 17
s 7009
= 7008 7010
imp 7011 89
all 7012
imp 7013 89
imp 7007 7014
all 7015
imp 7016 89
all 7017
imp 7018 89
* 127 6994
+ 7020 17
* 4944 7021
s 7022
= 4976 7023
imp 7024 89
all 7025
imp 7026 89
imp 6992 7027
all 7028
* 17 4803
+ 7030 1
spec 7017 7031 939
* 718 1
= 7033 5
imp 7034 89
all 7035
imp 7036 89
s 5054
* 4640 7038
* 112 7038
+ 7040 5
* 3230 7041
s 7042
= 1 7023
* 4944 1
s 7045
* 127 7046
+ 7047 1
* 4944 7048
s 7049
* 4946 7046
= 7050 7051
* 3534 1
s 7053
* 5 7054
+ 7055 1
* 3534 7056
s 7057
* 3534 5
s 7059
* 7060 7054
= 7058 7061
all 7062
spec 411 3230 939
spec 7063 112 7064
spec 7052 5 7065
refl 7043
law 7067
subst 7044 7043 7039 7066 7068
= 1 127
imp 7070 89
* 4946 6994
= 4976 7072
imp 7073 89
all 7074
imp 7075 89
* 3534 364
s 7077
= 7033 7078
imp 7079 89
all 7080
imp 7081 89
* 7078 5
= 7033 7083
imp 7084 89
all 7085
imp 7086 89
imp 7082 7087
= 4896 17
imp 7089 89
all 7090
imp 7091 89
= 4896 69
imp 7093 89
all 7094
imp 7095 89
imp 7092 7096
all 7097
* 193 512
s 7099
spec 249 7100 939
spec 7098 4640 7101
spec 7088 7038 7102
= 7 364
imp 7104 89
all 7105
imp 7106 89
= 7008 7078
imp 7108 89
all 7109
imp 7110 89
imp 4973 7111
spec 7112 1 939
spec 209 127 4524
spec 252 1 939
spec 251 127 7115
mp 6992 7116 939
mp 2619 7114 7117
mp 7071 7118 939
mp 7107 7113 7119
mp 4980 7103 7120
mp 7076 939 7121
intro 7122
* 3534 112
s 7124
* 7078 7125
= 7008 7126
imp 7127 89
all 7128
imp 7129 89
subst 3990 1 127 939 4113
* 810 690
s 7132
* 7133 1
= 7134 5
imp 7135 89
all 7136
imp 7137 89
* 7038 4640
= 1 7072
* 4946 1
* 1 4946
= 7141 7142
spec 66 4640 939
spec 7143 7038 7144
refl 7039
law 7146
subst 7140 7039 7139 7145 7147
* 2418 1
= 7149 6994
imp 7150 89
all 7151
imp 7152 89
= 7134 7125
imp 7154 89
all 7155
imp 7156 89
* 7125 5
= 7134 7158
imp 7159 89
all 7160
imp 7161 89
imp 7157 7162
* 1232 723
s 7164
* 7165 1
= 7166 17
imp 7167 89
all 7168
imp 7169 89
= 7166 69
imp 7171 89
all 7172
imp 7173 89
imp 7170 7174
all 7175
spec 249 2389 939
spec 7176 7038 7177
spec 7163 4640 7178
* 2389 17
= 7180 7038
spec 7151 17 939
mp 7181 7182 939
intro 7183
mp 7153 7179 7184
subst 7138 7139 7039 7148 7185
subst 7130 127 1 7131 7186
mp 7076 939 7187
intro 7188
mp 7071 7123 7189
intro 7190
dne 7191
subst 7037 7039 7043 7069 7192
intro 7193
gen 7194
mp 7029 7032 7195
intro 7196
mp 7019 939 7197
intro 7198
gen 7199
mp 6916 939 7200
intro 7201
dne 7202
mp 7003 939 7203
intro 7204
gen 7205
mp 6919 6988 7206
intro 7207
dne 7208
mp 6912 939 7209
intro 7210
gen 7211
mp 6830 6897 7212
intro 7213
dne 7214
intro 7215
intro 7216
gen 7217
mp 6845 6893 7218
mp 6833 6837 7219
intro 7220
intro 7221
gen 7222
gen 7223
mp 443 6826 7224
intro 7225
s 148
* 17 7227
+ 7228 5
* 112 7229
s 7230
= 7231 1
* 17 17
* 5 7233
* 1 7234
* 1 17
+ 7236 5898
+ 7235 7237
+ 51 7238
s 348
* 7240 7227
= 1 7241
= 7241 1
+ 51 5898
+ 51 7236
* 7244 7245
+ 51 5876
+ 51 1077
* 7247 7248
= 7249 1
+ 7235 5898
+ 7245 7251
* 5 5879
+ 7253 5876
+ 7248 7254
= 7255 1
+ 7236 7251
+ 51 7257
+ 1077 7254
+ 51 7259
= 7260 216
+ 7253 1
+ 1077 7262
+ 1077 1
+ 7253 7264
= 7263 7265
+ 1401 8
+ 1401 1
+ 5 7268
= 7267 7269
all 7270
spec 34 7236 939
spec 7271 7235 7272
spec 7266 5898 7273
refl 7258
law 7275
subst 7261 7257 7238 7274 7276
+ 7248 1
+ 51 7264
= 7278 7279
+ 5402 1
= 7281 6731
all 7282
spec 23 51 939
spec 7283 7236 7284
spec 7280 7251 7285
subst 7256 7258 7239 7277 7286
* 51 7245
* 5898 7245
+ 7288 7289
* 51 7248
* 5876 7248
+ 7291 7292
= 7293 1
+ 7245 7289
+ 7248 7292
= 7296 7278
= 7292 1
+ 5898 7235
+ 5876 1
+ 1 5876
= 7300 7301
spec 15 5898 939
spec 7302 7235 7303
* 5898 7236
+ 6193 7305
* 5876 51
* 5876 1077
+ 7307 7308
= 7309 1
+ 5898 7305
+ 5876 7308
= 7312 7300
= 7308 1
* 1 7233
* 5 7315
* 5 5878
* 17 7317
= 7318 1
* 64 7233
spec 6202 7233 6203
* 59 7233
* 69 5878
* 1 5878
= 7323 7324
= 70 7236
spec 66 5 939
spec 7326 1 7327
refl 7322
law 7329
subst 7325 59 64 7328 7330
= 1 7323
* 148 1
* 112 59
= 7333 7334
all 7335
spec 86 5 939
spec 7336 1 7337
spec 84 7233 7338
subst 7332 7322 7316 7339 7330
subst 7319 7322 7320 7331 7340
subst 7319 7320 7235 7321 7341
* 17 7236
* 5 7343
* 112 1077
* 17 7345
= 7346 70
= 7345 1
* 7236 17
* 1077 1
* 5 238
= 7350 7351
spec 85 17 5744
spec 7352 17 7353
* 70 17
* 148 112
= 7356 6389
= 238 6389
spec 66 17 939
spec 7358 1 7359
refl 7355
law 7361
subst 7357 70 7236 7360 7362
= 1 7356
spec 6132 1 6133
spec 7335 17 7365
subst 7364 7355 7343 7366 7362
subst 7348 7355 7349 7363 7367
subst 7348 7349 7315 7354 7368
refl 7344
law 7370
subst 7347 7343 7315 7369 7371
* 17 238
= 6220 7373
spec 7336 17 7337
spec 7374 7236 7375
subst 7314 7344 7316 7372 7376
subst 7314 7316 7235 7342 7377
refl 7311
law 7379
subst 7313 7305 7235 7378 7380
+ 1 7308
= 7309 7382
spec 53 5898 939
refl 7306
law 7385
subst 7383 6193 5898 7384 7386
subst 7310 7311 7299 7381 7387
* 5876 216
+ 7307 6220
= 7389 7390
* 968 8
* 968 5
+ 7393 6126
= 7392 7394
all 7395
spec 74 5898 939
spec 7396 51 7397
spec 7391 7236 7398
subst 7298 7306 7299 7388 7399
subst 7298 7299 7251 7304 7400
refl 7295
law 7402
subst 7297 7289 7251 7401 7403
+ 1 7292
= 7293 7405
= 7291 1
* 51 7236
+ 1047 7408
* 51 1077
+ 1047 7410
= 7411 1
+ 51 7408
+ 51 7410
= 7414 216
spec 56 7236 939
refl 7413
law 7417
subst 7415 7408 7236 7416 7418
+ 1 7410
= 7411 7420
refl 7409
law 7422
subst 7421 1047 51 1130 7423
subst 7412 7413 7245 7419 7424
* 51 216
+ 1047 55
= 7426 7427
spec 6700 51 6701
spec 7428 7236 7429
subst 7407 7409 7245 7425 7430
refl 7290
law 7432
subst 7406 7288 7245 7431 7433
subst 7294 7295 7252 7404 7434
* 7247 1
+ 55 6220
= 7436 7437
spec 5406 5898 5407
spec 7438 7245 7439
subst 7250 7290 7252 7435 7440
subst 7250 7252 7239 7287 7441
* 7244 402
* 7247 7227
= 7444 7436
= 7227 1
+ 7236 51
+ 1 1077
= 7264 7448
spec 15 7236 939
spec 7449 51 7450
s 7236
+ 1077 51
= 1 7453
= 7453 1
+ 7236 0
s 7456
+ 1077 0
s 7458
= 7459 193
add0 7236
law 7461
refl 7457
law 7463
subst 7460 7456 7236 7462 7464
addS 7236 0
law 7466
subst 7455 7457 7452 7465 7467
refl 7447
law 7469
subst 7454 7447 7452 7468 7470
= 7227 193
refl 402
law 7473
subst 7472 70 7236 7360 7474
subst 7446 7452 7447 7471 7475
subst 7446 7447 7245 7451 7476
refl 7443
law 7478
subst 7445 402 7245 7477 7479
* 1 7227
= 7241 7481
= 7240 1
+ 5898 51
spec 7302 51 7303
s 5898
+ 5876 51
= 1 7487
= 7487 1
+ 5898 0
s 7490
+ 5876 0
s 7492
= 7493 193
add0 5898
law 7495
refl 7491
law 7497
subst 7494 7490 5898 7496 7498
addS 5898 0
law 7500
subst 7489 7491 7486 7499 7501
refl 7484
law 7503
subst 7488 7484 7486 7502 7504
= 7240 193
spec 7358 5 7359
refl 407
law 7508
subst 7506 69 5898 7507 7509
subst 7483 7486 7484 7505 7510
subst 7483 7484 7244 7485 7511
refl 408
law 7513
subst 7482 407 7244 7512 7514
subst 7243 7443 7246 7480 7515
subst 7243 7246 7239 7442 7516
subst 7242 408 7239 7517 7514
+ 7238 51
+ 1077 5876
+ 7253 7520
+ 7521 51
= 7522 1
+ 51 7237
+ 7235 7524
+ 7253 216
+ 51 7262
= 7526 7527
* 17 5902
+ 7529 8
+ 7529 1
+ 5 7531
= 7530 7532
all 7533
spec 34 7235 939
spec 7534 51 7535
spec 7528 7237 7536
+ 7237 51
+ 7235 7538
+ 7520 51
+ 7253 7540
= 7541 7262
= 7540 1
+ 7236 7244
+ 1077 216
= 7545 7279
spec 7271 51 7272
spec 7546 5898 7547
+ 7236 7484
+ 1077 7487
= 7550 7264
refl 7549
law 7552
subst 7551 7484 7244 7485 7553
+ 7520 1
+ 1077 7300
= 7555 7556
+ 1401 5
+ 7558 1
= 7559 7267
all 7560
spec 23 7236 939
spec 7561 5898 7562
spec 7557 51 7563
subst 7543 7549 7544 7554 7564
subst 7543 7544 7524 7548 7565
refl 7539
law 7567
subst 7542 7538 7524 7566 7568
+ 7521 1
+ 7253 7555
= 7570 7571
+ 7529 5
+ 7573 1
= 7574 7530
all 7575
spec 23 7235 939
spec 7576 7237 7577
spec 7572 51 7578
subst 7523 7539 7525 7569 7579
subst 7523 7525 7239 7537 7580
s 7238
= 1 7522
+ 7238 0
s 7584
+ 7521 0
s 7586
= 7587 193
add0 7238
law 7589
refl 7585
law 7591
subst 7588 7584 7238 7590 7592
addS 7238 0
law 7594
subst 7523 7585 7582 7593 7595
refl 7519
law 7597
subst 7583 7519 7582 7596 7598
= 7231 193
= 7230 1
* 1 5898
+ 7602 5
+ 1 7603
* 17 7604
* 5 5876
+ 7606 17
+ 5 7607
* 112 7608
= 7609 1
* 17 7603
+ 70 7611
* 112 7607
+ 148 7613
= 7614 1
+ 7236 7611
+ 1077 7613
= 7617 7264
= 7613 1
* 17 7602
+ 7620 69
* 112 7606
+ 7622 348
= 7623 1
+ 7235 69
+ 7253 348
= 7626 7262
refl 7625
law 7628
subst 7627 69 5898 7507 7629
+ 1 348
= 7623 7631
= 7622 1
* 17 5898
* 1 7634
* 5 6588
= 7636 59
= 6588 1
* 5898 17
spec 7374 17 7375
* 69 17
= 6594 6389
refl 7641
law 7643
subst 7642 69 5898 7507 7644
= 1 6594
* 348 1
* 112 70
= 7647 7648
spec 6132 5 6133
spec 7649 17 7650
subst 7646 7641 7634 7651 7644
subst 7638 7641 7639 7645 7652
subst 7638 7639 7234 7640 7653
refl 7635
law 7655
subst 7637 7634 7234 7654 7656
* 7236 5898
spec 7352 5898 7353
* 70 5898
* 148 5876
= 7661 5877
refl 7660
law 7663
subst 7662 70 7236 7360 7664
= 1 7661
spec 7335 5898 7365
subst 7666 7660 7620 7667 7664
subst 7633 7660 7658 7665 7668
subst 7633 7658 7635 7659 7669
subst 7633 7635 7235 7657 7670
refl 7621
law 7672
subst 7632 7620 7235 7671 7673
subst 7624 7625 7251 7630 7674
+ 7606 1
* 112 7676
+ 7622 238
= 7677 7678
spec 6099 7602 6100
spec 7679 5 7680
subst 7619 7621 7251 7675 7681
refl 7616
law 7683
subst 7618 7611 7251 7682 7684
+ 1 7613
= 7614 7686
refl 7612
law 7688
subst 7687 70 7236 7360 7689
subst 7615 7616 7257 7685 7690
spec 6099 1 6100
spec 5250 7603 7692
subst 7610 7612 7257 7691 7693
subst 7610 7257 7238 7274 7694
= 7230 238
= 7229 1
+ 7603 1
+ 7607 5
= 7699 1
+ 7602 13
+ 7606 8
+ 5 7676
= 7702 7703
* 17 968
+ 7705 8
+ 7705 1
+ 5 7707
= 7706 7708
all 7709
spec 34 7602 939
spec 7710 1 7711
spec 7704 5 7712
+ 7602 8
+ 7606 18
= 7715 7676
refl 7714
law 7717
subst 7716 8 13 5451 7718
+ 7607 1
+ 7606 25
= 7720 7721
+ 7705 5
+ 7723 1
= 7724 7706
all 7725
spec 23 7602 939
spec 7726 5 7727
spec 7722 1 7728
subst 7700 7714 7701 7719 7729
subst 7700 7701 7604 7713 7730
= 7229 13
= 7228 1
* 5 7245
* 17 7248
= 7735 1
+ 5 7602
spec 4550 7602 4551
* 5 7236
+ 5234 7739
* 17 1077
+ 5237 7741
= 7742 1
+ 5 7739
+ 17 7741
= 7745 25
= 7741 1
* 64 17
spec 6202 17 6203
* 59 17
* 69 112
= 7751 6389
refl 7750
law 7753
subst 7752 59 64 7328 7754
= 1 7751
spec 84 17 7338
subst 7756 7750 7739 7757 7754
subst 7747 7750 7748 7755 7758
subst 7747 7748 7602 7749 7759
refl 7744
law 7761
subst 7746 7739 7602 7760 7762
+ 1 7741
= 7742 7764
refl 7740
law 7766
subst 7765 5234 5 5260 7767
subst 7743 7744 7737 7763 7768
spec 5267 7236 5268
subst 7736 7740 7737 7769 7770
subst 7736 7737 7603 7738 7771
= 7228 70
refl 403
law 7774
subst 7773 402 7245 7477 7775
subst 7733 7734 7603 7772 7776
refl 404
law 7778
subst 7732 403 7603 7777 7779
subst 7697 7698 7604 7731 7780
refl 405
law 7782
subst 7696 404 7604 7781 7783
subst 7601 7605 7238 7695 7784
refl 406
law 7786
subst 7600 405 7238 7785 7787
subst 7232 7582 7519 7599 7788
subst 7232 7519 7239 7581 7789
subst 7232 7239 408 7518 7790
gen 7791
gen 7792
gen 7793
mp 412 7226 7794
intro 7795
* 1719 5
* 2389 1
s 7798
= 7797 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
= 58 364
imp 7807 89
all 7808
spec 3227 193 939
spec 220 1 939
mp 220 7810 7811
= 113 127
imp 7813 89
all 7814
imp 7815 89
imp 635 186
imp 3101 7817
spec 6878 17 6879
spec 7818 112 7819
+ 193 5
= 7821 17
spec 421 5 939
+ 6 17
= 7824 1
+ 51 13
+ 168 5
= 1 7827
= 7827 1
+ 51 17
+ 7830 5
= 7831 1
+ 51 18
= 7833 216
refl 6731
law 7835
subst 7834 8 13 5451 7836
+ 7830 1
+ 51 25
= 7838 7839
spec 7283 5 7284
spec 7840 1 7841
subst 7832 6731 7826 7837 7842
= 7827 13
= 168 1
+ 5 51
spec 4550 51 4551
+ 17 51
= 1 7848
= 7848 1
+ 5 0
s 7851
+ 17 0
s 7853
= 7854 193
add0 5
law 7856
refl 7852
law 7858
subst 7855 7851 5 7857 7859
addS 5 0
law 7861
subst 7850 7852 6 7860 7862
refl 7846
law 7864
subst 7849 7846 6 7863 7865
subst 7845 7846 5402 7847 7866
refl 7
law 7868
subst 7844 6 5402 7867 7869
subst 7829 7281 7826 7843 7870
subst 7828 7 7826 7871 7869
+ 216 5
spec 7283 1 7284
spec 7282 5 7874
= 7824 42
= 6 1
spec 15 1 939
spec 14 51 7878
= 1 7846
= 7846 1
s 1139
= 7852 193
add0 1
law 7884
refl 7882
law 7886
subst 7883 1139 1 7885 7887
addS 1 0
law 7889
subst 7881 7882 193 7888 7890
refl 1157
law 7892
subst 7880 1157 193 7891 7893
subst 7877 1157 216 7879 7894
refl 7821
law 7896
subst 7876 193 216 7895 7897
subst 7825 7873 7826 7875 7898
subst 7825 7826 7 7872 7899
subst 7825 7 17 939 7900
mp 7822 7823 7901
intro 7902
mp 423 7820 7903
mp 7816 7904 939
mp 4572 7812 7905
* 3381 5
s 7149
= 7907 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
* 1719 1
* 1718 1718
* 1718 7917
s 7918
= 7916 7919
imp 7920 89
all 7921
= 216 1718
imp 7923 89
all 7924
imp 7925 89
spec 346 380 939
= 216 568
imp 7928 89
all 7929
imp 7930 89
imp 229 7931
imp 4750 7932
spec 236 168 939
spec 7933 364 7934
mp 4746 7935 4781
mp 3274 7936 939
mp 7926 7927 7937
* 563 690
s 7939
* 7940 5
s 7134
= 7941 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
* 561 17
* 561 3380
* 7950 7951
+ 7952 5
* 3381 7953
= 7954 7908
imp 7955 89
all 7956
imp 7957 89
* 283 5
* 283 1718
* 7959 7960
+ 7961 1
spec 7947 7962 939
* 1719 7962
* 2389 7961
s 7965
= 7964 7966
spec 7956 7961 939
= 7954 1
* 1719 7961
+ 7970 7916
* 3381 7952
+ 7972 7907
= 7973 1
+ 7970 7919
* 3380 3380
* 3380 7976
s 7977
+ 7972 7978
= 7979 1
* 513 7961
s 7981
+ 7970 7982
* 2302 7952
s 7984
+ 7972 7985
= 7986 1
+ 1719 513
* 7988 7961
s 7989
+ 3381 2302
* 7991 7952
s 7992
* 1 7952
s 7994
= 7993 7995
= 1 2418
= 2418 1
+ 283 168
* 7999 512
s 8000
+ 561 283
* 8002 519
s 8003
= 8004 1
+ 1718 513
s 8006
= 1 7991
+ 3381 1
+ 3380 1
s 8010
= 8009 8011
spec 11 1718 939
spec 8012 513 8013
refl 7988
law 8015
subst 8008 7988 8007 8014 8016
= 8004 193
* 8002 1
+ 571 288
= 8019 8020
+ 563 5
* 8022 1
+ 3986 59
= 8023 8024
all 8025
spec 80 283 939
spec 8026 168 8027
spec 8021 512 8028
refl 8001
law 8030
subst 8018 8000 8006 8029 8031
subst 8005 8007 7988 8017 8032
* 1 519
s 8034
= 2418 8035
+ 283 17
s 8037
= 1 8002
addS 283 17
law 8040
refl 7999
law 8042
subst 8039 7999 8038 8041 8043
= 563 193
+ 561 112
= 1 8046
refl 8037
law 8048
subst 8047 8037 127 939 8049
refl 561
law 8051
subst 8045 127 8037 8050 8052
subst 5414 8038 7999 8044 8053
refl 2389
law 8055
subst 8036 561 7999 8054 8056
subst 7998 8001 7988 8033 8057
subst 7997 2389 7988 8058 8056
refl 7990
law 8060
subst 7996 7988 2389 8059 8061
+ 7970 7981
s 8063
+ 7972 7984
s 8065
= 8066 193
= 1 7992
* 7991 1
* 3381 1
* 2302 1
+ 8070 8071
= 8069 8072
+ 7940 5
* 8074 1
* 7940 1
+ 8076 59
= 8075 8077
all 8078
spec 80 1719 939
spec 8079 513 8080
spec 8073 7961 8081
refl 7989
law 8083
subst 8068 7989 8063 8082 8084
refl 8064
law 8086
subst 8067 8063 7989 8085 8087
addS 7970 7981
law 8089
subst 7987 8064 7990 8088 8090
subst 7987 7990 7966 8062 8091
+ 7972 193
= 7979 8093
= 1 7984
= 7984 1
* 168 7959
* 512 7960
* 8097 8098
* 519 7951
* 1 8100
= 8101 7977
* 283 7950
= 1 8103
= 8103 1
* 168 5
* 283 8106
* 283 17
* 561 8108
= 8109 571
refl 8107
law 8111
subst 8110 8106 512 939 8112
+ 7606 1077
+ 5898 8114
+ 5 8115
= 1 8109
= 8109 1
+ 5 5898
* 6040 8119
* 5383 5881
= 8121 1
+ 8119 8114
+ 5881 1
+ 17 7300
= 8124 8125
spec 5140 5898 5141
spec 8126 8114 8127
* 51 8119
* 112 8119
+ 8129 8130
* 51 5881
* 127 5881
+ 8132 8133
= 8134 1
+ 8119 8130
+ 5881 8133
= 8137 8124
= 8133 1
+ 1077 7606
+ 1 1401
= 7268 8141
spec 15 1077 939
spec 8142 7606 8143
* 112 5898
+ 148 8145
* 127 5876
+ 146 8147
= 8148 1
+ 1077 8145
+ 1401 8147
= 8151 7268
= 8147 1
* 5 348
* 17 5870
= 8155 70
refl 8154
law 8157
subst 8156 348 5876 6294 8158
* 1077 17
* 1401 1
* 17 5747
= 8161 8162
spec 7336 112 7337
spec 8163 17 8164
* 148 17
* 146 112
= 8167 6389
refl 8166
law 8169
subst 8168 148 1077 6629 8170
= 1 8167
* 146 1
* 127 70
= 8173 8174
spec 6604 5 6605
spec 8175 17 8176
subst 8172 8166 8145 8177 8170
subst 8153 8166 8160 8171 8178
subst 8153 8160 8154 8165 8179
subst 8153 8154 7606 8159 8180
refl 8150
law 8182
subst 8152 8145 7606 8181 8183
+ 1 8147
= 8148 8185
refl 8146
law 8187
subst 8186 148 1077 6629 8188
subst 8149 8150 8140 8184 8189
* 127 25
+ 146 5747
= 8191 8192
* 364 8
+ 5749 5399
= 8194 8195
all 8196
spec 74 112 939
spec 8197 5 8198
spec 8193 5898 8199
subst 8139 8146 8140 8190 8200
subst 8139 8140 8114 8144 8201
refl 8136
law 8203
subst 8138 8130 8114 8202 8204
+ 1 8133
= 8134 8206
= 8132 1
* 51 5898
+ 760 8209
+ 1612 6675
= 8211 1
+ 5 8209
+ 17 6675
= 8214 25
spec 56 5898 939
refl 8213
law 8217
subst 8215 8209 5898 8216 8218
+ 1 6675
= 8211 8220
refl 8210
law 8222
subst 8221 760 5 6689 8223
subst 8212 8213 8119 8219 8224
spec 6696 5898 6702
subst 8208 8210 8119 8225 8226
refl 8131
law 8228
subst 8207 8129 8119 8227 8229
subst 8135 8136 8123 8205 8230
spec 6797 8119 6798
subst 8122 8131 8123 8231 8232
subst 8122 8123 8116 8128 8233
* 6040 8106
* 5383 8108
= 8236 6795
= 8108 1
* 7830 5
* 6040 17
= 8240 1
+ 760 69
+ 1612 348
= 8243 1
+ 5 69
+ 17 348
= 8246 25
refl 8245
law 8248
subst 8247 69 5898 7507 8249
= 8243 7631
refl 8242
law 8252
subst 8251 760 5 6689 8253
subst 8244 8245 8119 8250 8254
= 6776 6779
spec 5406 17 5407
spec 8256 5 8257
subst 8241 8242 8119 8255 8258
= 8108 7236
= 283 1
spec 2904 51 2905
= 1 6248
= 6248 1
= 6253 193
add0 17
law 8266
refl 7854
law 8268
subst 8265 7853 17 8267 8269
addS 17 0
law 8271
subst 8264 7854 168 8270 8272
refl 7848
law 8274
subst 8263 7848 168 8273 8275
subst 8261 7848 7830 8262 8276
refl 8106
law 8278
subst 8260 168 7830 8277 8279
subst 8238 8239 8119 8259 8280
refl 8235
law 8282
subst 8237 8106 8119 8281 8283
* 1 8108
= 8109 8285
subst 8286 283 6040 6266 8112
subst 8118 8235 8120 8284 8287
subst 8118 8120 8116 8234 8288
subst 8117 8107 8116 8289 8112
+ 5 1077
* 7830 8291
+ 17 1401
* 6040 8293
= 8294 1
+ 5898 7606
+ 8291 8296
+ 5876 7705
+ 8293 8298
= 8299 1
+ 1077 8296
+ 5 8301
+ 1401 8298
+ 17 8303
= 8304 25
= 8303 1
+ 5898 8140
+ 1401 7705
+ 5876 8308
= 8309 7300
refl 8307
law 8311
subst 8310 8140 8114 8144 8312
+ 1401 7300
+ 5876 7268
= 8314 8315
+ 818 8
+ 818 1
+ 5 8318
= 8317 8319
all 8320
spec 34 1077 939
spec 8321 5898 8322
spec 8316 7606 8323
subst 8306 8307 8115 8313 8324
refl 8302
law 8326
subst 8305 8301 8115 8325 8327
+ 8293 1
+ 17 7268
= 8329 8330
spec 5140 1077 5141
spec 8331 8296 8332
subst 8300 8302 8116 8328 8333
* 51 8291
* 17 8291
+ 8335 8336
* 51 8293
* 112 8293
+ 8338 8339
= 8340 1
+ 8291 8336
+ 8293 8339
= 8343 8329
= 8339 1
+ 69 7741
* 112 1401
+ 348 8347
= 8348 1
+ 5898 7741
+ 5876 8347
= 8351 7300
= 8347 1
* 5898 112
spec 7374 112 7375
* 348 127
= 8356 5739
refl 7751
law 8358
subst 8357 69 5898 7507 8359
= 1 8356
spec 7649 112 7650
subst 8361 7751 7741 8362 8359
subst 8353 7751 8354 8360 8363
subst 8353 8354 7606 8355 8364
refl 8350
law 8366
subst 8352 7741 7606 8365 8367
+ 1 8347
= 8348 8369
refl 8346
law 8371
subst 8370 69 5898 7507 8372
subst 8349 8350 8296 8368 8373
* 112 25
+ 348 238
= 8375 8376
spec 6099 5 6100
spec 8377 1077 8378
subst 8345 8346 8296 8374 8379
refl 8342
law 8381
subst 8344 8336 8296 8380 8382
+ 1 8339
= 8340 8384
= 8338 1
+ 760 7410
* 51 1401
+ 1612 8388
= 8389 1
+ 5 7410
+ 17 8388
= 8392 25
spec 56 1077 939
refl 8391
law 8395
subst 8393 7410 1077 8394 8396
+ 1 8388
= 8389 8398
refl 8387
law 8400
subst 8399 760 5 6689 8401
subst 8390 8391 8291 8397 8402
spec 6696 1077 6702
subst 8386 8387 8291 8403 8404
refl 8337
law 8406
subst 8385 8335 8291 8405 8407
subst 8341 8342 8297 8383 8408
spec 8256 8291 8257
subst 8295 8337 8297 8409 8410
subst 8295 8297 8116 8334 8411
* 7830 7959
* 6040 7950
= 8414 6776
= 7950 1
* 6040 5
* 5383 17
= 8418 1
+ 760 148
+ 1612 146
= 8421 1
+ 5 148
+ 17 146
= 8424 25
refl 8423
law 8426
subst 8425 148 1077 6629 8427
+ 1 146
= 8421 8429
refl 8420
law 8431
subst 8430 760 5 6689 8432
subst 8422 8423 8291 8428 8433
spec 6797 5 6798
subst 8419 8420 8291 8434 8435
= 7950 7236
refl 7959
law 8438
subst 8437 283 6040 6266 8439
subst 8416 8417 8291 8436 8440
refl 8413
law 8442
subst 8415 7959 8291 8441 8443
* 1 7950
= 8103 8445
refl 8097
law 8447
subst 8446 168 7830 8277 8448
subst 8105 8413 8292 8444 8449
subst 8105 8292 8116 8412 8450
subst 8105 8116 8107 8290 8451
subst 8105 8107 1718 8113 8452
subst 8104 8097 1718 8453 8448
* 3380 1
= 8455 7977
= 1 8100
= 8100 1
* 512 283
* 8459 1718
* 519 561
* 8461 3380
* 1 3380
= 8462 8463
* 519 1
= 8465 8034
spec 66 512 939
spec 8466 283 8467
refl 8460
law 8469
subst 8464 8459 1718 8468 8470
= 1 8462
* 8461 1
* 519 571
= 8473 8474
* 690 5
* 8476 1
* 690 59
= 8477 8478
all 8479
spec 86 512 939
spec 8480 283 8481
spec 8475 1718 8482
subst 8472 8460 8098 8483 8470
subst 8458 8460 7917 8471 8484
refl 8098
law 8486
subst 8457 8098 7917 8485 8487
refl 7918
law 8489
subst 8456 7917 8098 8488 8490
subst 8102 1718 8097 8454 8491
* 7950 1
* 2302 8493
* 8103 8465
= 8494 8495
* 2348 59
* 690 1
* 568 8498
= 8497 8499
all 8500
* 3982 59
* 2573 70
= 8502 8503
all 8504
all 8505
spec 354 168 939
spec 8506 512 8507
spec 8501 7959 8508
spec 8496 7960 8509
subst 8096 8099 7918 8492 8510
refl 7981
law 8512
subst 8095 7981 7918 8511 8513
refl 7975
law 8515
subst 8094 7918 7981 8514 8516
subst 7980 7983 7966 8092 8517
+ 7972 1
= 7973 8519
refl 7971
law 8521
subst 8520 7916 7919 939 8522
subst 7974 7975 7966 8518 8523
+ 7952 1
* 3381 8525
+ 7972 8070
= 8526 8527
* 7940 8
+ 7941 8076
= 8529 8530
all 8531
spec 74 1719 939
spec 8532 7961 8533
spec 8528 1 8534
subst 7969 7971 7966 8524 8535
mp 7967 7968 8536
intro 8537
mp 7958 7963 8538
intro 8539
mp 7949 939 8540
intro 8541
gen 8542
mp 7922 7938 8543
intro 8544
dne 8545
mp 7915 939 8546
intro 8547
gen 8548
mp 7809 7906 8549
intro 8550
dne 8551
mp 7806 939 8552
intro 8553
gen 8554
mp 378 939 8555
intro 8556
dne 8557
intro 8558
intro 8559
intro 8560
intro 8561
gen 8562
gen 8563
gen 8564
gen 8565
mp 401 7796 8566
intro 8567
* 5870 69
= 8569 1
* 112 83
* 112 69
* 127 8572
= 8573 1
* 112 6201
* 146 148
= 1 8576
spec 8175 70 8176
refl 350
law 8579
subst 8577 350 8575 8578 8580
= 8573 5747
= 8572 1
* 17 148
= 1 8584
= 8584 1
= 8584 70
refl 6201
law 8588
subst 8587 70 7236 7360 8589
subst 8586 7739 7602 7760 8590
subst 8585 6201 7602 8591 8589
* 17 64
= 8145 1
* 1 69
= 8154 59
refl 8595
law 8597
subst 8596 69 5898 7507 8598
* 7236 5
spec 7352 5 7353
* 70 5
= 8166 7236
refl 8602
law 8604
subst 8603 70 7236 7360 8605
= 1 8166
spec 7335 5 7365
subst 8607 8602 8593 8608 8605
subst 8594 8602 8600 8606 8609
subst 8594 8600 8595 8601 8610
subst 8594 8595 7602 8599 8611
= 8572 238
refl 83
law 8614
subst 8613 59 64 7328 8615
subst 8583 8593 7602 8612 8616
subst 8583 7602 6201 8592 8617
refl 8571
law 8619
subst 8582 83 6201 8618 8620
subst 8574 8575 350 8581 8621
spec 6603 59 6606
subst 8570 8571 350 8622 8623
gen 8624
gen 8625
gen 8626
gen 8627
mp 355 8568 8628
intro 8629
spec 337 1 939
mp 229 8631 939
* 168 1
* 17 7233
s 8634
= 8633 8635
imp 8636 89
all 8637
imp 8638 89
s 59
* 6 8640
= 8641 341
spec 8637 8640 939
s 64
* 193 8644
* 1 1
* 1 8646
s 8647
= 8645 8648
subst 1989 5 193 939 1991
* 6 5
s 8651
* 1973 8652
= 8653 1
+ 8646 8647
+ 8646 8655
+ 8646 8656
+ 1 8657
+ 1 8658
+ 1 8659
+ 51 8660
+ 51 8661
* 193 193
* 193 8663
s 8664
* 6 6
* 6 8666
s 8667
= 1 8668
= 8668 1
+ 8661 51
+ 339 340
+ 339 8672
+ 339 8673
+ 5 8674
+ 5 8675
+ 5 8676
+ 51 8677
+ 8678 51
= 8679 1
+ 8660 51
+ 51 8681
+ 8677 51
+ 51 8683
= 8684 216
= 8683 1
+ 51 8659
+ 1 8687
spec 6732 8659 6734
+ 8659 51
+ 1 8690
+ 8676 51
+ 5 8692
= 8693 8
= 8692 1
+ 51 8658
+ 1 8696
spec 6732 8658 6734
+ 8658 51
+ 1 8699
+ 8675 51
+ 5 8701
= 8702 8
= 8701 1
+ 51 8657
+ 1 8705
spec 6732 8657 6734
+ 8657 51
+ 1 8708
+ 8674 51
+ 5 8710
= 8711 8
= 8710 1
+ 51 8656
+ 8646 8714
+ 339 216
+ 339 1
+ 51 8717
= 8716 8718
+ 7233 8
+ 7233 1
+ 5 8721
= 8720 8722
all 8723
spec 34 8646 939
spec 8724 51 8725
spec 8719 8656 8726
+ 8656 51
+ 8646 8728
+ 8673 51
+ 339 8730
= 8731 8717
= 8730 1
+ 51 8655
+ 8646 8734
spec 8719 8655 8726
+ 8655 51
+ 8646 8737
+ 8672 51
+ 339 8739
= 8740 8717
= 8739 1
+ 51 8647
+ 8646 8743
spec 8719 8647 8726
+ 8647 51
+ 8646 8746
+ 340 51
+ 339 8748
= 8749 8717
+ 340 1
+ 1 340
= 8751 8752
spec 15 8647 939
spec 8753 51 8754
refl 8747
law 8756
subst 8750 8746 8743 8755 8757
+ 8672 1
+ 339 8751
= 8759 8760
+ 7233 5
+ 8762 1
= 8763 8720
all 8764
spec 23 8646 939
spec 8765 8647 8766
spec 8761 51 8767
subst 8742 8747 8744 8758 8768
subst 8742 8744 8734 8745 8769
refl 8738
law 8771
subst 8741 8737 8734 8770 8772
+ 8673 1
+ 339 8759
= 8774 8775
spec 8765 8655 8766
spec 8776 51 8777
subst 8733 8738 8735 8773 8778
subst 8733 8735 8714 8736 8779
refl 8729
law 8781
subst 8732 8728 8714 8780 8782
+ 8674 1
+ 339 8774
= 8784 8785
spec 8765 8656 8766
spec 8786 51 8787
subst 8713 8729 8715 8783 8788
subst 8713 8715 8705 8727 8789
refl 8709
law 8791
subst 8712 8708 8705 8790 8792
+ 8675 1
+ 5 8784
= 8794 8795
spec 22 8657 5183
spec 8796 51 8797
subst 8704 8709 8706 8793 8798
subst 8704 8706 8696 8707 8799
refl 8700
law 8801
subst 8703 8699 8696 8800 8802
+ 8676 1
+ 5 8794
= 8804 8805
spec 22 8658 5183
spec 8806 51 8807
subst 8695 8700 8697 8803 8808
subst 8695 8697 8687 8698 8809
refl 8691
law 8811
subst 8694 8690 8687 8810 8812
+ 8677 1
+ 5 8804
= 8814 8815
spec 22 8659 5183
spec 8816 51 8817
subst 8686 8691 8688 8813 8818
subst 8686 8688 8661 8689 8819
refl 8682
law 8821
subst 8685 8681 8661 8820 8822
+ 8678 1
+ 51 8814
= 8824 8825
spec 7283 8660 7284
spec 8826 51 8827
subst 8680 8682 8662 8823 8828
s 8661
= 1 8679
+ 8661 0
s 8832
+ 8678 0
s 8834
= 8835 193
add0 8661
law 8837
refl 8833
law 8839
subst 8836 8832 8661 8838 8840
addS 8661 0
law 8842
subst 8680 8833 8830 8841 8843
refl 8671
law 8845
subst 8831 8671 8830 8844 8846
= 8668 193
= 8667 1
+ 1 8646
+ 1 8850
+ 51 8851
* 216 8852
+ 5 339
+ 5 8854
+ 51 8855
* 5402 8856
= 8857 1
+ 1 8656
+ 8852 8859
+ 5 8673
+ 8856 8861
= 8862 1
+ 8851 8859
+ 51 8864
+ 8855 8861
+ 51 8866
= 8867 216
= 8866 1
+ 8850 8859
+ 1 8870
+ 8854 8861
+ 5 8872
= 8873 8
= 8872 1
+ 8646 8859
+ 1 8876
+ 339 8861
+ 5 8878
= 8879 8
+ 339 8
+ 5 8717
= 8881 8882
spec 8724 1 8725
spec 8883 8656 8884
refl 8877
law 8886
subst 8880 8876 8658 8885 8887
+ 8854 1
= 8889 8882
spec 22 8646 5183
spec 8890 8859 8891
subst 8875 8877 8659 8888 8892
refl 8871
law 8894
subst 8874 8870 8659 8893 8895
+ 8855 1
+ 5 8889
= 8897 8898
spec 22 8850 5183
spec 8899 8859 8900
subst 8869 8871 8660 8896 8901
refl 8865
law 8903
subst 8868 8864 8660 8902 8904
+ 8856 1
+ 51 8897
= 8906 8907
spec 7283 8851 7284
spec 8908 8859 8909
subst 8863 8865 8661 8905 8910
* 51 8852
* 1 8852
+ 8912 8913
* 51 8856
* 5 8856
+ 8915 8916
= 8917 1
+ 8852 8913
+ 8856 8916
= 8920 8906
= 8916 1
* 1 8851
+ 52 8923
* 5 8855
+ 5234 8925
= 8926 1
+ 1 8923
+ 5 8925
= 8929 8
= 8925 1
* 1 8850
+ 8646 8932
* 5 8854
+ 339 8934
= 8935 8717
* 5 8
+ 339 59
= 8937 8938
spec 73 1 5288
spec 8939 8646 8940
refl 8933
law 8942
subst 8936 8932 8655 8941 8943
spec 8939 8850 8940
subst 8931 8933 8656 8944 8945
refl 8928
law 8947
subst 8930 8923 8656 8946 8948
+ 1 8925
= 8926 8950
refl 8924
law 8952
subst 8951 52 1 5296 8953
subst 8927 8928 8859 8949 8954
spec 5303 8851 5304
subst 8922 8924 8859 8955 8956
refl 8919
law 8958
subst 8921 8913 8859 8957 8959
+ 1 8916
= 8917 8961
= 8915 1
* 51 8851
+ 1047 8964
* 51 8855
+ 1047 8966
= 8967 1
+ 51 8964
+ 51 8966
= 8970 216
= 8966 1
* 51 8850
+ 55 8973
* 51 8854
+ 760 8975
= 8976 1
+ 1 8973
+ 5 8975
= 8979 8
= 8975 1
* 51 8646
+ 55 8982
* 51 339
+ 760 8984
= 8985 1
+ 1 8982
+ 5 8984
= 8988 8
spec 56 8646 939
refl 8987
law 8991
subst 8989 8982 8646 8990 8992
+ 1 8984
= 8985 8994
refl 8983
law 8996
subst 8995 55 1 940 8997
subst 8986 8987 8850 8993 8998
spec 6700 1 6701
spec 6699 8646 9000
subst 8981 8983 8850 8999 9001
refl 8978
law 9003
subst 8980 8973 8850 9002 9004
+ 1 8975
= 8976 9006
refl 8974
law 9008
subst 9007 55 1 940 9009
subst 8977 8978 8851 9005 9010
spec 6699 8850 9000
subst 8972 8974 8851 9011 9012
refl 8969
law 9014
subst 8971 8964 8851 9013 9015
+ 1 8966
= 8967 9017
refl 8965
law 9019
subst 9018 1047 51 1130 9020
subst 8968 8969 8852 9016 9021
spec 7428 8851 7429
subst 8963 8965 8852 9022 9023
refl 8914
law 9025
subst 8962 8912 8852 9024 9026
subst 8918 8919 8860 8960 9027
spec 5406 1 5407
spec 5405 8852 9029
subst 8858 8914 8860 9028 9030
subst 8858 8860 8661 8911 9031
* 216 8663
* 5402 8666
= 9034 5403
= 8666 1
* 216 216
* 5402 5402
= 9038 1
+ 216 8850
spec 7282 8850 7874
* 1 216
+ 7426 9042
* 51 5402
* 5 5402
+ 9044 9045
= 9046 1
+ 216 9042
+ 5402 9045
= 9049 7281
= 9045 1
+ 52 8646
+ 5234 339
+ 1 339
= 9053 9054
refl 9052
law 9056
subst 9055 52 1 5296 9057
spec 5303 1 5304
subst 9051 9052 8850 9058 9059
refl 9048
law 9061
subst 9050 9042 8850 9060 9062
+ 1 9045
= 9046 9064
= 9044 1
+ 1047 760
= 9067 1
+ 51 55
+ 51 760
= 9070 216
refl 9069
law 9072
subst 9071 55 1 940 9073
+ 1 760
= 9067 9075
refl 7427
law 9077
subst 9076 1047 51 1130 9078
subst 9068 9069 216 9074 9079
spec 7428 1 7429
subst 9066 7427 216 9080 9081
refl 9043
law 9083
subst 9065 7426 216 9082 9084
subst 9047 9048 9040 9063 9085
spec 5405 216 9029
subst 9039 9043 9040 9086 9087
subst 9039 9040 8852 9041 9088
* 216 193
* 5402 6
= 9091 5403
refl 9090
law 9093
subst 9092 193 216 7895 9094
* 1 6
= 8666 9096
refl 8663
law 9098
subst 9097 193 216 7895 9099
subst 9036 9090 9037 9095 9100
subst 9036 9037 8852 9089 9101
refl 9033
law 9103
subst 9035 8663 8852 9102 9104
* 1 8666
= 8667 9106
refl 8664
law 9108
subst 9107 193 216 7895 9109
subst 8849 9033 8853 9105 9110
subst 8849 8853 8661 9032 9111
refl 8665
law 9113
subst 8848 8664 8661 9112 9114
subst 8670 8830 8671 8847 9115
subst 8670 8671 8662 8829 9116
subst 8669 8665 8662 9117 9114
+ 51 216
+ 51 8850
* 9119 9120
+ 51 5402
+ 51 8854
* 9122 9123
= 9124 1
+ 1 8859
+ 51 9126
+ 9120 9127
+ 5 8861
+ 51 9129
+ 9123 9130
= 9131 1
+ 8850 9127
+ 51 9133
+ 8854 9130
+ 51 9135
= 9136 216
= 9135 1
+ 8646 9127
+ 1 9139
+ 339 9130
+ 5 9141
= 9142 8
= 9141 1
+ 8646 9126
+ 51 9145
+ 339 9129
+ 51 9147
= 9148 216
= 9147 1
spec 8883 8859 8884
subst 9150 8877 8659 8888 9151
refl 9146
law 9153
subst 9149 9145 8659 9152 9154
spec 8719 9126 8726
subst 9144 9146 8687 9155 9156
refl 9140
law 9158
subst 9143 9139 8687 9157 9159
spec 8890 9127 8891
subst 9138 9140 8688 9160 9161
subst 9138 8688 8661 8689 9162
refl 9134
law 9164
subst 9137 9133 8661 9163 9165
+ 9123 1
+ 51 8889
= 9167 9168
spec 7283 8850 7284
spec 9169 9127 9170
subst 9132 9134 8662 9166 9171
* 51 9120
* 216 9120
+ 9173 9174
* 51 9123
* 5402 9123
+ 9176 9177
= 9178 1
+ 9120 9174
+ 9123 9177
= 9181 9167
= 9177 1
+ 1 8655
+ 9120 9184
+ 5 8672
+ 9123 9186
= 9187 1
+ 8850 9184
+ 51 9189
+ 8854 9186
+ 51 9191
= 9192 216
= 9191 1
+ 8646 9184
+ 1 9195
+ 339 9186
+ 5 9197
= 9198 8
spec 8883 8655 8884
refl 9196
law 9201
subst 9199 9195 8859 9200 9202
spec 8890 9184 8891
subst 9194 9196 9126 9203 9204
refl 9190
law 9206
subst 9193 9189 9126 9205 9207
spec 9169 9184 9170
subst 9188 9190 9127 9208 9209
* 1 9120
+ 9173 9211
* 5 9123
+ 9176 9213
= 9214 1
+ 9120 9211
+ 9123 9213
= 9217 9167
= 9213 1
+ 52 8932
+ 5234 8934
= 9221 1
+ 1 8932
+ 5 8934
= 9224 8
refl 9223
law 9226
subst 9225 8932 8655 8941 9227
+ 1 8934
= 9221 9229
refl 9220
law 9231
subst 9230 52 1 5296 9232
subst 9222 9223 9184 9228 9233
spec 5303 8850 5304
subst 9219 9220 9184 9234 9235
refl 9216
law 9237
subst 9218 9211 9184 9236 9238
+ 1 9213
= 9214 9240
= 9176 1
+ 1047 8973
+ 1047 8975
= 9244 1
+ 51 8973
+ 51 8975
= 9247 216
refl 9246
law 9249
subst 9248 8973 8850 9002 9250
= 9244 9006
refl 9243
law 9253
subst 9252 1047 51 1130 9254
subst 9245 9246 9120 9251 9255
spec 7428 8850 7429
subst 9242 9243 9120 9256 9257
refl 9212
law 9259
subst 9241 9173 9120 9258 9260
subst 9215 9216 9185 9239 9261
spec 5405 9120 9029
subst 9183 9212 9185 9262 9263
subst 9183 9185 9127 9210 9264
refl 9180
law 9266
subst 9182 9174 9127 9265 9267
+ 1 9177
= 9178 9269
refl 9175
law 9271
subst 9270 9173 9120 9258 9272
subst 9179 9180 9128 9268 9273
* 9122 1
+ 55 5403
= 9275 9276
spec 5406 216 5407
spec 9277 9120 9278
subst 9125 9175 9128 9274 9279
subst 9125 9128 8662 9172 9280
* 193 1
s 9282
* 9119 9283
* 9122 8652
= 9285 9275
= 8652 1
+ 8850 51
+ 8854 51
= 9289 1
+ 51 8646
+ 1 9291
spec 6732 8646 6734
+ 8646 51
+ 1 9294
+ 339 51
+ 5 9296
= 9297 8
= 8717 9054
spec 15 8646 939
spec 9299 51 9300
refl 9295
law 9302
subst 9298 9294 9291 9301 9303
spec 8890 51 8891
subst 9290 9295 9292 9304 9305
subst 9290 9292 9120 9293 9306
s 8850
= 1 9289
+ 8850 0
s 9310
+ 8854 0
s 9312
= 9313 193
add0 8850
law 9315
refl 9311
law 9317
subst 9314 9310 8850 9316 9318
addS 8850 0
law 9320
subst 9290 9311 9308 9319 9321
refl 9288
law 9323
subst 9309 9288 9308 9322 9324
= 8652 193
= 8651 1
* 216 1
* 5402 5
= 9329 1
+ 55 8646
+ 760 339
= 9332 9054
refl 9331
law 9334
subst 9333 55 1 940 9335
spec 5405 1 9029
subst 9330 9331 8850 9336 9337
= 8651 64
refl 9282
law 9340
subst 9339 193 216 7895 9341
subst 9327 9328 8850 9338 9342
refl 9283
law 9344
subst 9326 9282 8850 9343 9345
subst 9287 9308 9288 9325 9346
subst 9287 9288 9120 9307 9347
refl 9284
law 9349
subst 9286 9283 9120 9348 9350
* 1 8652
= 8653 9352
s 193
= 1973 1
+ 216 51
+ 5402 51
= 9357 1
+ 51 1157
+ 51 7846
= 9360 216
refl 9359
law 9362
subst 9361 1157 216 7879 9363
spec 7282 51 7874
subst 9358 9359 9119 9364 9365
s 216
= 1 9357
+ 216 0
s 9369
+ 5402 0
s 9371
= 9372 193
add0 216
law 9374
refl 9370
law 9376
subst 9373 9369 216 9375 9377
addS 216 0
law 9379
subst 9358 9370 9367 9378 9380
refl 9356
law 9382
subst 9368 9356 9367 9381 9383
= 1973 193
refl 9354
law 9386
subst 9385 193 216 7895 9387
subst 9355 9367 9356 9384 9388
subst 9355 9356 9119 9366 9389
* 9354 9283
refl 9391
law 9392
subst 9353 9354 9119 9390 9393
subst 8654 9284 9121 9351 9394
subst 8654 9121 8662 9281 9395
subst 8654 8662 8665 9118 9396
subst 8649 193 5 8650 9397
mp 8642 8643 9398
intro 9399
mp 8639 939 9400
intro 9401
gen 9402
mp 196 8632 9403
intro 9404
dne 9405
intro 9406
gen 9407
mp 347 8630 9408
intro 9409
spec 198 1 939
= 0 1
imp 9412 89
imp 229 9413
spec 189 0 939
spec 9414 1 9415
mp 229 9416 939
subst 3990 1 0 939 4113
mp 9412 9417 9418
intro 9419
mp 192 9411 9420
intro 9421
gen 9422
mp 338 9410 9423
intro 9424
imp 316 89
all 9426
= 3775 17
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 616 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
* 193 5
spec 300 9438 939
spec 9437 17 9439
imp 624 89
all 9441
imp 9442 89
spec 9441 1 939
imp 3782 624
* 381 1
+ 9446 5
= 9447 512
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 1345 9452
imp 9453 89
imp 9454 1354
all 9455
= 309 519
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
imp 307 9461
imp 9462 89
= 519 318
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 307 9468
imp 9469 89
imp 9463 9470
all 9471
all 9472
spec 329 112 939
spec 9473 17 9474
spec 9456 5 9475
spec 9445 1 9476
mp 316 9477 939
mp 325 9444 9478
intro 9479
mp 9443 939 9480
intro 9481
gen 9482
mp 9427 9440 9483
intro 9484
dne 9485
gen 9486
gen 9487
gen 9488
mp 336 9425 9489
intro 9490
mp 315 939 3921
intro 9492
dne 9493
mp 307 939 9494
mp 313 939 939
intro 9496
intro 9497
mp 315 939 9498
intro 9499
dne 9500
spec 464 1 939
= 364 1
= 1 3934
subst 9504 309 127 939 3945
subst 9503 309 318 3946 9505
mp 319 9502 9506
intro 9507
mp 466 939 9508
intro 9509
gen 9510
mp 312 9501 9511
intro 9512
dne 9513
mp 322 9495 9514
intro 9515
intro 9516
gen 9517
gen 9518
gen 9519
gen 9520
mp 330 9491 9521
intro 9522
= 289 168
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 287 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 299 9533
all 9534
= 7 168
imp 9536 89
all 9537
imp 9538 89
+ 8633 5
= 9540 0
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 9539 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
ind 299
+ 58 0
= 9552 0
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 220 9557
imp 9558 89
spec 9548 0 939
mp 220 939 7811
* 193 0
+ 9562 0
= 9563 0
spec 9554 0 939
* 6 0
+ 9566 0
= 9567 1
mul0 193
law 9569
add0 9562
law 9571
subst 9568 9562 0 9570 9572
mp 9564 9565 9573
intro 9574
mp 9556 9561 9575
intro 9576
mp 9559 9560 9577
intro 9578
mp 9550 9551 9579
+ 571 5
= 9581 283
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 6901 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
mp 293 939 939
intro 9592
intro 9593
mp 295 939 9594
intro 9595
dne 9596
+ 3986 5
= 9598 561
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 6992 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
= 6 283
imp 9609 89
= 1656 561
imp 9611 89
all 9612
imp 9613 89
+ 571 168
= 9615 283
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
imp 9614 9620
imp 9621 89
spec 9606 6 939
imp 7845 89
= 1662 5
imp 9625 89
all 9626
imp 9627 89
imp 9624 9628
imp 1193 9629
spec 210 6 939
spec 9630 283 9631
mp 3122 9632 939
mp 9610 9633 939
mp 9614 939 9634
+ 288 6
= 9636 168
spec 9617 1 939
+ 568 168
= 9639 1
s 289
s 3968
= 9642 193
refl 9641
law 9644
subst 9643 289 17 939 9645
addS 288 5
law 9647
subst 9640 9641 168 9646 9648
mp 9637 9638 9649
intro 9650
mp 9619 9635 9651
intro 9652
mp 9622 9623 9653
intro 9654
mp 9608 939 9655
intro 9656
+ 571 0
= 9658 283
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 4750 9663
imp 9664 89
spec 9606 0 939
spec 220 112 939
mp 4750 939 9667
* 283 193
+ 9669 0
= 9670 168
spec 9660 193 939
+ 4418 0
= 9673 1
+ 288 283
= 4259 1
+ 64 1
+ 64 168
= 9677 9678
= 1 561
= 1 168
refl 6
law 9682
subst 9681 6 283 939 9683
refl 283
law 9685
subst 9680 283 6 9684 9686
+ 58 6
refl 9688
law 9689
subst 9679 6 283 9687 9690
subst 9676 9636 168 9649 9691
mulS 283 1
law 9693
add0 9669
law 9695
subst 9674 9669 9675 9694 9696
subst 9674 9675 168 9692 9697
mp 9671 9672 9698
intro 9699
mp 9662 9668 9700
intro 9701
mp 9665 9666 9702
intro 9703
mp 9608 939 9704
intro 9705
mp 9610 9657 9706
intro 9707
dne 9708
mp 9608 939 9709
intro 9710
gen 9711
mp 292 9597 9712
intro 9713
dne 9714
intro 9715
mp 295 939 4148
intro 9717
dne 9718
mp 287 9716 9719
mp 9591 939 9720
intro 9721
gen 9722
mp 298 939 9723
intro 9724
dne 9725
intro 9726
gen 9727
mp 9535 9580 9728
gen 9729
mp 301 9523 9730
intro 9731
= 8 283
imp 9733 89
all 9734
imp 9735 89
imp 9736 268
imp 229 9737
all 9738
imp 9739 272
imp 9740 89
imp 9741 89
imp 229 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 280 9747
all 9748
= 8 0
imp 9750 89
all 9751
imp 9752 89
imp 9753 268
imp 229 9754
all 9755
imp 9756 200
imp 9757 89
imp 9758 89
imp 229 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
ind 280
= 59 168
imp 9766 89
all 9767
imp 9768 89
imp 9753 9769
imp 229 9770
all 9771
imp 102 89
imp 9772 9773
imp 9774 89
imp 9775 89
imp 220 9776
imp 9777 89
spec 9762 193 939
= 216 0
imp 9780 89
all 9781
imp 9782 89
spec 181 0 939
imp 108 229
imp 225 9785
all 9786
spec 125 51 939
spec 9787 1 9788
spec 9786 0 9789
mp 229 9790 939
mp 9753 9791 939
mp 9783 9784 9792
intro 9793
dne 9794
intro 9795
intro 9796
gen 9797
mp 9772 939 9798
mp 102 9799 3757
intro 9800
mp 9775 9561 9801
intro 9802
mp 9778 9779 9803
intro 9804
mp 9764 9765 9805
= 8 561
imp 9807 89
all 9808
imp 9809 89
imp 9810 268
imp 229 9811
all 9812
imp 635 89
imp 9813 9814
imp 9815 89
imp 9816 89
imp 229 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
* 5 168
= 216 9823
imp 9824 89
all 9825
imp 9826 89
* 17 283
= 59 9828
imp 9829 89
all 9830
imp 9831 89
imp 9736 9832
imp 229 9833
all 9834
= 113 9823
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9835 9840
imp 9841 89
imp 9842 89
imp 9827 9843
imp 9844 89
spec 9820 9096 939
= 216 168
imp 9847 89
all 9848
imp 9849 89
spec 236 1 939
spec 235 6 9851
mp 229 9852 939
spec 220 5 939
mp 9850 9853 9854
mp 9827 939 9855
imp 9681 89
= 70 112
imp 9858 89
all 9859
imp 9860 89
= 70 148
imp 9862 89
all 9863
imp 9864 89
imp 9861 9865
spec 249 1 939
spec 248 5 9867
spec 9866 168 9868
imp 363 416
imp 229 9870
spec 9871 1 939
mp 229 9872 939
spec 251 17 7115
spec 209 168 4524
mp 9736 9875 939
mp 9857 9876 939
mp 287 9874 9877
mp 264 9873 9878
mp 268 9869 9879
mp 9832 939 9880
intro 9881
= 64 9823
spec 9830 5 939
= 7236 9828
subst 3990 1 168 939 4113
* 1 283
= 288 9887
spec 66 168 939
spec 9888 5 9889
subst 9885 168 1 9886 9890
mp 9883 9884 9891
intro 9892
mp 9832 939 9893
intro 9894
mp 9857 9882 9895
intro 9896
dne 9897
intro 9898
intro 9899
gen 9900
mp 9835 939 9901
= 8 9823
imp 9903 89
all 9904
imp 9905 89
spec 2896 1 2897
spec 4691 9096 9907
mp 121 9908 939
spec 259 1 939
spec 258 6 9910
mp 9850 9911 9854
mp 9906 9909 9912
mp 9839 9902 9913
intro 9914
mp 9842 9856 9915
intro 9916
mp 9845 9846 9917
intro 9918
intro 9919
mp 121 939 939
intro 9921
intro 9922
mp 273 939 9923
intro 9924
dne 9925
mp 121 9920 9926
intro 9927
mp 271 939 939
intro 9929
intro 9930
mp 273 939 9931
intro 9932
dne 9933
mp 271 9928 9934
intro 9935
mp 274 939 939
intro 9937
intro 9938
mp 276 939 9939
intro 9940
dne 9941
mp 274 9936 9942
intro 9943
mp 276 939 3079
intro 9945
dne 9946
mp 229 9944 9947
intro 9948
mp 277 9949 939
mp 9822 939 9950
intro 9951
gen 9952
mp 279 939 9953
intro 9954
dne 9955
intro 9956
gen 9957
mp 9749 9806 9958
gen 9959
mp 282 9732 9960
intro 9961
+ 5237 1
= 9963 69
imp 9964 89
all 9965
imp 9966 89
= 25 5237
imp 9968 89
all 9969
imp 9970 89
= 113 6085
imp 9972 89
all 9973
imp 9974 89
+ 6085 1
= 9976 5
imp 9977 89
all 9978
imp 9979 89
imp 9980 121
imp 9975 9981
spec 4692 5234 4693
spec 9982 59 9983
= 5 5234
spec 4531 5234 4532
= 1 5237
refl 5234
law 9988
subst 9987 5234 5 5260 9989
mp 9985 9986 9990
mp 9971 9984 9991
= 9976 148
imp 9993 89
all 9994
imp 9995 89
imp 229 9996
imp 6923 9997
= 147 6096
imp 9999 89
all 10000
imp 10001 89
imp 108 10002
imp 4742 10003
all 10004
= 2611 112
imp 10006 89
all 10007
imp 10008 89
* 364 17
+ 10010 1
= 10011 148
imp 10012 89
all 10013
imp 10014 89
imp 108 10015
imp 10009 10016
all 10017
all 10018
spec 157 5 939
spec 10019 5 10020
spec 10005 51 10021
spec 9998 1 10022
mp 3114 10023 3116
mp 229 10024 939
mp 9967 9992 10025
intro 10026
gen 10027
gen 10028
mp 260 9962 10029
intro 10030
+ 7848 1
= 10032 7846
imp 10033 89
all 10034
imp 10035 89
= 5964 18
imp 10037 89
all 10038
imp 10039 89
imp 10040 4689
all 10041
spec 166 5 939
spec 10042 1 10043
spec 164 51 10044
= 169 7846
imp 10046 89
all 10047
imp 10048 89
= 10032 168
imp 10050 89
all 10051
imp 10052 89
+ 6248 1
= 10054 283
imp 10055 89
all 10056
imp 10057 89
= 10054 5
imp 10059 89
all 10060
imp 10061 89
imp 1193 10062
imp 10058 10063
+ 5415 1
= 10065 17
imp 10066 89
all 10067
imp 10068 89
= 10065 5
imp 10070 89
all 10071
imp 10072 89
imp 108 10073
imp 10069 10074
all 10075
spec 125 7846 939
spec 10076 6 10077
spec 10064 1157 10078
= 7846 6
imp 7850 10062
spec 110 7846 939
spec 10081 6 10082
subst 9681 6 5402 7867 9683
subst 7850 5402 6 10084 7847
mp 10080 10083 10085
mp 10053 10079 10086
= 7 7846
imp 10088 89
all 10089
imp 10090 89
= 665 168
imp 10092 89
all 10093
imp 10094 89
imp 186 1193
imp 10095 10096
spec 1206 193 1207
spec 10097 1157 10098
mp 173 10099 939
= 193 1157
imp 7877 186
spec 110 193 939
spec 10102 1157 10103
subst 7880 1157 216 7879 7893
subst 7877 216 1157 10105 7895
mp 10101 10104 10106
mp 10091 10100 10107
mp 10049 10087 10108
mp 10036 10045 10109
intro 10110
gen 10111
gen 10112
mp 253 10031 10113
intro 10114
= 5747 348
imp 10116 89
all 10117
imp 10118 89
* 112 64
= 10120 69
spec 10117 64 939
* 127 5898
= 10123 1
* 238 5
* 6096 17
= 10126 7236
refl 10125
law 10128
subst 10127 238 17 939 10129
= 1 10126
spec 6604 1 6605
spec 6131 5 10132
subst 10131 10125 10120 10133 10129
subst 10124 10125 69 10130 10134
mp 10121 10122 10135
intro 10136
mp 10119 939 10137
intro 10138
gen 10139
mp 241 939 10140
intro 10141
dne 10142
intro 10143
gen 10144
gen 10145
gen 10146
mp 250 10115 10147
intro 10148
+ 1047 1
= 10150 69
imp 10151 89
all 10152
imp 10153 89
= 216 1047
imp 10155 89
all 10156
imp 10157 89
= 10150 5
imp 10159 89
all 10160
imp 10161 89
imp 10162 229
imp 10158 10163
spec 9787 1047 9788
spec 10164 59 10165
= 51 1047
= 51 1
imp 10168 229
spec 110 51 939
spec 10169 1047 10170
= 1 1047
refl 1047
law 10173
subst 10172 1047 51 1130 10174
mp 10167 10171 10175
mp 10158 10166 10176
= 10150 148
imp 10178 89
all 10179
imp 10180 89
imp 229 10181
imp 493 10182
= 4761 6096
imp 10184 89
all 10185
imp 10186 89
imp 108 10187
imp 359 10188
all 10189
spec 4776 5 4777
spec 10190 51 10191
spec 10183 1 10192
mp 225 10193 939
mp 229 10194 939
mp 10154 10177 10195
intro 10196
intro 10197
gen 10198
gen 10199
mp 237 10149 10200
intro 10201
imp 97 220
spec 175 0 939
spec 10203 1 10204
mp 97 10205 6883
gen 10206
mp 221 10202 10207
intro 10208
spec 1206 1 1207
spec 6877 5 10210
spec 1954 1 1955
mp 108 10212 939
mp 187 10213 939
mp 186 10211 10214
mp 204 10215 939
mp 1180 1181 10216
intro 10217
dne 10218
intro 10219
intro 10220
gen 10221
gen 10222
mp 215 10209 10223
intro 10224
mp 192 9411 939
= 562 112
imp 10227 89
all 10228
imp 10229 89
spec 10228 1 939
+ 561 5
= 10232 1
= 1 133
refl 135
law 10235
subst 10234 135 17 939 10236
subst 5053 17 135 10237 5060
= 10232 128
+ 51 2903
+ 112 193
+ 127 6
= 1 10242
= 10242 1
+ 112 216
+ 127 5402
= 10246 1
+ 51 113
+ 51 2701
= 10249 216
spec 5640 1 5641
refl 10248
law 10252
subst 10250 113 2903 10251 10253
+ 127 216
+ 51 128
= 10255 10256
spec 5652 51 5653
spec 10257 1 10258
subst 10247 10248 10240 10254 10259
= 10242 128
refl 10241
law 10262
subst 10261 193 216 7895 10263
subst 10244 10245 10240 10260 10264
subst 10243 10241 10240 10265 10263
+ 6040 1
+ 5383 5
= 10268 1
+ 5383 1
= 10270 10256
spec 7283 112 7284
spec 10271 1 10272
subst 10269 10248 10240 10254 10273
= 10232 13
refl 665
law 10276
subst 10275 283 6040 6266 10277
subst 10233 10267 10240 10274 10278
subst 10233 10240 10241 10266 10279
subst 10239 193 5 8650 10280
subst 10233 135 17 10238 10281
mp 6872 10231 10282
intro 10283
mp 10230 939 10284
intro 10285
gen 10286
mp 196 10226 10287
intro 10288
dne 10289
mp 6875 939 10290
intro 10291
= 112 1
= 112 113
= 1 6252
refl 7853
law 10296
subst 10295 7853 17 8267 10297
subst 10294 0 1 9418 10298
subst 10293 25 5 939 10299
mp 37 939 10300
intro 10301
dne 10302
mp 6875 939 10303
intro 10304
mp 192 10292 10305
intro 10306
dne 10307
mp 6875 939 10308
intro 10309
gen 10310
mp 107 939 10311
intro 10312
dne 10313
intro 10314
intro 10315
gen 10316
gen 10317
mp 211 10225 10318
intro 10319
imp 186 89
= 8 168
imp 10322 89
all 10323
imp 10324 89
imp 10321 10325
all 10326
imp 206 10327
all 10328
imp 97 89
imp 10330 9753
all 10331
ind 206
mp 97 939 6883
intro 10334
dne 10335
intro 10336
gen 10337
mp 10332 10333 10338
= 25 283
imp 10340 89
all 10341
imp 10342 89
spec 175 1 939
spec 174 17 10344
imp 9814 363
spec 10346 1 939
= 562 6
imp 10348 89
all 10349
imp 10350 89
imp 635 10351
spec 175 17 939
spec 10352 1 10353
mp 121 10354 939
subst 1203 193 5 8650 10355
mp 6875 939 10356
intro 10357
mp 272 10347 10358
mp 264 10345 10359
subst 9810 193 5 8650 10360
mp 10343 939 10361
intro 10362
gen 10363
mp 196 10226 10364
intro 10365
dne 10366
mp 10325 939 10367
intro 10368
spec 97 6 939
subst 9736 0 1 9418 10370
mp 10325 939 10371
intro 10372
mp 192 10369 10373
intro 10374
dne 10375
intro 10376
gen 10377
intro 10378
gen 10379
mp 10329 10339 10380
mp 207 10320 10381
intro 10382
= 193 0
imp 10384 89
= 6 193
imp 10386 89
all 10387
imp 10388 89
imp 10385 10389
imp 198 10390
all 10391
= 0 0
imp 10393 89
= 0 193
imp 10395 89
all 10396
imp 10397 89
imp 10394 10398
ind 198
refl 0
law 10401
mp 10393 939 10402
intro 10403
dne 10404
intro 10405
mp 10399 10400 10406
= 193 193
spec 10387 1 939
refl 193
law 10410
mp 10408 10409 10411
intro 10412
intro 10413
intro 10414
gen 10415
mp 10392 10407 10416
mp 199 10383 10417
intro 10418
mp 186 10211 939
spec 110 1 939
spec 109 5 10421
subst 1989 5 1 939 1991
mp 3990 10422 10423
mp 204 10420 10424
mp 1180 1181 10425
intro 10426
intro 10427
gen 10428
gen 10429
mp 190 10419 10430
intro 10431
nz 1
law 10433
+ 5 193
= 10435 7851
+ 1 6
= 10437 1139
= 6 0
imp 10438 10439
+ 1 168
= 10441 13
= 168 5
imp 10442 10443
all 10444
spec 46 193 939
spec 10445 0 10446
spec 10440 5 10447
+ 17 6
= 10449 1
= 1 7853
refl 7851
law 10452
subst 10451 7851 5 7857 10453
subst 7829 5 7851 10454 939
+ 17 5402
= 10456 1
+ 17 216
= 10458 7839
spec 5493 51 5494
spec 10459 1 10460
subst 10457 6731 7826 7837 10461
= 10449 25
refl 10435
law 10464
subst 10463 193 216 7895 10465
subst 10450 6730 7826 10462 10466
subst 10450 7826 7 7872 10467
subst 10450 7 7851 10455 10468
mp 10436 10448 10469
mp 10384 10434 10470
mp 89 939 10471
intro 10472
gen 10473
mp 179 939 10474
intro 10475
dne 10476
intro 10477
gen 10478
mp 182 10432 10479
intro 10480
spec 10093 1 939
+ 283 5
= 10483 193
= 1 135
refl 25
law 10486
subst 10485 25 5 939 10487
subst 1989 5 25 10488 1991
= 10483 1
+ 51 42
s 25
s 135
= 1 10493
= 10493 1
+ 42 51
+ 5 112
+ 10497 51
= 10498 1
+ 1 7830
spec 6732 17 6734
+ 1 7848
+ 5 6248
= 10503 8
refl 10502
law 10505
subst 10504 7848 7830 8262 10506
+ 10497 1
= 10508 5491
spec 22 17 5183
spec 10509 51 10510
subst 10499 10502 10500 10507 10511
subst 10499 10500 10491 10501 10512
s 42
= 1 10498
+ 42 0
s 10516
+ 10497 0
s 10518
= 10519 193
add0 42
law 10521
refl 10517
law 10523
subst 10520 10516 42 10522 10524
addS 42 0
law 10526
subst 10499 10517 10514 10525 10527
refl 10496
law 10529
subst 10515 10496 10514 10528 10530
= 10493 193
spec 2904 1 2905
refl 10492
law 10534
subst 10532 25 42 10533 10535
subst 10495 10514 10496 10531 10536
subst 10495 10496 10491 10513 10537
subst 10494 10492 10491 10538 10535
+ 6040 5
= 10540 1
+ 51 135
= 10542 216
refl 7839
law 10544
subst 10543 25 42 10533 10545
= 10267 10248
spec 7283 17 7284
spec 10547 1 10548
subst 10541 7839 10491 10546 10549
= 10483 13
refl 169
law 10552
subst 10551 168 7830 8277 10553
subst 10490 7838 10491 10550 10554
subst 10490 10491 10492 10539 10555
subst 10484 25 5 10489 10556
mp 170 10482 10557
intro 10558
mp 10095 939 10559
intro 10560
gen 10561
mp 107 939 10562
intro 10563
dne 10564
intro 10565
gen 10566
gen 10567
mp 176 10481 10568
intro 10569
spec 130 1 939
+ 113 5
= 10572 18
= 5964 113
= 2701 112
imp 10574 10575
= 2543 8
= 2542 5
imp 10577 10578
all 10579
spec 40 113 939
spec 10580 17 10581
spec 10576 5 10582
+ 2701 17
= 10584 1
+ 1 10497
+ 133 5
= 1 10587
= 10587 1
+ 17 127
+ 10590 5
= 10591 1
+ 5 2903
spec 32 112 5509
+ 17 2701
= 10595 25
refl 5491
law 10597
subst 10596 113 2903 10251 10598
+ 10590 1
+ 17 128
= 10600 10601
spec 5140 112 5141
spec 10602 1 10603
subst 10592 5491 10593 10599 10604
subst 10592 10593 10586 10594 10605
= 10587 13
spec 5640 5 5641
refl 159
law 10609
subst 10607 135 10497 10608 10610
subst 10589 10508 10586 10606 10611
subst 10588 159 10586 10612 10610
+ 2903 5
+ 5 127
+ 10615 17
= 10616 1
+ 1 135
+ 5 133
= 10619 8
refl 10618
law 10621
subst 10620 135 10497 10608 10622
+ 10615 1
= 10624 5661
spec 22 112 5183
spec 10625 5 10626
subst 10617 10618 10586 10623 10627
= 10584 42
refl 10572
law 10630
subst 10629 113 2903 10251 10631
subst 10585 10614 10586 10628 10632
subst 10585 10586 159 10613 10633
subst 10585 159 18 939 10634
mp 10573 10583 10635
mp 114 10571 10636
intro 10637
mp 132 939 10638
intro 10639
gen 10640
mp 162 939 10641
intro 10642
dne 10643
intro 10644
gen 10645
gen 10646
gen 10647
mp 167 10570 10648
intro 10649
* 364 112
+ 10651 1
= 10652 146
imp 10653 89
all 10654
imp 10655 89
* 512 127
+ 10657 1
= 10658 10651
imp 10659 89
all 10660
imp 10661 89
+ 1077 5747
+ 10651 10663
= 10664 146
spec 10660 10663 939
+ 1401 64
+ 10657 10667
= 10668 6389
= 1 5022
refl 475
law 10671
subst 10670 475 127 939 10672
subst 3936 127 475 10673 3938
* 5022 5
+ 1401 10675
+ 10657 10676
* 5022 1
= 10677 10678
= 1 2701
refl 113
law 10681
subst 10680 113 17 939 10682
subst 5053 17 113 10683 5060
= 10677 1
+ 1077 818
+ 5066 10686
+ 64 10687
* 475 113
* 5022 2701
= 1 10690
= 10690 1
+ 5 364
* 10693 2903
+ 17 512
* 10695 10615
= 10696 1
+ 64 1077
+ 5066 818
+ 10698 10699
+ 5898 1401
+ 893 1256
+ 10701 10702
= 10703 1
+ 1077 10699
+ 64 10705
+ 1401 10702
+ 5898 10707
= 10708 5915
+ 1401 5110
+ 893 7268
= 10710 10711
spec 8321 5066 8322
spec 10712 818 10713
refl 10706
law 10715
subst 10709 10705 10687 10714 10716
+ 10701 1
+ 5898 7268
= 10718 10719
spec 6031 1077 6032
spec 10720 10699 10721
subst 10704 10706 10688 10717 10722
* 5 2903
* 364 2903
+ 10724 10725
* 17 10615
* 512 10615
+ 10727 10728
= 10729 1
+ 10698 10725
+ 10701 10728
= 10732 10718
= 10728 1
+ 5399 10651
+ 5720 10657
= 10736 1
+ 5066 10651
+ 893 10657
= 10739 5110
spec 5727 112 5728
refl 10738
law 10742
subst 10740 10651 818 10741 10743
+ 1 10657
= 10736 10745
refl 10735
law 10747
subst 10746 5399 5066 5729 10748
subst 10737 10738 10699 10744 10749
* 512 8
+ 5720 5726
= 10751 10752
* 519 8
* 519 5
+ 10755 8465
= 10754 10756
all 10757
spec 74 364 939
spec 10758 1 10759
spec 10753 112 10760
subst 10734 10735 10699 10750 10761
refl 10731
law 10763
subst 10733 10725 10699 10762 10764
+ 1 10728
= 10729 10766
= 10727 1
+ 59 1077
+ 69 1401
= 10770 8141
refl 10769
law 10772
subst 10771 59 64 7328 10773
spec 5251 1 5252
spec 72 112 10775
subst 10768 10769 10698 10774 10776
refl 10726
law 10778
subst 10767 10724 10698 10777 10779
subst 10730 10731 10700 10765 10780
* 10695 1
+ 70 5726
= 10782 10783
* 135 1
+ 238 59
= 10785 10786
all 10787
spec 80 5 939
spec 10788 364 10789
spec 10784 2903 10790
subst 10697 10726 10700 10781 10791
subst 10697 10700 10688 10723 10792
* 10693 113
* 10695 2701
= 10795 10782
refl 10794
law 10797
subst 10796 113 2903 10251 10798
* 1 2701
= 10690 10800
spec 5345 5 5346
refl 10689
law 10803
subst 10801 475 10693 10802 10804
subst 10692 10794 10694 10799 10805
subst 10692 10694 10688 10793 10806
subst 10691 10689 10688 10807 10804
+ 5066 1077
+ 64 10809
+ 818 10810
+ 893 1401
+ 5898 10812
+ 1256 10813
= 10814 1
+ 818 10809
+ 64 10816
+ 1256 10812
+ 5898 10818
= 10819 5915
= 10818 1
+ 818 1077
+ 5066 10822
+ 1256 1401
+ 893 10824
= 10825 5110
+ 1256 1
+ 1 1256
= 10827 10828
spec 15 818 939
spec 10829 1077 10830
refl 10823
law 10832
subst 10826 10822 10686 10831 10833
+ 1256 5110
+ 893 10827
= 10835 10836
+ 1311 8
+ 1311 1
+ 5 10839
= 10838 10840
all 10841
spec 34 818 939
spec 10842 5066 10843
spec 10837 1077 10844
subst 10821 10823 10687 10834 10845
refl 10817
law 10847
subst 10820 10816 10687 10846 10848
+ 1256 5915
+ 5898 10827
= 10850 10851
spec 10842 64 10843
spec 10852 10809 10853
subst 10815 10817 10688 10849 10854
* 475 1
+ 1077 10856
+ 818 10857
+ 1256 10676
= 10859 10827
= 10676 1
+ 64 5066
+ 1077 10862
+ 5898 893
+ 1401 10864
= 10865 1
+ 1077 5066
+ 64 10867
+ 1401 893
+ 5898 10869
= 10870 5915
spec 8142 5066 8143
refl 10868
law 10873
subst 10871 10867 10809 10872 10874
+ 1401 5915
= 10876 10719
spec 8321 64 8322
spec 10877 5066 10878
subst 10866 10868 10810 10875 10879
= 10676 7268
= 10675 1
* 10693 1
* 10695 5
= 10884 1
+ 59 5399
+ 69 5720
= 10887 1
+ 64 5399
+ 5898 5720
= 10890 5915
refl 10889
law 10892
subst 10891 5399 5066 5729 10893
= 10887 5733
refl 10886
law 10896
subst 10895 59 64 7328 10897
subst 10888 10889 10862 10894 10898
spec 10784 1 10790
subst 10885 10886 10862 10899 10900
= 10675 64
refl 10856
law 10903
subst 10902 475 10693 10802 10904
subst 10882 10883 10862 10901 10905
refl 10857
law 10907
subst 10881 10856 10862 10906 10908
subst 10861 10863 10810 10880 10909
refl 10858
law 10911
subst 10860 10857 10810 10910 10912
+ 1 10676
= 10677 10914
+ 10651 10857
refl 10916
law 10917
subst 10915 10651 818 10741 10918
subst 10685 10858 10811 10913 10919
subst 10685 10811 10688 10855 10920
subst 10685 10688 10689 10808 10921
subst 10679 113 17 10684 10922
subst 10669 475 127 10674 10923
mp 10665 10666 10924
intro 10925
mp 10662 939 10926
intro 10927
gen 10928
mp 116 939 10929
intro 10930
dne 10931
mp 10656 939 10932
intro 10933
gen 10934
mp 131 939 10935
intro 10936
dne 10937
intro 10938
intro 10939
gen 10940
gen 10941
gen 10942
gen 10943
mp 158 10650 10944
intro 10945
+ 364 112
+ 10947 1
= 10948 133
imp 10949 89
all 10950
imp 10951 89
+ 512 127
+ 10953 1
= 10954 10947
imp 10955 89
all 10956
imp 10957 89
+ 10947 8
= 10959 133
spec 10956 8 939
+ 10953 18
= 10962 2903
+ 5022 1
= 10962 10964
= 10962 1
+ 112 364
+ 5 10967
+ 1 10968
+ 475 113
+ 5022 2701
= 1 10971
= 10971 1
+ 10693 2903
+ 10695 10615
= 10975 1
+ 1 10967
+ 5 10977
spec 32 10967 5509
+ 364 2903
+ 5 10980
+ 512 10615
+ 17 10982
= 10983 25
= 10982 1
+ 1 10947
+ 5 10953
= 10987 8
spec 5345 112 5346
refl 10986
law 10990
subst 10988 10947 10967 10989 10991
+ 512 8
+ 5 2623
= 10993 10994
+ 519 8
+ 5 2638
= 10996 10997
all 10998
spec 34 364 939
spec 10999 1 11000
spec 10995 112 11001
subst 10985 10986 10977 10992 11002
refl 10981
law 11004
subst 10984 10980 10977 11003 11005
+ 10695 1
+ 17 2623
= 11007 11008
spec 5140 364 5141
spec 11009 2903 11010
subst 10976 10981 10978 11006 11011
subst 10976 10978 10969 10979 11012
+ 10693 113
+ 10695 2701
= 11015 11007
refl 11014
law 11017
subst 11016 113 2903 10251 11018
+ 1 2701
= 10971 11020
refl 10970
law 11022
subst 11021 475 10693 10802 11023
subst 10973 11014 10974 11019 11024
subst 10973 10974 10969 11013 11025
subst 10972 10970 10969 11026 11023
+ 10967 13
+ 127 512
+ 11029 5192
= 11030 1
+ 1 10693
+ 112 11032
+ 5 10695
+ 127 11034
= 11035 1
+ 112 10693
+ 1 11037
+ 127 10695
+ 5 11039
= 11040 8
+ 127 25
= 11042 10601
spec 5652 5 5653
spec 11043 364 11044
refl 11038
law 11046
subst 11041 11037 10968 11045 11047
spec 5662 10693 5663
subst 11036 11038 10969 11048 11049
+ 364 13
+ 112 11051
+ 512 5192
+ 127 11053
= 11054 128
= 11053 1
+ 1 475
+ 5 5022
= 11058 8
refl 11057
law 11060
subst 11059 475 10693 10802 11061
spec 10995 5 11001
subst 11056 11057 11032 11062 11063
refl 11052
law 11065
subst 11055 11051 11032 11064 11066
+ 11029 1
+ 127 2623
= 11068 11069
+ 475 1
= 11071 5649
all 11072
spec 23 112 939
spec 11073 364 11074
spec 11070 13 11075
subst 11031 11052 11033 11067 11076
subst 11031 11033 10969 11050 11077
+ 10967 8
+ 11029 18
= 11080 11068
refl 11079
law 11082
subst 11081 8 13 5451 11083
+ 1 18
= 10962 11085
refl 10959
law 11087
subst 11086 10947 10967 10989 11088
subst 10966 11079 11028 11084 11089
subst 10966 11028 10969 11078 11090
subst 10966 10969 10970 11027 11091
subst 10965 113 17 10684 11092
subst 10963 475 127 10674 11093
mp 10960 10961 11094
intro 11095
mp 10958 939 11096
intro 11097
gen 11098
mp 116 939 11099
intro 11100
dne 11101
mp 10952 939 11102
intro 11103
gen 11104
mp 131 939 11105
intro 11106
dne 11107
intro 11108
intro 11109
gen 11110
gen 11111
gen 11112
gen 11113
mp 145 10946 11114
intro 11115
= 5660 17
spec 10007 8 939
+ 364 18
= 11119 1
= 11119 13
= 1 2542
subst 11122 2701 112 939 2708
refl 112
law 11124
subst 7070 112 2701 11123 11125
+ 1 10615
+ 2542 5
= 1 11128
= 11128 1
+ 2900 5
= 11131 1
+ 5 3970
spec 32 127 5509
+ 17 475
= 11135 25
spec 5416 1 5417
refl 5661
law 11138
subst 11136 128 3970 11137 11139
+ 2900 1
+ 17 2611
= 11141 11142
spec 5140 127 5141
spec 11143 1 11144
subst 11132 5661 11133 11140 11145
subst 11132 11133 11127 11134 11146
= 11128 13
spec 5416 5 5417
refl 5964
law 11150
subst 11148 2701 10615 11149 11151
subst 11130 10624 11127 11147 11152
subst 11129 5964 11127 11153 11151
+ 127 13
+ 364 5192
= 11156 1
+ 5 2542
= 11158 8
refl 11020
law 11160
subst 11159 2701 10615 11149 11161
all 10995
spec 34 127 939
spec 11163 1 11164
spec 5651 5 11165
subst 11157 11020 11127 11162 11166
= 11119 2611
refl 5660
law 11169
subst 11168 8 13 5451 11170
subst 11120 11155 11127 11167 11171
subst 11120 11127 5964 11154 11172
subst 11121 2701 112 11126 11173
subst 11120 113 17 10684 11174
mp 11117 11118 11175
intro 11176
mp 10009 939 11177
intro 11178
gen 11179
mp 116 939 11180
intro 11181
dne 11182
mp 4689 939 11183
intro 11184
gen 11185
mp 116 939 11186
intro 11187
dne 11188
intro 11189
intro 11190
gen 11191
gen 11192
gen 11193
mp 126 11116 11194
intro 11195
= 7851 1
spec 106 0 939
= 7853 1
subst 11199 5 1 939 7857
mp 11197 11198 11200
intro 11201
intro 11202
gen 11203
gen 11204
mp 111 11196 11205
intro 11206
= 1157 193
spec 100 51 939
= 1 6
subst 11210 193 216 7895 10411
subst 7881 216 193 11211 7879
mp 11208 11209 11212
intro 11213
gen 11214
mp 103 11207 11215
intro 11216
spec 95 1 939
spec 3 1 939
mp 3 11218 11219
intro 11220
gen 11221
mp 98 11217 11222
intro 11223
= 1139 1
spec 90 0 939
mp 11225 11226 7885
intro 11227
gen 11228
mp 93 11224 11229
intro 11230
* 69 193
* 5 193
* 17 11233
= 11232 11234
imp 84 11235
all 11236
* 59 0
* 1 0
* 5 11239
= 11238 11240
ind 84
* 69 0
= 11243 1
* 5 0
* 17 0
= 11246 70
= 1 11245
mul0 1
law 11249
refl 11239
law 11251
subst 11248 11239 0 11250 11252
refl 11245
law 11254
subst 11247 0 11239 11253 11255
= 1 11246
mul0 5
law 11258
subst 11257 11245 0 11259 11255
subst 9412 11245 11240 11256 11260
mul0 59
law 11262
subst 11244 0 11240 11261 11263
mp 11241 11242 11264
* 348 6
= 11266 1
+ 82 69
* 348 5
+ 11269 348
= 11270 1
+ 83 69
+ 8572 348
= 11273 1
+ 59 5
* 17 11275
+ 69 17
* 112 11277
= 11278 238
* 17 6
= 1 11280
mulS 5 1
law 11282
refl 11233
law 11284
subst 11281 11233 11275 11283 11285
refl 11276
law 11287
subst 11279 11275 11233 11286 11288
= 1 11278
+ 69 1
* 112 11291
+ 8572 238
= 11292 11293
spec 6099 59 6100
spec 11294 5 11295
subst 11290 11276 11272 11296 11288
subst 11274 11276 11234 11289 11297
= 11270 7631
refl 11268
law 11300
subst 11299 82 83 939 11301
subst 11271 11272 11234 11298 11302
mulS 69 1
law 11304
subst 11267 11268 11234 11303 11305
intro 11306
gen 11307
mp 11237 11265 11308
gen 11309
gen 11310
mp 87 11231 11311
intro 11312
+ 112 17
* 11314 5
= 11315 1
* 1 18
* 5 11314
= 11318 1
+ 7236 64
+ 1077 5898
= 11321 1
+ 70 64
+ 148 5898
+ 148 1
= 11324 11325
spec 66 1 939
spec 65 5 11327
refl 11323
law 11329
subst 11326 64 59 11328 11330
+ 1 5898
= 11321 11332
spec 65 17 11327
refl 11320
law 11335
subst 11333 7236 70 11334 11336
subst 11322 11323 77 11331 11337
* 5 113
+ 1077 59
= 11339 11340
spec 73 17 5288
spec 11341 5 11342
subst 11319 11320 77 11338 11343
* 11314 1
* 1 11314
= 11345 11346
spec 66 18 939
spec 11347 1 11348
subst 11316 11317 77 11344 11349
gen 11350
gen 11351
gen 11352
mp 81 11313 11353
intro 11354
* 17 10435
* 17 193
+ 69 11357
= 11356 11358
imp 72 11359
all 11360
* 5 1139
+ 59 11245
= 11362 11363
ind 72
* 17 7851
= 11366 1
= 69 1
+ 59 0
+ 69 0
= 11370 11291
refl 11369
law 11372
subst 11371 0 11245 11260 11373
= 1 11370
add0 59
law 11376
subst 11375 11369 59 11377 11373
subst 11368 11369 11363 11374 11378
= 11366 70
refl 11362
law 11381
subst 11380 1139 1 7885 11382
subst 11367 59 11363 11379 11383
mp 11364 11365 11384
* 112 10449
= 11386 1
* 17 9
s 18
* 112 11389
= 11390 1
+ 68 17
* 112 18
+ 11393 112
= 11394 1
+ 71 17
+ 348 148
+ 11397 112
= 11398 1
+ 70 17
+ 69 11400
+ 148 112
+ 348 11402
+ 348 1
= 11403 11404
* 112 6
= 1 11406
mulS 17 1
law 11408
refl 11357
law 11410
subst 11407 11357 11400 11409 11411
refl 11401
law 11413
subst 11405 11400 11357 11412 11414
+ 11397 1
+ 348 11325
= 11416 11417
+ 5870 5
+ 11419 1
+ 5870 8
= 11420 11421
all 11422
spec 23 69 939
spec 11423 70 11424
spec 11418 17 11425
subst 11399 11401 11358 11415 11426
= 11394 2903
refl 11392
law 11429
subst 11428 68 71 939 11430
subst 11395 11396 11358 11427 11431
mulS 17 8
law 11433
subst 11391 11392 11358 11432 11434
= 11386 238
addS 5 1
law 11437
refl 11356
law 11439
subst 11436 10435 9 11438 11440
subst 11387 11388 11358 11435 11441
intro 11442
gen 11443
mp 11361 11385 11444
gen 11445
gen 11446
mp 75 11355 11447
intro 11448
= 11233 9438
imp 65 11450
all 11451
= 11239 48
ind 65
= 11245 1
* 0 5
= 1 11456
spec 49 1 939
refl 48
law 11459
subst 11457 48 0 11458 11460
subst 11455 0 48 11461 11250
mp 11453 11454 11462
= 11280 1
= 11277 1
+ 64 5
* 6 17
= 1 11467
spec 62 1 939
spec 61 5 11469
refl 9438
law 11471
subst 11468 9438 11466 11470 11472
= 11277 42
refl 11275
law 11475
subst 11474 59 64 939 11476
subst 11465 11466 9438 11473 11477
subst 11464 11275 9438 11478 11283
intro 11479
gen 11480
mp 11452 11463 11481
gen 11482
mp 67 11449 11483
intro 11484
* 6 193
+ 11233 193
= 11486 11487
imp 61 11488
all 11489
+ 11239 0
= 9562 11491
ind 61
= 9566 1
+ 11245 0
= 1 11495
add0 11239
law 11497
refl 11491
law 11499
subst 11496 11491 11239 11498 11500
subst 9412 11239 11491 11501 11253
subst 11494 0 11491 11502 9570
mp 11492 11493 11503
* 168 6
= 11505 1
+ 8106 168
= 11507 1
+ 60 6
+ 69 5
+ 11510 168
= 11511 1
+ 60 5
s 11513
+ 11510 17
s 11515
= 11516 1
+ 11275 1
s 11518
+ 11277 5
s 11520
= 11521 1
+ 11275 193
+ 11277 6
= 11524 10437
refl 11523
law 11526
subst 11525 11275 11233 11286 11527
= 1 11524
addS 11275 1
law 11530
subst 11529 11523 11519 11531 11527
subst 11522 11523 11487 11528 11532
= 11516 193
+ 11510 1
+ 11291 5
= 11535 11536
+ 445 1
+ 11404 5
= 11538 11539
all 11540
spec 29 59 939
spec 11541 1 11542
spec 11537 5 11543
refl 11514
law 11545
subst 11534 11513 11518 11544 11546
subst 11517 11519 11487 11533 11547
addS 60 5
law 11549
subst 11512 11514 11487 11548 11550
= 11507 10441
subst 11552 58 60 939 9690
subst 11508 11509 11487 11551 11553
mulS 6 1
law 11555
subst 11506 9688 11487 11554 11556
intro 11557
gen 11558
mp 11490 11504 11559
gen 11560
mp 63 11485 11561
intro 11562
* 51 193
= 11564 193
imp 56 11565
all 11566
* 51 0
= 11568 0
ind 56
mul0 51
law 11571
mp 11569 11570 11572
* 51 6
= 11574 1
+ 55 51
+ 760 51
= 11577 1
+ 55 0
s 11579
+ 760 0
s 11581
= 11582 1
s 55
= 761 193
refl 11584
law 11586
subst 11585 55 1 939 11587
= 11582 193
add0 55
law 11590
refl 11580
law 11592
subst 11589 11579 55 11591 11593
subst 11583 11584 193 11588 11594
addS 55 0
law 11596
subst 11578 11580 193 11595 11597
mulS 51 1
law 11599
subst 11575 11576 193 11598 11600
intro 11601
gen 11602
mp 11567 11573 11603
mp 57 11563 11604
intro 11605
= 5234 1
+ 11239 1
+ 11245 5
= 11609 1
= 11609 13
refl 11608
law 11612
subst 11611 11239 0 11250 11613
subst 11610 2 1 11219 11614
mulS 1 0
law 11616
subst 11607 11608 1 11615 11617
gen 11618
mp 54 11606 11619
intro 11620
* 0 193
= 11622 0
imp 49 11623
all 11624
* 0 0
= 11626 0
ind 49
mul0 0
law 11629
mp 11627 11628 11630
* 0 6
= 11632 1
+ 48 0
+ 11456 0
= 11635 1
add0 48
law 11637
subst 11636 48 0 939 11638
mulS 0 1
law 11640
subst 11633 11634 0 11639 11641
intro 11642
gen 11643
mp 11625 11631 11644
mp 50 11621 11645
intro 11646
= 113 25
imp 11648 3967
= 128 8
= 127 5
imp 11650 11651
all 11652
spec 40 17 939
spec 11653 5 11654
spec 11649 1 11655
= 135 1
= 10497 1
spec 14 5 7878
subst 11658 13 8 11659 939
subst 11657 42 8 11660 10533
mp 36 11656 11661
intro 11662
gen 11663
gen 11664
gen 11665
mp 47 11647 11666
intro 11667
+ 17 193
= 11669 10435
imp 11670 37
imp 38 11671
all 11672
= 7851 1139
imp 11674 104
ind 38
subst 11199 1139 1 7885 939
subst 1951 7851 1 11677 10454
intro 11678
mp 11675 11676 11679
= 10492 9
inj 25 8
law 11682
+ 112 6
= 11684 1
subst 11685 10435 9 11438 939
= 1 11684
addS 17 1
law 11688
refl 11669
law 11690
subst 11687 11669 10492 11689 11691
subst 10495 11669 9 11686 11692
mp 11681 11683 11693
mp 36 939 11694
intro 11695
intro 11696
gen 11697
mp 11673 11680 11698
gen 11699
gen 11700
mp 41 11668 11701
intro 11702
+ 112 18
= 11704 1
+ 11314 5
= 11706 1
+ 5192 1
+ 17 112
+ 11709 1
= 11710 5942
spec 5140 17 5141
spec 11711 1 11712
= 11706 13
spec 2904 5 2905
refl 19
law 11716
subst 11714 18 5192 11715 11717
subst 11707 11708 31 11713 11718
= 1 11706
+ 11314 1
= 11721 5941
spec 5966 5 5967
spec 11722 1 11723
subst 11720 19 20 11724 11717
subst 11705 19 31 11719 11725
gen 11726
gen 11727
gen 11728
mp 35 11703 11729
intro 11730
+ 17 13
+ 135 17
= 1 11733
spec 5966 1 5967
spec 5139 5 11735
refl 26
law 11737
subst 11734 26 11732 11736 11738
= 11704 113
refl 20
law 11741
subst 11740 8 13 5451 11742
subst 11705 11732 26 11739 11743
subst 11707 20 26 11744 11724
gen 11745
gen 11746
gen 11747
mp 30 11731 11748
intro 11749
+ 18 193
+ 17 10435
= 11751 11752
imp 21 11753
all 11754
+ 8 0
+ 5 1139
= 11756 11757
ind 21
+ 18 0
= 11760 1
= 18 25
= 1 7851
refl 1139
law 11764
subst 11763 1139 1 7885 11765
refl 8
law 11767
subst 11762 1 1139 11766 11768
add0 8
law 11770
subst 11761 8 11757 11769 11771
mp 11758 11759 11772
+ 11314 6
= 11774 1
s 19
s 11706
= 11777 1
s 20
s 11704
= 11780 1
+ 17 9
+ 112 11389
= 11783 113
= 1 10449
subst 11785 10435 9 11438 10465
refl 11782
law 11787
subst 11784 9 10435 11786 11788
= 1 11783
addS 17 8
law 11791
subst 11790 11782 11779 11792 11788
subst 11781 11782 11752 11789 11793
= 11777 193
refl 11776
law 11796
subst 11795 19 20 939 11797
subst 11778 11779 11752 11794 11798
addS 18 1
law 11800
subst 11775 11776 11752 11799 11801
intro 11802
gen 11803
mp 11755 11773 11804
gen 11805
gen 11806
mp 24 11750 11807
intro 11808
= 10435 7821
imp 14 11810
all 11811
= 1139 2
ind 14
+ 0 5
= 1 11815
refl 2
law 11817
subst 11816 2 1 11219 11818
subst 11197 1 2 11819 7885
mp 11813 11814 11820
= 11389 1
s 13
= 1 7824
spec 11 1 939
spec 10 5 11825
subst 11824 7821 11823 11826 7897
= 11389 193
refl 9
law 11829
subst 11828 8 13 939 11830
subst 11822 11823 7821 11827 11831
subst 10450 9 7821 11832 11438
intro 11833
gen 11834
mp 11812 11821 11835
gen 11836
mp 16 11809 11837
intro 11838
+ 6 193
s 10435
= 11840 11841
imp 10 11842
all 11843
+ 193 0
= 11845 7882
ind 10
+ 6 0
= 11848 1
subst 10386 1 1139 11766 10411
add0 193
law 11851
subst 11849 193 7882 11850 11852
mp 11846 11847 11853
+ 168 6
= 11855 1
s 7
s 7827
= 11858 1
s 9
s 11389
= 11861 193
refl 11860
law 11863
subst 11862 9 10435 11786 11864
= 11858 193
refl 11857
law 11867
subst 11866 7 9 939 11868
subst 11859 11860 11841 11865 11869
addS 6 1
law 11871
subst 11856 11857 11841 11870 11872
intro 11873
gen 11874
mp 11844 11854 11875
gen 11876
mp 12 11839 11877
intro 11878
+ 0 193
= 11880 193
imp 3 11881
all 11882
+ 0 0
= 11884 0
ind 3
add0 0
law 11887
mp 11885 11886 11888
+ 0 6
= 11890 1
s 2
s 11815
= 11893 193
refl 11892
law 11895
subst 11894 2 1 939 11896
addS 0 1
law 11898
subst 11891 11892 193 11897 11899
intro 11900
gen 11901
mp 11883 11889 11902
mp 4 11879 11903"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0))))))))) :=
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
