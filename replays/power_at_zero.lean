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
= 24 0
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
v n6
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
= 73 7
imp 74 9
all 75
imp 76 9
+ 14 31
= 13 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 77 83
imp 84 9
imp 85 9
imp 71 86
imp 87 9
imp 88 9
imp 22 89
imp 90 9
imp 91 9
all 92
imp 93 9
imp 94 9
all 95
imp 96 9
= 3 1
imp 97 98
all 99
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
s 51
+ 324 1
* 51 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 51
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
= 155 0
imp 341 89
all 342
imp 343 89
v n6
* 5 345
s 346
+ 347 1
s 154
* 349 107
s 350
= 348 351
imp 352 89
all 353
imp 354 89
* 1 351
+ 356 346
= 122 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 355 362
imp 363 89
imp 275 364
imp 344 365
all 366
all 367
+ 229 1
= 369 327
imp 370 89
all 371
imp 372 89
+ 332 107
= 17 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 373 379
imp 380 89
imp 381 89
imp 368 382
imp 383 89
imp 384 89
imp 340 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
hyp
= 5 51
= 17 51
* 51 17
s 396
= 207 397
imp 398 89
all 399
imp 400 89
* 1 397
+ 402 122
= 107 403
imp 404 89
all 405
imp 406 89
imp 407 89
imp 401 408
imp 409 89
= 7 397
imp 411 89
all 412
imp 413 89
+ 402 5
= 107 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 414 420
imp 421 89
= 107 1
imp 422 423
imp 410 424
* 51 107
s 426
= 155 427
imp 428 89
all 429
imp 430 89
* 1 427
+ 432 17
= 122 433
imp 434 89
all 435
imp 436 89
imp 437 89
imp 431 438
imp 439 89
= 7 427
imp 441 89
all 442
imp 443 89
+ 432 5
= 122 445
imp 446 89
all 447
imp 448 89
imp 449 89
imp 444 450
imp 451 89
imp 452 99
imp 440 453
all 454
= 345 297
imp 456 89
all 457
imp 458 89
imp 459 89
imp 295 460
imp 461 89
= 345 309
imp 463 89
all 464
imp 465 89
imp 466 89
imp 308 467
imp 468 89
imp 469 99
imp 462 470
all 471
all 472
all 473
spec 322 5 393
spec 474 1 475
spec 320 0 476
spec 455 17 477
spec 425 51 478
mp 381 479 393
mp 340 480 393
intro 481
mp 381 393 393
intro 483
intro 484
mp 383 393 485
intro 486
dne 487
mp 381 482 488
intro 489
mp 368 393 393
intro 491
intro 492
mp 383 393 493
intro 494
dne 495
mp 368 490 496
intro 497
mp 384 393 393
intro 499
intro 500
mp 386 393 501
intro 502
dne 503
mp 384 498 504
intro 505
mp 340 393 393
intro 507
intro 508
mp 386 393 509
intro 510
dne 511
mp 340 506 512
intro 513
mp 387 514 393
mp 395 393 515
intro 516
gen 517
mp 389 393 518
intro 519
dne 520
mp 394 393 521
intro 522
gen 523
mp 392 393 524
intro 525
dne 526
intro 527
gen 528
gen 529
intro 530
* 291 1
+ 532 5
= 533 208
imp 534 89
all 535
imp 536 89
imp 537 89
imp 308 538
imp 539 89
+ 532 17
= 541 208
imp 542 89
all 543
imp 544 89
imp 545 89
imp 295 546
imp 547 89
* 206 208
s 549
= 369 550
imp 551 89
all 552
imp 553 89
* 550 1
+ 555 107
= 556 345
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
= 7 550
imp 564 89
all 565
imp 566 89
+ 555 5
= 568 345
imp 569 89
all 570
imp 571 89
imp 572 89
imp 567 573
imp 574 89
= 17 1
imp 575 576
imp 563 577
* 209 345
s 579
= 155 580
imp 581 89
all 582
imp 583 89
* 580 1
+ 585 17
v n7
= 586 587
imp 588 89
all 589
imp 590 89
imp 591 89
imp 584 592
imp 593 89
= 7 580
imp 595 89
all 596
imp 597 89
+ 585 5
= 599 587
imp 600 89
all 601
imp 602 89
imp 603 89
imp 598 604
imp 605 89
imp 606 99
imp 594 607
all 608
v n8
= 235 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 233 615
imp 616 89
= 247 610
imp 618 89
all 619
imp 620 89
imp 621 89
imp 246 622
imp 623 89
imp 624 99
imp 617 625
all 626
all 627
spec 259 122 393
spec 628 261 629
spec 609 5 630
spec 578 1 631
* 1 550
+ 633 5
= 345 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 567 639
imp 640 89
imp 641 575
* 154 345
s 643
= 7 644
imp 645 89
all 646
imp 647 89
* 1 644
+ 649 5
= 587 650
imp 651 89
all 652
imp 653 89
imp 654 89
imp 648 655
imp 656 89
* 644 1
+ 658 5
= 659 587
imp 660 89
all 661
imp 662 89
imp 663 89
imp 648 664
imp 665 89
imp 657 666
all 667
= 610 268
imp 669 89
all 670
imp 671 89
imp 672 89
imp 266 673
imp 674 89
= 277 610
imp 676 89
all 677
imp 678 89
imp 679 89
imp 266 680
imp 681 89
imp 675 682
all 683
all 684
spec 288 122 393
spec 685 107 686
spec 668 17 687
spec 642 5 688
mp 304 689 393
mp 548 632 690
spec 642 1 688
mp 316 692 393
mp 540 691 693
intro 694
intro 695
gen 696
gen 697
gen 698
gen 699
gen 700
mp 323 531 701
intro 702
mp 266 393 393
intro 704
intro 705
mp 274 393 706
intro 707
dne 708
mp 266 393 709
mp 272 393 393
intro 711
intro 712
mp 274 393 713
intro 714
dne 715
spec 543 1 393
* 291 5
+ 718 17
= 719 1
= 1 208
refl 122
law 722
subst 721 122 268 393 723
= 719 42
= 532 296
spec 66 262 393
spec 726 1 727
refl 277
law 729
subst 725 276 267 728 730
subst 720 268 122 724 731
mp 278 717 732
intro 733
mp 545 393 734
intro 735
gen 736
mp 271 716 737
intro 738
dne 739
mp 281 710 740
intro 741
intro 742
gen 743
gen 744
gen 745
gen 746
mp 289 703 747
intro 748
imp 219 89
all 750
= 107 17
+ 214 17
= 215 753
+ 1 122
+ 1 107
= 755 756
= 122 107
imp 757 758
+ 1 208
= 760 13
= 208 5
imp 761 762
all 763
spec 46 107 393
spec 764 17 765
spec 759 214 766
* 209 17
+ 768 122
= 769 1
= 345 1
* 209 1
+ 772 107
+ 768 107
= 773 774
= 1 5
= 1 17
= 8 107
imp 778 89
all 779
imp 780 89
imp 781 576
imp 116 782
spec 197 5 393
spec 783 1 784
= 369 209
imp 786 89
all 787
imp 788 89
s 345
= 207 790
imp 791 89
all 792
imp 793 89
* 209 5
+ 795 107
= 796 345
+ 772 122
= 798 345
imp 799 182
imp 797 800
imp 794 801
+ 209 1
s 587
= 803 804
imp 805 89
all 806
imp 807 89
* 790 5
+ 809 122
= 810 587
* 790 1
+ 812 208
= 813 587
imp 814 182
imp 811 815
imp 808 816
all 817
+ 790 1
s 610
= 819 820
imp 821 89
all 822
imp 823 89
* 804 5
+ 825 208
= 826 610
* 804 1
+ 828 17
= 829 610
imp 830 182
imp 827 831
imp 824 832
all 833
all 834
v n9
s 836
= 207 837
imp 838 89
all 839
imp 840 89
* 820 5
+ 842 107
= 843 836
* 820 1
+ 845 17
= 846 836
imp 847 182
imp 844 848
imp 841 849
all 850
all 851
all 852
v n10
= 215 854
= 218 854
imp 856 182
imp 855 857
imp 213 858
all 859
all 860
all 861
all 862
spec 227 208 393
spec 863 122 864
spec 853 17 865
spec 835 107 866
spec 818 1 867
spec 802 5 868
mp 789 869 393
mp 219 870 393
mp 216 871 393
mp 103 785 872
= 803 790
imp 874 89
all 875
imp 876 89
= 769 345
= 773 345
imp 879 781
imp 878 880
imp 877 881
= 819 804
imp 883 89
all 884
imp 885 89
+ 809 208
= 887 587
+ 812 122
= 889 587
imp 890 182
imp 888 891
imp 886 892
all 893
+ 804 1
= 895 820
imp 896 89
all 897
imp 898 89
+ 825 345
= 900 610
imp 901 831
imp 899 902
all 903
all 904
spec 853 107 865
spec 905 17 906
spec 894 5 907
spec 882 1 908
mp 213 909 393
mp 216 910 393
mp 219 911 393
mp 182 873 912
refl 5
law 914
subst 777 5 1 913 915
refl 1
law 917
subst 776 1 5 916 918
refl 753
law 920
subst 775 5 1 919 921
= 1 796
refl 218
law 924
subst 923 218 208 393 925
subst 771 218 753 922 926
subst 770 208 753 927 393
mp 754 767 928
mp 752 393 929
intro 930
gen 931
mp 751 393 932
intro 933
dne 934
mp 37 393 935
intro 936
gen 937
mp 238 393 938
intro 939
dne 940
intro 941
mp 251 393 393
intro 943
intro 944
mp 253 393 945
intro 946
dne 947
mp 251 942 948
intro 949
mp 246 393 393
intro 951
intro 952
mp 253 393 953
intro 954
dne 955
mp 246 950 956
intro 957
mp 254 958 393
intro 959
mp 239 393 393
intro 961
intro 962
mp 241 393 963
intro 964
dne 965
mp 239 960 966
intro 967
mp 233 393 393
intro 969
intro 970
mp 241 393 971
intro 972
dne 973
mp 233 968 974
intro 975
mp 242 976 393
intro 977
intro 978
gen 979
gen 980
gen 981
gen 982
mp 260 749 983
intro 984
s 769
+ 986 1
= 987 769
imp 988 89
all 989
imp 990 89
spec 167 215 393
+ 796 1
= 993 769
imp 994 89
all 995
imp 996 89
= 987 796
imp 998 89
all 999
imp 1000 89
* 790 107
+ 1002 208
s 1003
+ 1004 1
* 790 17
+ 1006 122
= 1005 1007
imp 1008 89
all 1009
imp 1010 89
+ 1007 1
= 1012 5
imp 1013 89
all 1014
imp 1015 89
= 1005 5
imp 1017 89
all 1018
imp 1019 89
imp 1016 1020
imp 1011 1021
* 804 122
+ 1023 345
s 1024
+ 1025 1
= 1026 17
imp 1027 89
all 1028
imp 1029 89
= 1026 5
imp 1031 89
all 1032
imp 1033 89
imp 103 1034
imp 1030 1035
all 1036
s 215
spec 120 1038 393
spec 1037 218 1039
spec 1022 215 1040
+ 768 209
+ 1042 1
= 1043 796
imp 1044 89
all 1045
imp 1046 89
= 987 1042
imp 1048 89
all 1049
imp 1050 89
+ 1002 790
= 1005 1052
imp 1053 89
all 1054
imp 1055 89
+ 1052 1
= 1057 5
imp 1058 89
all 1059
imp 1060 89
imp 1061 1020
imp 1056 1062
+ 214 206
spec 1037 1064 1039
spec 1063 218 1065
+ 768 206
+ 1067 1
= 1068 1042
imp 1069 89
all 1070
imp 1071 89
= 987 1067
imp 1073 89
all 1074
imp 1075 89
+ 1002 209
= 1005 1077
imp 1078 89
all 1079
imp 1080 89
+ 1077 1
= 1082 5
imp 1083 89
all 1084
imp 1085 89
imp 1086 1020
imp 1081 1087
+ 214 229
spec 1037 1089 1039
spec 1088 1064 1090
= 1038 1089
= 986 1
imp 1093 1020
spec 105 1038 393
spec 1094 1089 1095
= 1 1067
addS 214 107
law 1098
refl 1089
law 1100
subst 1097 1089 1038 1099 1101
mp 1092 1096 1102
mp 1076 1091 1103
+ 768 1
= 1105 768
imp 1106 89
all 1107
imp 1108 89
+ 1002 1
= 1110 1002
imp 1111 89
all 1112
imp 1113 89
= 803 5
imp 1115 89
all 1116
imp 1117 89
+ 1002 5
= 1082 1119
imp 1120 89
all 1121
imp 1122 89
imp 1118 1123
imp 1114 1124
+ 1023 1
= 1126 1023
imp 1127 89
all 1128
imp 1129 89
+ 1023 17
+ 1131 1
+ 1023 5
= 1132 1133
imp 1134 89
all 1135
imp 1136 89
imp 103 1137
imp 1130 1138
all 1139
* 820 208
+ 1141 1
= 1142 107
imp 1143 89
all 1144
imp 1145 89
+ 1141 17
+ 1147 1
= 1148 130
imp 1149 89
all 1150
imp 1151 89
imp 103 1152
imp 1146 1153
all 1154
all 1155
spec 139 214 393
spec 1156 214 1157
spec 1140 229 1158
spec 1125 206 1159
spec 92 214 393
mp 1109 1160 1161
mp 213 1162 393
mp 1072 1104 1163
mp 1051 1066 1164
+ 795 1
= 1166 796
imp 1167 89
all 1168
imp 1169 89
= 1043 795
imp 1171 89
all 1172
imp 1173 89
= 1057 1006
imp 1175 89
all 1176
imp 1177 89
+ 1006 1
= 1179 5
imp 1180 89
all 1181
imp 1182 89
imp 1183 1061
imp 1178 1184
+ 1023 804
+ 1186 1
= 1187 17
imp 1188 89
all 1189
imp 1190 89
= 1187 5
imp 1192 89
all 1193
imp 1194 89
imp 103 1195
imp 1191 1196
all 1197
spec 120 1064 393
spec 1198 217 1199
spec 1185 218 1200
* 209 154
+ 1202 1
= 1203 795
imp 1204 89
all 1205
imp 1206 89
= 1043 1202
imp 1208 89
all 1209
imp 1210 89
* 790 229
= 1057 1212
imp 1213 89
all 1214
imp 1215 89
+ 1212 1
= 1217 5
imp 1218 89
all 1219
imp 1220 89
imp 1221 1061
imp 1216 1222
* 206 6
spec 1198 1224 1199
spec 1223 217 1225
= 1064 1224
= 1042 1
imp 1228 1061
spec 105 1064 393
spec 1229 1224 1230
= 1 1202
mulS 206 5
law 1233
refl 1224
law 1235
subst 1232 1224 1064 1234 1236
mp 1227 1231 1237
mp 1211 1226 1238
= 803 209
imp 1240 89
all 1241
imp 1242 89
= 819 790
imp 1244 89
all 1245
imp 1246 89
= 369 5
imp 1248 89
all 1249
imp 1250 89
= 1217 809
imp 1252 89
all 1253
imp 1254 89
imp 1251 1255
imp 1247 1256
= 895 804
imp 1258 89
all 1259
imp 1260 89
* 804 17
+ 1262 1
= 1263 825
imp 1264 89
all 1265
imp 1266 89
imp 103 1267
imp 1261 1268
all 1269
+ 820 1
= 1271 107
imp 1272 89
all 1273
imp 1274 89
* 820 17
+ 1276 1
= 1277 143
imp 1278 89
all 1279
imp 1280 89
imp 103 1281
imp 1275 1282
all 1283
all 1284
spec 152 206 393
spec 1285 206 1286
spec 1270 6 1287
spec 1257 1 1288
spec 92 206 393
mp 1243 1289 1290
mp 190 1291 393
mp 1207 1239 1292
mp 1174 1201 1293
= 218 218
spec 1168 17 393
mp 1295 1296 925
intro 1297
mp 1170 1294 1298
mp 1047 1165 1299
mp 1001 1041 1300
= 218 215
= 796 1
imp 1303 1016
spec 105 218 393
spec 1304 215 1305
= 1 769
refl 215
law 1308
subst 1307 215 208 393 1309
subst 1303 208 215 1310 393
mp 1302 1306 1311
mp 997 1301 1312
mp 991 992 1313
intro 1314
imp 182 89
spec 204 1 393
spec 203 5 1317
mp 1316 1318 393
mp 190 1315 1319
intro 1320
dne 1321
intro 1322
intro 1323
intro 1324
gen 1325
gen 1326
gen 1327
gen 1328
gen 1329
gen 1330
mp 228 985 1331
intro 1332
imp 776 89
spec 193 1 393
spec 192 5 1335
imp 116 89
imp 1337 781
spec 184 5 393
spec 1338 1 1339
mp 178 1340 393
mp 182 1336 1341
imp 576 116
spec 105 5 393
spec 1343 1 1344
subst 776 1 5 393 918
mp 99 1345 1346
mp 103 393 1347
intro 1348
mp 1334 1342 1349
intro 1350
gen 1351
gen 1352
mp 205 1333 1353
intro 1354
= 155 17
imp 1356 89
all 1357
imp 1358 89
spec 167 5 393
= 369 17
imp 1361 89
all 1362
imp 1363 89
imp 103 1251
imp 1364 1365
= 207 17
imp 1367 89
all 1368
imp 1369 89
= 207 5
imp 1371 89
all 1372
imp 1373 89
imp 103 1374
imp 1370 1375
all 1376
spec 120 6 393
spec 1377 1 1378
spec 1366 5 1379
imp 576 89
imp 1381 1251
imp 116 1382
spec 193 5 393
spec 1383 1 1384
mp 103 1385 393
mp 186 1386 393
mp 190 1380 1387
mp 182 1388 393
mp 1359 1360 1389
intro 1390
dne 1391
intro 1392
intro 1393
gen 1394
gen 1395
mp 198 1355 1396
intro 1397
spec 176 1 393
mp 170 1399 393
= 207 107
imp 1401 89
all 1402
imp 1403 89
spec 1402 1 393
+ 206 5
= 1406 1
= 1 107
= 1 128
refl 130
law 1410
subst 1409 130 17 393 1411
refl 17
law 1413
subst 1408 17 130 1412 1414
= 1406 123
subst 777 5 171 393 915
+ 51 756
+ 107 171
+ 122 6
= 1 1420
= 1420 1
+ 51 1
+ 107 1423
+ 51 5
+ 122 1425
= 1426 1
+ 51 108
+ 122 5
+ 51 1429
= 1430 1423
= 123 755
spec 15 107 393
spec 1432 1 1433
refl 1428
law 1435
subst 1431 108 756 1434 1436
+ 122 1423
+ 51 123
= 1438 1439
+ 208 8
+ 208 1
+ 5 1442
= 1441 1443
all 1444
spec 34 107 393
spec 1445 51 1446
spec 1440 1 1447
subst 1427 1428 1418 1437 1448
= 1420 123
= 6 1
+ 1 51
spec 15 1 393
spec 14 51 1453
+ 5 51
= 1 1455
= 1455 1
+ 1 0
s 1458
+ 5 0
s 1460
= 1461 171
add0 1
law 1463
refl 1459
law 1465
subst 1462 1458 1 1464 1466
addS 1 0
law 1468
subst 1457 1459 171 1467 1469
refl 1452
law 1471
subst 1456 1452 171 1470 1472
subst 1451 1452 1423 1454 1473
refl 1419
law 1475
subst 1450 171 1423 1474 1476
subst 1422 1424 1418 1449 1477
subst 1421 1419 1418 1478 1476
+ 51 107
+ 1480 1
+ 51 122
+ 1482 5
= 1483 1
+ 1482 1
= 1485 1439
+ 1425 1
+ 51 8
= 1487 1488
all 1489
spec 23 51 393
spec 1490 107 1491
spec 1486 1 1492
subst 1484 1428 1418 1437 1493
= 1406 13
= 206 1
+ 107 51
spec 1432 51 1433
+ 122 51
= 1 1499
= 1499 1
+ 107 0
s 1502
+ 122 0
s 1504
= 1505 171
add0 107
law 1507
refl 1503
law 1509
subst 1506 1502 107 1508 1510
addS 107 0
law 1512
subst 1501 1503 229 1511 1513
refl 1497
law 1515
subst 1500 1497 229 1514 1516
subst 1496 1497 1480 1498 1517
refl 369
law 1519
subst 1495 229 1480 1518 1520
subst 1407 1481 1418 1494 1521
subst 1407 1418 1419 1479 1522
subst 1416 171 5 1417 1523
subst 1407 130 17 1415 1524
mp 1361 1405 1525
intro 1526
mp 1404 393 1527
intro 1528
gen 1529
mp 174 1400 1530
intro 1531
dne 1532
mp 1364 393 1533
intro 1534
= 107 108
subst 776 1 0 393 918
= 1 1502
+ 17 0
add0 17
law 1540
refl 1539
law 1542
subst 1538 1539 17 1541 1543
subst 1536 0 1 1537 1544
subst 423 25 5 393 1545
mp 37 393 1546
intro 1547
dne 1548
mp 1364 393 1549
intro 1550
mp 170 1535 1551
intro 1552
dne 1553
mp 1364 393 1554
intro 1555
gen 1556
mp 102 393 1557
intro 1558
dne 1559
intro 1560
intro 1561
gen 1562
gen 1563
mp 194 1398 1564
intro 1565
imp 190 89
= 8 154
imp 1568 89
all 1569
imp 1570 89
imp 1567 1571
all 1572
imp 184 1573
all 1574
imp 97 89
= 8 0
imp 1577 89
all 1578
imp 1579 89
imp 1576 1580
all 1581
ind 184
spec 97 1 393
mp 97 393 1584
intro 1585
dne 1586
intro 1587
gen 1588
mp 1582 1583 1589
= 25 229
imp 1591 89
all 1592
imp 1593 89
= 8 206
imp 1595 89
all 1596
imp 1597 89
spec 161 1 393
spec 160 17 1599
= 123 5
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
= 8 122
imp 1606 89
all 1607
imp 1608 89
imp 1605 1609
spec 1610 1 393
= 207 6
imp 1612 89
all 1613
imp 1614 89
imp 1604 1615
spec 161 17 393
spec 1616 1 1617
mp 116 1618 393
subst 1374 171 5 1417 1619
mp 1364 393 1620
intro 1621
mp 1337 1611 1622
mp 781 1600 1623
subst 1598 171 5 1417 1624
mp 1594 393 1625
intro 1626
gen 1627
mp 174 1400 1628
intro 1629
dne 1630
mp 1571 393 1631
intro 1632
= 8 229
imp 1634 89
all 1635
imp 1636 89
spec 97 6 393
subst 1637 0 1 1537 1638
mp 1571 393 1639
intro 1640
mp 170 1633 1641
intro 1642
dne 1643
intro 1644
gen 1645
intro 1646
gen 1647
mp 1575 1590 1648
mp 185 1566 1649
intro 1650
= 171 0
imp 1652 89
= 6 171
imp 1654 89
all 1655
imp 1656 89
imp 1653 1657
imp 176 1658
all 1659
= 0 0
imp 1661 89
= 0 171
imp 1663 89
all 1664
imp 1665 89
imp 1662 1666
ind 176
refl 0
law 1669
mp 1661 393 1670
intro 1671
dne 1672
intro 1673
mp 1667 1668 1674
= 171 171
spec 1655 1 393
refl 171
law 1678
mp 1676 1677 1679
intro 1680
intro 1681
intro 1682
gen 1683
mp 1660 1675 1684
mp 177 1651 1685
intro 1686
nz 1
law 1688
+ 5 171
= 1690 1460
+ 1 6
= 1692 1458
= 6 0
imp 1693 1694
+ 1 154
= 1696 13
= 154 5
imp 1697 1698
all 1699
spec 46 171 393
spec 1700 0 1701
spec 1695 5 1702
+ 17 6
= 1704 1
+ 154 5
= 1706 1
= 1 1539
add0 5
law 1709
refl 1460
law 1711
subst 1708 1460 5 1710 1712
subst 1707 5 1460 1713 393
+ 51 13
= 1 1706
+ 51 17
+ 1717 5
= 1718 1
+ 51 18
= 1720 1423
= 25 42
spec 15 5 393
spec 1722 1 1723
refl 1488
law 1725
subst 1721 8 13 1724 1726
+ 1717 1
+ 51 25
= 1728 1729
spec 1490 5 1491
spec 1730 1 1731
subst 1719 1488 1715 1727 1732
= 1706 13
= 154 1
spec 1722 51 1723
+ 17 51
= 1 1737
= 1737 1
s 1539
= 1740 171
refl 1461
law 1742
subst 1741 1460 5 1710 1743
addS 5 0
law 1745
subst 1739 1461 6 1744 1746
refl 1455
law 1748
subst 1738 1455 6 1747 1749
subst 1735 1455 1425 1736 1750
refl 7
law 1752
subst 1734 6 1425 1751 1753
subst 1707 1487 1715 1733 1754
subst 1716 7 1715 1755 1753
+ 5 1423
+ 17 1425
= 1758 1
+ 17 1423
= 1760 1729
+ 107 8
+ 5 108
= 1762 1763
all 1764
spec 34 5 393
spec 1765 51 1766
spec 1761 1 1767
subst 1759 1488 1715 1727 1768
= 1704 25
refl 1690
law 1771
subst 1770 171 1423 1474 1772
subst 1705 1757 1715 1769 1773
subst 1705 1715 7 1756 1774
subst 1705 7 1460 1714 1775
mp 1691 1703 1776
mp 1652 1689 1777
mp 89 393 1778
intro 1779
gen 1780
mp 165 393 1781
intro 1782
dne 1783
intro 1784
gen 1785
mp 168 1687 1786
intro 1787
= 369 154
imp 1789 89
all 1790
imp 1791 89
spec 1790 1 393
+ 229 5
= 1794 171
= 1 130
refl 25
law 1797
subst 1796 25 5 393 1798
subst 777 5 25 1799 915
= 1794 1
+ 51 42
s 25
s 130
= 1 1804
= 1804 1
+ 42 51
+ 5 107
+ 1808 51
= 1809 1
+ 1 1717
= 1757 1488
spec 34 1 393
spec 33 51 1813
spec 1812 17 1814
+ 1 1737
+ 5 1497
= 1817 8
= 108 756
spec 15 17 393
spec 1819 51 1820
refl 1816
law 1822
subst 1818 1737 1717 1821 1823
+ 1808 1
= 1825 1763
spec 23 1 393
spec 22 17 1827
spec 1826 51 1828
subst 1810 1816 1811 1824 1829
subst 1810 1811 1802 1815 1830
s 42
= 1 1809
+ 42 0
s 1834
+ 1808 0
s 1836
= 1837 171
add0 42
law 1839
refl 1835
law 1841
subst 1838 1834 42 1840 1842
addS 42 0
law 1844
subst 1810 1835 1832 1843 1845
refl 1807
law 1847
subst 1833 1807 1832 1846 1848
= 1804 171
spec 1819 1 1820
refl 1803
law 1852
subst 1850 25 42 1851 1853
subst 1806 1832 1807 1849 1854
subst 1806 1807 1802 1831 1855
subst 1805 1803 1802 1856 1853
+ 1480 5
= 1858 1
+ 51 130
= 1860 1423
refl 1729
law 1862
subst 1861 25 42 1851 1863
= 1481 1428
spec 1490 17 1491
spec 1865 1 1866
subst 1859 1729 1802 1864 1867
= 1794 13
= 229 1
= 1 1497
= 1497 1
= 1503 171
refl 1740
law 1874
subst 1873 1539 17 1541 1875
addS 17 0
law 1877
subst 1872 1740 154 1876 1878
refl 1737
law 1880
subst 1871 1737 154 1879 1881
subst 1870 1737 1717 1821 1882
refl 155
law 1884
subst 1869 154 1717 1883 1885
subst 1801 1728 1802 1868 1886
subst 1801 1802 1803 1857 1887
subst 1795 25 5 1800 1888
mp 156 1793 1889
intro 1890
mp 1792 393 1891
intro 1892
gen 1893
mp 102 393 1894
intro 1895
dne 1896
intro 1897
gen 1898
gen 1899
mp 162 1788 1900
intro 1901
* 208 107
+ 1903 1
= 1904 141
imp 1905 89
all 1906
imp 1907 89
* 345 122
+ 1909 1
= 1910 1903
imp 1911 89
all 1912
imp 1913 89
* 5 107
* 122 1
+ 1915 1916
+ 1903 1917
= 1918 141
spec 1912 1917 393
* 17 122
+ 1921 64
+ 1909 1922
* 1 107
= 1923 1924
+ 208 5
+ 345 17
= 1 1927
refl 1926
law 1929
subst 1928 1926 122 393 1930
subst 721 122 1926 1931 723
* 1927 5
+ 1921 1933
+ 1909 1934
* 1927 1
= 1935 1936
= 1 1429
refl 108
law 1939
subst 1938 108 17 393 1940
subst 1408 17 108 1941 1414
= 1935 1
* 1 208
* 107 208
+ 1915 1945
+ 1944 1946
+ 64 1947
* 1926 108
* 1927 1429
= 1 1950
= 1950 1
+ 5 208
* 1953 756
+ 17 345
+ 5 122
* 1955 1956
= 1957 1
+ 64 1915
+ 1944 1945
+ 1959 1960
* 5 17
+ 1962 1921
* 122 345
+ 346 1964
+ 1963 1965
= 1966 1
+ 1915 1960
+ 64 1968
+ 1921 1965
+ 1962 1970
+ 1962 1
= 1971 1972
+ 346 1
+ 1921 1974
+ 1921 1
+ 346 1976
= 1975 1977
+ 1945 8
+ 1945 1
+ 5 1980
= 1979 1981
all 1982
spec 34 1915 393
spec 1983 1944 1984
spec 1978 1945 1985
refl 1969
law 1987
subst 1973 1968 1947 1986 1988
+ 1963 1
+ 1962 1976
= 1990 1991
* 17 107
+ 1993 5
+ 1994 1
+ 1993 8
= 1995 1996
all 1997
spec 23 64 393
spec 1998 1915 1999
spec 1992 1960 2000
subst 1967 1969 1948 1989 2001
* 5 756
* 208 756
+ 2003 2004
* 17 1956
* 345 1956
+ 2006 2007
= 2008 1
+ 1959 2004
+ 1963 2007
= 2011 1990
= 2007 1
* 208 1
+ 2014 1903
* 345 5
+ 2016 1909
= 2017 1
+ 1944 1903
+ 346 1909
= 2020 1974
* 345 1
* 1 345
= 2022 2023
spec 66 208 393
spec 2024 107 2025
refl 2019
law 2027
subst 2021 1903 1945 2026 2028
+ 1 1909
= 2017 2030
spec 2024 1 2025
refl 2015
law 2033
subst 2031 2014 1944 2032 2034
subst 2018 2019 1960 2029 2035
* 345 8
+ 2016 2022
= 2037 2038
* 587 8
* 587 5
* 587 1
+ 2041 2042
= 2040 2043
all 2044
spec 74 208 393
spec 2045 1 2046
spec 2039 107 2047
subst 2013 2015 1960 2036 2048
refl 2010
law 2050
subst 2012 2004 1960 2049 2051
+ 1 2007
= 2008 2053
= 2006 1
+ 59 1915
+ 69 1921
+ 1 1921
= 2057 2058
* 1 17
= 70 2060
spec 66 5 393
spec 2061 1 2062
refl 2056
law 2064
subst 2059 59 64 2063 2065
* 107 8
* 107 1
+ 143 2068
= 2067 2069
all 2070
spec 74 5 393
spec 2071 1 2072
spec 72 107 2073
subst 2055 2056 1959 2066 2074
refl 2005
law 2076
subst 2054 2003 1959 2075 2077
subst 2009 2010 1961 2052 2078
* 1955 1
+ 70 2022
= 2080 2081
* 130 1
+ 2068 59
= 2083 2084
all 2085
spec 80 5 393
spec 2086 208 2087
spec 2082 756 2088
subst 1958 2005 1961 2079 2089
subst 1958 1961 1948 2002 2090
* 1953 108
* 1955 1429
= 2093 2080
refl 2092
law 2095
subst 2094 108 756 1434 2096
* 1 1429
= 1950 2098
+ 345 1
+ 1 345
= 2100 2101
spec 15 208 393
spec 2102 5 2103
refl 1949
law 2105
subst 2099 1926 1953 2104 2106
subst 1952 2092 1954 2097 2107
subst 1952 1954 1948 2091 2108
subst 1951 1949 1948 2109 2106
+ 1944 1915
+ 64 2111
+ 1945 2112
+ 346 1921
+ 1962 2114
+ 1964 2115
= 2116 1
+ 1945 2111
+ 64 2118
+ 1964 2114
+ 1962 2120
= 2121 1972
= 2120 1
+ 1945 1915
+ 1944 2124
+ 1964 1921
+ 346 2126
= 2127 1974
+ 1964 1
+ 1 1964
= 2129 2130
spec 15 1945 393
spec 2131 1915 2132
refl 2125
law 2134
subst 2128 2124 1946 2133 2135
+ 1964 1974
+ 346 2129
= 2137 2138
* 208 587
+ 2140 8
+ 2140 1
+ 5 2142
= 2141 2143
all 2144
spec 34 1945 393
spec 2145 1944 2146
spec 2139 1915 2147
subst 2123 2125 1947 2136 2148
refl 2119
law 2150
subst 2122 2118 1947 2149 2151
+ 1964 1972
+ 1962 2129
= 2153 2154
spec 2145 64 2146
spec 2155 2111 2156
subst 2117 2119 1948 2152 2157
* 1926 1
+ 1915 2159
+ 1945 2160
+ 1964 1934
= 2162 2129
= 1934 1
+ 64 1944
+ 1915 2165
+ 1962 346
+ 1921 2167
= 2168 1
+ 1915 1944
+ 64 2170
+ 1921 346
+ 1962 2172
= 2173 1972
= 1976 2058
spec 15 1915 393
spec 2175 1944 2176
refl 2171
law 2178
subst 2174 2170 2111 2177 2179
+ 1921 1972
= 2181 1991
spec 1983 64 1984
spec 2182 1944 2183
subst 2169 2171 2112 2180 2184
= 1934 1976
= 1933 1
* 1953 1
* 1955 5
= 2189 1
+ 59 2014
+ 69 2016
= 2192 1
+ 64 2014
+ 1962 2016
= 2195 1972
refl 2194
law 2197
subst 2196 2014 1944 2032 2198
+ 1 2016
= 2192 2200
refl 2191
law 2202
subst 2201 59 64 2063 2203
subst 2193 2194 2165 2199 2204
spec 2082 1 2088
subst 2190 2191 2165 2205 2206
= 1933 64
refl 2159
law 2209
subst 2208 1926 1953 2104 2210
subst 2187 2188 2165 2207 2211
refl 2160
law 2213
subst 2186 2159 2165 2212 2214
subst 2164 2166 2112 2185 2215
refl 2161
law 2217
subst 2163 2160 2112 2216 2218
+ 1 1934
= 1935 2220
+ 1903 2160
refl 2222
law 2223
subst 2221 1903 1945 2026 2224
subst 1943 2161 2113 2219 2225
subst 1943 2113 1948 2158 2226
subst 1943 1948 1949 2110 2227
subst 1937 108 17 1942 2228
subst 1925 1926 122 1932 2229
mp 1919 1920 2230
intro 2231
mp 1914 393 2232
intro 2233
gen 2234
mp 111 393 2235
intro 2236
dne 2237
mp 1908 393 2238
intro 2239
gen 2240
mp 126 393 2241
intro 2242
dne 2243
intro 2244
intro 2245
gen 2246
gen 2247
gen 2248
gen 2249
mp 153 1902 2250
intro 2251
+ 208 107
+ 2253 1
= 2254 128
imp 2255 89
all 2256
imp 2257 89
+ 345 122
+ 2259 1
= 2260 2253
imp 2261 89
all 2262
imp 2263 89
+ 2253 8
= 2265 128
spec 2262 8 393
+ 2259 18
= 2268 756
+ 1927 1
= 2268 2270
= 2268 1
+ 107 208
+ 5 2273
+ 1 2274
+ 1926 108
+ 1927 1429
= 1 2277
= 2277 1
+ 1953 756
+ 1955 1956
= 2281 1
+ 1 2273
+ 5 2283
spec 1765 1 1766
spec 32 2273 2285
+ 208 756
+ 5 2287
+ 345 1956
+ 17 2289
= 2290 25
= 2289 1
+ 1 2253
+ 5 2259
= 2294 8
spec 2102 107 2103
refl 2293
law 2297
subst 2295 2253 2273 2296 2298
+ 345 8
+ 5 2100
= 2300 2301
+ 587 8
+ 587 1
+ 5 2304
= 2303 2305
all 2306
spec 34 208 393
spec 2307 1 2308
spec 2302 107 2309
subst 2292 2293 2283 2299 2310
refl 2288
law 2312
subst 2291 2287 2283 2311 2313
+ 1955 1
+ 17 2100
= 2315 2316
+ 130 1
= 2318 1762
all 2319
spec 23 5 393
spec 2320 208 2321
spec 2317 756 2322
subst 2282 2288 2284 2314 2323
subst 2282 2284 2275 2286 2324
+ 1953 108
+ 1955 1429
= 2327 2315
refl 2326
law 2329
subst 2328 108 756 1434 2330
+ 1 1429
= 2277 2332
refl 2276
law 2334
subst 2333 1926 1953 2104 2335
subst 2279 2326 2280 2331 2336
subst 2279 2280 2275 2325 2337
subst 2278 2276 2275 2338 2335
+ 2273 13
+ 122 345
+ 5 17
+ 2341 2342
= 2343 1
+ 1 1953
+ 107 2345
+ 5 1955
+ 122 2347
= 2348 1
+ 107 1953
+ 1 2350
+ 122 1955
+ 5 2352
= 2353 8
+ 122 25
+ 17 123
= 2355 2356
spec 1445 5 1446
spec 2357 208 2358
refl 2351
law 2360
subst 2354 2350 2274 2359 2361
+ 122 8
+ 5 123
= 2363 2364
spec 1445 1 1446
spec 2365 1953 2366
subst 2349 2351 2275 2362 2367
+ 208 13
+ 107 2369
+ 345 2342
+ 122 2371
= 2372 123
= 2371 1
+ 1 1926
+ 5 1927
= 2376 8
refl 2375
law 2378
subst 2377 1926 1953 2104 2379
spec 2302 5 2309
subst 2374 2375 2345 2380 2381
refl 2370
law 2383
subst 2373 2369 2345 2382 2384
+ 2341 1
+ 122 2100
= 2386 2387
+ 1926 1
= 2389 1441
all 2390
spec 23 107 393
spec 2391 208 2392
spec 2388 13 2393
subst 2344 2370 2346 2385 2394
subst 2344 2346 2275 2368 2395
+ 2273 8
+ 2341 18
= 2398 2386
refl 2397
law 2400
subst 2399 8 13 1724 2401
+ 1 18
= 2268 2403
refl 2265
law 2405
subst 2404 2253 2273 2296 2406
subst 2272 2397 2340 2402 2407
subst 2272 2340 2275 2396 2408
subst 2272 2275 2276 2339 2409
subst 2271 108 17 1942 2410
subst 2269 1926 122 1932 2411
mp 2266 2267 2412
intro 2413
mp 2264 393 2414
intro 2415
gen 2416
mp 111 393 2417
intro 2418
dne 2419
mp 2258 393 2420
intro 2421
gen 2422
mp 126 393 2423
intro 2424
dne 2425
intro 2426
intro 2427
gen 2428
gen 2429
gen 2430
gen 2431
mp 140 2252 2432
intro 2433
= 123 17
imp 2435 89
all 2436
imp 2437 89
= 1442 107
imp 2439 89
all 2440
imp 2441 89
= 2363 17
spec 2440 8 393
+ 208 18
= 2445 1
= 2445 13
= 1 122
+ 208 17
= 1 2449
refl 1429
law 2451
subst 2450 1429 107 393 2452
refl 107
law 2454
subst 2448 107 1429 2453 2455
+ 1 1956
+ 1429 1
+ 2449 5
= 1 2459
= 2459 1
+ 1956 1
+ 17 208
+ 2463 5
= 2464 1
+ 5 755
spec 32 122 2285
+ 17 1926
= 2468 25
= 1442 760
spec 15 122 393
spec 2470 1 2471
refl 2364
law 2473
subst 2469 123 755 2472 2474
+ 2463 1
+ 17 1442
= 2476 2477
spec 2320 122 2321
spec 2478 1 2479
subst 2465 2364 2466 2475 2480
subst 2465 2466 2457 2467 2481
= 2459 13
spec 2470 5 2471
refl 2458
law 2485
subst 2483 1429 1956 2484 2486
subst 2461 2462 2457 2482 2487
subst 2460 2458 2457 2488 2486
+ 122 13
+ 208 2342
= 2491 1
+ 5 2449
= 2493 8
refl 2332
law 2495
subst 2494 1429 1956 2484 2496
all 2302
spec 34 122 393
spec 2498 1 2499
spec 1444 5 2500
subst 2492 2332 2457 2497 2501
= 2445 1442
refl 2363
law 2504
subst 2503 8 13 1724 2505
subst 2446 2490 2457 2502 2506
subst 2446 2457 2458 2489 2507
subst 2447 1429 107 2456 2508
subst 2446 108 17 1942 2509
mp 2443 2444 2510
intro 2511
mp 2442 393 2512
intro 2513
gen 2514
mp 111 393 2515
intro 2516
dne 2517
mp 2438 393 2518
intro 2519
gen 2520
mp 111 393 2521
intro 2522
dne 2523
intro 2524
intro 2525
gen 2526
gen 2527
gen 2528
mp 121 2434 2529
intro 2530
= 1460 1
spec 101 0 393
= 1539 1
subst 2534 5 1 393 1710
mp 2532 2533 2535
intro 2536
intro 2537
gen 2538
gen 2539
mp 106 2531 2540
intro 2541
spec 95 1 393
spec 3 1 393
mp 3 2543 2544
intro 2545
gen 2546
mp 98 2542 2547
intro 2548
= 1458 1
spec 90 0 393
mp 2550 2551 1464
intro 2552
gen 2553
mp 93 2549 2554
intro 2555
* 69 171
* 5 171
* 17 2558
= 2557 2559
imp 84 2560
all 2561
* 59 0
* 1 0
* 5 2564
= 2563 2565
ind 84
* 69 0
= 2568 1
= 0 1
* 5 0
* 17 0
= 2572 70
= 1 2571
mul0 1
law 2575
refl 2564
law 2577
subst 2574 2564 0 2576 2578
refl 2571
law 2580
subst 2573 0 2564 2579 2581
= 1 2572
mul0 5
law 2584
subst 2583 2571 0 2585 2581
subst 2570 2571 2565 2582 2586
mul0 59
law 2588
subst 2569 0 2565 2587 2589
mp 2566 2567 2590
* 107 17
* 2592 6
= 2593 1
+ 82 69
* 2592 5
+ 2596 2592
= 2597 1
+ 83 69
* 107 69
+ 2600 2592
= 2601 1
+ 59 5
* 17 2603
+ 69 17
* 107 2605
= 2606 2068
* 17 6
= 1 2608
mulS 5 1
law 2610
refl 2558
law 2612
subst 2609 2558 2603 2611 2613
refl 2604
law 2615
subst 2607 2603 2558 2614 2616
= 1 2606
+ 69 1
* 107 2619
+ 2600 2068
= 2620 2621
* 122 8
* 122 5
+ 2624 1916
= 2623 2625
all 2626
spec 74 17 393
spec 2627 59 2628
spec 2622 5 2629
subst 2618 2604 2599 2630 2616
subst 2602 2604 2559 2617 2631
+ 1 2592
= 2597 2633
refl 2595
law 2635
subst 2634 82 83 393 2636
subst 2598 2599 2559 2632 2637
mulS 69 1
law 2639
subst 2594 2595 2559 2638 2640
intro 2641
gen 2642
mp 2562 2591 2643
gen 2644
gen 2645
mp 87 2556 2646
intro 2647
+ 107 17
* 2649 5
= 2650 1
* 1 18
* 5 2649
= 2653 1
+ 2060 64
+ 1915 1962
= 2656 1
+ 70 64
+ 143 1962
+ 143 1
= 2659 2660
spec 66 1 393
spec 65 5 2662
refl 2658
law 2664
subst 2661 64 59 2663 2665
+ 1 1962
= 2656 2667
spec 65 17 2662
refl 2655
law 2670
subst 2668 2060 70 2669 2671
subst 2657 2658 77 2666 2672
* 5 108
+ 1915 59
= 2674 2675
spec 74 1 393
spec 73 17 2677
spec 2676 5 2678
subst 2654 2655 77 2673 2679
* 2649 1
* 1 2649
= 2681 2682
spec 66 18 393
spec 2683 1 2684
subst 2651 2652 77 2680 2685
gen 2686
gen 2687
gen 2688
mp 81 2648 2689
intro 2690
* 17 1690
* 17 171
+ 69 2693
= 2692 2694
imp 72 2695
all 2696
* 5 1458
+ 59 2571
= 2698 2699
ind 72
* 17 1460
= 2702 1
= 69 1
+ 59 0
+ 69 0
= 2706 2619
refl 2705
law 2708
subst 2707 0 2571 2586 2709
= 1 2706
add0 59
law 2712
subst 2711 2705 59 2713 2709
subst 2704 2705 2699 2710 2714
= 2702 70
refl 2698
law 2717
subst 2716 1458 1 1464 2718
subst 2703 59 2699 2715 2719
mp 2700 2701 2720
* 107 1704
= 2722 1
* 17 9
s 18
* 107 2725
= 2726 1
+ 68 17
* 107 18
+ 2729 107
= 2730 1
+ 71 17
+ 2592 143
+ 2733 107
= 2734 1
+ 70 17
+ 69 2736
+ 143 107
+ 2592 2738
+ 2592 1
= 2739 2740
* 107 6
= 1 2742
mulS 17 1
law 2744
refl 2693
law 2746
subst 2743 2693 2736 2745 2747
refl 2737
law 2749
subst 2741 2736 2693 2748 2750
+ 2733 1
+ 2592 2660
= 2752 2753
* 122 107
+ 2755 5
+ 2756 1
+ 2755 8
= 2757 2758
all 2759
spec 23 69 393
spec 2760 70 2761
spec 2754 17 2762
subst 2735 2737 2694 2751 2763
= 2730 756
refl 2728
law 2766
subst 2765 68 71 393 2767
subst 2731 2732 2694 2764 2768
mulS 17 8
law 2770
subst 2727 2728 2694 2769 2771
= 2722 2068
addS 5 1
law 2774
refl 2692
law 2776
subst 2773 1690 9 2775 2777
subst 2723 2724 2694 2772 2778
intro 2779
gen 2780
mp 2697 2721 2781
gen 2782
gen 2783
mp 75 2691 2784
intro 2785
* 171 5
= 2558 2787
imp 65 2788
all 2789
= 2564 48
ind 65
= 2571 1
* 0 5
= 1 2794
spec 49 1 393
refl 48
law 2797
subst 2795 48 0 2796 2798
subst 2793 0 48 2799 2576
mp 2791 2792 2800
= 2608 1
= 2605 1
+ 64 5
* 6 17
= 1 2805
spec 62 1 393
spec 61 5 2807
refl 2787
law 2809
subst 2806 2787 2804 2808 2810
= 2605 42
refl 2603
law 2813
subst 2812 59 64 393 2814
subst 2803 2804 2787 2811 2815
subst 2802 2603 2787 2816 2611
intro 2817
gen 2818
mp 2790 2801 2819
gen 2820
mp 67 2786 2821
intro 2822
* 6 171
+ 2558 171
= 2824 2825
imp 61 2826
all 2827
* 171 0
+ 2564 0
= 2829 2830
ind 61
* 6 0
= 2833 1
+ 2571 0
= 1 2835
add0 2564
law 2837
refl 2830
law 2839
subst 2836 2830 2564 2838 2840
subst 2570 2564 2830 2841 2579
mul0 171
law 2843
subst 2834 0 2830 2842 2844
mp 2831 2832 2845
* 154 6
= 2847 1
+ 58 6
* 154 5
+ 2850 154
= 2851 1
+ 60 6
+ 69 5
+ 2854 154
= 2855 1
+ 60 5
s 2857
+ 2854 17
s 2859
= 2860 1
+ 2603 1
s 2862
+ 2605 5
s 2864
= 2865 1
+ 2603 171
+ 2605 6
= 2868 1692
refl 2867
law 2870
subst 2869 2603 2558 2614 2871
= 1 2868
addS 2603 1
law 2874
subst 2873 2867 2863 2875 2871
subst 2866 2867 2825 2872 2876
= 2860 171
+ 2854 1
+ 2619 5
= 2879 2880
+ 2592 5
+ 2882 1
+ 2740 5
= 2883 2884
all 2885
spec 29 59 393
spec 2886 1 2887
spec 2881 5 2888
refl 2858
law 2890
subst 2878 2857 2862 2889 2891
subst 2861 2863 2825 2877 2892
addS 60 5
law 2894
subst 2856 2858 2825 2893 2895
= 2851 1696
refl 2849
law 2898
subst 2897 58 60 393 2899
subst 2852 2853 2825 2896 2900
mulS 6 1
law 2902
subst 2848 2849 2825 2901 2903
intro 2904
gen 2905
mp 2828 2846 2906
gen 2907
mp 63 2823 2908
intro 2909
* 51 171
= 2911 171
imp 56 2912
all 2913
* 51 0
= 2915 0
ind 56
mul0 51
law 2918
mp 2916 2917 2919
* 51 6
= 2921 1
+ 55 51
+ 326 51
= 2924 1
+ 55 0
s 2926
+ 326 0
s 2928
= 2929 1
s 55
= 327 171
refl 2931
law 2933
subst 2932 55 1 393 2934
= 2929 171
add0 55
law 2937
refl 2927
law 2939
subst 2936 2926 55 2938 2940
subst 2930 2931 171 2935 2941
addS 55 0
law 2943
subst 2925 2927 171 2942 2944
mulS 51 1
law 2946
subst 2922 2923 171 2945 2947
intro 2948
gen 2949
mp 2914 2920 2950
mp 57 2910 2951
intro 2952
* 5 51
= 2954 1
+ 2564 1
+ 2571 5
= 2957 1
= 2957 13
refl 2956
law 2960
subst 2959 2564 0 2576 2961
subst 2958 2 1 2544 2962
mulS 1 0
law 2964
subst 2955 2956 1 2963 2965
gen 2966
mp 54 2953 2967
intro 2968
* 0 171
= 2970 0
imp 49 2971
all 2972
* 0 0
= 2974 0
ind 49
mul0 0
law 2977
mp 2975 2976 2978
* 0 6
= 2980 1
+ 48 0
+ 2794 0
= 2983 1
add0 48
law 2985
subst 2984 48 0 393 2986
mulS 0 1
law 2988
subst 2981 2982 0 2987 2989
intro 2990
gen 2991
mp 2973 2979 2992
mp 50 2969 2993
intro 2994
= 108 25
imp 2996 752
= 123 8
= 122 5
imp 2998 2999
all 3000
spec 40 17 393
spec 3001 5 3002
spec 2997 1 3003
= 130 1
= 1808 1
spec 14 5 1453
subst 3006 13 8 3007 393
subst 3005 42 8 3008 1851
mp 36 3004 3009
intro 3010
gen 3011
gen 3012
gen 3013
mp 47 2995 3014
intro 3015
+ 17 171
= 3017 1690
imp 3018 37
imp 38 3019
all 3020
= 1460 1458
imp 3022 99
ind 38
subst 2534 1458 1 1464 393
subst 576 1460 1 3025 1713
intro 3026
mp 3023 3024 3027
= 1803 9
inj 25 8
law 3030
+ 107 6
= 3032 1
subst 3033 1690 9 2775 393
= 1 3032
addS 17 1
law 3036
refl 3017
law 3038
subst 3035 3017 1803 3037 3039
subst 1806 3017 9 3034 3040
mp 3029 3031 3041
mp 36 393 3042
intro 3043
intro 3044
gen 3045
mp 3021 3028 3046
gen 3047
gen 3048
mp 41 3016 3049
intro 3050
+ 107 18
= 3052 1
+ 2649 5
= 3054 1
+ 2342 1
+ 17 107
+ 3057 1
+ 17 108
= 3058 3059
spec 2320 17 2321
spec 3060 1 3061
= 3054 13
spec 1819 5 1820
refl 19
law 3065
subst 3063 18 2342 3064 3066
subst 3055 3056 31 3062 3067
= 1 3054
+ 2649 1
+ 107 25
= 3070 3071
= 2458 2363
all 3073
spec 23 17 393
spec 3074 5 3075
spec 3072 1 3076
subst 3069 19 20 3077 3066
subst 3053 19 31 3068 3078
gen 3079
gen 3080
gen 3081
mp 35 3051 3082
intro 3083
+ 17 13
+ 130 17
= 1 3086
spec 3074 1 3075
spec 2319 5 3088
refl 26
law 3090
subst 3087 26 3085 3089 3091
= 3052 108
refl 20
law 3094
subst 3093 8 13 1724 3095
subst 3053 3085 26 3092 3096
subst 3055 20 26 3097 3077
gen 3098
gen 3099
gen 3100
mp 30 3084 3101
intro 3102
+ 18 171
+ 17 1690
= 3104 3105
imp 21 3106
all 3107
+ 8 0
+ 5 1458
= 3109 3110
ind 21
+ 18 0
= 3113 1
= 18 25
= 1 1460
refl 1458
law 3117
subst 3116 1458 1 1464 3118
refl 8
law 3120
subst 3115 1 1458 3119 3121
add0 8
law 3123
subst 3114 8 3110 3122 3124
mp 3111 3112 3125
+ 2649 6
= 3127 1
s 19
s 3054
= 3130 1
s 20
s 3052
= 3133 1
+ 17 9
+ 107 2725
= 3136 108
= 1 1704
subst 3138 1690 9 2775 1772
refl 3135
law 3140
subst 3137 9 1690 3139 3141
= 1 3136
addS 17 8
law 3144
subst 3143 3135 3132 3145 3141
subst 3134 3135 3105 3142 3146
= 3130 171
refl 3129
law 3149
subst 3148 19 20 393 3150
subst 3131 3132 3105 3147 3151
addS 18 1
law 3153
subst 3128 3129 3105 3152 3154
intro 3155
gen 3156
mp 3108 3126 3157
gen 3158
gen 3159
mp 24 3103 3160
intro 3161
+ 171 5
= 1690 3163
imp 14 3164
all 3165
= 1458 2
ind 14
+ 0 5
= 1 3169
refl 2
law 3171
subst 3170 2 1 2544 3172
subst 2532 1 2 3173 1464
mp 3167 3168 3174
= 2725 1
s 13
+ 6 17
= 1 3178
spec 11 1 393
spec 10 5 3180
refl 3163
law 3182
subst 3179 3163 3177 3181 3183
= 2725 171
refl 9
law 3186
subst 3185 8 13 393 3187
subst 3176 3177 3163 3184 3188
subst 1705 9 3163 3189 2775
intro 3190
gen 3191
mp 3166 3175 3192
gen 3193
mp 16 3162 3194
intro 3195
+ 6 171
s 1690
= 3197 3198
imp 10 3199
all 3200
+ 171 0
= 3202 1459
ind 10
+ 6 0
= 3205 1
subst 1654 1 1458 3119 1679
add0 171
law 3208
subst 3206 171 1459 3207 3209
mp 3203 3204 3210
+ 154 6
= 3212 1
s 7
s 1706
= 3215 1
s 9
s 2725
= 3218 171
refl 3217
law 3220
subst 3219 9 1690 3139 3221
= 3215 171
refl 3214
law 3224
subst 3223 7 9 393 3225
subst 3216 3217 3198 3222 3226
addS 6 1
law 3228
subst 3213 3214 3198 3227 3229
intro 3230
gen 3231
mp 3201 3211 3232
gen 3233
mp 12 3196 3234
intro 3235
+ 0 171
= 3237 171
imp 3 3238
all 3239
+ 0 0
= 3241 0
ind 3
add0 0
law 3244
mp 3242 3243 3245
+ 0 6
= 3247 1
s 2
s 3169
= 3250 171
refl 3249
law 3252
subst 3251 2 1 393 3253
addS 0 1
law 3255
subst 3248 3249 171 3254 3256
intro 3257
gen 3258
mp 3240 3246 3259
mp 4 3236 3260"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) :=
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
