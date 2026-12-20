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
  peanis_table% "v n5
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 10 3
imp 9 11
v n4
+ 13 1
= 14 4
imp 15 6
all 16
imp 17 6
imp 18 11
s 4
+ 20 1
= 21 0
imp 22 6
all 23
imp 24 6
= 21 13
imp 26 6
all 27
imp 28 6
v n1
s 30
= 31 13
* 4 30
s 33
= 21 34
imp 35 6
all 36
imp 37 6
* 1 34
+ 39 4
= 10 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
s 10
+ 48 1
v n6
= 49 50
imp 51 6
all 52
imp 53 6
+ 31 1
v n3
* 48 56
s 57
= 55 58
imp 59 6
all 60
imp 61 6
* 1 58
+ 63 30
= 13 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
v n11
* 30 72
s 73
+ 74 1
s 48
* 76 56
s 77
= 75 78
imp 79 6
all 80
imp 81 6
* 1 78
+ 83 73
= 13 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
imp 71 91
imp 54 92
all 93
all 94
s 56
+ 96 1
s 13
* 98 30
s 99
= 97 100
imp 101 6
all 102
imp 103 6
* 1 100
+ 105 56
= 10 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 95 114
imp 115 6
imp 116 6
imp 47 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 55 50
imp 126 6
all 127
imp 128 6
+ 50 1
v n7
* 30 131
= 130 132
imp 133 6
all 134
imp 135 6
imp 136 6
imp 129 137
imp 138 6
imp 139 6
imp 125 140
imp 141 6
imp 142 6
imp 32 143
imp 144 6
imp 145 6
all 146
imp 147 6
imp 148 6
all 149
imp 150 6
imp 29 151
imp 25 152
imp 153 6
imp 19 154
imp 155 6
imp 156 6
imp 12 157
imp 158 6
= 49 56
imp 160 6
all 161
imp 162 6
v n9
* 30 164
s 165
+ 166 1
= 167 78
imp 168 6
all 169
imp 170 6
+ 83 165
= 13 172
imp 173 6
all 174
imp 175 6
imp 176 6
imp 171 177
imp 178 6
imp 71 179
imp 54 180
all 181
all 182
imp 183 114
imp 184 6
imp 185 6
imp 47 186
imp 187 6
imp 188 6
all 189
imp 190 6
imp 191 6
all 192
imp 193 6
= 55 13
imp 195 6
all 196
imp 197 6
imp 194 198
imp 163 199
imp 159 200
all 201
all 202
all 203
all 204
all 205"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 51
+ 223 1
= 224 112
imp 225 89
all 226
imp 227 89
= 224 17
imp 229 89
all 230
imp 231 89
= 113 51
imp 233 89
all 234
imp 235 89
imp 236 191
= 25 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 6 17
* 51 5
s 244
= 224 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n6
= 169 259
imp 260 89
all 261
imp 262 89
* 168 112
s 264
= 7 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 5
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
v n9
* 5 279
s 280
+ 281 1
s 168
* 283 112
s 284
= 282 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 280
= 127 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 278 298
imp 263 299
all 300
all 301
s 112
+ 303 1
s 127
* 305 5
s 306
= 304 307
imp 308 89
all 309
imp 310 89
* 1 307
+ 312 112
= 17 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 311 318
imp 319 89
imp 320 89
imp 302 321
imp 322 89
imp 323 89
imp 258 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 329 89
all 330
imp 331 89
= 7 127
imp 333 89
all 334
imp 335 89
v n5
* 5 337
= 128 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
imp 345 89
imp 332 346
imp 347 89
imp 348 89
imp 243 349
imp 350 89
imp 351 89
all 352
imp 353 89
imp 354 89
all 355
imp 356 89
imp 232 357
imp 228 358
imp 359 89
imp 242 360
imp 361 89
imp 362 89
imp 237 363
imp 364 89
imp 365 357
imp 232 366
imp 228 367
all 368
all 369
all 370
+ 51 1
= 372 5
imp 373 89
all 374
imp 375 89
= 25 69
imp 377 89
all 378
imp 379 89
imp 376 380
all 381
all 382
= 70 5
imp 384 89
all 385
imp 386 89
imp 192 108
imp 387 388
all 389
all 390
= 169 0
imp 392 89
all 393
imp 394 89
s 338
+ 396 1
= 397 285
imp 398 89
all 399
imp 400 89
+ 290 338
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 401 407
imp 408 89
imp 278 409
imp 395 410
all 411
all 412
imp 258 89
imp 413 414
imp 415 89
imp 416 89
imp 258 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
all 425
= 372 6
imp 427 89
all 428
imp 429 89
all 430
= 372 17
imp 432 89
all 433
imp 434 89
= 372 69
imp 436 89
all 437
imp 438 89
imp 376 439
imp 435 440
all 441
all 442
* 112 1
= 444 17
imp 445 89
all 446
imp 447 89
= 444 69
imp 449 89
all 450
imp 451 89
imp 448 452
all 453
all 454
all 455
imp 173 108
all 457
all 458
= 8 112
imp 460 89
all 461
imp 462 89
= 59 17
imp 464 89
all 465
imp 466 89
imp 463 467
imp 376 468
all 469
imp 121 89
imp 470 471
imp 472 89
imp 473 89
imp 376 474
imp 475 89
imp 476 89
all 477
imp 478 89
all 479
all 480
= 7 303
imp 482 89
all 483
imp 484 89
* 303 1
+ 486 5
= 487 17
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
all 495
imp 496 89
all 497
all 498
* 265 1
+ 500 5
= 501 127
imp 502 89
all 503
imp 504 89
imp 505 89
imp 269 506
imp 507 89
imp 508 278
all 509
all 510
all 511
all 512
imp 278 89
all 514
imp 515 89
all 516
all 517
all 518
imp 376 197
all 520
* 5 5
* 5 522
s 523
= 58 524
imp 525 89
all 526
imp 527 89
imp 376 528
all 529
* 112 17
* 531 59
* 148 70
= 532 533
all 534
all 535
all 536
all 537
= 372 127
imp 539 89
all 540
imp 541 89
= 8 127
imp 543 89
all 544
imp 545 89
= 59 337
imp 547 89
all 548
imp 549 89
imp 546 550
imp 376 551
all 552
= 25 112
imp 554 89
all 555
imp 556 89
* 168 337
s 558
* 559 5
* 303 337
s 561
* 562 1
s 563
= 560 564
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 219 571
imp 557 572
imp 553 573
imp 542 574
all 575
all 576
all 577
all 578
s 70
* 5 580
+ 581 1
* 17 582
s 583
s 69
* 585 580
= 584 586
all 587
all 588
all 589
= 59 112
imp 591 89
all 592
imp 593 89
imp 204 594
imp 376 595
all 596
= 7 112
imp 598 89
all 599
imp 600 89
* 6 127
s 602
* 603 1
* 303 127
s 605
* 606 17
s 607
= 604 608
imp 609 89
all 610
imp 611 89
imp 601 612
all 613
imp 614 89
all 615
imp 616 89
imp 597 617
imp 435 618
all 619
all 620
s 486
+ 531 5
* 622 623
+ 17 624
* 1 623
+ 626 17
* 627 303
+ 628 5
= 625 629
all 630
all 631
all 632
all 633
= 169 606
imp 635 89
all 636
imp 637 89
* 1 606
+ 639 17
= 337 640
imp 641 89
all 642
imp 643 89
imp 644 89
imp 638 645
imp 646 89
* 606 1
= 648 5
imp 649 89
all 650
imp 651 89
+ 337 5
= 653 640
imp 654 89
all 655
imp 656 89
imp 657 89
imp 638 658
imp 659 89
imp 652 660
imp 647 661
all 662
all 663
all 664
all 665
all 666
= 372 112
imp 668 89
all 669
imp 670 89
= 59 127
imp 672 89
all 673
imp 674 89
imp 463 675
imp 376 676
all 677
= 5 640
imp 679 89
all 680
imp 681 89
imp 682 89
imp 638 683
imp 684 89
= 169 337
imp 686 89
all 687
imp 688 89
* 168 259
s 690
= 7 691
imp 692 89
all 693
imp 694 89
v n7
* 1 691
+ 697 5
= 696 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 695 703
imp 704 89
= 112 698
imp 706 89
all 707
imp 708 89
imp 709 89
imp 695 710
imp 711 89
imp 705 712
imp 689 713
all 714
all 715
imp 716 89
imp 685 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 463 722
imp 678 723
imp 671 724
all 725
all 726
all 727
all 728
imp 278 546
all 730
all 731
all 732
all 733
+ 305 1
s 337
= 735 736
imp 737 89
all 738
imp 739 89
+ 306 112
= 741 337
* 305 1
+ 743 17
= 744 337
imp 745 204
imp 742 746
imp 740 747
all 748
all 749
all 750
all 751
all 752
all 753
= 169 303
imp 755 89
all 756
imp 757 89
+ 486 17
= 759 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
= 487 127
imp 767 89
all 768
imp 769 89
imp 770 89
imp 485 771
imp 772 89
imp 773 104
imp 766 774
all 775
all 776
all 777
all 778
imp 278 508
all 780
all 781
all 782
all 783
= 7 606
imp 785 89
all 786
imp 787 89
+ 639 5
= 337 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 796 104
imp 647 797
all 798
all 799
all 800
all 801
all 802
= 128 5
imp 804 89
all 805
imp 806 89
* 168 127
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 112 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
imp 705 822
imp 689 823
all 824
all 825
imp 826 89
all 827
imp 828 89
imp 807 829
imp 470 830
imp 376 831
all 832
all 833
all 834
all 835
* 168 696
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n8
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 278
imp 263 853
all 854
all 855
imp 856 89
imp 320 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
all 865
all 866
all 867
all 868
* 168 843
s 870
= 7 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 5
= 279 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 705
imp 689 885
all 886
all 887
= 169 112
imp 889 89
all 890
imp 891 89
= 337 815
imp 893 89
all 894
imp 895 89
imp 896 89
imp 813 897
imp 898 89
imp 899 705
imp 892 900
imp 888 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
* 5 696
s 910
+ 911 1
= 912 285
imp 913 89
all 914
imp 915 89
+ 290 910
= 127 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 278 924
imp 263 925
all 926
all 927
imp 928 321
imp 929 89
imp 930 89
imp 258 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
s 259
= 169 940
imp 941 89
all 942
imp 943 89
imp 944 925
all 945
all 946
* 112 337
s 948
+ 949 1
s 305
* 951 5
s 952
= 950 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 948
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 947 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 939 978
all 979
all 980
all 981
imp 939 89
all 983
imp 984 89
all 985
all 986
* 5 259
s 988
+ 989 1
= 990 285
imp 991 89
all 992
imp 993 89
+ 290 988
= 127 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
imp 278 1002
imp 395 1003
all 1004
all 1005
= 304 245
imp 1007 89
all 1008
imp 1009 89
+ 250 112
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 1006 1019
imp 1020 89
imp 1021 89
imp 258 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 1 51
imp 1030 1031
all 1032
all 1033
= 304 953
imp 1035 89
all 1036
imp 1037 89
+ 958 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 947 1047
imp 1048 89
imp 1049 89
imp 258 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 169 696
imp 1059 89
all 1060
imp 1061 89
* 5 843
s 1063
+ 1064 1
= 1065 285
imp 1066 89
all 1067
imp 1068 89
+ 290 1063
= 127 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 278 1077
imp 1062 1078
all 1079
all 1080
* 736 5
s 1082
= 304 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1081 1097
imp 1098 89
imp 1099 89
imp 258 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
* 1 112
= 5 1109
imp 1110 89
imp 1108 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1058 1116
all 1117
all 1118
all 1119
= 735 1083
imp 1121 89
all 1122
imp 1123 89
+ 1088 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 89
imp 1081 1133
imp 1134 89
imp 1135 89
imp 258 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1108 104
imp 1144 1145
all 1146
all 1147
all 1148
all 1149
+ 843 259
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 299
all 1156
all 1157
* 337 112
s 1159
+ 1160 1
+ 259 127
s 1162
* 1163 5
s 1164
= 1161 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 1159
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1158 1179
imp 1180 89
imp 1181 89
imp 258 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 332 1190
all 1191
all 1192
imp 939 1193
all 1194
all 1195
all 1196
= 169 843
imp 1198 89
all 1199
imp 1200 89
imp 1201 299
all 1202
all 1203
* 940 5
s 1205
= 735 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
imp 258 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1062 299
all 1232
all 1233
imp 1234 1097
imp 1235 89
imp 1236 89
imp 258 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 387
imp 1231 1246
imp 132 1247
all 1248
all 1249
all 1250
all 1251
all 1252
imp 939 376
all 1254
all 1255
imp 376 1256
all 1257
= 372 337
imp 1259 89
all 1260
imp 1261 89
imp 1245 108
imp 1231 1263
imp 132 1264
imp 1262 1265
all 1266
all 1267
all 1268
all 1269
all 1270
imp 365 191
imp 241 1272
all 1273
all 1274
all 1275
imp 236 1272
all 1277
all 1278
all 1279
+ 337 1
= 1281 51
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
hyp
= 128 51
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
= 224 337
imp 1293 89
all 1294
imp 1295 89
= 6 127
v n11
* 5 1298
s 1299
+ 1300 1
= 1301 285
imp 1302 89
all 1303
imp 1304 89
+ 290 1299
= 127 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 278 1313
imp 263 1314
all 1315
all 1316
imp 1317 321
imp 1318 89
imp 1319 89
imp 258 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 7 259
imp 1329 89
all 1330
imp 1331 89
+ 259 1
= 1333 910
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 89
imp 1328 1341
imp 1342 89
imp 1343 89
imp 1297 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
= 17 0
imp 1285 1352
imp 1291 1352
= 224 127
imp 1355 89
all 1356
imp 1357 89
imp 1351 89
imp 1358 1359
imp 1296 1360
imp 1361 89
imp 1354 1362
imp 1363 89
imp 1364 89
imp 1353 1365
imp 1366 89
= 224 259
imp 1368 89
all 1369
imp 1370 89
= 1333 51
imp 1372 89
all 1373
imp 1374 89
imp 1375 191
imp 1285 191
v n12
* 5 1378
s 1379
+ 1380 1
= 1381 285
imp 1382 89
all 1383
imp 1384 89
+ 290 1379
= 127 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1385 1391
imp 1392 89
imp 278 1393
imp 263 1394
all 1395
all 1396
imp 1397 321
imp 1398 89
imp 1399 89
imp 258 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 7 696
imp 1409 89
all 1410
imp 1411 89
+ 696 1
= 1413 1063
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1412 1418
imp 1419 89
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 243 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1296 1432
imp 1371 1433
imp 1434 89
imp 1377 1435
imp 1436 89
imp 1437 89
imp 1376 1438
imp 1439 89
imp 1440 1432
imp 1296 1441
imp 1371 1442
= 224 696
imp 1444 89
all 1445
imp 1446 89
= 1413 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 191
v n13
* 5 1453
s 1454
+ 1455 1
= 1456 285
imp 1457 89
all 1458
imp 1459 89
+ 290 1454
= 127 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1460 1466
imp 1467 89
imp 278 1468
imp 263 1469
all 1470
all 1471
imp 1472 321
imp 1473 89
imp 1474 89
imp 258 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 128 280
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 336 1488
imp 1489 89
imp 1490 89
imp 1483 1491
imp 1492 89
imp 1493 89
imp 243 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 232 1502
imp 1447 1503
imp 1504 89
imp 242 1505
imp 1506 89
imp 1507 89
imp 1452 1508
imp 1509 89
imp 1510 1502
imp 232 1511
imp 1447 1512
all 1513
spec 370 127 1287
spec 1514 112 1515
spec 1443 17 1516
mp 1296 1517 1287
= 1281 5
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
= 7 337
imp 1524 89
all 1525
imp 1526 89
imp 1523 1527
spec 221 112 1287
spec 1528 51 1529
mp 1292 1530 1287
mp 1358 1518 1531
mp 1367 1532 1287
= 304 259
imp 1534 89
all 1535
imp 1536 89
= 304 6
imp 1538 89
all 1539
imp 1540 89
= 735 168
imp 1542 89
all 1543
imp 1544 89
= 735 5
imp 1546 89
all 1547
imp 1548 89
imp 186 1549
imp 1545 1550
+ 736 1
= 1552 17
imp 1553 89
all 1554
imp 1555 89
= 1552 5
imp 1557 89
all 1558
imp 1559 89
imp 108 1560
imp 1556 1561
all 1562
spec 125 168 1287
spec 1563 193 1564
spec 1551 337 1565
= 735 6
imp 1567 89
all 1568
imp 1569 89
imp 807 1570
spec 175 17 1287
spec 1571 1 1572
imp 1201 1314
all 1574
all 1575
= 1552 1206
imp 1577 89
all 1578
imp 1579 89
+ 1211 337
= 17 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1580 1586
imp 1587 89
imp 1588 89
imp 1576 1589
imp 1590 89
imp 1591 89
imp 258 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
= 128 17
imp 1601 89
all 1602
imp 1603 89
= 372 696
imp 1605 89
all 1606
imp 1607 89
= 372 843
imp 1609 89
all 1610
imp 1611 89
= 1281 112
imp 1613 89
all 1614
imp 1615 89
= 169 279
imp 1617 89
all 1618
imp 1619 89
imp 1620 1394
all 1621
all 1622
+ 940 1
s 696
* 1625 5
s 1626
= 1624 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 259
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
imp 1623 1641
imp 1642 89
imp 1643 89
imp 258 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1062 1394
all 1653
all 1654
imp 1655 1097
imp 1656 89
imp 1657 89
imp 258 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 807
imp 1652 1667
imp 1616 1668
imp 1612 1669
= 372 279
imp 1671 89
all 1672
imp 1673 89
= 1333 127
imp 1675 89
all 1676
imp 1677 89
v n10
= 169 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 1469
all 1684
all 1685
s 843
* 1687 5
s 1688
= 735 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 127
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1686 1703
imp 1704 89
imp 1705 89
imp 258 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1201 1469
all 1715
all 1716
= 304 1206
imp 1718 89
all 1719
imp 1720 89
+ 1211 112
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1721 1727
imp 1728 89
imp 1729 89
imp 1717 1730
imp 1731 89
imp 1732 89
imp 258 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 108
imp 1714 1742
imp 1678 1743
imp 1674 1744
all 1745
= 372 1679
imp 1747 89
all 1748
imp 1749 89
= 1413 112
imp 1751 89
all 1752
imp 1753 89
= 169 1298
imp 1755 89
all 1756
imp 1757 89
v n14
* 5 1759
s 1760
+ 1761 1
= 1762 285
imp 1763 89
all 1764
imp 1765 89
+ 290 1760
= 127 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
imp 278 1774
imp 1758 1775
all 1776
all 1777
s 279
* 1779 5
s 1780
= 735 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 127
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1794 89
imp 1778 1795
imp 1796 89
imp 1797 89
imp 258 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1062 1775
all 1807
all 1808
imp 1809 1097
imp 1810 89
imp 1811 89
imp 258 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 108
imp 1806 1821
imp 1754 1822
imp 1750 1823
all 1824
all 1825
= 372 1298
imp 1827 89
all 1828
imp 1829 89
v n15
* 5 1831
s 1832
+ 1833 1
= 1834 285
imp 1835 89
all 1836
imp 1837 89
+ 290 1832
= 127 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 278 1846
imp 1201 1847
all 1848
all 1849
imp 1850 1220
imp 1851 89
imp 1852 89
imp 258 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1062 1847
all 1862
all 1863
imp 1864 1097
imp 1865 89
imp 1866 89
imp 258 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 108
imp 1861 1876
imp 132 1877
imp 1830 1878
all 1879
all 1880
all 1881
spec 1270 259 1287
spec 1882 112 1883
spec 1826 5 1884
spec 1746 17 1885
spec 1670 1 1886
= 372 223
imp 1888 89
all 1889
imp 1890 89
= 224 5
imp 1892 89
all 1893
imp 1894 89
imp 1895 376
imp 1891 1896
imp 108 376
imp 435 1898
all 1899
spec 125 51 1287
spec 1900 223 1901
spec 1897 259 1902
spec 102 51 1287
mp 1891 1903 1904
mp 1447 1905 1287
mp 1608 1887 1906
= 1552 6
imp 1908 89
all 1909
imp 1910 89
imp 1911 1522
spec 458 112 1287
spec 1912 5 1913
= 1 168
refl 6
law 1916
subst 1915 6 127 1287 1917
subst 1560 127 6 1918 1287
mp 1545 1914 1919
mp 1604 1907 1920
mp 1600 1921 1287
mp 1328 1922 1287
mp 121 1573 1923
mp 1541 1566 1924
mp 1332 1925 1287
intro 1926
mp 1337 1287 1287
intro 1928
intro 1929
mp 1339 1287 1930
intro 1931
dne 1932
mp 1337 1927 1933
intro 1934
mp 1332 1287 1287
intro 1936
intro 1937
mp 1339 1287 1938
intro 1939
dne 1940
mp 1332 1935 1941
intro 1942
mp 1340 1287 1287
intro 1944
intro 1945
mp 1342 1287 1946
intro 1947
dne 1948
mp 1340 1943 1949
intro 1950
mp 1328 1287 1287
intro 1952
intro 1953
mp 1342 1287 1954
intro 1955
dne 1956
mp 1328 1951 1957
intro 1958
mp 1343 1287 1287
intro 1960
intro 1961
mp 1345 1287 1962
intro 1963
dne 1964
mp 1343 1959 1965
intro 1966
mp 1297 1287 1287
intro 1968
intro 1969
mp 1345 1287 1970
intro 1971
dne 1972
mp 1297 1967 1973
intro 1974
mp 1346 1975 1287
mp 1537 1287 1976
intro 1977
gen 1978
mp 1348 1287 1979
intro 1980
dne 1981
mp 689 1287 1982
intro 1983
gen 1984
mp 1351 1533 1985
intro 1986
dne 1987
intro 1988
= 1333 5
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1994 1332
spec 221 127 1287
spec 1995 51 1996
mp 1286 1997 1287
mp 1296 1989 1998
mp 336 1287 1999
intro 2000
= 169 17
imp 2002 89
all 2003
imp 2004 89
spec 181 5 1287
= 304 127
imp 2007 89
all 2008
imp 2009 89
= 304 5
imp 2011 89
all 2012
imp 2013 89
imp 807 2014
imp 2010 2015
= 735 17
imp 2017 89
all 2018
imp 2019 89
imp 108 1549
imp 2020 2021
all 2022
spec 125 6 1287
spec 2023 17 2024
spec 2016 5 2025
mp 892 2026 1287
= 1 112
imp 1440 191
imp 1285 2029
imp 1510 191
imp 241 2031
all 2032
spec 1275 127 1287
spec 2033 112 2034
spec 2030 17 2035
mp 1291 2036 1287
mp 1367 2037 1287
refl 17
law 2039
subst 2028 17 0 2038 2040
spec 97 5 1287
subst 463 0 17 2041 2042
mp 117 2027 2043
mp 2005 2006 2044
intro 2045
dne 2046
mp 336 1287 2047
intro 2048
mp 1292 2001 2049
intro 2050
dne 2051
mp 336 1287 2052
intro 2053
imp 1375 2029
imp 1451 2031
all 2056
spec 1279 127 1287
spec 2057 112 2058
spec 2055 17 2059
mp 1285 2060 1287
mp 1367 2061 1287
subst 2028 17 0 2062 2040
subst 463 0 17 2063 2042
mp 117 2027 2064
mp 2005 2006 2065
intro 2066
dne 2067
mp 336 1287 2068
intro 2069
mp 1286 2054 2070
intro 2071
dne 2072
intro 2073
intro 2074
intro 2075
gen 2076
gen 2077
gen 2078
gen 2079
gen 2080
intro 2081
mp 237 1287 1287
intro 2083
intro 2084
mp 364 1287 2085
intro 2086
dne 2087
mp 236 2088 1287
intro 2089
intro 2090
gen 2091
gen 2092
gen 2093
mp 1280 2082 2094
intro 2095
mp 362 1287 1287
intro 2097
intro 2098
mp 364 1287 2099
intro 2100
dne 2101
mp 242 1287 1287
intro 2103
intro 2104
mp 361 2102 2105
intro 2106
dne 2107
mp 241 2108 1287
intro 2109
intro 2110
gen 2111
gen 2112
gen 2113
mp 1276 2096 2114
intro 2115
= 444 5
imp 2117 89
all 2118
imp 2119 89
imp 192 121
imp 2120 2121
spec 390 5 1287
spec 2122 1 2123
= 1281 127
imp 2125 89
all 2126
imp 2127 89
* 5 1679
s 2129
+ 2130 1
= 2131 285
imp 2132 89
all 2133
imp 2134 89
+ 290 2129
= 127 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 278 2143
imp 1620 2144
all 2145
all 2146
= 1552 1627
imp 2148 89
all 2149
imp 2150 89
+ 1632 337
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 2158 89
imp 2159 89
imp 2147 2160
imp 2161 89
imp 2162 89
imp 258 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 1201 2144
all 2172
all 2173
imp 2174 1730
imp 2175 89
imp 2176 89
imp 258 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 2120
imp 2171 2186
imp 2128 2187
= 1333 337
imp 2189 89
all 2190
imp 2191 89
imp 1683 1314
all 2193
all 2194
imp 2195 1703
imp 2196 89
imp 2197 89
imp 258 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 1620 1314
all 2207
all 2208
= 304 1627
imp 2210 89
all 2211
imp 2212 89
+ 1632 112
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2213 2219
imp 2220 89
imp 2221 89
imp 2209 2222
imp 2223 89
imp 2224 89
imp 258 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 387
imp 2206 2234
imp 2192 2235
all 2236
imp 1758 1394
all 2238
all 2239
imp 2240 1795
imp 2241 89
imp 2242 89
imp 258 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 1666 387
imp 2251 2252
imp 1754 2253
all 2254
all 2255
imp 1717 1220
imp 2257 89
imp 2258 89
imp 258 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 1062 1469
all 2268
all 2269
imp 2270 1097
imp 2271 89
imp 2272 89
imp 258 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 387
imp 2267 2282
imp 132 2283
all 2284
all 2285
all 2286
spec 1252 127 1287
spec 2287 112 2288
spec 2256 17 2289
spec 2237 5 2290
spec 2188 1 2291
mp 132 2292 1287
mp 1231 2293 1287
mp 1245 2294 1287
mp 387 2124 2295
= 0 1
imp 2297 89
imp 376 2298
spec 189 0 1287
spec 2299 1 2300
imp 2185 376
imp 1328 376
all 2303
spec 1257 127 1287
mp 1262 2305 1287
spec 2304 17 2306
spec 2302 1 2307
mp 1245 2308 1287
mp 376 2301 2309
= 1 5
refl 1
law 2312
subst 2311 1 0 1287 2313
mp 2297 2310 2314
intro 2315
mp 192 2296 2316
intro 2317
intro 2318
intro 2319
intro 2320
gen 2321
gen 2322
gen 2323
gen 2324
gen 2325
mp 1271 2116 2326
intro 2327
imp 1058 376
all 2329
imp 1255 2330
all 2331
imp 1030 376
all 2333
ind 1255
imp 395 925
all 2336
all 2337
imp 2338 1019
imp 2339 89
imp 2340 89
imp 258 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 1031
spec 1033 5 1287
spec 2350 1 2351
mp 1030 2352 1287
subst 2311 1 51 2353 2313
spec 92 51 1287
subst 376 51 1 2354 2355
intro 2356
gen 2357
mp 2334 2335 2358
= 169 1625
imp 2360 89
all 2361
imp 2362 89
imp 2363 1078
all 2364
all 2365
s 736
* 2367 5
s 2368
= 304 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 112
= 17 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
imp 2382 89
imp 2366 2383
imp 2384 89
imp 2385 89
imp 258 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 1204 1730
imp 2395 89
imp 2396 89
imp 258 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
* 1 127
= 5 2406
imp 2407 89
imp 2405 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2394 2413
imp 944 299
all 2415
all 2416
imp 2417 1047
imp 2418 89
imp 2419 89
imp 258 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 1062 2144
all 2429
all 2430
imp 2431 1097
imp 2432 89
imp 2433 89
imp 258 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
* 1 337
= 5 2443
imp 2444 89
imp 2442 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2428 2450
all 2451
spec 1119 17 1287
spec 2452 5 2453
spec 2414 1 2454
mp 1058 2455 1287
= 1 17
mp 1110 1287 1287
intro 2458
intro 2459
mp 1112 1287 2460
intro 2461
dne 2462
refl 5
law 2464
subst 2457 5 1109 2463 2465
spec 442 1 1287
spec 441 112 2467
imp 2405 376
spec 2469 1 1287
mp 1108 1287 1287
intro 2471
intro 2472
mp 1112 1287 2473
intro 2474
dne 2475
mp 1108 2470 2476
mp 376 2468 2477
mp 542 2478 1287
subst 376 1109 5 2466 2479
mp 435 1287 2480
intro 2481
gen 2482
mp 1115 2456 2483
intro 2484
dne 2485
intro 2486
gen 2487
intro 2488
gen 2489
mp 2332 2359 2490
intro 2491
gen 2492
mp 1258 2328 2493
intro 2494
imp 1328 89
all 2496
imp 1408 89
all 2498
imp 2499 89
spec 986 337 1287
spec 2500 1 2501
* 127 1
= 2503 112
imp 2504 89
all 2505
imp 2506 89
* 337 1
= 2508 5
imp 2509 89
all 2510
imp 2511 89
imp 2209 2160
imp 2513 89
imp 2514 89
imp 258 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 259 112
s 2524
+ 2525 1
= 2526 1627
imp 2527 89
all 2528
imp 2529 89
+ 1632 2524
= 17 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2530 2536
imp 2537 89
imp 2538 89
imp 2209 2539
imp 2540 89
imp 2541 89
imp 258 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 1683 1394
all 2551
all 2552
* 696 127
s 2554
+ 2555 1
= 2556 1689
imp 2557 89
all 2558
imp 2559 89
+ 1694 2554
= 17 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2560 2566
imp 2567 89
imp 2568 89
imp 2553 2569
imp 2570 89
imp 2571 89
imp 258 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
= 304 1689
imp 2581 89
all 2582
imp 2583 89
+ 1694 112
= 17 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2584 2590
imp 2591 89
imp 2592 89
imp 2553 2593
imp 2594 89
imp 2595 89
imp 258 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
* 127 5
= 2605 1
imp 2604 2606
imp 2580 2607
imp 1758 1469
all 2609
all 2610
imp 2611 1795
imp 2612 89
imp 2613 89
imp 258 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
= 304 1781
imp 2623 89
all 2624
imp 2625 89
+ 1786 112
= 17 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2626 2632
imp 2633 89
imp 2634 89
imp 2611 2635
imp 2636 89
imp 2637 89
imp 258 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 104
imp 2622 2647
all 2648
imp 1809 1133
imp 2650 89
imp 2651 89
imp 258 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 1820 104
imp 2660 2661
all 2662
all 2663
spec 1149 259 1287
spec 2664 127 2665
spec 2649 444 2666
spec 2608 17 2667
imp 689 1394
all 2669
all 2670
* 303 5
s 2672
= 2556 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 2554
= 17 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
imp 2686 89
imp 2671 2687
imp 2688 89
imp 2689 89
imp 258 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
+ 1298 696
= 169 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 1394
all 2704
all 2705
* 696 112
s 2707
+ 2708 1
+ 279 337
s 2710
* 2711 5
s 2712
= 2709 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 2707
= 17 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
imp 2726 89
imp 2706 2727
imp 2728 89
imp 2729 89
imp 258 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 1666 2738
+ 1378 259
= 169 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 1469
all 2745
all 2746
* 843 112
s 2748
+ 2749 1
+ 1679 127
s 2751
* 2752 5
s 2753
= 2750 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 2748
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
imp 2767 89
imp 2747 2768
imp 2769 89
imp 2770 89
imp 258 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 1483 2779
all 2780
= 1624 1689
imp 2782 89
all 2783
imp 2784 89
+ 1694 259
= 17 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2785 2791
imp 2792 89
imp 2793 89
imp 2195 2794
imp 2795 89
imp 2796 89
imp 258 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2240 2635
imp 2806 89
imp 2807 89
imp 258 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 263 1775
all 2817
all 2818
imp 2819 321
imp 2820 89
imp 2821 89
imp 258 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
+ 1453 259
= 169 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 1775
all 2836
all 2837
+ 1298 127
s 2839
* 2840 5
s 2841
= 1161 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 1159
= 17 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
imp 2855 89
imp 2838 2856
imp 2857 89
imp 2858 89
imp 258 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2830 2867
all 2868
all 2869
imp 2816 2870
imp 263 1847
all 2872
all 2873
imp 2874 321
imp 2875 89
imp 2876 89
imp 258 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 1155 1847
all 2886
all 2887
imp 2888 1179
imp 2889 89
imp 2890 89
imp 258 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2885 2899
all 2900
all 2901
imp 1483 2902
all 2903
spec 1196 259 1287
spec 2904 337 2905
spec 2871 112 2906
mp 2805 2907 1287
spec 2781 5 2908
spec 2739 1 2909
mp 1328 2910 1287
subst 2698 653 127 1287 2911
mp 2550 2668 2912
mp 2523 2913 1287
= 444 444
= 2503 2605
imp 2916 89
spec 2917 1 1287
refl 444
law 2919
mp 2915 2918 2920
intro 2921
subst 2512 444 17 2914 2922
mp 2507 1287 2923
intro 2924
gen 2925
mp 2497 2502 2926
intro 2927
dne 2928
mp 448 1287 2929
intro 2930
gen 2931
mp 131 1287 2932
intro 2933
dne 2934
intro 2935
intro 2936
intro 2937
gen 2938
gen 2939
gen 2940
gen 2941
gen 2942
mp 1253 2495 2943
intro 2944
+ 843 940
= 169 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 299
all 2951
all 2952
+ 259 305
s 2954
* 2955 5
s 2956
= 1161 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 1159
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
imp 2970 89
imp 2953 2971
imp 2972 89
imp 2973 89
imp 258 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2428 2982
all 2983
imp 1192 2984
all 2985
imp 395 1078
all 2987
all 2988
imp 2989 1019
imp 2990 89
imp 2991 89
imp 258 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
+ 696 0
= 169 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 1078
all 3006
all 3007
* 127 112
s 3009
+ 3010 1
+ 337 0
s 3012
* 3013 5
s 3014
= 3011 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 3009
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
imp 3028 89
imp 3008 3029
imp 3030 89
imp 3031 89
imp 258 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3000 3040
all 3041
ind 1192
+ 843 0
= 169 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 299
all 3049
all 3050
+ 259 0
s 3052
* 3053 5
s 3054
= 304 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 112
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
imp 3068 89
imp 3051 3069
imp 3070 89
imp 3071 89
imp 258 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
= 1 69
= 70 17
imp 395 299
all 3083
all 3084
imp 3085 1019
imp 3086 89
imp 3087 89
imp 258 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 1031
spec 1033 112 1287
spec 3097 1 3098
mp 3000 3099 1287
subst 2311 1 51 3100 2313
spec 53 5 1287
subst 3082 51 1 3101 3102
refl 59
law 3104
subst 3081 59 5 3103 3105
imp 689 299
all 3107
all 3108
= 1552 2673
imp 3110 89
all 3111
imp 3112 89
+ 2678 337
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3113 3119
imp 3120 89
imp 3121 89
imp 3109 3122
imp 3123 89
imp 3124 89
imp 258 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
+ 17 0
+ 112 0
= 1 3135
add0 17
law 3137
refl 3134
law 3139
subst 3136 3134 17 3138 3140
subst 3133 17 3134 3141 1287
subst 3080 5 59 3106 3142
intro 3143
gen 3144
mp 3042 3043 3145
imp 2363 2144
all 3147
all 3148
imp 3149 2383
imp 3150 89
imp 3151 89
imp 258 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 1576 1730
imp 3161 89
imp 3162 89
imp 258 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
* 1 259
= 5 3172
imp 3173 89
imp 3171 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3160 3179
imp 944 1314
all 3181
all 3182
imp 3183 1047
imp 3184 89
imp 3185 89
imp 258 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
* 1 696
= 5 3195
imp 3196 89
imp 1666 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3194 3202
all 3203
spec 1119 127 1287
spec 3204 5 3205
spec 3180 1 3206
mp 2428 3207 1287
+ 279 1625
= 169 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 2144
all 3214
all 3215
* 259 127
s 3217
+ 3218 1
+ 696 736
s 3220
* 3221 5
s 3222
= 3219 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 3217
= 17 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3236 89
imp 3216 3237
imp 3238 89
imp 3239 89
imp 258 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
+ 1679 1687
= 169 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 1314
all 3254
all 3255
s 2946
* 3257 5
s 3258
= 304 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 112
= 17 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3263 3270
imp 3271 89
imp 3272 89
imp 3256 3273
imp 3274 89
imp 3275 89
imp 258 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
* 444 337
* 2605 259
= 3286 1
* 112 2443
* 127 988
= 3289 2503
subst 2457 5 2443 1287 2465
refl 3288
law 3292
subst 3290 2443 5 3291 3293
* 1 948
= 1 3289
= 3289 1
* 1109 337
* 5 127
* 3299 1
* 5 2503
= 3300 3301
spec 86 1 1287
spec 85 112 3303
spec 3302 337 3304
= 3286 3172
= 2503 2406
spec 66 112 1287
spec 3307 1 3308
refl 3285
law 3310
subst 3306 444 1109 3309 3311
= 1 3286
* 2605 1
* 127 59
= 3314 3315
* 337 5
* 3317 1
* 337 59
= 3318 3319
all 3320
spec 86 112 1287
spec 3321 1 3322
spec 3316 337 3323
subst 3313 3285 3288 3324 3311
subst 3297 3285 3298 3312 3325
subst 3297 3298 3295 3305 3326
subst 3296 3288 3295 3327 3293
subst 3287 3298 3295 3305 3312
subst 3287 3295 3288 3328 3329
subst 3287 3288 148 3294 3330
imp 689 1314
all 3332
all 3333
* 2554 279
s 3335
+ 3336 1
= 3337 2673
imp 3338 89
all 3339
imp 3340 89
+ 2678 3335
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 3334 3350
imp 3351 89
imp 3352 89
imp 258 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
s 133
+ 127 168
+ 337 112
s 3364
= 3365 1
+ 17 127
+ 51 3367
+ 337 303
= 1 3369
= 3369 1
+ 51 17
+ 127 3372
+ 51 112
+ 337 3374
= 3375 1
+ 51 133
+ 51 3364
= 3378 372
+ 1 337
= 1281 3380
spec 15 127 1287
spec 3381 17 3382
refl 3377
law 3384
subst 3379 133 3367 3383 3385
+ 337 372
+ 51 1281
= 3387 3388
+ 259 8
+ 5 1333
= 3390 3391
all 3392
spec 34 127 1287
spec 3393 51 3394
spec 3389 17 3395
subst 3376 3377 3368 3386 3396
= 3369 1281
= 303 1
+ 17 51
+ 1 112
= 113 3401
spec 15 17 1287
spec 3402 51 3403
+ 112 51
= 1 3405
= 3405 1
s 3134
s 3135
= 3409 193
refl 3408
law 3411
subst 3410 3134 17 3138 3412
addS 17 0
law 3414
subst 3407 3408 168 3413 3415
refl 3400
law 3417
subst 3406 3400 168 3416 3418
subst 3399 3400 3372 3404 3419
refl 3363
law 3421
subst 3398 168 3372 3420 3422
subst 3371 3373 3368 3397 3423
subst 3370 3363 3368 3424 3422
+ 3367 51
+ 112 337
+ 3427 51
= 3428 1
+ 51 127
+ 17 3430
+ 112 372
+ 51 113
= 3432 3433
+ 127 8
+ 5 128
= 3435 3436
all 3437
spec 34 17 1287
spec 3438 51 3439
spec 3434 127 3440
+ 127 51
+ 17 3442
+ 337 51
+ 112 3444
= 3445 113
spec 3381 51 3382
refl 3443
law 3448
subst 3446 3442 3430 3447 3449
+ 3427 1
+ 112 1281
= 3451 3452
+ 127 5
+ 3454 1
= 3455 3435
all 3456
spec 23 17 1287
spec 3457 127 3458
spec 3453 51 3459
subst 3429 3443 3431 3450 3460
subst 3429 3431 3368 3441 3461
s 3367
= 1 3428
+ 3367 0
s 3465
+ 3427 0
s 3467
= 3468 193
add0 3367
law 3470
refl 3466
law 3472
subst 3469 3465 3367 3471 3473
addS 3367 0
law 3475
subst 3429 3466 3463 3474 3476
refl 3426
law 3478
subst 3464 3426 3463 3477 3479
= 3365 193
refl 3362
law 3482
subst 3481 133 3367 3383 3483
subst 3366 3463 3426 3480 3484
subst 3366 3426 3368 3462 3485
subst 3366 3368 3363 3425 3486
+ 279 696
= 169 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 2144
all 3493
all 3494
+ 696 337
s 3496
* 3497 5
s 3498
= 2526 3499
imp 3500 89
all 3501
imp 3502 89
* 1 3499
+ 3504 2524
= 17 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3503 3510
imp 3511 89
imp 3512 89
imp 3495 3513
imp 3514 89
imp 3515 89
imp 258 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
+ 1679 843
= 169 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 1314
all 3530
all 3531
s 1151
* 3533 5
s 3534
= 304 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 112
= 17 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
imp 3548 89
imp 3532 3549
imp 3550 89
imp 3551 89
imp 258 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
s 3525
= 169 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 1314
all 3566
all 3567
* 112 279
s 3569
+ 3570 1
s 3533
* 3572 5
s 3573
= 3571 3574
imp 3575 89
all 3576
imp 3577 89
* 1 3574
+ 3579 3569
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3578 3585
imp 3586 89
imp 3587 89
imp 3568 3588
imp 3589 89
imp 3590 89
imp 258 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3560 3599
imp 944 1394
all 3601
all 3602
* 112 1679
s 3604
+ 3605 1
= 3606 953
imp 3607 89
all 3608
imp 3609 89
+ 958 3604
= 17 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3610 3616
imp 3617 89
imp 3618 89
imp 3603 3619
imp 3620 89
imp 3621 89
imp 258 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 1408 3630
all 3631
spec 981 337 1287
spec 3632 133 3633
spec 3600 444 3634
= 2709 3535
imp 3636 89
all 3637
imp 3638 89
+ 3540 2707
= 17 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
imp 3647 89
imp 3532 3648
imp 3649 89
imp 3650 89
imp 258 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3171 3659
spec 3660 1 1287
mp 2442 3661 1287
mp 3524 3635 3662
subst 3361 3362 3363 3487 3663
subst 3284 3285 148 3331 3664
intro 3665
mp 2444 1287 1287
intro 3667
intro 3668
mp 2446 1287 3669
intro 3670
dne 3671
mp 2444 3666 3672
intro 3673
mp 2442 1287 1287
intro 3675
intro 3676
mp 2446 1287 3677
intro 3678
dne 3679
mp 2442 3674 3680
intro 3681
mp 2447 3682 1287
mp 3248 1287 3683
intro 3684
gen 3685
mp 2449 3208 3686
intro 3687
dne 3688
intro 3689
gen 3690
intro 3691
gen 3692
mp 2986 3146 3693
intro 3694
gen 3695
gen 3696
gen 3697
mp 1197 2945 3698
intro 3699
= 735 2369
imp 3701 89
all 3702
imp 3703 89
+ 2374 127
= 17 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3704 3710
imp 3711 89
imp 3712 89
imp 2366 3713
imp 3714 89
imp 3715 89
imp 258 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 2394 104
imp 3724 3725
all 3726
all 3727
imp 1148 3728
all 3729
= 735 245
imp 3731 89
all 3732
imp 3733 89
+ 250 127
= 17 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3734 3740
imp 3741 89
imp 3742 89
imp 2338 3743
imp 3744 89
imp 3745 89
imp 258 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 2349 104
imp 3754 3755
all 3756
all 3757
ind 1148
= 17 1
imp 3000 1031
spec 1033 17 1287
spec 3761 1 3762
mp 2349 3763 1287
subst 2311 1 51 3764 2313
spec 3761 5 3762
mp 3754 3766 1287
subst 3760 51 1 3765 3767
intro 3768
intro 3769
gen 3770
gen 3771
mp 3758 3759 3772
= 17 2406
imp 3774 89
imp 2405 3775
imp 3776 89
imp 3777 89
all 3778
= 169 1687
imp 3780 89
all 3781
imp 3782 89
imp 3783 299
all 3784
all 3785
s 940
* 3787 5
s 3788
= 304 3789
imp 3790 89
all 3791
imp 3792 89
* 1 3789
+ 3794 112
= 17 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3793 3800
imp 3801 89
imp 3802 89
imp 3786 3803
imp 3804 89
imp 3805 89
imp 258 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 2147 2222
imp 3815 89
imp 3816 89
imp 258 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 2445
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3814 3830
imp 944 2144
all 3832
all 3833
imp 3834 1047
imp 3835 89
imp 3836 89
imp 258 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 1062 1314
all 3846
all 3847
imp 3848 1097
imp 3849 89
imp 3850 89
imp 258 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 3174
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3845 3864
all 3865
spec 1119 112 1287
spec 3866 17 3867
spec 3831 5 3868
mp 3724 3869 1287
= 17 2443
imp 3871 89
imp 3825 3872
imp 3873 89
imp 3874 89
all 3875
= 735 3789
imp 3877 89
all 3878
imp 3879 89
+ 3794 127
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 3888 89
imp 3786 3889
imp 3890 89
imp 3891 89
imp 258 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
= 169 1779
imp 3901 89
all 3902
imp 3903 89
imp 3904 2144
all 3905
all 3906
s 1625
* 3908 5
s 3909
= 304 3910
imp 3911 89
all 3912
imp 3913 89
* 1 3910
+ 3915 112
= 17 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3914 3921
imp 3922 89
imp 3923 89
imp 3907 3924
imp 3925 89
imp 3926 89
imp 258 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 2195 2593
imp 3936 89
imp 3937 89
imp 258 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 3174
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3935 3951
spec 3204 112 3205
spec 3952 5 3953
mp 3900 3954 1287
= 112 17
= 127 1
* 17 259
= 3958 1
mp 3871 1287 1287
intro 3960
intro 3961
mp 3873 1287 3962
intro 3963
dne 3964
subst 2028 17 2443 3965 2040
= 3958 3172
= 735 1627
imp 3968 89
all 3969
imp 3970 89
+ 1632 127
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3971 3977
imp 3978 89
imp 3979 89
imp 2147 3980
imp 3981 89
imp 3982 89
imp 258 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
= 1552 1689
imp 3992 89
all 3993
imp 3994 89
+ 1694 337
= 17 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
imp 4003 89
imp 2195 4004
imp 4005 89
imp 4006 89
imp 258 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 3946 3760
imp 4015 4016
imp 2816 104
imp 2251 4018
all 4019
spec 4020 5 1287
spec 4017 1 4021
= 112 338
imp 4023 89
imp 3991 4024
mp 3991 1287 1287
intro 4026
intro 4027
mp 4025 1287 4028
intro 4029
dne 4030
mp 3991 4022 4031
mp 3825 1287 1287
intro 4033
intro 4034
mp 3873 1287 4035
intro 4036
dne 4037
mp 3825 4032 4038
refl 338
law 4040
subst 3967 5 1 4039 4041
subst 3959 2443 17 3966 4042
mp 4023 1287 1287
intro 4044
intro 4045
mp 4025 1287 4046
intro 4047
dne 4048
subst 3957 338 17 4043 4049
mp 3956 1287 4050
intro 4051
gen 4052
mp 3876 3955 4053
intro 4054
dne 4055
mp 37 1287 4056
intro 4057
gen 4058
mp 3779 3870 4059
intro 4060
dne 4061
intro 4062
intro 4063
gen 4064
gen 4065
intro 4066
gen 4067
mp 3730 3773 4068
gen 4069
mp 1150 3700 4070
intro 4071
imp 3779 89
= 112 2443
imp 4074 89
imp 3825 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
* 736 17
s 4081
= 7 4082
imp 4083 89
all 4084
imp 4085 89
* 1 4082
+ 4087 5
= 112 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4086 4093
imp 4094 89
imp 4095 89
all 4096
= 337 271
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 269 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
all 4107
spec 518 5 1287
spec 4108 1 4109
spec 516 112 4110
= 127 3172
imp 4112 89
imp 3946 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
spec 4116 1 1287
= 127 251
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 249 4124
imp 4125 89
= 259 271
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 269 4131
imp 4132 89
= 259 291
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 289 4138
imp 4139 89
imp 4133 4140
imp 1201 4141
all 4142
all 4143
= 169 1206
imp 4145 89
all 4146
imp 4147 89
+ 1211 17
= 127 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4148 4154
imp 4155 89
imp 4156 89
imp 4144 4157
imp 4158 89
imp 4159 89
imp 4126 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
spec 3823 17 1287
* 51 17
s 4167
= 224 4168
imp 4169 89
all 4170
imp 4171 89
* 1 4168
+ 4173 51
= 112 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4172 4179
imp 4180 89
* 283 127
s 4182
= 1065 4183
imp 4184 89
all 4185
imp 4186 89
* 1 4183
+ 4188 1063
= 337 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4187 4194
imp 4195 89
imp 899 4196
imp 1062 4197
all 4198
all 4199
imp 4200 4096
imp 4201 89
imp 4202 89
imp 4181 4203
imp 4204 89
spec 4163 5 1287
mp 4181 1287 1287
= 304 1687
imp 4208 89
all 4209
imp 4210 89
= 7 562
imp 4212 89
all 4213
imp 4214 89
* 1 562
+ 4216 5
= 259 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
s 303
* 4225 337
s 4226
= 282 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 280
= 259 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
imp 4224 4240
imp 4211 4241
* 283 259
s 4243
= 2131 4244
imp 4245 89
all 4246
imp 4247 89
* 1 4244
+ 4249 2129
= 696 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
imp 705 4257
imp 3904 4258
all 4259
spec 4260 5 1287
spec 4242 1 4261
= 1413 1625
imp 4263 89
all 4264
imp 4265 89
= 304 843
imp 4267 89
all 4268
imp 4269 89
+ 843 1
= 4271 5
imp 4272 89
all 4273
imp 4274 89
imp 4275 2014
imp 4270 4276
spec 2023 259 2024
spec 4277 940 4278
mp 1062 4279 1287
spec 102 259 1287
mp 4266 4280 4281
mp 2363 4262 4282
mp 899 4283 1287
intro 4284
intro 4285
gen 4286
gen 4287
mp 4200 1287 4288
mp 4095 4289 1287
intro 4290
mp 4202 4207 4291
intro 4292
mp 4205 4206 4293
intro 4294
mp 4165 4166 4295
intro 4296
mp 3825 1287 4297
* 2367 17
s 4299
= 990 4300
imp 4301 89
all 4302
imp 4303 89
* 1 4300
+ 4305 988
= 112 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4304 4311
imp 4312 89
= 735 4300
imp 4314 89
all 4315
imp 4316 89
+ 4305 127
= 112 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
* 3787 112
s 4326
= 1552 4327
imp 4328 89
all 4329
imp 4330 89
* 1 4327
+ 4332 337
= 127 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4331 4338
imp 4339 89
= 7 4327
imp 4341 89
all 4342
imp 4343 89
+ 4332 5
= 127 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 3957
imp 4340 4353
* 3908 127
s 4355
= 169 4356
imp 4357 89
all 4358
imp 4359 89
* 1 4356
+ 4361 17
= 337 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4360 4367
imp 4368 89
= 7 4356
imp 4370 89
all 4371
imp 4372 89
+ 4361 5
= 337 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4373 4379
imp 4380 89
imp 4381 104
imp 4369 4382
all 4383
= 169 562
imp 4385 89
all 4386
imp 4387 89
+ 4216 17
= 259 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4388 4394
imp 4395 89
imp 4224 104
imp 4396 4397
all 4398
all 4399
= 696 640
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 638 4405
imp 4406 89
= 696 789
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 788 4412
imp 4413 89
imp 4414 104
imp 4407 4415
all 4416
all 4417
all 4418
spec 802 17 1287
spec 4419 5 4420
spec 4400 305 4421
spec 4384 112 4422
spec 4354 2443 4423
mp 4325 4424 1287
= 1552 736
imp 4426 89
all 4427
imp 4428 89
= 1624 940
imp 4430 89
all 4431
imp 4432 89
* 940 112
s 4434
= 7 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 5
= 127 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
= 912 4327
imp 4449 89
all 4450
imp 4451 89
+ 4332 910
= 127 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4452 4458
imp 4459 89
imp 4448 4460
imp 4433 4461
imp 2363 4197
all 4463
spec 4464 127 1287
spec 4462 1 4465
spec 92 305 1287
mp 4429 4466 4467
mp 4095 4468 1287
mp 4313 4425 4469
mp 4074 4298 4470
intro 4471
mp 4077 4119 4472
intro 4473
mp 4118 1287 4474
intro 4475
gen 4476
mp 4097 4111 4477
intro 4478
dne 4479
intro 4480
mp 1046 1287 1287
intro 4482
intro 4483
mp 1048 1287 4484
intro 4485
dne 4486
mp 1046 4481 4487
intro 4488
mp 947 1287 1287
intro 4490
intro 4491
mp 1048 1287 4492
intro 4493
dne 4494
mp 947 4489 4495
intro 4496
mp 1049 1287 1287
intro 4498
intro 4499
mp 1051 1287 4500
intro 4501
dne 4502
mp 1049 4497 4503
intro 4504
mp 258 1287 1287
intro 4506
intro 4507
mp 1051 1287 4508
intro 4509
dne 4510
mp 258 4505 4511
intro 4512
mp 1052 4513 1287
mp 4080 1287 4514
intro 4515
gen 4516
mp 1054 1287 4517
intro 4518
dne 4519
mp 4073 1287 4520
intro 4521
gen 4522
mp 1057 1287 4523
intro 4524
dne 4525
intro 4526
gen 4527
gen 4528
gen 4529
mp 1120 4072 4530
intro 4531
= 5 51
= 17 51
= 735 4168
imp 4535 89
all 4536
imp 4537 89
+ 4173 127
= 112 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4538 4544
imp 4545 89
= 7 4168
imp 4547 89
all 4548
imp 4549 89
+ 4173 5
= 112 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4550 4556
imp 4557 89
= 112 1
imp 4558 4559
imp 4546 4560
* 51 112
s 4562
= 169 4563
imp 4564 89
all 4565
imp 4566 89
* 1 4563
+ 4568 17
= 127 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
= 7 4563
imp 4577 89
all 4578
imp 4579 89
+ 4568 5
= 127 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4580 4586
imp 4587 89
imp 4588 104
imp 4576 4589
all 4590
= 259 640
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 638 4596
imp 4597 89
= 259 789
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 788 4603
imp 4604 89
imp 4605 104
imp 4598 4606
all 4607
all 4608
all 4609
spec 802 5 1287
spec 4610 1 4611
spec 800 0 4612
spec 4591 17 4613
spec 4561 51 4614
mp 1018 4615 1287
mp 258 4616 1287
intro 4617
mp 1018 1287 1287
intro 4619
intro 4620
mp 1020 1287 4621
intro 4622
dne 4623
mp 1018 4618 4624
intro 4625
mp 1006 1287 1287
intro 4627
intro 4628
mp 1020 1287 4629
intro 4630
dne 4631
mp 1006 4626 4632
intro 4633
mp 1021 1287 1287
intro 4635
intro 4636
mp 1023 1287 4637
intro 4638
dne 4639
mp 1021 4634 4640
intro 4641
mp 1023 1287 4508
intro 4643
dne 4644
mp 258 4642 4645
intro 4646
mp 1024 4647 1287
mp 4534 1287 4648
intro 4649
gen 4650
mp 1026 1287 4651
intro 4652
dne 4653
mp 4533 1287 4654
intro 4655
gen 4656
mp 1029 1287 4657
intro 4658
dne 4659
intro 4660
gen 4661
gen 4662
mp 1034 4532 4663
intro 4664
imp 1058 89
all 4666
imp 4667 89
imp 985 4668
all 4669
imp 1030 89
all 4671
imp 4672 89
ind 985
spec 4671 51 1287
spec 425 1 1287
mp 425 4675 4676
intro 4677
mp 4673 4674 4678
imp 2394 89
all 4680
imp 4681 89
* 1 17
spec 4680 4683 1287
* 112 259
s 4685
+ 4686 1
= 4687 2369
imp 4688 89
all 4689
imp 4690 89
+ 2374 4685
= 17 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4691 4697
imp 4698 89
imp 4699 89
imp 2366 4700
imp 4701 89
imp 4702 89
imp 258 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 1108 4711
* 112 696
s 4713
+ 4714 1
= 4715 953
imp 4716 89
all 4717
imp 4718 89
+ 958 4713
= 17 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4719 4725
imp 4726 89
imp 4727 89
imp 2417 4728
imp 4729 89
imp 4730 89
imp 258 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 332 4739
all 4740
spec 981 17 1287
spec 4741 5 4742
spec 4712 1 4743
mp 939 4744 1287
mp 978 4684 4745
intro 4746
mp 4682 1287 4747
intro 4748
gen 4749
mp 984 1287 4750
intro 4751
dne 4752
intro 4753
gen 4754
mp 4670 4679 4755
gen 4756
mp 987 4665 4757
intro 4758
* 127 259
s 4760
+ 4761 1
= 4762 2369
imp 4763 89
all 4764
imp 4765 89
+ 2374 4760
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 89
imp 2366 4775
imp 4776 89
imp 4777 89
imp 258 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
* 337 696
s 4787
+ 4788 1
= 4789 3789
imp 4790 89
all 4791
imp 4792 89
+ 3794 4787
= 17 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 4801 89
imp 3786 4802
imp 4803 89
imp 4804 89
imp 258 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
= 7 559
imp 4814 89
all 4815
imp 4816 89
* 1 559
+ 4818 5
= 259 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4817 4824
imp 4825 89
imp 4826 278
imp 3783 4827
all 4828
all 4829
imp 4830 89
imp 4801 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 705 278
imp 3904 4839
all 4840
all 4841
imp 4842 89
imp 3923 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
* 17 127
= 279 845
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 842 4857
imp 4858 89
imp 4859 278
imp 263 4860
all 4861
all 4862
imp 4863 89
imp 320 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
all 4872
all 4873
spec 868 5 1287
spec 4874 1 4875
spec 866 303 4876
spec 4851 4852 4877
* 259 843
s 4879
+ 4880 1
= 4881 3910
imp 4882 89
all 4883
imp 4884 89
+ 3915 4879
= 17 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4885 4891
imp 4892 89
imp 4893 89
imp 3907 4894
imp 4895 89
imp 4896 89
imp 258 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
s 1679
= 169 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 1314
all 4911
all 4912
* 696 279
s 4914
+ 4915 1
s 1687
* 4917 5
s 4918
= 4916 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 4914
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
imp 4932 89
imp 4913 4933
imp 4934 89
imp 4935 89
imp 258 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
= 112 251
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 249 4949
imp 4950 89
= 337 2136
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 2135 4956
imp 4957 89
imp 4104 4958
imp 3904 4959
all 4960
all 4961
= 112 4886
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4885 4967
imp 4968 89
imp 4969 89
imp 4962 4970
imp 4971 89
imp 4972 89
imp 4951 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
spec 4942 5 1287
spec 4976 1 1287
= 224 4563
imp 4981 89
all 4982
imp 4983 89
+ 4568 51
= 127 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
= 372 940
imp 4993 89
all 4994
imp 4995 89
= 372 1625
imp 4997 89
all 4998
imp 4999 89
* 51 127
s 5001
= 7 5002
imp 5003 89
all 5004
imp 5005 89
* 1 5002
+ 5007 5
= 337 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5006 5013
imp 5014 89
imp 5015 4558
imp 5000 5016
spec 4829 0 1287
spec 5017 51 5018
spec 430 337 1287
mp 4996 5019 5020
mp 4992 5021 1287
mp 258 1287 5022
= 5 696
imp 5024 89
* 283 337
s 5026
= 282 5027
imp 5028 89
all 5029
imp 5030 89
* 1 5027
+ 5032 280
= 259 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5031 5038
imp 5039 89
+ 283 1
= 5041 1687
imp 5042 89
all 5043
imp 5044 89
+ 4225 1
= 5046 1779
imp 5047 89
all 5048
imp 5049 89
* 4225 259
s 5051
= 7 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 5
= 696 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
* 4225 127
s 5066
= 7 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 5
= 337 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
imp 5065 5080
imp 5050 5081
* 1 843
imp 852 4826
imp 4910 5084
all 5085
spec 5086 6 1287
spec 5082 5083 5087
= 5046 6
imp 5089 89
all 5090
imp 5091 89
imp 2014 5092
spec 175 6 1287
spec 5093 696 5094
mp 1201 5095 1287
mp 5045 5088 5096
= 304 279
imp 5098 89
all 5099
imp 5100 89
* 303 259
s 5102
= 7 5103
imp 5104 89
all 5105
imp 5106 89
* 1 5103
+ 5108 5
= 696 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5107 5114
imp 5115 89
= 2131 5052
imp 5117 89
all 5118
imp 5119 89
+ 5057 2129
= 696 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5120 5126
imp 5127 89
imp 5116 5128
imp 5101 5129
* 283 696
s 5131
= 1301 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 1299
= 843 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 852 5145
imp 1683 5146
all 5147
spec 5148 5 1287
spec 5130 1 5149
mp 1201 5150 1287
all 5086
s 1298
= 169 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 885
all 5158
all 5159
= 304 1779
imp 5161 89
all 5162
imp 5163 89
imp 796 5116
imp 5164 5165
imp 5160 5166
s 1378
= 169 5168
imp 5169 89
all 5170
imp 5171 89
* 168 279
s 5173
= 7 5174
imp 5175 89
all 5176
imp 5177 89
* 1 5174
+ 5179 5
= 1679 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5178 5185
imp 5186 89
imp 5187 852
imp 5172 5188
all 5189
all 5190
imp 4826 852
imp 4910 5192
imp 5191 5193
all 5194
* 168 1679
s 5196
= 7 5197
imp 5198 89
all 5199
imp 5200 89
* 1 5197
+ 5202 5
= 1298 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5201 5208
imp 5209 89
imp 5210 884
imp 689 5211
all 5212
all 5213
imp 705 884
imp 892 5215
imp 5214 5216
all 5217
all 5218
* 168 1298
s 5220
= 7 5221
imp 5222 89
all 5223
imp 5224 89
* 1 5221
+ 5226 5
= 1378 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
imp 5225 5232
imp 5233 89
= 1679 698
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 695 5239
imp 5240 89
imp 5234 5241
imp 689 5242
all 5243
all 5244
= 843 815
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 813 5250
imp 5251 89
imp 5252 5187
imp 892 5253
imp 5245 5254
all 5255
all 5256
all 5257
* 168 1378
s 5259
= 7 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 5
= 1453 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
imp 5273 705
imp 689 5274
all 5275
all 5276
imp 899 5210
imp 892 5278
imp 5277 5279
all 5280
all 5281
all 5282
all 5283
= 1759 877
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 875 5289
imp 5290 89
imp 5291 705
imp 689 5292
all 5293
all 5294
= 1378 698
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 695 5300
imp 5301 89
imp 899 5302
imp 892 5303
imp 5295 5304
all 5305
all 5306
all 5307
all 5308
all 5309
spec 908 337 1287
spec 5310 127 5311
spec 5284 112 5312
spec 5258 17 5313
spec 5219 1625 5314
spec 5195 5 5315
spec 5167 1 5316
mp 5152 5317 1287
mp 3783 5318 1287
mp 278 5319 1287
mp 4826 5151 5320
mp 5040 5097 5321
intro 5322
= 25 843
imp 5324 89
all 5325
imp 5326 89
imp 3760 89
imp 5328 2014
imp 121 5329
spec 210 5 1287
spec 5330 696 5331
imp 1541 121
spec 458 5 1287
spec 5333 696 5334
mp 3783 5335 1287
mp 5327 5332 5336
mp 5025 5337 1287
mp 1201 5323 5338
mp 298 1287 5339
intro 5340
* 17 1679
s 5342
+ 5343 1
s 6
* 5345 127
s 5346
= 5344 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 5342
= 337 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
subst 2457 5 696 1287 2465
s 1779
* 5362 127
s 5363
= 2131 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 2129
= 337 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
* 1687 112
s 5378
= 7 5379
imp 5380 89
all 5381
imp 5382 89
* 1 5379
+ 5384 5
= 127 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5383 5390
imp 5391 89
+ 1625 1
= 5393 5379
imp 5394 89
all 5395
imp 5396 89
+ 5384 696
= 127 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5397 5403
imp 5404 89
+ 1687 1
* 1779 127
s 5407
= 5406 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 843
= 337 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
= 7 5408
imp 5422 89
all 5423
imp 5424 89
+ 5413 5
= 337 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
= 696 1
imp 5433 5434
imp 5421 5435
* 4906 337
s 5437
= 169 5438
imp 5439 89
all 5440
imp 5441 89
* 1 5438
+ 5443 17
= 259 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 5442 5449
imp 5450 89
= 7 5438
imp 5452 89
all 5453
imp 5454 89
+ 5443 5
= 259 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
imp 5463 104
imp 5451 5464
all 5465
= 169 5103
imp 5467 89
all 5468
imp 5469 89
+ 5108 17
= 696 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5116 104
imp 5478 5479
all 5480
all 5481
= 843 640
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 638 5487
imp 5488 89
= 843 789
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 788 5494
imp 5495 89
imp 5496 104
imp 5489 5497
all 5498
all 5499
all 5500
spec 802 112 1287
spec 5501 17 5502
spec 5482 696 5503
spec 5466 259 5504
spec 5436 1 5505
* 1687 337
s 5507
= 5393 5508
imp 5509 89
all 5510
imp 5511 89
* 1 5508
+ 5513 696
= 259 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5512 5519
imp 5520 89
= 5406 1687
imp 5522 89
all 5523
imp 5524 89
+ 1779 1
= 5526 1779
imp 5527 89
all 5528
imp 5529 89
* 1779 259
s 5531
= 7 5532
imp 5533 89
all 5534
imp 5535 89
* 1 5532
+ 5537 5
= 696 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5536 5543
imp 5544 89
imp 5545 5433
imp 5530 5546
spec 5086 696 1287
spec 5547 259 5548
spec 92 1625 1287
mp 5525 5549 5550
mp 5521 5551 1287
mp 5405 5506 5552
= 169 603
imp 5554 89
all 5555
imp 5556 89
* 1 603
+ 5558 17
= 337 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
subst 5566 5 696 1287 1287
mp 5392 5553 5567
subst 5377 259 1 5568 1287
subst 5360 696 5 5361 5569
mp 298 1287 5570
intro 5571
mp 5025 5341 5572
intro 5573
dne 5574
intro 5575
intro 5576
gen 5577
gen 5578
mp 3786 1287 5579
mp 4801 5580 1287
intro 5581
mp 4804 5023 5582
intro 5583
mp 4807 4980 5584
intro 5585
mp 4978 4979 5586
intro 5587
intro 5588
mp 4830 1287 1287
intro 5590
intro 5591
mp 4832 1287 5592
intro 5593
dne 5594
mp 4830 5589 5595
intro 5596
mp 4801 1287 1287
intro 5598
intro 5599
mp 4832 1287 5600
intro 5601
dne 5602
mp 4801 5597 5603
intro 5604
mp 4833 5605 1287
mp 4944 1287 5606
intro 5607
gen 5608
mp 4835 1287 5609
intro 5610
dne 5611
mp 4905 1287 5612
intro 5613
gen 5614
mp 4838 4878 5615
intro 5616
dne 5617
intro 5618
mp 320 1287 1287
intro 5620
intro 5621
mp 929 1287 5622
intro 5623
dne 5624
mp 320 5619 5625
intro 5626
mp 928 1287 1287
intro 5628
intro 5629
mp 929 1287 5630
intro 5631
dne 5632
mp 928 5627 5633
intro 5634
mp 930 1287 1287
intro 5636
intro 5637
mp 932 1287 5638
intro 5639
dne 5640
mp 930 5635 5641
intro 5642
mp 932 1287 4508
intro 5644
dne 5645
mp 258 5643 5646
intro 5647
mp 933 5648 1287
mp 4813 1287 5649
intro 5650
gen 5651
mp 935 1287 5652
intro 5653
dne 5654
mp 4786 1287 5655
intro 5656
gen 5657
mp 938 1287 5658
intro 5659
dne 5660
intro 5661
gen 5662
gen 5663
gen 5664
mp 982 4759 5665
intro 5666
* 303 696
s 5668
= 7 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 5
= 843 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
imp 5682 89
all 5683
imp 884 89
all 5685
imp 5686 89
= 1679 271
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 269 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
all 5697
spec 518 259 1287
spec 5698 337 5699
spec 5687 5 5700
= 169 5669
imp 5702 89
all 5703
imp 5704 89
+ 5674 17
= 843 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 5705 5711
imp 5712 89
* 305 843
s 5714
= 7 5715
imp 5716 89
all 5717
imp 5718 89
* 1 5715
+ 5720 5
= 279 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5719 5726
imp 5727 89
* 305 259
s 5729
= 169 5730
imp 5731 89
all 5732
imp 5733 89
* 1 5730
+ 5735 17
= 696 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5734 5741
imp 5742 89
= 7 5730
imp 5744 89
all 5745
imp 5746 89
+ 5735 5
= 696 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5747 5753
imp 5754 89
imp 5755 104
imp 5743 5756
* 736 696
s 5758
= 169 5759
imp 5760 89
all 5761
imp 5762 89
* 1 5759
+ 5764 17
= 843 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5763 5770
imp 5771 89
= 7 5759
imp 5773 89
all 5774
imp 5775 89
+ 5764 5
= 843 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5776 5782
imp 5783 89
imp 5784 104
imp 5772 5785
all 5786
* 303 843
s 5788
= 169 5789
imp 5790 89
all 5791
imp 5792 89
* 1 5789
+ 5794 17
= 279 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5793 5800
imp 5801 89
= 7 5789
imp 5803 89
all 5804
imp 5805 89
+ 5794 5
= 279 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5806 5812
imp 5813 89
imp 5814 104
imp 5802 5815
all 5816
all 5817
= 1679 640
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 638 5823
imp 5824 89
= 1679 789
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 788 5830
imp 5831 89
imp 5832 104
imp 5825 5833
all 5834
all 5835
all 5836
spec 802 337 1287
spec 5837 127 5838
spec 5818 17 5839
spec 5787 1 5840
spec 5757 5 5841
= 735 337
imp 5843 89
all 5844
imp 5845 89
imp 5728 5755
imp 5846 5847
imp 263 5188
all 5849
spec 5850 17 1287
spec 5848 1 5851
mp 2010 5852 1287
mp 5682 5853 1287
mp 4224 5842 5854
mp 4396 5855 1287
subst 5728 1 5 5856 1287
mp 5713 1287 5857
intro 5858
gen 5859
mp 5684 5701 5860
intro 5861
dne 5862
intro 5863
intro 5864
intro 5865
gen 5866
gen 5867
gen 5868
gen 5869
gen 5870
gen 5871
gen 5872
mp 909 5667 5873
intro 5874
imp 546 467
imp 376 5876
all 5877
+ 337 17
+ 5879 1
= 5880 5
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
imp 5887 89
imp 376 5888
imp 5889 89
imp 5890 89
all 5891
+ 259 112
+ 5893 1
= 5894 5
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 470 5899
imp 5900 89
imp 5901 89
imp 376 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
spec 480 113 1287
spec 5907 5 5908
imp 884 278
imp 1062 5910
all 5911
all 5912
imp 5913 89
imp 1132 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 852 822
imp 263 5923
all 5924
all 5925
imp 5926 89
all 5927
= 8 337
imp 5929 89
all 5930
imp 5931 89
imp 5932 467
imp 376 5933
all 5934
imp 884 822
imp 1062 5936
all 5937
all 5938
imp 5939 89
all 5940
imp 5941 89
imp 1993 5942
imp 5935 5943
imp 376 5944
= 1413 5
imp 5946 89
all 5947
imp 5948 89
imp 5187 822
imp 689 5950
all 5951
all 5952
imp 5953 89
all 5954
imp 5955 89
imp 5949 5956
imp 470 5957
imp 376 5958
all 5959
= 1298 698
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 695 5965
imp 5966 89
imp 5967 822
imp 689 5968
all 5969
all 5970
imp 5971 89
all 5972
imp 5973 89
imp 4275 5974
imp 470 5975
imp 376 5976
all 5977
all 5978
spec 835 127 1287
spec 5979 112 5980
spec 5960 17 5981
spec 5945 1 5982
mp 376 5983 1287
mp 5878 5984 1287
= 1281 5879
imp 5986 89
all 5987
imp 5988 89
= 1333 5893
imp 5990 89
all 5991
imp 5992 89
imp 5898 1993
imp 5993 5994
= 1413 17
imp 5996 89
all 5997
imp 5998 89
imp 108 5949
imp 5999 6000
all 6001
spec 125 127 1287
spec 6002 3454 6003
spec 5995 1 6004
= 3454 3454
spec 5987 5 1287
refl 3454
law 6008
mp 6006 6007 6009
intro 6010
mp 5989 6005 6011
mp 5884 6012 1287
mp 1522 5985 6013
imp 5187 278
imp 1201 6015
all 6016
all 6017
imp 6018 89
imp 1588 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
* 736 112
s 6028
= 735 6029
imp 6030 89
all 6031
imp 6032 89
* 1 6029
+ 6034 127
= 5 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6033 6040
imp 6041 89
= 127 4819
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 4817 6047
imp 6048 89
= 112 4819
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 4817 6054
imp 6055 89
imp 6049 6056
imp 1062 6057
all 6058
all 6059
imp 6060 89
imp 6042 6061
imp 6062 89
imp 6063 89
all 6064
imp 5932 594
imp 376 6066
all 6067
= 8 259
imp 6069 89
all 6070
imp 6071 89
imp 6072 675
imp 376 6073
all 6074
* 940 127
s 6076
= 169 6077
imp 6078 89
all 6079
imp 6080 89
* 1 6077
+ 6082 17
= 5 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6081 6088
imp 6089 89
= 337 698
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 695 6095
imp 6096 89
imp 6097 712
imp 1201 6098
all 6099
all 6100
imp 6101 89
imp 6090 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 463 6107
imp 6075 6108
imp 671 6109
imp 463 550
imp 376 6111
all 6112
= 5 4389
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 4388 6118
imp 6119 89
= 259 845
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 842 6125
imp 6126 89
= 112 845
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 842 6132
imp 6133 89
imp 6127 6134
imp 689 6135
all 6136
all 6137
imp 6138 89
imp 6120 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 546 6144
imp 6113 6145
imp 542 6146
all 6147
spec 728 1 1287
spec 727 5 6149
spec 6148 112 6150
spec 6110 17 6151
mp 435 6152 1287
mp 6068 6153 1287
= 5894 17
imp 6155 89
all 6156
imp 6157 89
= 113 5893
imp 6159 89
all 6160
imp 6161 89
+ 696 127
= 128 6163
imp 6164 89
all 6165
imp 6166 89
+ 6163 1
= 6168 5
imp 6169 89
all 6170
imp 6171 89
imp 6172 807
imp 6167 6173
= 1281 17
imp 6175 89
all 6176
imp 6177 89
imp 108 1522
imp 6178 6179
all 6180
spec 125 17 1287
spec 6181 5879 6182
spec 6174 5 6183
+ 17 337
= 6185 5879
spec 6160 337 1287
spec 3402 337 3403
mp 6186 6187 6188
intro 6189
mp 6162 6184 6190
mp 6158 6191 1287
mp 117 6154 6192
imp 5210 278
imp 1620 6194
all 6195
all 6196
imp 6197 89
imp 1640 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
spec 6204 1 1287
imp 884 6056
imp 1062 6208
all 6209
all 6210
imp 6211 89
imp 6042 6212
imp 6213 89
spec 6022 17 1287
mp 6042 1287 1287
= 337 5109
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 5107 6221
imp 6222 89
= 127 5109
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 5107 6228
imp 6229 89
imp 6223 6230
imp 4270 6231
= 337 845
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 842 6237
imp 6238 89
imp 6127 6239
imp 1620 6240
all 6241
spec 6242 5 1287
spec 6232 1 6243
mp 1062 6244 1287
* 303 279
s 6246
= 7 6247
imp 6248 89
all 6249
imp 6250 89
* 1 6247
+ 6252 5
= 1679 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6251 6258
imp 6259 89
imp 6260 6223
imp 4270 6261
imp 5210 6127
imp 1620 6263
all 6264
spec 6265 5 1287
spec 6262 1 6266
mp 1062 6267 1287
mp 884 6268 1287
mp 6049 6245 6269
intro 6270
intro 6271
gen 6272
gen 6273
mp 6211 6216 6274
intro 6275
mp 6214 6215 6276
intro 6277
mp 6024 6207 6278
intro 6279
intro 6280
mp 6060 1287 1287
intro 6282
intro 6283
mp 6062 1287 6284
intro 6285
dne 6286
mp 6060 6281 6287
intro 6288
intro 6216
intro 6290
mp 6062 1287 6291
intro 6292
dne 6293
mp 6042 6289 6294
intro 6295
mp 6063 6296 1287
mp 6206 1287 6297
intro 6298
gen 6299
mp 6065 6193 6300
intro 6301
dne 6302
mp 6027 1287 6303
intro 6304
gen 6305
mp 5928 6014 6306
intro 6307
dne 6308
intro 6309
mp 5884 1287 1287
intro 6311
intro 6312
mp 5886 1287 6313
intro 6314
dne 6315
mp 5884 6310 6316
intro 6317
mp 5878 1287 1287
intro 6319
intro 6320
mp 5886 1287 6321
intro 6322
dne 6323
mp 5878 6318 6324
intro 6325
mp 5887 1287 1287
intro 6327
intro 6328
mp 5889 1287 6329
intro 6330
dne 6331
mp 5887 6326 6332
intro 6333
mp 376 1287 1287
intro 6335
intro 6336
mp 5889 1287 6337
intro 6338
dne 6339
mp 376 6334 6340
intro 6341
mp 5890 6342 1287
mp 5922 1287 6343
intro 6344
gen 6345
mp 5892 5909 6346
intro 6347
dne 6348
gen 6349
gen 6350
gen 6351
gen 6352
mp 869 5875 6353
intro 6354
= 169 127
imp 6356 89
all 6357
imp 6358 89
imp 852 6056
imp 6359 6360
all 6361
all 6362
imp 6363 89
all 6364
imp 6365 89
imp 463 6366
all 6367
= 25 17
imp 6369 89
all 6370
imp 6371 89
spec 6367 5 1287
spec 92 5 1287
mp 6372 6373 6374
intro 6375
= 169 305
imp 6377 89
all 6378
imp 6379 89
imp 6380 6360
all 6381
all 6382
imp 6383 89
all 6384
imp 6385 89
imp 601 6386
imp 6367 6387
all 6388
= 2 17
imp 6390 89
all 6391
imp 6392 89
imp 395 823
all 6394
all 6395
imp 6396 89
all 6397
imp 6398 89
imp 6393 6399
ind 6367
= 0 271
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 269 6406
imp 6407 89
imp 4826 6408
imp 395 6409
all 6410
all 6411
spec 6397 0 1287
= 304 0
imp 6414 89
all 6415
imp 6416 89
imp 97 2014
imp 6417 6418
spec 2023 0 2024
spec 6419 5 6420
mp 395 6421 1287
mp 6393 6422 2042
mp 2005 2006 6423
intro 6424
dne 6425
intro 6426
intro 6427
gen 6428
gen 6429
mp 6412 6413 6430
intro 6431
intro 6432
mp 6400 6401 6433
mp 463 1287 1287
= 169 736
imp 6436 89
all 6437
imp 6438 89
imp 884 712
imp 6439 6440
all 6441
all 6442
imp 6443 89
all 6444
imp 6445 89
imp 5116 89
all 6447
imp 852 89
all 6449
imp 6450 89
= 279 271
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 269 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
all 6461
spec 518 337 1287
spec 6462 127 6463
spec 6451 5 6464
imp 5187 6134
imp 944 6466
all 6467
all 6468
imp 6469 89
all 6470
imp 6471 89
* 305 337
s 6473
= 169 6474
imp 6475 89
all 6476
imp 6477 89
* 1 6474
+ 6479 17
= 5 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6478 6485
imp 6486 89
imp 6239 6134
imp 263 6488
all 6489
all 6490
imp 6491 89
imp 6487 6492
imp 6493 89
imp 6494 89
all 6495
= 59 259
imp 6497 89
all 6498
imp 6499 89
imp 5932 6500
imp 376 6501
all 6502
* 736 259
s 6504
= 169 6505
imp 6506 89
all 6507
imp 6508 89
* 1 6505
+ 6510 17
= 5 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6509 6516
imp 6517 89
= 259 877
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 875 6523
imp 6524 89
= 112 877
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 875 6530
imp 6531 89
imp 6525 6532
imp 1062 6533
all 6534
all 6535
imp 6536 89
imp 6518 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 5932 6542
imp 6503 6543
imp 1262 6544
= 372 259
imp 6546 89
all 6547
imp 6548 89
= 59 696
imp 6550 89
all 6551
imp 6552 89
imp 463 6553
imp 376 6554
all 6555
= 5 5706
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 5705 6561
imp 6562 89
= 696 5180
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 5178 6568
imp 6569 89
= 112 5180
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 5178 6575
imp 6576 89
imp 6570 6577
imp 689 6578
all 6579
all 6580
imp 6581 89
imp 6563 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6072 6587
imp 6556 6588
imp 6549 6589
all 6590
= 843 698
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 695 6596
imp 6597 89
imp 6598 712
imp 689 6599
all 6600
all 6601
imp 6602 89
imp 685 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 463 6608
imp 678 6609
imp 671 6610
all 6611
all 6612
spec 728 5 1287
spec 6613 112 6614
spec 6591 17 6615
spec 6545 1 6616
mp 542 6617 1287
= 8 696
imp 6619 89
all 6620
imp 6621 89
imp 6622 6500
imp 376 6623
spec 6624 1 1287
mp 376 6625 1287
= 128 259
imp 6627 89
all 6628
imp 6629 89
= 25 337
imp 6631 89
all 6632
imp 6633 89
imp 1522 108
imp 6634 6635
spec 125 1 1287
spec 124 112 6637
spec 6636 337 6638
mp 546 6639 1287
mp 6630 6640 1287
mp 6072 6626 6641
intro 6642
intro 6643
gen 6644
mp 553 6618 6645
= 1413 127
imp 6647 89
all 6648
imp 6649 89
imp 4275 108
imp 5327 6651
spec 124 259 6637
spec 6652 112 6653
* 305 696
s 6655
= 7 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 5
= 843 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
= 8 843
imp 6670 89
all 6671
imp 6672 89
imp 6669 6673
= 8 279
imp 6675 89
all 6676
imp 6677 89
imp 884 6678
all 6679
= 8 1679
imp 6681 89
all 6682
imp 6683 89
imp 5694 6684
all 6685
all 6686
spec 733 259 1287
spec 6687 337 6688
spec 6680 17 6689
spec 6674 1 6690
mp 5116 6691 1287
mp 6622 6654 6692
mp 6650 6693 1287
mp 546 6646 6694
imp 5210 6532
imp 2363 6696
all 6697
all 6698
imp 6699 89
all 6700
imp 6701 89
spec 6700 1 1287
= 5 337
imp 6704 89
= 304 696
imp 6706 89
all 6707
imp 6708 89
= 259 5807
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 5806 6714
imp 6715 89
= 127 5807
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 5806 6721
imp 6722 89
imp 6716 6723
imp 6709 6724
= 337 5180
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 5178 6730
imp 6731 89
imp 6570 6732
imp 1201 6733
all 6734
spec 6735 5 1287
spec 6725 1 6736
mp 263 6737 1287
* 303 1679
s 6739
= 7 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 5
= 1298 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
imp 6753 6716
imp 6709 6754
imp 5234 6570
imp 1201 6756
all 6757
spec 6758 5 1287
spec 6755 1 6759
mp 263 6760 1287
mp 5187 6761 1287
mp 6239 6738 6762
intro 6763
= 25 259
imp 6765 89
all 6766
imp 6767 89
spec 5330 337 5331
spec 5333 337 5334
mp 944 6770 1287
mp 6768 6769 6771
mp 6705 6772 1287
mp 263 6764 6773
mp 6134 1287 6774
intro 6775
* 6 843
s 6777
= 169 6778
imp 6779 89
all 6780
imp 6781 89
* 1 6778
+ 6783 17
= 127 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6782 6789
imp 6790 89
subst 2457 5 337 1287 2465
* 940 279
s 6793
= 7 6794
imp 6795 89
all 6796
imp 6797 89
* 1 6794
+ 6799 5
= 1679 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
* 1625 843
s 6808
= 7 6809
imp 6810 89
all 6811
imp 6812 89
* 1 6809
+ 6814 5
= 127 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6813 6820
imp 6821 89
= 735 6794
imp 6823 89
all 6824
imp 6825 89
+ 6799 127
= 1679 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6826 6832
imp 6833 89
* 1625 1679
s 6835
= 1552 6836
imp 6837 89
all 6838
imp 6839 89
* 1 6836
+ 6841 337
= 1298 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
= 7 6836
imp 6850 89
all 6851
imp 6852 89
+ 6841 5
= 1298 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6853 6859
imp 6860 89
imp 6861 3957
imp 6849 6862
* 1687 1298
s 6864
= 169 6865
imp 6866 89
all 6867
imp 6868 89
* 1 6865
+ 6870 17
= 1378 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6869 6876
imp 6877 89
= 7 6865
imp 6879 89
all 6880
imp 6881 89
+ 6870 5
= 1378 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6882 6888
imp 6889 89
imp 6890 104
imp 6878 6891
all 6892
* 303 1378
s 6894
= 169 6895
imp 6896 89
all 6897
imp 6898 89
* 1 6895
+ 6900 17
= 1453 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6899 6906
imp 6907 89
= 7 6895
imp 6909 89
all 6910
imp 6911 89
+ 6900 5
= 1453 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6912 6918
imp 6919 89
imp 6920 104
imp 6908 6921
all 6922
all 6923
= 1759 640
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 638 6929
imp 6930 89
= 1759 789
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 788 6936
imp 6937 89
imp 6938 104
imp 6931 6939
all 6940
all 6941
all 6942
spec 802 279 1287
spec 6943 843 6944
spec 6924 337 6945
spec 6893 112 6946
spec 6863 1 6947
mp 6834 6948 1287
mp 6807 6949 1287
subst 6822 112 1 6950 1287
intro 6951
* 6 1679
s 6953
= 169 6954
imp 6955 89
all 6956
imp 6957 89
* 1 6954
+ 6959 17
= 1298 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
= 1 259
refl 337
law 6969
subst 6968 337 5 6792 6970
subst 6967 5 337 6971 1287
mp 6807 6952 6972
subst 6791 337 5 6792 6973
mp 6134 1287 6974
intro 6975
mp 6705 6776 6976
intro 6977
dne 6978
intro 6979
intro 6980
gen 6981
gen 6982
mp 6469 6703 6983
intro 6984
intro 6985
mp 6491 1287 1287
intro 6987
intro 6988
mp 6493 1287 6989
intro 6990
dne 6991
mp 6491 6986 6992
intro 6993
mp 6487 1287 1287
intro 6995
intro 6996
mp 6493 1287 6997
intro 6998
dne 6999
mp 6487 6994 7000
intro 7001
mp 6494 7002 1287
mp 6702 1287 7003
intro 7004
gen 7005
mp 6496 6695 7006
intro 7007
dne 7008
mp 6472 1287 7009
intro 7010
gen 7011
mp 6448 6465 7012
intro 7013
dne 7014
mp 6446 1287 7015
intro 7016
gen 7017
mp 6365 6435 7018
intro 7019
dne 7020
intro 7021
= 25 168
imp 7023 89
all 7024
imp 7025 89
imp 186 108
imp 7026 7027
spec 124 193 6637
spec 7028 17 7029
spec 102 1 1287
mp 102 7030 7031
mp 601 7032 1287
mp 463 7022 7033
intro 7034
intro 7035
gen 7036
mp 6389 6434 7037
mp 6368 6376 7038
intro 7039
intro 7040
intro 7041
gen 7042
gen 7043
gen 7044
gen 7045
mp 836 6355 7046
intro 7047
+ 648 5
= 7049 337
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 788 7054
imp 7055 89
+ 648 17
= 7057 337
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 638 7062
imp 7063 89
= 304 6474
imp 7065 89
all 7066
imp 7067 89
* 6474 1
+ 7069 112
= 7070 259
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
= 7 6474
imp 7078 89
all 7079
imp 7080 89
+ 7069 5
= 7082 259
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7081 7087
imp 7088 89
imp 7089 3760
imp 7077 7090
* 6505 1
+ 7092 17
= 7093 696
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 6509 7098
imp 7099 89
= 7 6505
imp 7101 89
all 7102
imp 7103 89
+ 7092 5
= 7105 696
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7104 7110
imp 7111 89
imp 7112 104
imp 7100 7113
all 7114
= 759 843
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 758 7120
imp 7121 89
= 487 843
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 485 7127
imp 7128 89
imp 7129 104
imp 7122 7130
all 7131
all 7132
spec 778 127 1287
spec 7133 264 7134
spec 7115 5 7135
spec 7091 1 7136
+ 6479 5
= 259 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7081 7143
imp 7144 89
imp 7145 7089
* 691 1
+ 7147 5
= 7148 696
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 695 7153
imp 7154 89
imp 705 7155
all 7156
= 843 271
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 269 7162
imp 7163 89
= 501 843
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 269 7169
imp 7170 89
imp 7164 7171
all 7172
all 7173
spec 783 127 1287
spec 7174 112 7175
spec 7157 17 7176
spec 7146 5 7177
mp 647 7178 1287
mp 7064 7137 7179
spec 7146 1 7177
mp 796 7181 1287
mp 7056 7180 7182
intro 7183
intro 7184
gen 7185
gen 7186
gen 7187
gen 7188
gen 7189
mp 803 7048 7190
intro 7191
mp 269 1287 1287
intro 7193
intro 7194
mp 277 1287 7195
intro 7196
dne 7197
mp 269 1287 7198
mp 275 1287 1287
intro 7200
intro 7201
mp 277 1287 7202
intro 7203
dne 7204
spec 7059 1 1287
* 606 5
+ 7207 17
= 7208 1
= 1 337
refl 127
law 7211
subst 7210 127 271 1287 7212
= 7208 42
= 648 639
spec 66 265 1287
spec 7215 1 7216
refl 501
law 7218
subst 7214 500 270 7217 7219
subst 7209 271 127 7213 7220
mp 502 7206 7221
intro 7222
mp 7061 1287 7223
intro 7224
gen 7225
mp 274 7205 7226
intro 7227
dne 7228
mp 505 7199 7229
intro 7230
intro 7231
gen 7232
gen 7233
gen 7234
gen 7235
mp 784 7192 7236
intro 7237
imp 745 89
all 7239
+ 306 17
= 741 7241
+ 1 127
= 7243 3401
= 127 112
imp 7244 7245
= 3380 13
= 337 5
imp 7247 7248
all 7249
spec 46 112 1287
spec 7250 17 7251
spec 7246 306 7252
+ 4081 127
= 7254 1
= 259 1
* 736 1
+ 7257 112
+ 4081 112
= 7258 7259
imp 463 3760
imp 121 7261
spec 214 5 1287
spec 7262 1 7263
= 304 736
imp 7265 89
all 7266
imp 7267 89
= 735 940
imp 7269 89
all 7270
imp 7271 89
+ 1082 112
= 7273 259
+ 7257 127
= 7275 259
imp 7276 204
imp 7274 7277
imp 7272 7278
= 1552 1625
imp 7280 89
all 7281
imp 7282 89
+ 1205 127
= 7284 696
* 940 1
+ 7286 337
= 7287 696
imp 7288 204
imp 7285 7289
imp 7283 7290
all 7291
= 1624 1687
imp 7293 89
all 7294
imp 7295 89
+ 1626 337
= 7297 843
* 1625 1
+ 7299 17
= 7300 843
imp 7301 204
imp 7298 7302
imp 7296 7303
all 7304
all 7305
= 735 1779
imp 7307 89
all 7308
imp 7309 89
+ 1688 112
= 7311 279
* 1687 1
+ 7313 17
= 7314 279
imp 7315 204
imp 7312 7316
imp 7310 7317
all 7318
all 7319
all 7320
= 741 1679
= 744 1679
imp 7323 204
imp 7322 7324
imp 740 7325
all 7326
all 7327
all 7328
all 7329
spec 753 337 1287
spec 7330 127 7331
spec 7321 17 7332
spec 7306 112 7333
spec 7292 1 7334
spec 7279 5 7335
mp 7268 7336 1287
mp 745 7337 1287
mp 742 7338 1287
mp 108 7264 7339
= 1552 940
imp 7341 89
all 7342
imp 7343 89
= 7254 259
= 7258 259
imp 7346 463
imp 7345 7347
imp 7344 7348
= 1624 1625
imp 7350 89
all 7351
imp 7352 89
+ 1205 337
= 7354 696
+ 7286 127
= 7356 696
imp 7357 204
imp 7355 7358
imp 7353 7359
all 7360
= 5393 1687
imp 7362 89
all 7363
imp 7364 89
+ 1626 259
= 7366 843
imp 7367 7302
imp 7365 7368
all 7369
all 7370
spec 7321 112 7332
spec 7371 17 7372
spec 7361 5 7373
spec 7349 1 7374
mp 740 7375 1287
mp 742 7376 1287
mp 745 7377 1287
mp 204 7340 7378
subst 2457 5 1 7379 2465
subst 2311 1 5 7380 2313
refl 7241
law 7382
subst 7260 5 1 7381 7383
= 1 7273
refl 744
law 7386
subst 7385 744 337 1287 7387
subst 7256 744 7241 7384 7388
subst 7255 337 7241 7389 1287
mp 7242 7253 7390
mp 3956 1287 7391
intro 7392
gen 7393
mp 7240 1287 7394
intro 7395
dne 7396
mp 37 1287 7397
intro 7398
gen 7399
mp 762 1287 7400
intro 7401
dne 7402
intro 7403
mp 770 1287 1287
intro 7405
intro 7406
mp 772 1287 7407
intro 7408
dne 7409
mp 770 7404 7410
intro 7411
mp 485 1287 1287
intro 7413
intro 7414
mp 772 1287 7415
intro 7416
dne 7417
mp 485 7412 7418
intro 7419
mp 773 7420 1287
intro 7421
mp 763 1287 1287
intro 7423
intro 7424
mp 765 1287 7425
intro 7426
dne 7427
mp 763 7422 7428
intro 7429
mp 758 1287 1287
intro 7431
intro 7432
mp 765 1287 7433
intro 7434
dne 7435
mp 758 7430 7436
intro 7437
mp 766 7438 1287
intro 7439
intro 7440
gen 7441
gen 7442
gen 7443
gen 7444
mp 779 7238 7445
intro 7446
s 7254
+ 7448 1
= 7449 7254
imp 7450 89
all 7451
imp 7452 89
spec 181 741 1287
+ 7273 1
= 7455 7254
imp 7456 89
all 7457
imp 7458 89
= 7449 7273
imp 7460 89
all 7461
imp 7462 89
+ 4434 337
s 7464
+ 7465 1
* 940 17
+ 7467 127
= 7466 7468
imp 7469 89
all 7470
imp 7471 89
+ 7468 1
= 7473 5
imp 7474 89
all 7475
imp 7476 89
= 7466 5
imp 7478 89
all 7479
imp 7480 89
imp 7477 7481
imp 7472 7482
* 1625 127
+ 7484 259
s 7485
+ 7486 1
= 7487 17
imp 7488 89
all 7489
imp 7490 89
= 7487 5
imp 7492 89
all 7493
imp 7494 89
imp 108 7495
imp 7491 7496
all 7497
s 741
spec 125 7499 1287
spec 7498 744 7500
spec 7483 741 7501
+ 4081 736
+ 7503 1
= 7504 7273
imp 7505 89
all 7506
imp 7507 89
= 7449 7503
imp 7509 89
all 7510
imp 7511 89
+ 4434 940
= 7466 7513
imp 7514 89
all 7515
imp 7516 89
+ 7513 1
= 7518 5
imp 7519 89
all 7520
imp 7521 89
imp 7522 7481
imp 7517 7523
+ 306 305
spec 7498 7525 7500
spec 7524 744 7526
+ 4081 305
+ 7528 1
= 7529 7503
imp 7530 89
all 7531
imp 7532 89
= 7449 7528
imp 7534 89
all 7535
imp 7536 89
+ 4434 736
= 7466 7538
imp 7539 89
all 7540
imp 7541 89
+ 7538 1
= 7543 5
imp 7544 89
all 7545
imp 7546 89
imp 7547 7481
imp 7542 7548
+ 306 303
spec 7498 7550 7500
spec 7549 7525 7551
= 7499 7550
= 7448 1
imp 7554 7481
spec 110 7499 1287
spec 7555 7550 7556
= 1 7528
addS 306 112
law 7559
refl 7550
law 7561
subst 7558 7550 7499 7560 7562
mp 7553 7557 7563
mp 7537 7552 7564
+ 4081 1
= 7566 4081
imp 7567 89
all 7568
imp 7569 89
+ 4434 1
= 7571 4434
imp 7572 89
all 7573
imp 7574 89
+ 4434 5
= 7543 7576
imp 7577 89
all 7578
imp 7579 89
imp 1560 7580
imp 7575 7581
+ 7484 1
= 7583 7484
imp 7584 89
all 7585
imp 7586 89
+ 7484 17
+ 7588 1
+ 7484 5
= 7589 7590
imp 7591 89
all 7592
imp 7593 89
imp 108 7594
imp 7587 7595
all 7596
+ 5507 1
= 7598 112
imp 7599 89
all 7600
imp 7601 89
+ 5507 17
+ 7603 1
= 7604 135
imp 7605 89
all 7606
imp 7607 89
imp 108 7608
imp 7602 7609
all 7610
all 7611
spec 144 306 1287
spec 7612 306 7613
spec 7597 303 7614
spec 7582 305 7615
spec 92 306 1287
mp 7570 7616 7617
mp 740 7618 1287
mp 7533 7565 7619
mp 7512 7527 7620
+ 1082 1
= 7622 7273
imp 7623 89
all 7624
imp 7625 89
= 7504 1082
imp 7627 89
all 7628
imp 7629 89
= 7518 7467
imp 7631 89
all 7632
imp 7633 89
+ 7467 1
= 7635 5
imp 7636 89
all 7637
imp 7638 89
imp 7639 7522
imp 7634 7640
+ 7484 1625
+ 7642 1
= 7643 17
imp 7644 89
all 7645
imp 7646 89
= 7643 5
imp 7648 89
all 7649
imp 7650 89
imp 108 7651
imp 7647 7652
all 7653
spec 125 7525 1287
spec 7654 743 7655
spec 7641 744 7656
* 736 168
+ 7658 1
= 7659 1082
imp 7660 89
all 7661
imp 7662 89
= 7504 7658
imp 7664 89
all 7665
imp 7666 89
* 940 303
= 7518 7668
imp 7669 89
all 7670
imp 7671 89
+ 7668 1
= 7673 5
imp 7674 89
all 7675
imp 7676 89
imp 7677 7522
imp 7672 7678
* 305 6
spec 7654 7680 7655
spec 7679 743 7681
= 7525 7680
= 7503 1
imp 7684 7522
spec 110 7525 1287
spec 7685 7680 7686
= 1 7658
mulS 305 5
law 7689
refl 7680
law 7691
subst 7688 7680 7525 7690 7692
mp 7683 7687 7693
mp 7667 7682 7694
= 7673 1205
imp 7696 89
all 7697
imp 7698 89
imp 2014 7699
imp 4433 7700
= 5393 1625
imp 7702 89
all 7703
imp 7704 89
* 1625 17
+ 7706 1
= 7707 1626
imp 7708 89
all 7709
imp 7710 89
imp 108 7711
imp 7705 7712
all 7713
= 5406 112
imp 7715 89
all 7716
imp 7717 89
* 1687 17
+ 7719 1
= 7720 148
imp 7721 89
all 7722
imp 7723 89
imp 108 7724
imp 7718 7725
all 7726
all 7727
spec 157 305 1287
spec 7728 305 7729
spec 7714 6 7730
spec 7701 1 7731
mp 4429 7732 4467
mp 186 7733 1287
mp 7663 7695 7734
mp 7630 7657 7735
= 744 744
spec 7624 17 1287
mp 7737 7738 7387
intro 7739
mp 7626 7736 7740
mp 7508 7621 7741
mp 7463 7502 7742
= 744 741
= 7273 1
imp 7745 7477
spec 110 744 1287
spec 7746 741 7747
= 1 7254
refl 741
law 7750
subst 7749 741 337 1287 7751
subst 7745 337 741 7752 1287
mp 7744 7748 7753
mp 7459 7743 7754
mp 7453 7454 7755
intro 7756
imp 204 89
spec 221 1 1287
spec 220 5 7759
mp 7758 7760 1287
mp 186 7757 7761
intro 7762
dne 7763
intro 7764
intro 7765
intro 7766
gen 7767
gen 7768
gen 7769
gen 7770
gen 7771
gen 7772
mp 754 7447 7773
intro 7774
+ 5 270
= 7776 127
spec 6632 270 1287
* 5 606
+ 17 7779
= 7780 1
= 25 42
spec 15 5 1287
spec 7782 270 7783
subst 7781 271 127 7213 7784
mp 7777 7778 7785
intro 7786
mp 6634 1287 7787
intro 7788
gen 7789
mp 274 7205 7790
intro 7791
dne 7792
intro 7793
gen 7794
gen 7795
gen 7796
gen 7797
mp 734 7775 7798
intro 7799
* 6 337
s 7801
* 7802 1
* 6474 17
s 7804
= 7803 7805
imp 7806 89
all 7807
imp 7808 89
imp 336 7809
all 7810
imp 7811 89
all 7812
imp 204 550
imp 376 7814
all 7815
* 6 259
s 7817
* 7818 1
* 5103 17
s 7820
= 7819 7821
imp 7822 89
all 7823
imp 7824 89
imp 601 7825
all 7826
imp 7827 89
all 7828
imp 7829 89
imp 7816 7830
imp 542 7831
spec 620 17 1287
spec 7832 5 7833
mp 671 7834 1287
mp 678 7835 1287
+ 6479 112
= 5 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7068 7842
imp 7843 89
imp 852 6134
imp 263 7845
all 7846
all 7847
imp 7848 89
imp 7844 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
s 7207
* 605 337
+ 7856 17
* 7855 7857
+ 337 7858
= 7859 640
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 638 7864
imp 7865 89
* 6505 112
s 7867
* 6504 696
+ 7869 127
* 7868 7870
+ 696 7871
= 7872 698
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 695 7877
imp 7878 89
imp 705 7879
imp 689 7880
all 7881
all 7882
imp 7883 89
imp 7866 7884
imp 7885 89
s 500
* 264 127
+ 7888 5
* 7887 7889
+ 127 7890
spec 7852 7891 1287
= 25 605
imp 7893 89
all 7894
imp 7895 89
imp 121 1541
spec 175 5 1287
spec 7897 264 7898
= 128 605
imp 7900 89
all 7901
imp 7902 89
= 25 127
imp 7904 89
all 7905
imp 7906 89
= 113 337
imp 7908 89
all 7909
imp 7910 89
imp 1522 121
imp 7911 7912
imp 108 807
imp 1604 7914
all 7915
spec 125 5 1287
spec 7916 112 7917
spec 7913 264 7918
mp 7907 7919 1287
+ 5001 1
= 7921 605
imp 7922 89
all 7923
imp 7924 89
= 128 5001
imp 7926 89
all 7927
imp 7928 89
* 51 337
= 1281 7930
imp 7931 89
all 7932
imp 7933 89
+ 7930 1
= 7935 5
imp 7936 89
all 7937
imp 7938 89
imp 7939 1522
imp 7934 7940
= 1333 17
imp 7942 89
all 7943
imp 7944 89
imp 108 1993
imp 7945 7946
all 7947
spec 125 112 1287
spec 7948 4562 7949
spec 7941 264 7950
= 112 4562
imp 3957 1522
spec 110 112 1287
spec 7953 4562 7954
= 1 5001
spec 56 112 1287
refl 4562
law 7958
subst 7956 4562 112 7957 7959
mp 7952 7955 7960
mp 7929 7951 7961
= 128 127
imp 7963 89
all 7964
imp 7965 89
= 372 303
imp 7967 89
all 7968
imp 7969 89
= 372 305
imp 7971 89
all 7972
imp 7973 89
= 7935 306
imp 7975 89
all 7976
imp 7977 89
imp 1522 7978
imp 7974 7979
= 372 736
imp 7981 89
all 7982
imp 7983 89
+ 4167 1
= 7985 1082
imp 7986 89
all 7987
imp 7988 89
imp 108 7989
imp 7984 7990
all 7991
= 7985 148
imp 7993 89
all 7994
imp 7995 89
imp 108 7996
imp 671 7997
all 7998
all 7999
spec 157 51 1287
spec 8000 168 8001
spec 7992 112 8002
spec 7980 112 8003
spec 430 17 1287
mp 7970 8004 8005
spec 92 112 1287
mp 7966 8006 8007
mp 7925 7962 8008
mp 7903 7920 8009
mp 7896 7899 8010
mp 638 1287 8011
* 1 7889
+ 8013 127
* 8014 265
+ 8015 5
= 7891 8016
spec 7861 8014 1287
s 648
* 8019 7857
+ 337 8020
* 1 7857
+ 8022 337
* 8023 606
+ 8024 17
= 8021 8025
s 7069
* 6473 259
+ 8028 5
* 8027 8029
+ 259 8030
* 1 8029
+ 8032 259
* 8033 6474
+ 8034 5
= 8031 8035
all 8036
s 7092
* 6504 17
+ 8039 5
* 8038 8040
+ 17 8041
* 1 8040
+ 8043 17
* 8044 6505
+ 8045 5
= 8042 8046
all 8047
all 8048
spec 633 264 1287
spec 8049 127 8050
spec 8037 5 8051
spec 8026 1 8052
mp 8017 8018 8053
intro 8054
mp 7863 8012 8055
intro 8056
mp 7866 1287 8057
= 7147 7871
imp 8059 89
all 8060
imp 8061 89
* 5669 1
= 8063 5
imp 8064 89
all 8065
imp 8066 89
+ 843 5
= 8068 5706
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 5705 8073
imp 8074 89
imp 8067 8075
imp 5713 8076
+ 8028 112
* 7805 8078
= 169 5715
imp 8080 89
all 8081
imp 8082 89
+ 5720 17
= 279 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
* 5715 1
= 8092 5
imp 8093 89
all 8094
imp 8095 89
+ 279 5
= 8097 8084
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8083 8102
imp 8103 89
imp 8096 8104
imp 8091 8105
all 8106
= 169 6247
imp 8108 89
all 8109
imp 8110 89
+ 6252 17
= 1679 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 8111 8117
imp 8118 89
* 6247 1
= 8120 5
imp 8121 89
all 8122
imp 8123 89
+ 1679 5
= 8125 8112
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8111 8130
imp 8131 89
imp 8124 8132
imp 8119 8133
all 8134
all 8135
= 1298 640
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 638 8141
imp 8142 89
+ 1298 5
= 8144 640
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 638 8149
imp 8150 89
imp 652 8151
imp 8143 8152
all 8153
all 8154
all 8155
spec 666 259 1287
spec 8156 337 8157
spec 8136 5 8158
spec 8107 1 8159
spec 8077 8079 8160
mp 705 8161 1287
= 7147 7868
imp 8163 89
all 8164
imp 8165 89
* 940 696
s 8167
* 8168 127
s 8169
= 8063 8170
imp 8171 89
all 8172
imp 8173 89
* 8170 5
= 8063 8175
imp 8176 89
all 8177
imp 8178 89
imp 8174 8179
= 8092 17
imp 8181 89
all 8182
imp 8183 89
= 8092 69
imp 8185 89
all 8186
imp 8187 89
imp 8184 8188
all 8189
spec 455 7802 1287
spec 8190 7805 8191
spec 8180 8078 8192
* 6 696
s 8194
* 8195 1
= 8196 8170
imp 8197 89
all 8198
imp 8199 89
imp 1332 8200
spec 8201 5 1287
mp 689 8202 1287
mp 8166 8193 8203
mp 8062 8162 8204
intro 8205
intro 8206
gen 8207
gen 8208
mp 7883 8058 8209
intro 8210
mp 7886 7892 8211
intro 8212
mp 7854 1287 8213
intro 8214
gen 8215
mp 7813 7836 8216
intro 8217
dne 8218
intro 8219
intro 8220
intro 8221
gen 8222
gen 8223
gen 8224
gen 8225
mp 729 7800 8226
intro 8227
mp 638 1287 1287
intro 8229
intro 8230
mp 646 1287 8231
intro 8232
dne 8233
mp 638 1287 8234
mp 644 1287 1287
intro 8236
intro 8237
mp 646 1287 8238
intro 8239
dne 8240
+ 259 17
= 8242 7837
imp 8243 89
all 8244
imp 8245 89
= 7069 17
imp 8247 89
all 8248
+ 696 112
+ 6510 127
= 8250 8251
imp 8252 89
all 8253
imp 8254 89
* 8 6474
+ 8256 112
= 8242 8257
spec 8253 8 1287
* 18 6505
+ 8260 127
= 3401 8261
* 5 6474
+ 8263 112
= 1 696
refl 259
law 8266
subst 8265 259 8264 1287 8267
* 17 6505
+ 8269 127
+ 8270 1
= 8271 8261
* 6505 5
= 1 8273
refl 7069
law 8275
subst 8274 7069 17 1287 8276
subst 2028 17 7069 8277 2040
+ 8270 8273
= 8279 1
* 127 337
* 1 8281
* 5 8281
+ 338 112
+ 8283 8284
+ 5 8285
+ 2443 8286
+ 8282 8287
+ 1 8288
= 1 8261
= 8261 1
+ 8283 338
+ 5 8292
+ 2443 8293
+ 8282 8294
+ 1 8295
+ 8296 112
* 337 259
* 5 8298
* 17 8298
+ 8300 3958
+ 17 8301
+ 988 8302
+ 8299 8303
+ 5 8304
+ 8305 127
= 8306 1
+ 8295 112
+ 1 8308
+ 8304 127
+ 5 8310
= 8311 8
= 8310 1
+ 8294 112
+ 8282 8314
+ 8303 127
+ 8299 8316
+ 8299 1
= 8317 8318
= 8316 1
+ 8293 112
+ 2443 8321
+ 8302 127
+ 988 8323
+ 988 1
= 8324 8325
= 8323 1
+ 8292 112
+ 5 8328
+ 8301 127
+ 17 8330
= 8331 25
+ 8301 1
+ 3958 1
+ 8300 8334
= 8333 8335
* 259 696
* 112 8337
+ 8338 5
+ 8339 1
+ 8338 8
= 8340 8341
all 8342
spec 23 8283 1287
spec 8343 338 8344
spec 8336 112 8345
refl 8329
law 8347
subst 8332 8328 8285 8346 8348
+ 8302 1
+ 17 8333
= 8350 8351
+ 112 8
= 159 8353
all 8354
spec 23 5 1287
spec 8355 8292 8356
spec 8352 112 8357
subst 8327 8329 8286 8349 8358
refl 8322
law 8360
subst 8326 8321 8286 8359 8361
+ 8303 1
+ 988 8350
= 8363 8364
* 17 696
+ 8366 5
+ 8367 1
+ 8366 8
= 8368 8369
all 8370
spec 23 2443 1287
spec 8371 8293 8372
spec 8365 112 8373
subst 8320 8322 8287 8362 8374
refl 8315
law 8376
subst 8319 8314 8287 8375 8377
+ 8304 1
+ 8299 8363
= 8379 8380
* 17 8337
+ 8382 5
+ 8383 1
+ 8382 8
= 8384 8385
all 8386
spec 23 8282 1287
spec 8387 8294 8388
spec 8381 112 8389
subst 8313 8315 8288 8378 8390
refl 8309
law 8392
subst 8312 8308 8288 8391 8393
+ 8305 1
+ 5 8379
= 8395 8396
spec 23 1 1287
spec 22 8295 8398
spec 8397 112 8399
subst 8307 8309 8289 8394 8400
= 8261 7243
= 8260 1
+ 8281 337
+ 51 8404
* 13 8405
+ 5 17
+ 8298 259
+ 51 8408
* 8407 8409
= 8410 1
+ 8282 2443
+ 1 8412
+ 8413 8293
+ 8299 988
+ 5 8415
+ 8416 8302
= 8417 1
+ 8412 8293
+ 1 8419
+ 8415 8302
+ 5 8421
= 8422 8
+ 8415 1
+ 8299 8325
= 8424 8425
spec 8387 2443 8388
spec 8426 8293 8427
refl 8420
law 8429
subst 8423 8419 8295 8428 8430
+ 8416 1
+ 5 8424
= 8432 8433
spec 22 8412 8398
spec 8434 8293 8435
subst 8418 8420 8296 8431 8436
* 1 8405
* 5 8405
+ 8438 8439
* 5 8409
* 17 8409
+ 8441 8442
= 8443 1
+ 8413 8439
+ 8416 8442
= 8446 8432
= 8442 1
* 5 51
* 5 8404
+ 8449 8450
* 17 51
* 17 8408
+ 8452 8453
= 8454 1
+ 5 8450
+ 17 8453
= 8457 25
+ 8298 1
* 17 8459
+ 8300 70
= 8460 8461
* 112 8
+ 148 444
= 8463 8464
all 8465
spec 74 5 1287
spec 8466 8281 8467
spec 8462 337 8468
refl 8456
law 8470
subst 8458 8450 8292 8469 8471
+ 1 8453
= 8454 8473
refl 8451
law 8475
subst 8474 8449 5 3102 8476
subst 8455 8456 8293 8472 8477
* 17 372
+ 8452 70
= 8479 8480
spec 8466 51 8467
spec 8481 8404 8482
subst 8448 8451 8293 8478 8483
refl 8445
law 8485
subst 8447 8439 8293 8484 8486
+ 1 8442
= 8443 8488
= 8441 1
* 1 8404
+ 52 8491
* 5 8408
+ 8449 8493
= 8494 1
+ 1 8491
+ 5 8493
= 8497 8
* 5 8459
+ 8299 59
= 8499 8500
spec 74 1 1287
spec 73 8281 8502
spec 8501 337 8503
refl 8496
law 8505
subst 8498 8491 8412 8504 8506
+ 1 8493
= 8494 8508
spec 53 1 1287
refl 8492
law 8511
subst 8509 52 1 8510 8512
subst 8495 8496 8413 8507 8513
* 5 372
+ 8449 59
= 8515 8516
spec 73 51 8502
spec 8517 8404 8518
subst 8490 8492 8413 8514 8519
refl 8440
law 8521
subst 8489 8438 8413 8520 8522
subst 8444 8445 8414 8487 8523
* 8407 1
+ 59 70
= 8525 8526
spec 80 1 1287
spec 79 5 8528
spec 8527 8405 8529
subst 8411 8440 8414 8524 8530
subst 8411 8414 8296 8437 8531
* 13 6474
* 8407 6505
= 8534 8525
= 6505 1
+ 8404 51
+ 8408 51
= 8538 1
+ 51 337
+ 8281 8540
+ 8298 372
+ 51 8459
= 8542 8543
+ 8337 8
+ 8337 1
+ 5 8546
= 8545 8547
all 8548
spec 34 8281 1287
spec 8549 51 8550
spec 8544 337 8551
+ 8281 3444
+ 259 51
+ 8298 8554
= 8555 8459
+ 1 259
= 1333 8557
spec 15 337 1287
spec 8558 51 8559
refl 8553
law 8561
subst 8556 3444 8540 8560 8562
+ 8408 1
+ 8298 1333
= 8564 8565
+ 8337 5
+ 8567 1
= 8568 8545
all 8569
spec 23 8281 1287
spec 8570 337 8571
spec 8566 51 8572
subst 8539 8553 8541 8563 8573
subst 8539 8541 8405 8552 8574
s 8404
= 1 8538
+ 8404 0
s 8578
+ 8408 0
s 8580
= 8581 193
add0 8404
law 8583
refl 8579
law 8585
subst 8582 8578 8404 8584 8586
addS 8404 0
law 8588
subst 8539 8579 8576 8587 8589
refl 8537
law 8591
subst 8577 8537 8576 8590 8592
= 6505 193
= 6504 1
* 3430 337
* 8540 259
= 8597 1
+ 337 8281
spec 8558 8281 8559
+ 7930 8281
* 51 259
+ 8602 8298
+ 1 8298
= 8603 8604
spec 56 337 1287
refl 8601
law 8607
subst 8605 7930 337 8606 8608
* 8540 1
+ 55 2508
= 8610 8611
+ 51 5
* 8613 1
+ 55 59
= 8614 8615
all 8616
spec 80 51 1287
spec 8617 127 8618
spec 8612 337 8619
subst 8598 8601 8599 8609 8620
subst 8598 8599 8404 8600 8621
= 6504 3172
= 736 1
= 1 3444
= 3444 1
+ 127 0
s 8627
= 3013 193
add0 127
law 8630
refl 8628
law 8632
subst 8629 8627 127 8631 8633
addS 127 0
law 8635
subst 8626 8628 305 8634 8636
refl 3442
law 8638
subst 8625 3442 305 8637 8639
subst 8624 3442 3430 3447 8640
refl 6473
law 8642
subst 8623 305 3430 8641 8643
subst 8595 8596 8404 8622 8644
refl 6474
law 8646
subst 8594 6473 8404 8645 8647
subst 8536 8576 8537 8593 8648
subst 8536 8537 8405 8575 8649
refl 8533
law 8651
subst 8535 6474 8405 8650 8652
= 8260 6510
spec 7782 1 7783
refl 8256
law 8656
subst 8654 8 13 8655 8657
subst 8403 8533 8406 8653 8658
subst 8403 8406 8296 8532 8659
refl 8257
law 8661
subst 8402 8256 8296 8660 8662
subst 8291 8297 8289 8401 8663
subst 8290 8257 8289 8664 8662
+ 8286 8413
+ 3958 127
+ 8300 8667
+ 17 8668
+ 8669 8416
= 8670 1
+ 2443 8285
+ 8282 8672
+ 1 8673
+ 5 8674
+ 988 8668
+ 8299 8676
+ 5 8677
+ 17 8678
= 8679 1
+ 5 8673
+ 1 8681
+ 17 8677
+ 5 8683
= 8684 8
= 8683 1
+ 5 8672
+ 8282 8687
+ 17 8676
+ 8299 8689
= 8690 8318
+ 17 8325
+ 988 25
= 8692 8693
+ 5 113
= 8353 8695
all 8696
spec 34 5 1287
spec 8697 2443 8698
spec 8694 8285 8699
refl 8688
law 8701
subst 8691 8687 8287 8700 8702
+ 17 8318
+ 8299 25
= 8704 8705
spec 8697 8282 8698
spec 8706 8672 8707
subst 8686 8688 8288 8703 8708
refl 8682
law 8710
subst 8685 8681 8288 8709 8711
spec 8697 1 8698
spec 32 8673 8713
subst 8680 8682 8289 8712 8714
+ 8285 8413
+ 5 8716
+ 8668 8416
+ 17 8718
= 8719 25
= 8718 1
+ 2443 8284
+ 8282 8722
+ 1 8723
+ 8283 8724
+ 988 8667
+ 8299 8726
+ 5 8727
+ 8300 8728
= 8729 1
+ 8283 8723
+ 1 8731
+ 8300 8727
+ 5 8733
= 8734 8
= 8733 1
+ 8283 8722
+ 8282 8737
+ 8300 8726
+ 8299 8739
= 8740 8318
+ 8300 8325
+ 8300 1
+ 988 8743
= 8742 8744
+ 8338 1
+ 5 8746
= 8341 8747
all 8748
spec 34 8283 1287
spec 8749 2443 8750
spec 8745 8284 8751
refl 8738
law 8753
subst 8741 8737 8672 8752 8754
+ 8300 8318
+ 8299 8743
= 8756 8757
spec 8749 8282 8750
spec 8758 8722 8759
subst 8736 8738 8673 8755 8760
refl 8732
law 8762
subst 8735 8731 8673 8761 8763
+ 8300 8
+ 5 8743
= 8765 8766
spec 8749 1 8750
spec 8767 8723 8768
subst 8730 8732 8674 8764 8769
+ 8284 8413
+ 8283 8771
+ 8667 8416
+ 8300 8773
= 8774 8743
= 8773 1
+ 2443 112
+ 8282 8777
+ 1 8778
+ 338 8779
+ 988 127
+ 8299 8781
+ 5 8782
+ 3958 8783
= 8784 1
+ 338 8778
+ 1 8786
+ 3958 8782
+ 5 8788
= 8789 8
= 8788 1
+ 338 8777
+ 8282 8792
+ 3958 8781
+ 8299 8794
= 8795 8318
+ 3958 8325
+ 988 8334
= 8797 8798
+ 4713 8
+ 4713 1
+ 5 8801
= 8800 8802
all 8803
spec 34 338 1287
spec 8804 2443 8805
spec 8799 112 8806
refl 8793
law 8808
subst 8796 8792 8722 8807 8809
+ 3958 8318
+ 8299 8334
= 8811 8812
spec 8804 8282 8805
spec 8813 8777 8814
subst 8791 8793 8723 8810 8815
refl 8787
law 8817
subst 8790 8786 8723 8816 8818
+ 3958 8
+ 5 8334
= 8820 8821
spec 8804 1 8805
spec 8822 8778 8823
subst 8785 8787 8724 8819 8824
+ 112 8413
+ 338 8826
+ 127 8416
+ 3958 8828
= 8829 8334
= 8828 1
+ 112 8412
+ 1 8832
+ 127 8415
+ 5 8834
= 8835 8
= 8834 1
+ 112 2443
+ 8282 8838
+ 127 988
+ 8299 8840
= 8841 8318
= 128 7243
spec 15 112 1287
spec 8843 2443 8844
refl 8839
law 8846
subst 8842 8838 8777 8845 8847
+ 127 8318
+ 8299 128
= 8849 8850
+ 337 8
+ 5 1281
= 8852 8853
all 8854
spec 34 112 1287
spec 8855 8282 8856
spec 8851 2443 8857
subst 8837 8839 8778 8848 8858
refl 8833
law 8860
subst 8836 8832 8778 8859 8861
spec 8855 1 8856
spec 3437 8412 8863
subst 8831 8833 8779 8862 8864
refl 8827
law 8866
subst 8830 8826 8779 8865 8867
+ 8667 1
+ 3958 128
= 8869 8870
+ 4713 5
+ 8872 1
= 8873 8800
all 8874
spec 23 338 1287
spec 8875 112 8876
spec 8871 8413 8877
subst 8776 8827 8780 8868 8878
subst 8776 8780 8724 8825 8879
refl 8772
law 8881
subst 8775 8771 8724 8880 8882
+ 8668 1
+ 8300 8869
= 8884 8885
spec 8343 8284 8344
spec 8886 8413 8887
subst 8721 8772 8725 8883 8888
subst 8721 8725 8674 8770 8889
refl 8717
law 8891
subst 8720 8716 8674 8890 8892
+ 8669 1
+ 17 8884
= 8894 8895
spec 8355 8285 8356
spec 8896 8413 8897
subst 8671 8717 8675 8893 8898
subst 8671 8675 8289 8715 8899
+ 8286 7069
+ 8669 8273
= 8902 8894
= 8273 1
* 8405 1
* 8409 5
= 8906 1
* 8404 1
+ 55 8908
* 8408 5
+ 244 8910
= 8911 1
+ 1 8908
+ 5 8910
= 8914 8
= 8910 1
* 8281 1
+ 8917 2508
* 8298 5
* 259 5
+ 8919 8920
= 8921 1
+ 8282 2508
+ 8299 8920
= 8924 8318
* 259 1
= 8926 3172
spec 66 337 1287
spec 8927 1 8928
refl 8923
law 8930
subst 8925 2508 2443 8929 8931
+ 1 8920
= 8921 8933
= 8919 1
* 127 2443
* 337 988
= 8937 1
* 2406 337
* 338 1
* 5 2508
= 8940 8941
spec 85 127 3303
spec 8942 337 8943
* 2503 337
* 3317 259
= 8946 3172
= 2508 2443
spec 66 127 1287
spec 8948 1 8949
refl 8945
law 8951
subst 8947 2503 2406 8950 8952
= 1 8946
* 8920 1
* 259 59
= 8955 8956
all 8957
spec 86 127 1287
spec 8958 1 8959
spec 3320 337 8960
subst 8954 8945 8936 8961 8952
subst 8938 8945 8939 8953 8962
subst 8938 8939 8282 8944 8963
* 127 2508
* 337 8920
= 8966 2508
refl 8965
law 8968
subst 8967 2508 2443 8929 8969
* 8298 1
* 337 8926
= 8971 8972
spec 8958 337 8959
spec 8973 1 8974
subst 8935 8965 8936 8970 8975
subst 8935 8936 8282 8964 8976
refl 8918
law 8978
subst 8934 8917 8282 8977 8979
subst 8922 8923 8412 8932 8980
* 8408 1
+ 8971 8926
= 8982 8983
* 8567 1
* 8337 1
+ 8986 59
= 8985 8987
all 8988
spec 80 8281 1287
spec 8989 337 8990
spec 8984 1 8991
subst 8916 8918 8412 8981 8992
refl 8913
law 8994
subst 8915 8908 8412 8993 8995
+ 1 8910
= 8911 8997
spec 56 1 1287
refl 8909
law 9000
subst 8998 55 1 8999 9001
subst 8912 8913 8413 8996 9002
* 8409 1
+ 55 8982
= 9004 9005
spec 8617 8404 8618
spec 9006 1 9007
subst 8907 8909 8413 9003 9008
= 8273 64
subst 9010 6474 8405 8650 8276
subst 8904 8905 8413 9009 9011
refl 8901
law 9013
subst 8903 7069 8413 9012 9014
+ 1 8273
= 8279 9016
= 8270 1
= 8270 7243
= 8269 1
= 8269 70
refl 8263
law 9022
subst 9021 6474 8405 8650 9023
subst 9020 8439 8293 8484 9024
refl 8264
law 9026
subst 9019 8263 8293 9025 9027
subst 9018 8321 8286 8359 9028
+ 8264 7069
refl 9030
law 9031
subst 9017 8264 8286 9029 9032
subst 8280 8901 8666 9015 9033
subst 8280 8666 8289 8900 9034
subst 8280 8289 8257 8665 9035
subst 8272 7069 17 8278 9036
subst 8262 8264 259 8268 9037
mp 8258 8259 9038
intro 9039
mp 8255 1287 9040
intro 9041
gen 9042
mp 8249 1287 9043
intro 9044
dne 9045
mp 8246 1287 9046
intro 9047
gen 9048
mp 643 8241 9049
intro 9050
dne 9051
mp 657 8235 9052
intro 9053
intro 9054
intro 9055
gen 9056
gen 9057
gen 9058
gen 9059
gen 9060
mp 667 8228 9061
intro 9062
+ 3009 17
* 307 9064
+ 112 9065
= 9066 1
* 5 112
* 1 9068
* 17 112
* 1 9070
* 112 112
* 17 9072
* 1 9073
+ 17 9070
+ 5 9075
+ 9074 9076
+ 9071 9077
+ 9069 9078
+ 64 9079
* 5 9064
+ 9081 112
* 9082 305
+ 9083 17
= 1 9084
= 9084 1
+ 9074 9075
+ 9071 9087
+ 9069 9088
+ 64 9089
+ 9090 5
* 5 17
* 5 4852
* 112 127
* 5 9094
* 127 127
* 112 9096
* 5 9097
+ 112 9094
+ 9098 9099
+ 9095 9100
+ 9093 9101
+ 9092 9102
+ 9103 17
= 9104 1
+ 9089 5
+ 64 9106
+ 9102 17
+ 9092 9108
+ 9092 1
= 9109 9110
= 9108 1
+ 9088 5
+ 9069 9113
+ 9101 17
+ 9093 9115
+ 9093 1
= 9116 9117
= 9115 1
+ 9087 5
+ 9071 9120
+ 9100 17
+ 9095 9122
+ 9095 1
= 9123 9124
= 9122 1
+ 9075 5
+ 9074 9127
+ 9099 17
+ 9098 9129
+ 9098 1
= 9130 9131
= 9129 1
+ 5 9070
+ 17 9134
+ 112 25
+ 17 113
= 9136 9137
spec 3438 5 3439
spec 9138 9070 9139
+ 9070 5
+ 17 9141
+ 9094 17
+ 112 9143
= 9144 113
+ 9094 1
+ 1 9094
= 9146 9147
spec 15 9070 1287
spec 9148 5 9149
refl 9142
law 9151
subst 9145 9141 9134 9150 9152
+ 9099 1
+ 112 9146
= 9154 9155
spec 3457 9070 3458
spec 9156 5 9157
subst 9133 9142 9135 9153 9158
subst 9133 9135 9076 9140 9159
refl 9128
law 9161
subst 9132 9127 9076 9160 9162
+ 9100 1
+ 9098 9154
= 9164 9165
* 337 337
* 127 9167
* 17 9168
+ 9169 5
+ 9170 1
+ 9169 8
= 9171 9172
all 9173
spec 23 9074 1287
spec 9174 9075 9175
spec 9166 5 9176
subst 9126 9128 9077 9163 9177
refl 9121
law 9179
subst 9125 9120 9077 9178 9180
+ 9101 1
+ 9095 9164
= 9182 9183
* 17 8281
+ 9185 5
+ 9186 1
+ 9185 8
= 9187 9188
all 9189
spec 23 9071 1287
spec 9190 9087 9191
spec 9184 5 9192
subst 9119 9121 9078 9181 9193
refl 9114
law 9195
subst 9118 9113 9078 9194 9196
+ 9102 1
+ 9093 9182
= 9198 9199
* 17 948
+ 9201 5
+ 9202 1
+ 9201 8
= 9203 9204
all 9205
spec 23 9069 1287
spec 9206 9088 9207
spec 9200 5 9208
subst 9112 9114 9079 9197 9209
refl 9107
law 9211
subst 9111 9106 9079 9210 9212
+ 9103 1
+ 9092 9198
= 9214 9215
+ 9141 1
+ 9070 8
= 9217 9218
all 9219
spec 23 64 1287
spec 9220 9089 9221
spec 9216 5 9222
subst 9105 9107 9080 9213 9223
= 9084 42
= 9083 1
+ 9071 17
+ 64 9227
* 9228 3374
+ 9095 112
+ 9092 9230
* 9231 3430
= 9232 1
+ 64 9069
+ 9234 9088
+ 9092 9093
+ 9236 1
+ 9092 9117
= 9237 9238
spec 9220 9069 9221
spec 9239 9088 9240
* 64 3374
* 9227 3374
+ 9242 9243
* 9092 3430
* 9230 3430
+ 9245 9246
= 9247 1
+ 9234 9243
+ 9236 9246
= 9250 9237
= 9246 1
+ 9071 9074
+ 9253 9075
+ 9095 9098
+ 9255 1
+ 9095 9131
= 9256 9257
spec 9190 9074 9191
spec 9258 9075 9259
* 9071 3374
* 17 3374
+ 9261 9262
* 9095 3430
* 112 3430
+ 9264 9265
= 9266 1
+ 9253 9262
+ 9255 9265
= 9269 9256
= 9265 1
+ 8452 9070
* 112 51
+ 9273 9094
= 9274 9147
spec 53 17 1287
refl 9272
law 9277
subst 9275 8452 17 9276 9278
* 112 372
+ 9273 444
= 9280 9281
* 127 8
+ 2605 2503
= 9283 9284
all 9285
spec 74 17 1287
spec 9286 51 9287
spec 9282 112 9288
subst 9271 9272 9075 9279 9289
refl 9268
law 9291
subst 9270 9262 9075 9290 9292
+ 1 9265
= 9266 9294
= 9264 1
* 9071 51
* 9071 112
+ 9297 9298
* 9095 51
* 9095 127
+ 9300 9301
= 9302 1
+ 9071 9298
+ 9095 9301
= 9305 9124
= 9301 1
* 9070 112
* 1 9308
* 9094 127
* 5 9310
= 9311 59
* 9094 1
* 112 2503
= 9313 9314
all 3316
spec 86 17 1287
spec 9316 112 9317
spec 9315 112 9318
refl 9309
law 9320
subst 9312 9308 9073 9319 9321
* 9095 1
* 5 9313
= 9323 9324
spec 85 9070 3303
spec 9325 112 9326
subst 9307 9309 9074 9322 9327
refl 9304
law 9329
subst 9306 9298 9074 9328 9330
+ 1 9301
= 9302 9332
spec 53 9071 1287
refl 9299
law 9335
subst 9333 9297 9071 9334 9336
subst 9303 9304 9253 9331 9337
* 9095 372
+ 9300 9323
= 9339 9340
* 9185 8
* 9185 5
* 9185 1
+ 9343 9344
= 9342 9345
all 9346
spec 74 9071 1287
spec 9347 51 9348
spec 9341 112 9349
subst 9296 9299 9253 9338 9350
refl 9263
law 9352
subst 9295 9261 9253 9351 9353
subst 9267 9268 9254 9293 9354
* 9230 1
+ 9323 444
= 9356 9357
* 9186 1
+ 9344 59
= 9359 9360
all 9361
spec 80 9071 1287
spec 9362 17 9363
spec 9358 3374 9364
subst 9252 9263 9254 9355 9365
subst 9252 9254 9088 9260 9366
refl 9249
law 9368
subst 9251 9243 9088 9367 9369
+ 1 9246
= 9247 9371
= 9245 1
* 64 51
* 64 112
+ 9374 9375
* 9092 51
* 9092 127
+ 9377 9378
= 9379 1
+ 64 9375
+ 9092 9378
= 9382 9110
* 9092 1
* 5 70
= 9384 9385
spec 85 5 3303
spec 9386 112 9387
refl 9381
law 9389
subst 9383 9375 9069 9388 9390
+ 1 9378
= 9379 9392
spec 53 64 1287
refl 9376
law 9395
subst 9393 9374 64 9394 9396
subst 9380 9381 9234 9391 9397
* 9092 372
+ 9377 9384
= 9399 9400
* 9070 8
* 9070 5
* 9070 1
+ 9403 9404
= 9402 9405
all 9406
spec 74 64 1287
spec 9407 51 9408
spec 9401 112 9409
subst 9373 9376 9234 9398 9410
refl 9244
law 9412
subst 9372 9242 9234 9411 9413
subst 9248 9249 9235 9370 9414
* 9231 1
+ 9384 9356
= 9416 9417
* 9141 1
+ 9404 59
= 9419 9420
all 9421
spec 80 64 1287
spec 9422 9227 9423
spec 9418 3374 9424
subst 9233 9244 9235 9415 9425
subst 9233 9235 9090 9241 9426
* 9228 303
* 9231 305
= 9429 9416
= 305 1
spec 8843 51 8844
= 1 3442
= 3442 1
= 8628 193
add0 112
law 9436
refl 3409
law 9438
subst 9435 3135 112 9437 9439
addS 112 0
law 9441
subst 9434 3409 303 9440 9442
refl 3405
law 9444
subst 9433 3405 303 9443 9445
subst 9431 3405 3374 9432 9446
refl 9428
law 9448
subst 9430 303 3374 9447 9449
* 1 305
= 9083 9451
= 9082 1
+ 64 9071
+ 9454 17
+ 9092 9095
+ 9456 1
+ 9092 9124
= 9457 9458
spec 9220 9071 9221
spec 9459 17 9460
= 9082 3401
= 9081 1
* 1 9134
* 5 25
+ 9092 59
= 9465 9466
spec 73 5 8502
spec 9467 9070 9468
= 9081 59
= 9064 1
= 9064 42
spec 3307 17 3308
refl 623
law 9474
subst 9472 531 9070 9473 9475
subst 9471 9141 9134 9150 9476
refl 626
law 9478
subst 9470 623 9134 9477 9479
subst 9463 9464 9454 9469 9480
refl 627
law 9482
subst 9462 626 9454 9481 9483
subst 9453 9455 9228 9461 9484
refl 628
law 9486
subst 9452 627 9228 9485 9487
subst 9226 9428 9229 9450 9488
subst 9226 9229 9090 9427 9489
refl 629
law 9491
subst 9225 628 9090 9490 9492
subst 9086 9091 9080 9224 9493
subst 9085 629 9080 9494 9492
+ 9074 9134
+ 9071 9496
+ 9069 9497
+ 64 9498
+ 17 9499
+ 17 9094
+ 9098 9501
+ 9095 9502
+ 9093 9503
+ 9092 9504
+ 112 9505
= 9506 1
+ 17 9498
+ 64 9508
+ 112 9504
+ 9092 9510
= 9511 9110
= 9510 1
+ 17 9497
+ 9069 9514
+ 112 9503
+ 9093 9516
= 9517 9117
= 9516 1
+ 17 9496
+ 9071 9520
+ 112 9502
+ 9095 9522
= 9523 9124
= 9522 1
+ 9074 9135
+ 112 9501
+ 9098 9527
= 9528 9131
refl 9526
law 9530
subst 9529 9135 9076 9140 9531
+ 112 9131
+ 9098 113
= 9533 9534
spec 3438 9074 3439
spec 9535 9134 9536
subst 9525 9526 9077 9532 9537
refl 9521
law 9539
subst 9524 9520 9077 9538 9540
+ 112 9124
+ 9095 113
= 9542 9543
spec 3438 9071 3439
spec 9544 9496 9545
subst 9519 9521 9078 9541 9546
refl 9515
law 9548
subst 9518 9514 9078 9547 9549
+ 112 9117
+ 9093 113
= 9551 9552
spec 3438 9069 3439
spec 9553 9497 9554
subst 9513 9515 9079 9550 9555
refl 9509
law 9557
subst 9512 9508 9079 9556 9558
+ 112 9110
+ 9092 113
= 9560 9561
spec 3438 64 3439
spec 9562 9498 9563
subst 9507 9509 9080 9559 9564
= 9066 113
= 9065 1
+ 1 1109
+ 51 9568
* 9569 9134
+ 5 3299
+ 51 9571
* 9572 9501
= 9573 1
+ 9069 9253
+ 64 9575
+ 9134 9576
+ 9093 9255
+ 9092 9578
+ 9501 9579
= 9580 1
+ 9074 9070
+ 9071 9582
+ 9069 9583
+ 64 9584
+ 5 9585
+ 9098 9094
+ 9095 9587
+ 9093 9588
+ 9092 9589
+ 17 9590
= 9591 1
+ 5 9584
+ 64 9593
+ 17 9589
+ 9092 9595
= 9596 9110
= 9595 1
+ 5 9583
+ 9069 9599
+ 17 9588
+ 9093 9601
= 9602 9117
= 9601 1
+ 5 9582
+ 9071 9605
+ 17 9587
+ 9095 9607
= 9608 9124
+ 17 9131
+ 9098 25
= 9610 9611
spec 8697 9074 8698
spec 9612 9070 9613
refl 9606
law 9615
subst 9609 9605 9496 9614 9616
+ 17 9124
+ 9095 25
= 9618 9619
spec 8697 9071 8698
spec 9620 9582 9621
subst 9604 9606 9497 9617 9622
refl 9600
law 9624
subst 9603 9599 9497 9623 9625
+ 17 9117
+ 9093 25
= 9627 9628
spec 8697 9069 8698
spec 9629 9583 9630
subst 9598 9600 9498 9626 9631
refl 9594
law 9633
subst 9597 9593 9498 9632 9634
+ 17 9110
+ 9092 25
= 9636 9637
spec 8697 64 8698
spec 9638 9584 9639
subst 9592 9594 9499 9635 9640
+ 9070 9576
+ 5 9642
+ 9094 9579
+ 17 9644
= 9645 25
= 9644 1
+ 9070 9575
+ 64 9648
+ 9094 9578
+ 9092 9650
= 9651 9110
= 9650 1
+ 9070 9253
+ 9069 9654
+ 9094 9255
+ 9093 9656
= 9657 9117
= 9656 1
+ 9070 9074
+ 9071 9660
+ 9094 9098
+ 9095 9662
= 9663 9124
spec 9148 9074 9149
refl 9661
law 9666
subst 9664 9660 9582 9665 9667
+ 9094 9124
+ 9095 9146
= 9669 9670
+ 8281 8
+ 8281 1
+ 5 9673
= 9672 9674
all 9675
spec 34 9070 1287
spec 9676 9071 9677
spec 9671 9074 9678
subst 9659 9661 9583 9668 9679
refl 9655
law 9681
subst 9658 9654 9583 9680 9682
+ 9094 9117
+ 9093 9146
= 9684 9685
spec 9676 9069 9677
spec 9686 9253 9687
subst 9653 9655 9584 9683 9688
refl 9649
law 9690
subst 9652 9648 9584 9689 9691
+ 9094 9110
+ 9092 9146
= 9693 9694
spec 9676 64 9677
spec 9695 9575 9696
subst 9647 9649 9585 9692 9697
refl 9643
law 9699
subst 9646 9642 9585 9698 9700
+ 9501 1
+ 17 9146
= 9702 9703
spec 8355 9070 8356
spec 9704 9576 9705
subst 9581 9643 9586 9701 9706
subst 9581 9586 9499 9641 9707
* 51 9134
* 9568 9134
+ 9709 9710
* 51 9501
* 9571 9501
+ 9712 9713
= 9714 1
+ 9134 9710
+ 9501 9713
= 9717 9702
= 9713 1
+ 9069 9074
+ 9454 9720
+ 9093 9098
+ 9456 9722
= 9723 1
+ 9071 9720
+ 64 9725
+ 9095 9722
+ 9092 9727
= 9728 9110
+ 9095 9117
+ 9093 9124
= 9730 9731
+ 9185 1
+ 5 9733
= 9188 9734
all 9735
spec 34 9071 1287
spec 9736 9069 9737
spec 9732 9074 9738
refl 9726
law 9740
subst 9729 9725 9575 9739 9741
spec 9459 9720 9460
subst 9724 9726 9576 9742 9743
* 1109 9134
+ 9464 9745
* 5 9501
* 3299 9501
+ 9747 9748
= 9749 1
+ 9454 9745
+ 9456 9748
= 9752 9457
= 9748 1
* 1109 5
* 1109 9070
+ 9755 9756
* 3299 17
* 3299 9094
+ 9758 9759
= 9760 1
+ 9069 9756
+ 9093 9759
= 9763 9117
= 9759 1
* 112 9070
* 1 9766
* 127 9094
* 5 9768
= 9769 59
= 9768 1
* 531 112
* 3009 127
= 9773 2406
refl 9772
law 9775
subst 9774 531 9070 9473 9776
= 1 9773
* 3009 1
* 127 444
= 9779 9780
spec 3321 17 3322
spec 9781 112 9782
subst 9778 9772 9766 9783 9776
subst 9771 9772 9308 9777 9784
subst 9771 9308 9073 9319 9785
refl 9767
law 9787
subst 9770 9766 9073 9786 9788
spec 3302 9070 3304
subst 9765 9767 9074 9789 9790
refl 9762
law 9792
subst 9764 9756 9074 9791 9793
+ 1 9759
= 9760 9795
= 9758 1
* 1 148
* 5 146
= 9799 59
spec 3307 5 3308
refl 9798
law 9802
subst 9800 148 9068 9801 9803
spec 3302 5 3304
subst 9797 9798 9069 9804 9805
refl 9757
law 9807
subst 9796 9755 9069 9806 9808
subst 9761 9762 9720 9794 9809
* 3299 25
+ 9758 3300
= 9811 9812
* 17 337
* 9814 8
* 9814 5
* 9814 1
+ 9816 9817
= 9815 9818
all 9819
spec 74 1109 1287
spec 9820 5 9821
spec 9813 9070 9822
subst 9754 9757 9720 9810 9823
refl 9751
law 9825
subst 9753 9745 9720 9824 9826
+ 1 9748
= 9749 9828
refl 9746
law 9830
subst 9829 9464 9454 9469 9831
subst 9750 9751 9721 9827 9832
* 9571 1
+ 59 3300
= 9834 9835
spec 79 1109 8528
spec 9836 9134 9837
subst 9719 9746 9721 9833 9838
subst 9719 9721 9576 9744 9839
refl 9716
law 9841
subst 9718 9710 9576 9840 9842
+ 1 9713
= 9714 9844
= 9712 1
* 51 9070
+ 244 9847
* 51 9094
+ 4167 9849
= 9850 1
+ 5 9847
+ 17 9849
= 9853 25
spec 56 9070 1287
refl 9852
law 9856
subst 9854 9847 9070 9855 9857
+ 1 9849
= 9850 9859
spec 56 5 1287
refl 9848
law 9862
subst 9860 244 5 9861 9863
subst 9851 9852 9134 9858 9864
* 51 25
+ 4167 55
= 9866 9867
* 51 8
+ 244 55
= 9869 9870
all 9871
spec 74 51 1287
spec 9872 5 9873
spec 9868 9070 9874
subst 9846 9848 9134 9865 9875
refl 9711
law 9877
subst 9845 9709 9134 9876 9878
subst 9715 9716 9577 9843 9879
* 9572 1
+ 55 9834
= 9881 9882
spec 8617 9568 8618
spec 9883 9134 9884
subst 9574 9711 9577 9880 9885
subst 9574 9577 9499 9708 9886
* 9569 623
* 9572 9064
= 9889 9881
refl 9888
law 9891
subst 9890 623 9134 9477 9892
* 1 9064
= 9065 9894
= 307 1
+ 9568 51
+ 9571 51
= 9898 1
+ 51 1109
+ 1 9900
+ 5 372
+ 51 8
= 9902 9903
spec 34 1 1287
spec 33 51 9905
spec 9904 1109 9906
+ 1109 51
+ 1 9908
+ 3299 51
+ 5 9910
= 9911 8
+ 3299 1
+ 1 3299
= 9913 9914
spec 15 1109 1287
spec 9915 51 9916
refl 9909
law 9918
subst 9912 9908 9900 9917 9919
+ 9571 1
+ 5 9913
= 9921 9922
spec 22 1109 8398
spec 9923 51 9924
subst 9899 9909 9901 9920 9925
subst 9899 9901 9569 9907 9926
s 9568
= 1 9898
+ 9568 0
s 9930
+ 9571 0
s 9932
= 9933 193
add0 9568
law 9935
refl 9931
law 9937
subst 9934 9930 9568 9936 9938
addS 9568 0
law 9940
subst 9899 9931 9928 9939 9941
refl 9897
law 9943
subst 9929 9897 9928 9942 9944
= 307 193
= 306 1
* 3374 1
* 3430 5
= 9949 1
+ 55 444
+ 244 2605
= 9952 1
+ 1 444
+ 5 2605
= 9955 8
refl 9954
law 9957
subst 9956 444 1109 3309 9958
+ 1 2605
= 9952 9960
refl 9951
law 9962
subst 9961 55 1 8999 9963
subst 9953 9954 9568 9959 9964
* 3430 1
+ 55 2503
= 9966 9967
spec 8617 112 8618
spec 9968 1 9969
subst 9950 9951 9568 9965 9970
= 306 64
refl 486
law 9973
subst 9972 303 3374 9447 9974
subst 9947 9948 9568 9971 9975
refl 622
law 9977
subst 9946 486 9568 9976 9978
subst 9896 9928 9897 9945 9979
subst 9896 9897 9569 9927 9980
refl 624
law 9982
subst 9895 622 9569 9981 9983
subst 9567 9888 9570 9893 9984
subst 9567 9570 9499 9887 9985
refl 625
law 9987
subst 9566 624 9499 9986 9988
subst 9067 9500 9080 9565 9989
subst 9067 9080 629 9495 9990
gen 9991
gen 9992
gen 9993
gen 9994
mp 634 9063 9995
intro 9996
imp 601 7809
all 9998
imp 9999 89
all 10000
imp 10001 89
imp 204 10002
all 10003
spec 10003 1 1287
spec 92 1 1287
mp 92 10005 10006
intro 10007
imp 485 7809
all 10009
imp 10010 89
all 10011
imp 10012 89
imp 219 10013
imp 10003 10014
all 10015
= 7 0
imp 10017 89
all 10018
imp 10019 89
imp 10020 612
all 10021
imp 10022 89
all 10023
imp 10024 89
imp 97 10025
ind 10003
* 6 112
s 10028
* 10029 1
* 265 0
s 10031
= 10030 10032
imp 10033 89
all 10034
imp 10035 89
imp 10020 10036
all 10037
spec 10023 0 1287
spec 181 1 1287
imp 97 186
imp 395 10041
= 304 17
imp 10043 89
all 10044
imp 10045 89
imp 108 2014
imp 10046 10047
all 10048
spec 125 193 1287
spec 10049 0 10050
spec 10042 1 10051
mp 10020 10052 1287
spec 97 1 1287
mp 97 10053 10054
mp 180 10040 10055
intro 10056
dne 10057
intro 10058
gen 10059
mp 10038 10039 10060
intro 10061
intro 10062
mp 10026 10027 10063
spec 7028 5 7029
mp 102 10065 7031
mp 219 10066 1287
mp 204 1287 10067
= 7 305
imp 10069 89
all 10070
imp 10071 89
* 6505 17
s 10073
= 7819 10074
imp 10075 89
all 10076
imp 10077 89
imp 10072 10078
all 10079
imp 10080 89
all 10081
imp 10082 89
* 562 5
= 10084 8027
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
= 113 112
imp 10091 89
all 10092
imp 10093 89
* 691 5
= 10095 8038
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 336 10102
imp 7966 10103
imp 6503 10104
imp 1262 10105
imp 6072 6553
imp 376 10107
all 10108
* 838 5
s 8063
= 10110 10111
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 219 10118
imp 6634 10119
imp 10109 10120
imp 6549 10121
all 10122
= 59 843
imp 10124 89
all 10125
imp 10126 89
imp 546 10127
imp 376 10128
all 10129
* 871 5
* 5789 1
s 10132
= 10131 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 219 10140
imp 557 10141
imp 10130 10142
imp 1608 10143
all 10144
all 10145
spec 578 112 1287
spec 10146 17 10147
spec 10123 17 10148
spec 10106 5 10149
mp 542 10150 1287
mp 553 10151 1287
spec 92 17 1287
mp 10094 10152 10153
mp 892 10154 1287
= 7 736
imp 10156 89
all 10157
imp 10158 89
* 8168 17
s 10160
= 8196 10161
imp 10162 89
all 10163
imp 10164 89
imp 10159 10165
all 10166
imp 10167 89
all 10168
imp 10169 89
= 7 940
imp 10171 89
all 10172
imp 10173 89
* 6778 1
* 6809 17
s 10176
= 10175 10177
imp 10178 89
all 10179
imp 10180 89
imp 10174 10181
all 10182
imp 10183 89
all 10184
imp 10185 89
* 127 10161
+ 10187 17
* 8168 10188
s 10189
= 8196 10190
imp 10191 89
all 10192
imp 10193 89
imp 10159 10194
all 10195
* 17 8027
+ 10197 1
spec 10184 10198 1287
* 871 1
= 10200 5
imp 10201 89
all 10202
imp 10203 89
s 8273
* 7868 10205
* 112 10205
+ 10207 5
* 6505 10208
s 10209
= 1 10190
* 8168 1
s 10212
* 127 10213
+ 10214 1
* 8168 10215
s 10216
* 8170 10213
= 10217 10218
* 6809 1
s 10220
* 5 10221
+ 10222 1
* 6809 10223
s 10224
* 6809 5
s 10226
* 10227 10221
= 10225 10228
all 10229
spec 589 6505 1287
spec 10230 112 10231
spec 10219 5 10232
refl 10210
law 10234
subst 10211 10210 10206 10233 10235
= 1 127
imp 10237 89
* 8170 10161
= 8196 10239
imp 10240 89
all 10241
imp 10242 89
* 6809 337
s 10244
= 10200 10245
imp 10246 89
all 10247
imp 10248 89
* 10245 5
= 10200 10250
imp 10251 89
all 10252
imp 10253 89
imp 10249 10254
= 8120 17
imp 10256 89
all 10257
imp 10258 89
= 8120 69
imp 10260 89
all 10261
imp 10262 89
imp 10259 10263
all 10264
* 193 259
s 10266
spec 455 10267 1287
spec 10265 7868 10268
spec 10255 10205 10269
= 10175 10245
imp 10271 89
all 10272
imp 10273 89
imp 1332 10274
spec 10275 1 1287
spec 210 1 1287
spec 209 127 10277
spec 458 1 1287
spec 457 127 10279
mp 10159 10280 1287
mp 5932 10278 10281
mp 10238 10282 1287
mp 1527 10276 10283
mp 8200 10270 10284
mp 10243 1287 10285
intro 10286
* 6809 112
s 10288
* 10245 10289
= 10175 10290
imp 10291 89
all 10292
imp 10293 89
subst 2311 1 127 1287 2313
* 940 843
s 10296
* 10297 1
= 10298 5
imp 10299 89
all 10300
imp 10301 89
* 10205 7868
= 1 10239
* 8170 1
* 1 8170
= 10305 10306
spec 66 7868 1287
spec 10307 10205 10308
refl 10206
law 10310
subst 10304 10206 10303 10309 10311
* 5759 1
= 10313 10161
imp 10314 89
all 10315
imp 10316 89
= 10298 10289
imp 10318 89
all 10319
imp 10320 89
* 10289 5
= 10298 10322
imp 10323 89
all 10324
imp 10325 89
imp 10321 10326
* 1625 279
s 10328
* 10329 1
= 10330 17
imp 10331 89
all 10332
imp 10333 89
= 10330 69
imp 10335 89
all 10336
imp 10337 89
imp 10334 10338
all 10339
spec 455 5730 1287
spec 10340 10205 10341
spec 10327 7868 10342
* 5730 17
= 10344 10205
spec 10315 17 1287
mp 10345 10346 1287
intro 10347
mp 10317 10343 10348
subst 10302 10303 10206 10312 10349
subst 10294 127 1 10295 10350
mp 10243 1287 10351
intro 10352
mp 10238 10287 10353
intro 10354
dne 10355
subst 10204 10206 10210 10236 10356
intro 10357
gen 10358
mp 10196 10199 10359
intro 10360
mp 10186 1287 10361
intro 10362
gen 10363
mp 10087 1287 10364
intro 10365
dne 10366
mp 10170 1287 10367
intro 10368
gen 10369
mp 10090 10155 10370
intro 10371
dne 10372
mp 10083 1287 10373
intro 10374
gen 10375
mp 10001 10068 10376
intro 10377
dne 10378
intro 10379
intro 10380
gen 10381
mp 10016 10064 10382
mp 10004 10008 10383
intro 10384
intro 10385
gen 10386
gen 10387
mp 621 9997 10388
intro 10389
s 148
* 17 10391
+ 10392 5
* 112 10393
s 10394
= 10395 1
* 17 17
* 5 10397
* 1 10398
+ 4683 9092
+ 10399 10400
+ 51 10401
s 531
* 10403 10391
= 1 10404
= 10404 1
+ 51 9092
+ 51 4683
* 10407 10408
+ 51 9070
+ 51 9068
* 10410 10411
= 10412 1
+ 10399 9092
+ 10408 10414
* 5 9073
+ 10416 9070
+ 10411 10417
= 10418 1
+ 4683 10414
+ 51 10420
+ 9068 10417
+ 51 10422
= 10423 372
+ 10416 1
+ 9068 10425
+ 9068 1
+ 10416 10427
= 10426 10428
+ 4852 8
+ 4852 1
+ 5 10431
= 10430 10432
all 10433
spec 34 4683 1287
spec 10434 10399 10435
spec 10429 9092 10436
refl 10421
law 10438
subst 10424 10420 10401 10437 10439
+ 10411 1
+ 51 10427
= 10441 10442
+ 8613 1
= 10444 9903
all 10445
spec 23 51 1287
spec 10446 4683 10447
spec 10443 10414 10448
subst 10419 10421 10402 10440 10449
* 51 10408
* 9092 10408
+ 10451 10452
* 51 10411
* 9070 10411
+ 10454 10455
= 10456 1
+ 10408 10452
+ 10411 10455
= 10459 10441
= 10455 1
+ 9092 10399
+ 9070 1
+ 1 9070
= 10463 10464
spec 15 9092 1287
spec 10465 10399 10466
* 9092 4683
+ 9377 10468
* 9070 51
* 9070 9068
+ 10470 10471
= 10472 1
+ 9092 10468
+ 9070 10471
= 10475 10463
= 10471 1
* 1 10397
* 5 10478
* 5 9072
* 17 10480
= 10481 1
* 64 10397
spec 9386 10397 9387
* 59 10397
* 69 9072
* 1 9072
= 10486 10487
= 70 4683
spec 66 5 1287
spec 10489 1 10490
refl 10485
law 10492
subst 10488 59 64 10491 10493
= 1 10486
* 148 1
* 112 59
= 10496 10497
all 10498
spec 86 5 1287
spec 10499 1 10500
spec 84 10397 10501
subst 10495 10485 10479 10502 10493
subst 10482 10485 10483 10494 10503
subst 10482 10483 10399 10484 10504
* 17 4683
* 5 10506
* 112 9068
* 17 10508
= 10509 70
= 10508 1
* 4683 17
* 9068 1
* 5 444
= 10513 10514
spec 85 17 3303
spec 10515 17 10516
* 70 17
* 148 112
= 10519 1109
= 444 1109
spec 66 17 1287
spec 10521 1 10522
refl 10518
law 10524
subst 10520 70 4683 10523 10525
= 1 10519
spec 9316 1 9317
spec 10498 17 10528
subst 10527 10518 10506 10529 10525
subst 10511 10518 10512 10526 10530
subst 10511 10512 10478 10517 10531
refl 10507
law 10533
subst 10510 10506 10478 10532 10534
* 17 444
= 9404 10536
spec 10499 17 10500
spec 10537 4683 10538
subst 10477 10507 10479 10535 10539
subst 10477 10479 10399 10505 10540
refl 10474
law 10542
subst 10476 10468 10399 10541 10543
+ 1 10471
= 10472 10545
spec 53 9092 1287
refl 10469
law 10548
subst 10546 9377 9092 10547 10549
subst 10473 10474 10462 10544 10550
* 9070 372
+ 10470 9404
= 10552 10553
* 9094 8
* 9094 5
+ 10556 9313
= 10555 10557
all 10558
spec 74 9092 1287
spec 10559 51 10560
spec 10554 4683 10561
subst 10461 10469 10462 10551 10562
subst 10461 10462 10414 10467 10563
refl 10458
law 10565
subst 10460 10452 10414 10564 10566
+ 1 10455
= 10456 10568
= 10454 1
* 51 51
* 51 4683
+ 10571 10572
* 51 9068
+ 10571 10574
= 10575 1
+ 51 10572
+ 51 10574
= 10578 372
spec 56 4683 1287
refl 10577
law 10581
subst 10579 10572 4683 10580 10582
+ 1 10574
= 10575 10584
spec 56 51 1287
refl 10573
law 10587
subst 10585 10571 51 10586 10588
subst 10576 10577 10408 10583 10589
* 51 372
+ 10571 55
= 10591 10592
spec 9872 51 9873
spec 10593 4683 10594
subst 10570 10573 10408 10590 10595
refl 10453
law 10597
subst 10569 10451 10408 10596 10598
subst 10457 10458 10415 10567 10599
* 10410 1
+ 55 9404
= 10601 10602
spec 8617 9092 8618
spec 10603 10408 10604
subst 10413 10453 10415 10600 10605
subst 10413 10415 10402 10450 10606
* 10407 580
* 10410 10391
= 10609 10601
= 10391 1
+ 4683 51
+ 1 9068
= 10427 10613
spec 15 4683 1287
spec 10614 51 10615
s 4683
+ 9068 51
= 1 10618
= 10618 1
+ 4683 0
s 10621
+ 9068 0
s 10623
= 10624 193
add0 4683
law 10626
refl 10622
law 10628
subst 10625 10621 4683 10627 10629
addS 4683 0
law 10631
subst 10620 10622 10617 10630 10632
refl 10612
law 10634
subst 10619 10612 10617 10633 10635
= 10391 193
refl 580
law 10638
subst 10637 70 4683 10523 10639
subst 10611 10617 10612 10636 10640
subst 10611 10612 10408 10616 10641
refl 10608
law 10643
subst 10610 580 10408 10642 10644
* 1 10391
= 10404 10646
= 10403 1
+ 9092 51
spec 10465 51 10466
s 9092
+ 9070 51
= 1 10652
= 10652 1
+ 9092 0
s 10655
+ 9070 0
s 10657
= 10658 193
add0 9092
law 10660
refl 10656
law 10662
subst 10659 10655 9092 10661 10663
addS 9092 0
law 10665
subst 10654 10656 10651 10664 10666
refl 10649
law 10668
subst 10653 10649 10651 10667 10669
= 10403 193
spec 10521 5 10522
refl 585
law 10673
subst 10671 69 9092 10672 10674
subst 10648 10651 10649 10670 10675
subst 10648 10649 10407 10650 10676
refl 586
law 10678
subst 10647 585 10407 10677 10679
subst 10406 10608 10409 10645 10680
subst 10406 10409 10402 10607 10681
subst 10405 586 10402 10682 10679
+ 10401 51
+ 9068 9070
+ 10416 10685
+ 10686 51
= 10687 1
+ 51 10400
+ 10399 10689
+ 10416 372
+ 51 10425
= 10691 10692
* 17 9097
+ 10694 8
+ 10694 1
+ 5 10696
= 10695 10697
all 10698
spec 34 10399 1287
spec 10699 51 10700
spec 10693 10400 10701
+ 10400 51
+ 10399 10703
+ 10685 51
+ 10416 10705
= 10706 10425
= 10705 1
+ 4683 10407
+ 9068 372
= 10710 10442
spec 10434 51 10435
spec 10711 9092 10712
+ 4683 10649
+ 9068 10652
= 10715 10427
refl 10714
law 10717
subst 10716 10649 10407 10650 10718
+ 10685 1
+ 9068 10463
= 10720 10721
+ 4852 5
+ 10723 1
= 10724 10430
all 10725
spec 23 4683 1287
spec 10726 9092 10727
spec 10722 51 10728
subst 10708 10714 10709 10719 10729
subst 10708 10709 10689 10713 10730
refl 10704
law 10732
subst 10707 10703 10689 10731 10733
+ 10686 1
+ 10416 10720
= 10735 10736
+ 10694 5
+ 10738 1
= 10739 10695
all 10740
spec 23 10399 1287
spec 10741 10400 10742
spec 10737 51 10743
subst 10688 10704 10690 10734 10744
subst 10688 10690 10402 10702 10745
s 10401
= 1 10687
+ 10401 0
s 10749
+ 10686 0
s 10751
= 10752 193
add0 10401
law 10754
refl 10750
law 10756
subst 10753 10749 10401 10755 10757
addS 10401 0
law 10759
subst 10688 10750 10747 10758 10760
refl 10684
law 10762
subst 10748 10684 10747 10761 10763
= 10395 193
= 10394 1
* 1 9092
+ 10767 5
+ 1 10768
* 17 10769
* 5 9070
+ 10771 17
+ 5 10772
* 112 10773
= 10774 1
* 17 10768
+ 70 10776
* 112 10772
+ 148 10778
= 10779 1
+ 4683 10776
+ 9068 10778
= 10782 10427
= 10778 1
* 17 10767
+ 10785 69
* 112 10771
+ 10787 531
= 10788 1
+ 10399 69
+ 10416 531
= 10791 10425
refl 10790
law 10793
subst 10792 69 9092 10672 10794
+ 1 531
= 10788 10796
= 10787 1
* 17 9092
* 1 10799
* 5 9766
= 10801 59
= 9766 1
* 9092 17
spec 10537 17 10538
* 69 17
= 9772 1109
refl 10806
law 10808
subst 10807 69 9092 10672 10809
= 1 9772
* 531 1
* 112 70
= 10812 10813
spec 9316 5 9317
spec 10814 17 10815
subst 10811 10806 10799 10816 10809
subst 10803 10806 10804 10810 10817
subst 10803 10804 10398 10805 10818
refl 10800
law 10820
subst 10802 10799 10398 10819 10821
* 4683 9092
spec 10515 9092 10516
* 70 9092
* 148 9070
= 10826 9071
refl 10825
law 10828
subst 10827 70 4683 10523 10829
= 1 10826
spec 10498 9092 10528
subst 10831 10825 10785 10832 10829
subst 10798 10825 10823 10830 10833
subst 10798 10823 10800 10824 10834
subst 10798 10800 10399 10822 10835
refl 10786
law 10837
subst 10797 10785 10399 10836 10838
subst 10789 10790 10414 10795 10839
+ 10771 1
* 112 10841
+ 10787 444
= 10842 10843
spec 9286 10767 9287
spec 10844 5 10845
subst 10784 10786 10414 10840 10846
refl 10781
law 10848
subst 10783 10776 10414 10847 10849
+ 1 10778
= 10779 10851
refl 10777
law 10853
subst 10852 70 4683 10523 10854
subst 10780 10781 10420 10850 10855
spec 9286 1 9287
spec 8465 10768 10857
subst 10775 10777 10420 10856 10858
subst 10775 10420 10401 10437 10859
= 10394 444
= 10393 1
+ 10768 1
+ 10772 5
= 10864 1
+ 10767 13
+ 10771 8
+ 5 10841
= 10867 10868
* 17 9094
+ 10870 8
+ 10870 1
+ 5 10872
= 10871 10873
all 10874
spec 34 10767 1287
spec 10875 1 10876
spec 10869 5 10877
+ 10767 8
+ 10771 18
= 10880 10841
refl 10879
law 10882
subst 10881 8 13 8655 10883
+ 10772 1
+ 10771 25
= 10885 10886
+ 10870 5
+ 10888 1
= 10889 10871
all 10890
spec 23 10767 1287
spec 10891 5 10892
spec 10887 1 10893
subst 10865 10879 10866 10884 10894
subst 10865 10866 10769 10878 10895
= 10393 13
= 10392 1
* 5 10408
* 17 10411
= 10900 1
+ 5 10767
spec 7782 10767 7783
* 5 4683
+ 8449 10904
* 17 9068
+ 8452 10906
= 10907 1
+ 5 10904
+ 17 10906
= 10910 25
= 10906 1
* 64 17
spec 9386 17 9387
* 59 17
* 69 112
= 10916 1109
refl 10915
law 10918
subst 10917 59 64 10491 10919
= 1 10916
spec 84 17 10501
subst 10921 10915 10904 10922 10919
subst 10912 10915 10913 10920 10923
subst 10912 10913 10767 10914 10924
refl 10909
law 10926
subst 10911 10904 10767 10925 10927
+ 1 10906
= 10907 10929
refl 10905
law 10931
subst 10930 8449 5 3102 10932
subst 10908 10909 10902 10928 10933
spec 8481 4683 8482
subst 10901 10905 10902 10934 10935
subst 10901 10902 10768 10903 10936
= 10392 70
refl 581
law 10939
subst 10938 580 10408 10642 10940
subst 10898 10899 10768 10937 10941
refl 582
law 10943
subst 10897 581 10768 10942 10944
subst 10862 10863 10769 10896 10945
refl 583
law 10947
subst 10861 582 10769 10946 10948
subst 10766 10770 10401 10860 10949
refl 584
law 10951
subst 10765 583 10401 10950 10952
subst 10396 10747 10684 10764 10953
subst 10396 10684 10402 10746 10954
subst 10396 10402 586 10683 10955
gen 10956
gen 10957
gen 10958
mp 590 10390 10959
intro 10960
* 5103 5
* 5730 1
s 10963
= 10962 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
= 58 337
imp 10972 89
all 10973
spec 6502 193 1287
spec 430 1 1287
mp 430 10975 10976
= 113 127
imp 10978 89
all 10979
imp 10980 89
imp 807 186
imp 6359 10982
spec 10049 17 10050
spec 10983 112 10984
+ 193 5
= 10986 17
spec 599 5 1287
+ 6 17
= 10989 1
+ 51 13
+ 168 5
= 1 10992
= 10992 1
+ 3372 5
= 10995 1
+ 51 18
= 10997 372
refl 9903
law 10999
subst 10998 8 13 8655 11000
+ 3372 1
+ 51 25
= 11002 11003
spec 10446 5 10447
spec 11004 1 11005
subst 10996 9903 10991 11001 11006
= 10992 13
= 168 1
+ 5 51
spec 7782 51 7783
= 1 3400
= 3400 1
+ 5 0
s 11014
= 3408 193
add0 5
law 11017
refl 11015
law 11019
subst 11016 11014 5 11018 11020
addS 5 0
law 11022
subst 11013 11015 6 11021 11023
refl 11010
law 11025
subst 11012 11010 6 11024 11026
subst 11009 11010 8613 11011 11027
refl 7
law 11029
subst 11008 6 8613 11028 11030
subst 10994 10444 10991 11007 11031
subst 10993 7 10991 11032 11030
+ 372 5
spec 10446 1 10447
spec 10445 5 11035
= 10989 42
= 6 1
+ 1 51
spec 15 1 1287
spec 14 51 11040
= 1 11010
= 11010 1
+ 1 0
s 11044
= 11015 193
add0 1
law 11047
refl 11045
law 11049
subst 11046 11044 1 11048 11050
addS 1 0
law 11052
subst 11043 11045 193 11051 11053
refl 11039
law 11055
subst 11042 11039 193 11054 11056
subst 11038 11039 372 11041 11057
refl 10986
law 11059
subst 11037 193 372 11058 11060
subst 10990 11034 10991 11036 11061
subst 10990 10991 7 11033 11062
subst 10990 7 17 1287 11063
mp 10987 10988 11064
intro 11065
mp 601 10985 11066
mp 10981 11067 1287
mp 336 10977 11068
* 6656 5
s 10313
= 11070 11071
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
* 5103 1
* 5102 5102
* 5102 11080
s 11081
= 11079 11082
imp 11083 89
all 11084
= 372 5102
imp 11086 89
all 11087
imp 11088 89
spec 529 558 1287
= 372 306
imp 11091 89
all 11092
imp 11093 89
imp 376 11094
imp 7974 11095
spec 442 168 1287
spec 11096 337 11097
mp 7970 11098 8005
mp 6549 11099 1287
mp 11089 11090 11100
* 736 843
s 11102
* 11103 5
s 10298
= 11104 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
* 305 17
* 305 6655
* 11113 11114
+ 11115 5
* 6656 11116
= 11117 11071
imp 11118 89
all 11119
imp 11120 89
* 303 5102
* 2672 11122
+ 11123 1
spec 11110 11124 1287
* 5103 11124
* 5730 11123
s 11127
= 11126 11128
spec 11119 11123 1287
= 11117 1
* 5103 11123
+ 11132 11079
* 6656 11115
+ 11134 11070
= 11135 1
+ 11132 11082
* 6655 6655
* 6655 11138
s 11139
+ 11134 11140
= 11141 1
* 690 11123
s 11143
+ 11132 11144
* 5668 11115
s 11146
+ 11134 11147
= 11148 1
+ 5103 690
* 11150 11123
s 11151
+ 6656 5668
* 11153 11115
s 11154
* 1 11115
s 11156
= 11155 11157
= 1 5759
= 5759 1
+ 303 168
* 11161 259
s 11162
+ 305 303
* 11164 696
s 11165
= 11166 1
+ 5102 690
s 11168
= 1 11153
+ 6656 1
+ 6655 1
s 11172
= 11171 11173
spec 11 5102 1287
spec 11174 690 11175
refl 11150
law 11177
subst 11170 11150 11169 11176 11178
= 11166 193
* 11164 1
+ 743 486
= 11181 11182
+ 736 5
* 11184 1
+ 7257 59
= 11185 11186
all 11187
spec 80 303 1287
spec 11188 168 11189
spec 11183 259 11190
refl 11163
law 11192
subst 11180 11162 11168 11191 11193
subst 11167 11169 11150 11179 11194
s 3195
= 5759 11196
+ 303 17
s 11198
= 1 11164
addS 303 17
law 11201
refl 11161
law 11203
subst 11200 11161 11199 11202 11204
= 736 193
+ 305 112
= 1 11207
refl 11198
law 11209
subst 11208 11198 127 1287 11210
refl 305
law 11212
subst 11206 127 11198 11211 11213
subst 8624 11199 11161 11205 11214
refl 5730
law 11216
subst 11197 305 11161 11215 11217
subst 11160 11163 11150 11195 11218
subst 11159 5730 11150 11219 11217
refl 11152
law 11221
subst 11158 11150 5730 11220 11222
+ 11132 11143
s 11224
+ 11134 11146
s 11226
= 11227 193
= 1 11154
* 11153 1
* 6656 1
* 5668 1
+ 11231 11232
= 11230 11233
+ 11103 5
* 11235 1
* 11103 1
+ 11237 59
= 11236 11238
all 11239
spec 80 5103 1287
spec 11240 690 11241
spec 11234 11123 11242
refl 11151
law 11244
subst 11229 11151 11224 11243 11245
refl 11225
law 11247
subst 11228 11224 11151 11246 11248
addS 11132 11143
law 11250
subst 11149 11225 11152 11249 11251
subst 11149 11152 11128 11223 11252
+ 11134 193
= 11141 11254
= 1 11146
= 11146 1
* 168 2672
* 259 11122
* 11258 11259
* 696 11114
* 1 11261
= 11262 11139
* 303 11113
= 1 11264
= 11264 1
* 168 5
* 303 11267
* 303 17
* 305 11269
= 11270 743
refl 11268
law 11272
subst 11271 11267 259 1287 11273
+ 10771 9068
+ 9092 11275
+ 5 11276
= 1 11270
= 11270 1
+ 5 9092
* 3374 11280
* 3430 9075
= 11282 1
+ 11280 11275
+ 9075 1
+ 17 10463
= 11285 11286
spec 8355 9092 8356
spec 11287 11275 11288
* 51 11280
* 112 11280
+ 11290 11291
* 51 9075
* 127 9075
+ 11293 11294
= 11295 1
+ 11280 11291
+ 9075 11294
= 11298 11285
= 11294 1
+ 9068 10771
+ 1 4852
= 10431 11302
spec 15 9068 1287
spec 11303 10771 11304
* 112 9092
+ 148 11306
* 127 9070
+ 146 11308
= 11309 1
+ 9068 11306
+ 4852 11308
= 11312 10431
= 11308 1
* 5 531
* 17 3009
= 11316 70
refl 11315
law 11318
subst 11317 531 9070 9473 11319
* 9068 17
* 4852 1
* 17 2503
= 11322 11323
spec 10499 112 10500
spec 11324 17 11325
* 148 17
* 146 112
= 11328 1109
refl 11327
law 11330
subst 11329 148 9068 9801 11331
= 1 11328
* 146 1
* 127 70
= 11334 11335
spec 3321 5 3322
spec 11336 17 11337
subst 11333 11327 11306 11338 11331
subst 11314 11327 11321 11332 11339
subst 11314 11321 11315 11326 11340
subst 11314 11315 10771 11320 11341
refl 11311
law 11343
subst 11313 11306 10771 11342 11344
+ 1 11308
= 11309 11346
refl 11307
law 11348
subst 11347 148 9068 9801 11349
subst 11310 11311 11301 11345 11350
* 127 25
+ 146 2503
= 11352 11353
* 337 8
+ 3317 2508
= 11355 11356
all 11357
spec 74 112 1287
spec 11358 5 11359
spec 11354 9092 11360
subst 11300 11307 11301 11351 11361
subst 11300 11301 11275 11305 11362
refl 11297
law 11364
subst 11299 11291 11275 11363 11365
+ 1 11294
= 11295 11367
= 11293 1
* 51 9092
+ 244 11370
+ 4167 9847
= 11372 1
+ 5 11370
+ 17 9847
= 11375 25
spec 56 9092 1287
refl 11374
law 11378
subst 11376 11370 9092 11377 11379
+ 1 9847
= 11372 11381
refl 11371
law 11383
subst 11382 244 5 9861 11384
subst 11373 11374 11280 11380 11385
spec 9868 9092 9874
subst 11369 11371 11280 11386 11387
refl 11292
law 11389
subst 11368 11290 11280 11388 11390
subst 11296 11297 11284 11366 11391
spec 9968 11280 9969
subst 11283 11292 11284 11392 11393
subst 11283 11284 11277 11289 11394
* 3374 11267
* 3430 11269
= 11397 9966
= 11269 1
* 3372 5
* 3374 17
= 11401 1
+ 244 69
+ 4167 531
= 11404 1
+ 5 69
+ 17 531
= 11407 25
refl 11406
law 11409
subst 11408 69 9092 10672 11410
= 11404 10796
refl 11403
law 11413
subst 11412 244 5 9861 11414
subst 11405 11406 11280 11411 11415
= 9948 9951
spec 8617 17 8618
spec 11417 5 11418
subst 11402 11403 11280 11416 11419
= 11269 4683
refl 11267
law 11422
subst 11421 168 3372 3420 11423
subst 11399 11400 11280 11420 11424
refl 11396
law 11426
subst 11398 11267 11280 11425 11427
* 1 11269
= 11270 11429
subst 11430 303 3374 9447 11273
subst 11279 11396 11281 11428 11431
subst 11279 11281 11277 11395 11432
subst 11278 11268 11277 11433 11273
+ 5 9068
* 3372 11435
+ 17 4852
* 3374 11437
= 11438 1
+ 9092 10771
+ 11435 11440
+ 9070 10870
+ 11437 11442
= 11443 1
+ 9068 11440
+ 5 11445
+ 4852 11442
+ 17 11447
= 11448 25
= 11447 1
+ 9092 11301
+ 4852 10870
+ 9070 11452
= 11453 10463
refl 11451
law 11455
subst 11454 11301 11275 11305 11456
+ 4852 10463
+ 9070 10431
= 11458 11459
+ 948 8
+ 948 1
+ 5 11462
= 11461 11463
all 11464
spec 34 9068 1287
spec 11465 9092 11466
spec 11460 10771 11467
subst 11450 11451 11276 11457 11468
refl 11446
law 11470
subst 11449 11445 11276 11469 11471
+ 11437 1
+ 17 10431
= 11473 11474
spec 8355 9068 8356
spec 11475 11440 11476
subst 11444 11446 11277 11472 11477
* 51 11435
* 17 11435
+ 11479 11480
* 51 11437
* 112 11437
+ 11482 11483
= 11484 1
+ 11435 11480
+ 11437 11483
= 11487 11473
= 11483 1
+ 69 10906
* 112 4852
+ 531 11491
= 11492 1
+ 9092 10906
+ 9070 11491
= 11495 10463
= 11491 1
* 9092 112
spec 10537 112 10538
* 531 127
= 11500 2406
refl 10916
law 11502
subst 11501 69 9092 10672 11503
= 1 11500
spec 10814 112 10815
subst 11505 10916 10906 11506 11503
subst 11497 10916 11498 11504 11507
subst 11497 11498 10771 11499 11508
refl 11494
law 11510
subst 11496 10906 10771 11509 11511
+ 1 11491
= 11492 11513
refl 11490
law 11515
subst 11514 69 9092 10672 11516
subst 11493 11494 11440 11512 11517
* 112 25
+ 531 444
= 11519 11520
spec 9286 5 9287
spec 11521 9068 11522
subst 11489 11490 11440 11518 11523
refl 11486
law 11525
subst 11488 11480 11440 11524 11526
+ 1 11483
= 11484 11528
= 11482 1
+ 244 10574
* 51 4852
+ 4167 11532
= 11533 1
+ 5 10574
+ 17 11532
= 11536 25
spec 56 9068 1287
refl 11535
law 11539
subst 11537 10574 9068 11538 11540
+ 1 11532
= 11533 11542
refl 11531
law 11544
subst 11543 244 5 9861 11545
subst 11534 11535 11435 11541 11546
spec 9868 9068 9874
subst 11530 11531 11435 11547 11548
refl 11481
law 11550
subst 11529 11479 11435 11549 11551
subst 11485 11486 11441 11527 11552
spec 11417 11435 11418
subst 11439 11481 11441 11553 11554
subst 11439 11441 11277 11478 11555
* 3372 2672
* 3374 11113
= 11558 9948
= 11113 1
* 3374 5
* 3430 17
= 11562 1
+ 244 148
+ 4167 146
= 11565 1
+ 5 148
+ 17 146
= 11568 25
refl 11567
law 11570
subst 11569 148 9068 9801 11571
+ 1 146
= 11565 11573
refl 11564
law 11575
subst 11574 244 5 9861 11576
subst 11566 11567 11435 11572 11577
spec 9968 5 9969
subst 11563 11564 11435 11578 11579
= 11113 4683
refl 2672
law 11582
subst 11581 303 3374 9447 11583
subst 11560 11561 11435 11580 11584
refl 11557
law 11586
subst 11559 2672 11435 11585 11587
* 1 11113
= 11264 11589
refl 11258
law 11591
subst 11590 168 3372 3420 11592
subst 11266 11557 11436 11588 11593
subst 11266 11436 11277 11556 11594
subst 11266 11277 11268 11434 11595
subst 11266 11268 5102 11274 11596
subst 11265 11258 5102 11597 11592
* 6655 1
= 11599 11139
= 1 11261
= 11261 1
* 259 303
* 11603 5102
* 696 305
* 11605 6655
* 1 6655
= 11606 11607
* 696 1
= 11609 3195
spec 66 259 1287
spec 11610 303 11611
refl 11604
law 11613
subst 11608 11603 5102 11612 11614
= 1 11606
* 11605 1
* 696 743
= 11617 11618
* 843 5
* 11620 1
* 843 59
= 11621 11622
all 11623
spec 86 259 1287
spec 11624 303 11625
spec 11619 5102 11626
subst 11616 11604 11259 11627 11614
subst 11602 11604 11080 11615 11628
refl 11259
law 11630
subst 11601 11259 11080 11629 11631
refl 11081
law 11633
subst 11600 11080 11259 11632 11634
subst 11263 5102 11258 11598 11635
* 11113 1
* 5668 11637
* 11264 11609
= 11638 11639
* 5714 59
* 843 1
* 306 11642
= 11641 11643
all 11644
* 4081 59
* 1082 70
= 11646 11647
all 11648
all 11649
spec 537 168 1287
spec 11650 259 11651
spec 11645 2672 11652
spec 11640 11122 11653
subst 11257 11260 11081 11636 11654
refl 11143
law 11656
subst 11256 11143 11081 11655 11657
refl 11137
law 11659
subst 11255 11081 11143 11658 11660
subst 11142 11145 11128 11253 11661
+ 11134 1
= 11135 11663
refl 11133
law 11665
subst 11664 11079 11082 1287 11666
subst 11136 11137 11128 11662 11667
+ 11115 1
* 6656 11669
+ 11134 11231
= 11670 11671
* 11103 8
+ 11104 11237
= 11673 11674
all 11675
spec 74 5103 1287
spec 11676 11123 11677
spec 11672 1 11678
subst 11131 11133 11128 11668 11679
mp 11129 11130 11680
intro 11681
mp 11121 11125 11682
intro 11683
mp 11112 1287 11684
intro 11685
gen 11686
mp 11085 11101 11687
intro 11688
dne 11689
mp 11078 1287 11690
intro 11691
gen 11692
mp 10974 11069 11693
intro 11694
dne 11695
mp 10971 1287 11696
intro 11697
gen 11698
mp 218 1287 11699
intro 11700
dne 11701
intro 11702
intro 11703
intro 11704
intro 11705
gen 11706
gen 11707
gen 11708
gen 11709
mp 579 10961 11710
intro 11711
* 3009 69
= 11713 1
* 112 83
* 112 69
* 127 11716
= 11717 1
* 112 9385
* 146 148
= 1 11720
spec 11336 70 11337
refl 533
law 11723
subst 11721 533 11719 11722 11724
= 11717 2503
= 11716 1
* 17 148
= 1 11728
= 11728 1
= 11728 70
refl 9385
law 11732
subst 11731 70 4683 10523 11733
subst 11730 10904 10767 10925 11734
subst 11729 9385 10767 11735 11733
* 17 64
= 11306 1
* 1 69
= 11315 59
refl 11739
law 11741
subst 11740 69 9092 10672 11742
* 4683 5
spec 10515 5 10516
* 70 5
= 11327 4683
refl 11746
law 11748
subst 11747 70 4683 10523 11749
= 1 11327
spec 10498 5 10528
subst 11751 11746 11737 11752 11749
subst 11738 11746 11744 11750 11753
subst 11738 11744 11739 11745 11754
subst 11738 11739 10767 11743 11755
= 11716 444
refl 83
law 11758
subst 11757 59 64 10491 11759
subst 11727 11737 10767 11756 11760
subst 11727 10767 9385 11736 11761
refl 11715
law 11763
subst 11726 83 9385 11762 11764
subst 11718 11719 533 11725 11765
spec 9781 59 9782
subst 11714 11715 533 11766 11767
gen 11768
gen 11769
gen 11770
gen 11771
mp 538 11712 11772
intro 11773
spec 520 1 1287
mp 376 11775 1287
* 168 1
* 17 10397
s 11778
= 11777 11779
imp 11780 89
all 11781
imp 11782 89
s 59
* 6 11784
= 11785 524
spec 11781 11784 1287
s 64
* 193 11788
* 1 1
* 1 11790
s 11791
= 11789 11792
subst 2457 5 193 1287 2465
* 6 5
s 11795
* 5345 11796
= 11797 1
+ 11790 11791
+ 11790 11799
+ 11790 11800
+ 1 11801
+ 1 11802
+ 1 11803
+ 51 11804
+ 51 11805
* 193 193
* 193 11807
s 11808
* 6 6
* 6 11810
s 11811
= 1 11812
= 11812 1
+ 11805 51
+ 522 523
+ 522 11816
+ 522 11817
+ 5 11818
+ 5 11819
+ 5 11820
+ 51 11821
+ 11822 51
= 11823 1
+ 11804 51
+ 51 11825
+ 11821 51
+ 51 11827
= 11828 372
= 11827 1
+ 51 11803
+ 1 11831
spec 9904 11803 9906
+ 11803 51
+ 1 11834
+ 11820 51
+ 5 11836
= 11837 8
= 11836 1
+ 51 11802
+ 1 11840
spec 9904 11802 9906
+ 11802 51
+ 1 11843
+ 11819 51
+ 5 11845
= 11846 8
= 11845 1
+ 51 11801
+ 1 11849
spec 9904 11801 9906
+ 11801 51
+ 1 11852
+ 11818 51
+ 5 11854
= 11855 8
= 11854 1
+ 51 11800
+ 11790 11858
+ 522 372
+ 522 1
+ 51 11861
= 11860 11862
+ 10397 8
+ 10397 1
+ 5 11865
= 11864 11866
all 11867
spec 34 11790 1287
spec 11868 51 11869
spec 11863 11800 11870
+ 11800 51
+ 11790 11872
+ 11817 51
+ 522 11874
= 11875 11861
= 11874 1
+ 51 11799
+ 11790 11878
spec 11863 11799 11870
+ 11799 51
+ 11790 11881
+ 11816 51
+ 522 11883
= 11884 11861
= 11883 1
+ 51 11791
+ 11790 11887
spec 11863 11791 11870
+ 11791 51
+ 11790 11890
+ 523 51
+ 522 11892
= 11893 11861
+ 523 1
+ 1 523
= 11895 11896
spec 15 11791 1287
spec 11897 51 11898
refl 11891
law 11900
subst 11894 11890 11887 11899 11901
+ 11816 1
+ 522 11895
= 11903 11904
+ 10397 5
+ 11906 1
= 11907 11864
all 11908
spec 23 11790 1287
spec 11909 11791 11910
spec 11905 51 11911
subst 11886 11891 11888 11902 11912
subst 11886 11888 11878 11889 11913
refl 11882
law 11915
subst 11885 11881 11878 11914 11916
+ 11817 1
+ 522 11903
= 11918 11919
spec 11909 11799 11910
spec 11920 51 11921
subst 11877 11882 11879 11917 11922
subst 11877 11879 11858 11880 11923
refl 11873
law 11925
subst 11876 11872 11858 11924 11926
+ 11818 1
+ 522 11918
= 11928 11929
spec 11909 11800 11910
spec 11930 51 11931
subst 11857 11873 11859 11927 11932
subst 11857 11859 11849 11871 11933
refl 11853
law 11935
subst 11856 11852 11849 11934 11936
+ 11819 1
+ 5 11928
= 11938 11939
spec 22 11801 8398
spec 11940 51 11941
subst 11848 11853 11850 11937 11942
subst 11848 11850 11840 11851 11943
refl 11844
law 11945
subst 11847 11843 11840 11944 11946
+ 11820 1
+ 5 11938
= 11948 11949
spec 22 11802 8398
spec 11950 51 11951
subst 11839 11844 11841 11947 11952
subst 11839 11841 11831 11842 11953
refl 11835
law 11955
subst 11838 11834 11831 11954 11956
+ 11821 1
+ 5 11948
= 11958 11959
spec 22 11803 8398
spec 11960 51 11961
subst 11830 11835 11832 11957 11962
subst 11830 11832 11805 11833 11963
refl 11826
law 11965
subst 11829 11825 11805 11964 11966
+ 11822 1
+ 51 11958
= 11968 11969
spec 10446 11804 10447
spec 11970 51 11971
subst 11824 11826 11806 11967 11972
s 11805
= 1 11823
+ 11805 0
s 11976
+ 11822 0
s 11978
= 11979 193
add0 11805
law 11981
refl 11977
law 11983
subst 11980 11976 11805 11982 11984
addS 11805 0
law 11986
subst 11824 11977 11974 11985 11987
refl 11815
law 11989
subst 11975 11815 11974 11988 11990
= 11812 193
= 11811 1
+ 1 11790
+ 1 11994
+ 51 11995
* 372 11996
+ 5 522
+ 5 11998
+ 51 11999
* 8613 12000
= 12001 1
+ 1 11800
+ 11996 12003
+ 5 11817
+ 12000 12005
= 12006 1
+ 11995 12003
+ 51 12008
+ 11999 12005
+ 51 12010
= 12011 372
= 12010 1
+ 11994 12003
+ 1 12014
+ 11998 12005
+ 5 12016
= 12017 8
= 12016 1
+ 11790 12003
+ 1 12020
+ 522 12005
+ 5 12022
= 12023 8
+ 522 8
+ 5 11861
= 12025 12026
spec 11868 1 11869
spec 12027 11800 12028
refl 12021
law 12030
subst 12024 12020 11802 12029 12031
+ 11998 1
= 12033 12026
spec 22 11790 8398
spec 12034 12003 12035
subst 12019 12021 11803 12032 12036
refl 12015
law 12038
subst 12018 12014 11803 12037 12039
+ 11999 1
+ 5 12033
= 12041 12042
spec 22 11994 8398
spec 12043 12003 12044
subst 12013 12015 11804 12040 12045
refl 12009
law 12047
subst 12012 12008 11804 12046 12048
+ 12000 1
+ 51 12041
= 12050 12051
spec 10446 11995 10447
spec 12052 12003 12053
subst 12007 12009 11805 12049 12054
* 51 11996
* 1 11996
+ 12056 12057
* 51 12000
* 5 12000
+ 12059 12060
= 12061 1
+ 11996 12057
+ 12000 12060
= 12064 12050
= 12060 1
* 1 11995
+ 52 12067
* 5 11999
+ 8449 12069
= 12070 1
+ 1 12067
+ 5 12069
= 12073 8
= 12069 1
* 1 11994
+ 11790 12076
* 5 11998
+ 522 12078
= 12079 11861
* 5 8
+ 522 59
= 12081 12082
spec 73 1 8502
spec 12083 11790 12084
refl 12077
law 12086
subst 12080 12076 11799 12085 12087
spec 12083 11994 12084
subst 12075 12077 11800 12088 12089
refl 12072
law 12091
subst 12074 12067 11800 12090 12092
+ 1 12069
= 12070 12094
refl 12068
law 12096
subst 12095 52 1 8510 12097
subst 12071 12072 12003 12093 12098
spec 8517 11995 8518
subst 12066 12068 12003 12099 12100
refl 12063
law 12102
subst 12065 12057 12003 12101 12103
+ 1 12060
= 12061 12105
= 12059 1
* 51 11995
+ 10571 12108
* 51 11999
+ 10571 12110
= 12111 1
+ 51 12108
+ 51 12110
= 12114 372
= 12110 1
* 51 11994
+ 55 12117
* 51 11998
+ 244 12119
= 12120 1
+ 1 12117
+ 5 12119
= 12123 8
= 12119 1
* 51 11790
+ 55 12126
* 51 522
+ 244 12128
= 12129 1
+ 1 12126
+ 5 12128
= 12132 8
spec 56 11790 1287
refl 12131
law 12135
subst 12133 12126 11790 12134 12136
+ 1 12128
= 12129 12138
refl 12127
law 12140
subst 12139 55 1 8999 12141
subst 12130 12131 11994 12137 12142
spec 9872 1 9873
spec 9871 11790 12144
subst 12125 12127 11994 12143 12145
refl 12122
law 12147
subst 12124 12117 11994 12146 12148
+ 1 12119
= 12120 12150
refl 12118
law 12152
subst 12151 55 1 8999 12153
subst 12121 12122 11995 12149 12154
spec 9871 11994 12144
subst 12116 12118 11995 12155 12156
refl 12113
law 12158
subst 12115 12108 11995 12157 12159
+ 1 12110
= 12111 12161
refl 12109
law 12163
subst 12162 10571 51 10586 12164
subst 12112 12113 11996 12160 12165
spec 10593 11995 10594
subst 12107 12109 11996 12166 12167
refl 12058
law 12169
subst 12106 12056 11996 12168 12170
subst 12062 12063 12004 12104 12171
spec 8617 1 8618
spec 8616 11996 12173
subst 12002 12058 12004 12172 12174
subst 12002 12004 11805 12055 12175
* 372 11807
* 8613 11810
= 12178 8614
= 11810 1
* 372 372
* 8613 8613
= 12182 1
+ 372 11994
spec 10445 11994 11035
* 1 372
+ 10591 12186
* 51 8613
* 5 8613
+ 12188 12189
= 12190 1
+ 372 12186
+ 8613 12189
= 12193 10444
= 12189 1
+ 52 11790
+ 8449 522
+ 1 522
= 12197 12198
refl 12196
law 12200
subst 12199 52 1 8510 12201
spec 8517 1 8518
subst 12195 12196 11994 12202 12203
refl 12192
law 12205
subst 12194 12186 11994 12204 12206
+ 1 12189
= 12190 12208
= 12188 1
+ 10571 244
= 12211 1
+ 51 55
+ 51 244
= 12214 372
refl 12213
law 12216
subst 12215 55 1 8999 12217
+ 1 244
= 12211 12219
refl 10592
law 12221
subst 12220 10571 51 10586 12222
subst 12212 12213 372 12218 12223
spec 10593 1 10594
subst 12210 10592 372 12224 12225
refl 12187
law 12227
subst 12209 10591 372 12226 12228
subst 12191 12192 12184 12207 12229
spec 8616 372 12173
subst 12183 12187 12184 12230 12231
subst 12183 12184 11996 12185 12232
* 372 193
* 8613 6
= 12235 8614
refl 12234
law 12237
subst 12236 193 372 11058 12238
* 1 6
= 11810 12240
refl 11807
law 12242
subst 12241 193 372 11058 12243
subst 12180 12234 12181 12239 12244
subst 12180 12181 11996 12233 12245
refl 12177
law 12247
subst 12179 11807 11996 12246 12248
* 1 11810
= 11811 12250
refl 11808
law 12252
subst 12251 193 372 11058 12253
subst 11993 12177 11997 12249 12254
subst 11993 11997 11805 12176 12255
refl 11809
law 12257
subst 11992 11808 11805 12256 12258
subst 11814 11974 11815 11991 12259
subst 11814 11815 11806 11973 12260
subst 11813 11809 11806 12261 12258
+ 51 372
+ 51 11994
* 12263 12264
+ 51 8613
+ 51 11998
* 12266 12267
= 12268 1
+ 1 12003
+ 51 12270
+ 12264 12271
+ 5 12005
+ 51 12273
+ 12267 12274
= 12275 1
+ 11994 12271
+ 51 12277
+ 11998 12274
+ 51 12279
= 12280 372
= 12279 1
+ 11790 12271
+ 1 12283
+ 522 12274
+ 5 12285
= 12286 8
= 12285 1
+ 11790 12270
+ 51 12289
+ 522 12273
+ 51 12291
= 12292 372
= 12291 1
spec 12027 12003 12028
subst 12294 12021 11803 12032 12295
refl 12290
law 12297
subst 12293 12289 11803 12296 12298
spec 11863 12270 11870
subst 12288 12290 11831 12299 12300
refl 12284
law 12302
subst 12287 12283 11831 12301 12303
spec 12034 12271 12035
subst 12282 12284 11832 12304 12305
subst 12282 11832 11805 11833 12306
refl 12278
law 12308
subst 12281 12277 11805 12307 12309
+ 12267 1
+ 51 12033
= 12311 12312
spec 10446 11994 10447
spec 12313 12271 12314
subst 12276 12278 11806 12310 12315
* 51 12264
* 372 12264
+ 12317 12318
* 51 12267
* 8613 12267
+ 12320 12321
= 12322 1
+ 12264 12318
+ 12267 12321
= 12325 12311
= 12321 1
+ 1 11799
+ 12264 12328
+ 5 11816
+ 12267 12330
= 12331 1
+ 11994 12328
+ 51 12333
+ 11998 12330
+ 51 12335
= 12336 372
= 12335 1
+ 11790 12328
+ 1 12339
+ 522 12330
+ 5 12341
= 12342 8
spec 12027 11799 12028
refl 12340
law 12345
subst 12343 12339 12003 12344 12346
spec 12034 12328 12035
subst 12338 12340 12270 12347 12348
refl 12334
law 12350
subst 12337 12333 12270 12349 12351
spec 12313 12328 12314
subst 12332 12334 12271 12352 12353
* 1 12264
+ 12317 12355
* 5 12267
+ 12320 12357
= 12358 1
+ 12264 12355
+ 12267 12357
= 12361 12311
= 12357 1
+ 52 12076
+ 8449 12078
= 12365 1
+ 1 12076
+ 5 12078
= 12368 8
refl 12367
law 12370
subst 12369 12076 11799 12085 12371
+ 1 12078
= 12365 12373
refl 12364
law 12375
subst 12374 52 1 8510 12376
subst 12366 12367 12328 12372 12377
spec 8517 11994 8518
subst 12363 12364 12328 12378 12379
refl 12360
law 12381
subst 12362 12355 12328 12380 12382
+ 1 12357
= 12358 12384
= 12320 1
+ 10571 12117
+ 10571 12119
= 12388 1
+ 51 12117
+ 51 12119
= 12391 372
refl 12390
law 12393
subst 12392 12117 11994 12146 12394
= 12388 12150
refl 12387
law 12397
subst 12396 10571 51 10586 12398
subst 12389 12390 12264 12395 12399
spec 10593 11994 10594
subst 12386 12387 12264 12400 12401
refl 12356
law 12403
subst 12385 12317 12264 12402 12404
subst 12359 12360 12329 12383 12405
spec 8616 12264 12173
subst 12327 12356 12329 12406 12407
subst 12327 12329 12271 12354 12408
refl 12324
law 12410
subst 12326 12318 12271 12409 12411
+ 1 12321
= 12322 12413
refl 12319
law 12415
subst 12414 12317 12264 12402 12416
subst 12323 12324 12272 12412 12417
* 12266 1
+ 55 8614
= 12419 12420
spec 8617 372 8618
spec 12421 12264 12422
subst 12269 12319 12272 12418 12423
subst 12269 12272 11806 12316 12424
* 193 1
s 12426
* 12263 12427
* 12266 11796
= 12429 12419
= 11796 1
+ 11994 51
+ 11998 51
= 12433 1
+ 51 11790
+ 1 12435
spec 9904 11790 9906
+ 11790 51
+ 1 12438
+ 522 51
+ 5 12440
= 12441 8
= 11861 12198
spec 15 11790 1287
spec 12443 51 12444
refl 12439
law 12446
subst 12442 12438 12435 12445 12447
spec 12034 51 12035
subst 12434 12439 12436 12448 12449
subst 12434 12436 12264 12437 12450
s 11994
= 1 12433
+ 11994 0
s 12454
+ 11998 0
s 12456
= 12457 193
add0 11994
law 12459
refl 12455
law 12461
subst 12458 12454 11994 12460 12462
addS 11994 0
law 12464
subst 12434 12455 12452 12463 12465
refl 12432
law 12467
subst 12453 12432 12452 12466 12468
= 11796 193
= 11795 1
* 372 1
* 8613 5
= 12473 1
+ 55 11790
+ 244 522
= 12476 12198
refl 12475
law 12478
subst 12477 55 1 8999 12479
spec 8616 1 12173
subst 12474 12475 11994 12480 12481
= 11795 64
refl 12426
law 12484
subst 12483 193 372 11058 12485
subst 12471 12472 11994 12482 12486
refl 12427
law 12488
subst 12470 12426 11994 12487 12489
subst 12431 12452 12432 12469 12490
subst 12431 12432 12264 12451 12491
refl 12428
law 12493
subst 12430 12427 12264 12492 12494
* 1 11796
= 11797 12496
s 193
= 5345 1
+ 372 51
+ 8613 51
= 12501 1
+ 51 11039
+ 51 11010
= 12504 372
refl 12503
law 12506
subst 12505 11039 372 11041 12507
spec 10445 51 11035
subst 12502 12503 12263 12508 12509
s 372
= 1 12501
+ 372 0
s 12513
+ 8613 0
s 12515
= 12516 193
add0 372
law 12518
refl 12514
law 12520
subst 12517 12513 372 12519 12521
addS 372 0
law 12523
subst 12502 12514 12511 12522 12524
refl 12500
law 12526
subst 12512 12500 12511 12525 12527
= 5345 193
refl 12498
law 12530
subst 12529 193 372 11058 12531
subst 12499 12511 12500 12528 12532
subst 12499 12500 12263 12510 12533
* 12498 12427
refl 12535
law 12536
subst 12497 12498 12263 12534 12537
subst 11798 12428 12265 12495 12538
subst 11798 12265 11806 12425 12539
subst 11798 11806 11809 12262 12540
subst 11793 193 5 11794 12541
mp 11786 11787 12542
intro 12543
mp 11783 1287 12544
intro 12545
gen 12546
mp 196 11776 12547
intro 12548
dne 12549
intro 12550
gen 12551
mp 530 11774 12552
intro 12553
spec 198 1 1287
mp 376 2301 1287
mp 2297 12556 2314
intro 12557
mp 192 12555 12558
intro 12559
gen 12560
mp 521 12554 12561
intro 12562
imp 508 89
all 12564
= 7049 17
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
imp 788 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
* 193 5
spec 498 12576 1287
spec 12575 17 12577
imp 796 89
all 12579
imp 12580 89
spec 12579 1 1287
imp 7056 796
* 559 1
+ 12584 5
= 12585 259
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 4817 12590
imp 12591 89
imp 12592 4826
all 12593
= 501 696
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
imp 269 12599
imp 12600 89
= 696 271
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 269 12606
imp 12607 89
imp 12601 12608
all 12609
all 12610
spec 512 112 1287
spec 12611 17 12612
spec 12594 5 12613
spec 12583 1 12614
mp 508 12615 1287
mp 278 12582 12616
intro 12617
mp 12581 1287 12618
intro 12619
gen 12620
mp 12565 12578 12621
intro 12622
dne 12623
gen 12624
gen 12625
gen 12626
mp 519 12563 12627
intro 12628
mp 507 1287 7195
intro 12630
dne 12631
mp 269 1287 12632
mp 505 1287 1287
intro 12634
intro 12635
mp 507 1287 12636
intro 12637
dne 12638
spec 642 1 1287
= 337 1
= 1 7208
subst 12642 501 127 1287 7219
subst 12641 501 271 7220 12643
mp 272 12640 12644
intro 12645
mp 644 1287 12646
intro 12647
gen 12648
mp 504 12639 12649
intro 12650
dne 12651
mp 275 12633 12652
intro 12653
intro 12654
gen 12655
gen 12656
gen 12657
gen 12658
mp 513 12629 12659
intro 12660
= 487 168
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 485 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 497 12671
all 12672
= 7 168
imp 12674 89
all 12675
imp 12676 89
+ 11777 5
= 12678 0
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12677 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
ind 497
+ 58 0
= 12690 0
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
imp 430 12695
imp 12696 89
spec 12686 0 1287
mp 430 1287 10976
* 193 0
+ 12700 0
= 12701 0
spec 12692 0 1287
* 6 0
+ 12704 0
= 12705 1
mul0 193
law 12707
add0 12700
law 12709
subst 12706 12700 0 12708 12710
mp 12702 12703 12711
intro 12712
mp 12694 12699 12713
intro 12714
mp 12697 12698 12715
intro 12716
mp 12688 12689 12717
+ 743 5
= 12719 303
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 10072 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
mp 491 1287 1287
intro 12730
intro 12731
mp 493 1287 12732
intro 12733
dne 12734
+ 7257 5
= 12736 305
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
imp 10159 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
= 6 303
imp 12747 89
= 5041 305
imp 12749 89
all 12750
imp 12751 89
+ 743 168
= 12753 303
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 12752 12758
imp 12759 89
spec 12744 6 1287
imp 11009 89
= 5046 5
imp 12763 89
all 12764
imp 12765 89
imp 12762 12766
imp 2014 12767
spec 210 6 1287
spec 12768 303 12769
mp 6380 12770 1287
mp 12748 12771 1287
mp 12752 1287 12772
+ 486 6
= 12774 168
spec 12755 1 1287
+ 306 168
= 12777 1
s 487
s 7241
= 12780 193
refl 12779
law 12782
subst 12781 487 17 1287 12783
addS 486 5
law 12785
subst 12778 12779 168 12784 12786
mp 12775 12776 12787
intro 12788
mp 12757 12773 12789
intro 12790
mp 12760 12761 12791
intro 12792
mp 12746 1287 12793
intro 12794
+ 743 0
= 12796 303
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 7974 12801
imp 12802 89
spec 12744 0 1287
spec 430 112 1287
mp 7974 1287 12805
* 303 193
+ 12807 0
= 12808 168
spec 12798 193 1287
+ 7680 0
= 12811 1
+ 486 303
= 7525 1
+ 64 1
+ 64 168
= 12815 12816
= 1 305
subst 1915 6 303 1287 1917
refl 303
law 12820
subst 12818 303 6 12819 12821
+ 58 6
refl 12823
law 12824
subst 12817 6 303 12822 12825
subst 12814 12774 168 12787 12826
mulS 303 1
law 12828
add0 12807
law 12830
subst 12812 12807 12813 12829 12831
subst 12812 12813 168 12827 12832
mp 12809 12810 12833
intro 12834
mp 12800 12806 12835
intro 12836
mp 12803 12804 12837
intro 12838
mp 12746 1287 12839
intro 12840
mp 12748 12795 12841
intro 12842
dne 12843
mp 12746 1287 12844
intro 12845
gen 12846
mp 490 12735 12847
intro 12848
dne 12849
intro 12850
mp 493 1287 7415
intro 12852
dne 12853
mp 485 12851 12854
mp 12729 1287 12855
intro 12856
gen 12857
mp 496 1287 12858
intro 12859
dne 12860
intro 12861
gen 12862
mp 12673 12718 12863
gen 12864
mp 499 12661 12865
intro 12866
= 8 303
imp 12868 89
all 12869
imp 12870 89
imp 12871 467
imp 376 12872
all 12873
imp 12874 471
imp 12875 89
imp 12876 89
imp 376 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 479 12882
all 12883
= 8 0
imp 12885 89
all 12886
imp 12887 89
imp 12888 467
imp 376 12889
all 12890
imp 12891 200
imp 12892 89
imp 12893 89
imp 376 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
ind 479
= 59 168
imp 12901 89
all 12902
imp 12903 89
imp 12888 12904
imp 376 12905
all 12906
imp 102 89
imp 12907 12908
imp 12909 89
imp 12910 89
imp 430 12911
imp 12912 89
spec 12897 193 1287
= 372 0
imp 12915 89
all 12916
imp 12917 89
spec 181 0 1287
spec 1900 1 1901
spec 1899 0 12920
mp 376 12921 1287
mp 12888 12922 1287
mp 12918 12919 12923
intro 12924
dne 12925
intro 12926
intro 12927
gen 12928
mp 12907 1287 12929
mp 102 12930 7031
intro 12931
mp 12910 12699 12932
intro 12933
mp 12913 12914 12934
intro 12935
mp 12899 12900 12936
= 8 305
imp 12938 89
all 12939
imp 12940 89
imp 12941 467
imp 376 12942
all 12943
imp 807 89
imp 12944 12945
imp 12946 89
imp 12947 89
imp 376 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
* 5 168
= 372 12954
imp 12955 89
all 12956
imp 12957 89
* 17 303
= 59 12959
imp 12960 89
all 12961
imp 12962 89
imp 12871 12963
imp 376 12964
all 12965
= 113 12954
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 12966 12971
imp 12972 89
imp 12973 89
imp 12958 12974
imp 12975 89
spec 12951 12240 1287
= 372 168
imp 12978 89
all 12979
imp 12980 89
spec 441 6 2467
mp 376 12982 1287
spec 430 5 1287
mp 12981 12983 12984
mp 12958 1287 12985
imp 1915 89
= 70 112
imp 12988 89
all 12989
imp 12990 89
= 70 148
imp 12992 89
all 12993
imp 12994 89
imp 12991 12995
spec 455 1 1287
spec 454 5 12997
spec 12996 168 12998
imp 546 594
imp 376 13000
spec 13001 1 1287
mp 376 13002 1287
spec 457 17 10279
spec 209 168 10277
mp 12871 13005 1287
mp 12987 13006 1287
mp 485 13004 13007
mp 463 13003 13008
mp 467 12999 13009
mp 12963 1287 13010
intro 13011
= 64 12954
spec 12961 5 1287
= 4683 12959
subst 2311 1 168 1287 2313
* 1 303
= 486 13017
spec 66 168 1287
spec 13018 5 13019
subst 13015 168 1 13016 13020
mp 13013 13014 13021
intro 13022
mp 12963 1287 13023
intro 13024
mp 12987 13012 13025
intro 13026
dne 13027
intro 13028
intro 13029
gen 13030
mp 12966 1287 13031
= 8 12954
imp 13033 89
all 13034
imp 13035 89
spec 6181 1 6182
spec 7915 12240 13037
mp 121 13038 1287
spec 382 1 1287
spec 381 6 13040
mp 12981 13041 12984
mp 13036 13039 13042
mp 12970 13032 13043
intro 13044
mp 12973 12986 13045
intro 13046
mp 12976 12977 13047
intro 13048
intro 13049
mp 121 1287 1287
intro 13051
intro 13052
mp 472 1287 13053
intro 13054
dne 13055
mp 121 13050 13056
intro 13057
mp 470 1287 1287
intro 13059
intro 13060
mp 472 1287 13061
intro 13062
dne 13063
mp 470 13058 13064
intro 13065
mp 473 1287 1287
intro 13067
intro 13068
mp 475 1287 13069
intro 13070
dne 13071
mp 473 13066 13072
intro 13073
mp 475 1287 6337
intro 13075
dne 13076
mp 376 13074 13077
intro 13078
mp 476 13079 1287
mp 12953 1287 13080
intro 13081
gen 13082
mp 478 1287 13083
intro 13084
dne 13085
intro 13086
gen 13087
mp 12884 12937 13088
gen 13089
mp 481 12867 13090
intro 13091
+ 3400 1
= 13093 11010
imp 13094 89
all 13095
imp 13096 89
= 3455 18
imp 13098 89
all 13099
imp 13100 89
imp 13101 1604
all 13102
spec 166 5 1287
spec 13103 1 13104
spec 164 51 13105
= 169 11010
imp 13107 89
all 13108
imp 13109 89
= 13093 168
imp 13111 89
all 13112
imp 13113 89
+ 3405 1
= 13115 303
imp 13116 89
all 13117
imp 13118 89
= 13115 5
imp 13120 89
all 13121
imp 13122 89
imp 2014 13123
imp 13119 13124
+ 3442 1
= 13126 17
imp 13127 89
all 13128
imp 13129 89
= 13126 5
imp 13131 89
all 13132
imp 13133 89
imp 108 13134
imp 13130 13135
all 13136
spec 125 11010 1287
spec 13137 6 13138
spec 13125 11039 13139
= 11010 6
imp 11013 13123
spec 110 11010 1287
spec 13142 6 13143
subst 1915 6 8613 11028 1917
subst 11013 8613 6 13145 11011
mp 13141 13144 13146
mp 13114 13140 13147
= 7 11010
imp 13149 89
all 13150
imp 13151 89
= 304 168
imp 13153 89
all 13154
imp 13155 89
imp 186 2014
imp 13156 13157
spec 2023 193 2024
spec 13158 11039 13159
mp 173 13160 1287
= 193 11039
imp 11038 186
spec 110 193 1287
spec 13163 11039 13164
subst 11042 11039 372 11041 11056
subst 11038 372 11039 13166 11058
mp 13162 13165 13167
mp 13152 13161 13168
mp 13110 13148 13169
mp 13097 13106 13170
intro 13171
gen 13172
gen 13173
mp 459 13092 13174
intro 13175
= 2503 531
imp 13177 89
all 13178
imp 13179 89
* 112 64
= 13181 69
spec 13178 64 1287
* 127 9092
= 13184 1
* 444 5
* 2605 17
= 13187 4683
refl 13186
law 13189
subst 13188 444 17 1287 13190
= 1 13187
spec 3316 5 3323
subst 13192 13186 13181 13193 13190
subst 13185 13186 69 13191 13194
mp 13182 13183 13195
intro 13196
mp 13180 1287 13197
intro 13198
gen 13199
mp 447 1287 13200
intro 13201
dne 13202
intro 13203
gen 13204
gen 13205
gen 13206
mp 456 13176 13207
intro 13208
+ 10571 1
= 13210 69
imp 13211 89
all 13212
imp 13213 89
= 372 10571
imp 13215 89
all 13216
imp 13217 89
= 13210 5
imp 13219 89
all 13220
imp 13221 89
imp 13222 376
imp 13218 13223
spec 1900 10571 1901
spec 13224 59 13225
= 51 10571
= 51 1
imp 13228 376
spec 110 51 1287
spec 13229 10571 13230
= 1 10571
refl 10571
law 13233
subst 13232 10571 51 10586 13234
mp 13227 13231 13235
mp 13218 13226 13236
= 13210 148
imp 13238 89
all 13239
imp 13240 89
imp 376 13241
imp 671 13242
= 7985 2605
imp 13244 89
all 13245
imp 13246 89
imp 108 13247
imp 542 13248
all 13249
spec 8000 5 8001
spec 13250 51 13251
spec 13243 1 13252
mp 435 13253 1287
mp 376 13254 1287
mp 13214 13237 13255
intro 13256
intro 13257
gen 13258
gen 13259
mp 443 13209 13260
intro 13261
imp 97 430
spec 175 0 1287
spec 13263 1 13264
mp 97 13265 10054
gen 13266
mp 431 13262 13267
intro 13268
= 51 251
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 249 13274
imp 13275 89
= 51 271
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 269 13281
imp 13282 89
s 3299
+ 13284 1
= 13285 285
imp 13286 89
all 13287
imp 13288 89
+ 290 3299
= 51 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13289 13295
imp 13296 89
imp 13283 13297
imp 395 13298
all 13299
all 13300
imp 13276 89
imp 13301 13302
imp 13303 89
imp 13304 89
imp 13276 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
spec 423 51 1287
s 10571
= 224 13312
imp 13313 89
all 13314
imp 13315 89
* 1 13312
+ 13317 51
= 51 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13316 13323
imp 13324 89
* 168 51
s 13326
= 7 13327
imp 13328 89
all 13329
imp 13330 89
* 1 13327
+ 13332 5
= 51 13333
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
imp 13331 13338
imp 13339 89
s 9068
+ 13341 1
* 283 51
s 13343
= 13342 13344
imp 13345 89
all 13346
imp 13347 89
* 1 13344
+ 13349 9068
= 51 13350
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 13348 13355
imp 13356 89
imp 13340 13357
imp 395 13358
all 13359
all 13360
imp 13325 89
imp 13361 13362
imp 13363 89
imp 13364 89
imp 13325 13365
imp 13366 89
spec 13308 51 1287
+ 223 0
= 13369 13312
spec 13314 0 1287
= 13369 1
+ 51 51
= 1 13312
= 13312 1
= 1 13373
= 13373 1
+ 51 0
s 13378
= 13379 193
add0 51
law 13381
refl 13379
law 13383
subst 13380 13378 51 13382 13384
addS 51 0
law 13386
subst 13377 13379 223 13385 13387
refl 13373
law 13389
subst 13376 13373 223 13388 13390
= 13312 193
refl 13312
law 13393
subst 13392 10571 51 10586 13394
subst 13375 223 13373 13391 13395
subst 13374 13312 13373 13396 13394
+ 13373 0
add0 13373
law 13399
= 13369 11044
refl 13369
law 13402
subst 13401 223 13373 13391 13403
subst 13372 13398 13373 13400 13404
subst 13372 13373 13312 13397 13405
mp 13370 13371 13406
intro 13407
mp 13316 1287 13408
* 0 13312
+ 13410 51
= 51 13411
spec 13320 0 1287
= 1 13411
= 13411 1
+ 0 51
spec 3 51 1287
= 13411 11039
= 13410 1
* 0 13373
spec 49 13373 1287
= 13410 48
refl 13410
law 13423
subst 13422 13312 13373 13396 13424
subst 13419 13420 0 13421 13425
refl 13411
law 13427
subst 13418 13410 0 13426 13428
subst 13415 13416 51 13417 13429
subst 13414 13411 51 13430 13428
mp 13412 13413 13431
intro 13432
mp 13322 13409 13433
intro 13434
mp 13325 1287 13435
mp 13361 1287 6430
mp 13325 13437 13435
intro 13438
mp 13364 13436 13439
intro 13440
mp 13367 13368 13441
intro 13442
mp 13310 13311 13443
intro 13444
gen 13445
mp 426 13269 13446
intro 13447
+ 148 1
= 13449 17
imp 13450 89
all 13451
imp 13452 89
= 113 148
imp 13454 89
all 13455
imp 13456 89
= 128 146
imp 13458 89
all 13459
imp 13460 89
= 147 5
imp 13462 89
all 13463
imp 13464 89
imp 13465 807
imp 13461 13466
spec 6181 70 6182
spec 13467 5 13468
= 128 2605
imp 13470 89
all 13471
imp 13472 89
imp 376 13473
spec 382 17 1287
spec 13474 1 13475
imp 2298 376
imp 97 13477
spec 210 0 1287
spec 13478 1 13479
mp 97 13480 10054
refl 0
law 13482
subst 191 0 1 1287 13483
mp 191 1287 13484
intro 13485
mp 2298 13481 13486
mp 376 13476 13487
mp 13457 13469 13488
= 148 1
imp 13490 13465
spec 110 70 1287
spec 13491 5 13492
mp 384 13493 1287
mp 13453 13489 13494
intro 13495
= 5 0
* 17 0
mul0 17
law 13499
= 148 444
refl 70
law 13502
subst 13501 1 0 1287 13503
subst 13490 13498 0 13500 13504
= 1 148
subst 13506 70 5 1287 13503
subst 3760 70 0 13505 13507
mp 13497 1287 13508
intro 13509
mp 192 13496 13510
mp 117 1287 13511
intro 13512
gen 13513
mp 386 1287 13514
intro 13515
dne 13516
intro 13517
intro 13518
gen 13519
gen 13520
mp 391 13448 13521
intro 13522
+ 8452 1
= 13524 69
imp 13525 89
all 13526
imp 13527 89
= 25 8452
imp 13529 89
all 13530
imp 13531 89
= 113 9273
imp 13533 89
all 13534
imp 13535 89
+ 9273 1
= 13537 5
imp 13538 89
all 13539
imp 13540 89
imp 13541 121
imp 13536 13542
spec 7916 8449 7917
spec 13543 59 13544
= 5 8449
imp 3760 121
spec 110 5 1287
spec 13547 8449 13548
= 1 8452
refl 8449
law 13551
subst 13550 8449 5 3102 13552
mp 13546 13549 13553
mp 13532 13545 13554
= 13537 148
imp 13556 89
all 13557
imp 13558 89
imp 376 13559
imp 10094 13560
= 147 2605
imp 13562 89
all 13563
imp 13564 89
imp 108 13565
imp 7966 13566
all 13567
* 337 17
+ 13569 1
= 13570 148
imp 13571 89
all 13572
imp 13573 89
imp 108 13574
imp 1616 13575
all 13576
all 13577
spec 157 5 1287
spec 13578 5 13579
spec 13568 51 13580
spec 13561 1 13581
mp 6372 13582 6374
mp 376 13583 1287
mp 13528 13555 13584
intro 13585
gen 13586
gen 13587
mp 383 13523 13588
intro 13589
mp 359 1287 1287
intro 13591
intro 13592
mp 361 2102 13593
intro 13594
dne 13595
mp 228 13596 1287
mp 232 13597 1287
intro 13598
intro 13599
intro 13600
gen 13601
gen 13602
gen 13603
mp 371 13590 13604
intro 13605
imp 2311 89
spec 209 5 10277
imp 471 463
spec 206 5 1287
spec 13609 1 13610
mp 200 13611 1287
mp 204 13608 13612
spec 13547 1 13548
subst 2311 1 5 1287 2313
mp 104 13614 13615
mp 108 1287 13616
intro 13617
mp 13607 13613 13618
intro 13619
gen 13620
gen 13621
mp 222 13606 13622
intro 13623
spec 2023 1 2024
spec 10048 5 13625
spec 5330 1 5331
mp 108 13627 1287
mp 187 13628 1287
mp 186 13626 13629
mp 204 13630 1287
mp 2005 2006 13631
intro 13632
dne 13633
intro 13634
intro 13635
gen 13636
gen 13637
mp 215 13624 13638
intro 13639
mp 192 12555 1287
= 735 112
imp 13642 89
all 13643
imp 13644 89
spec 13643 1 1287
+ 305 5
= 13647 1
= 1 133
refl 135
law 13650
subst 13649 135 17 1287 13651
subst 2028 17 135 13652 2040
= 13647 128
+ 51 3401
+ 112 193
+ 127 6
= 1 13657
= 13657 1
+ 127 8613
= 13660 1
+ 51 3454
= 13662 372
spec 8843 1 8844
refl 3433
law 13665
subst 13663 113 3401 13664 13666
+ 127 372
+ 51 128
= 13668 13669
spec 8855 51 8856
spec 13670 1 13671
subst 13661 3433 13655 13667 13672
= 13657 128
refl 13656
law 13675
subst 13674 193 372 11058 13676
subst 13659 3432 13655 13673 13677
subst 13658 13656 13655 13678 13676
+ 3374 1
+ 3430 5
= 13681 1
+ 3430 1
= 13683 13669
spec 10446 112 10447
spec 13684 1 13685
subst 13682 3433 13655 13667 13686
= 13647 13
refl 304
law 13689
subst 13688 303 3374 9447 13690
subst 13648 13680 13655 13687 13691
subst 13648 13655 13656 13679 13692
subst 13654 193 5 11794 13693
subst 13648 135 17 13653 13694
mp 10043 13646 13695
intro 13696
mp 13645 1287 13697
intro 13698
gen 13699
mp 196 13641 13700
intro 13701
dne 13702
mp 10046 1287 13703
intro 13704
= 112 113
subst 13706 0 1 2314 3141
subst 4559 25 5 1287 13707
mp 37 1287 13708
intro 13709
dne 13710
mp 10046 1287 13711
intro 13712
mp 192 13705 13713
intro 13714
dne 13715
mp 10046 1287 13716
intro 13717
gen 13718
mp 107 1287 13719
intro 13720
dne 13721
intro 13722
intro 13723
gen 13724
gen 13725
mp 211 13640 13726
intro 13727
imp 186 89
= 8 168
imp 13730 89
all 13731
imp 13732 89
imp 13729 13733
all 13734
imp 206 13735
all 13736
imp 97 89
imp 13738 12888
all 13739
ind 206
mp 97 1287 10054
intro 13742
dne 13743
intro 13744
gen 13745
mp 13740 13741 13746
= 25 303
imp 13748 89
all 13749
imp 13750 89
spec 175 1 1287
spec 174 17 13752
imp 12945 546
spec 13754 1 1287
mp 121 1573 1287
subst 1549 193 5 11794 13756
mp 10046 1287 13757
intro 13758
mp 471 13755 13759
mp 463 13753 13760
subst 12941 193 5 11794 13761
mp 13751 1287 13762
intro 13763
gen 13764
mp 196 13641 13765
intro 13766
dne 13767
mp 13733 1287 13768
intro 13769
spec 97 6 1287
subst 12871 0 1 2314 13771
mp 13733 1287 13772
intro 13773
mp 192 13770 13774
intro 13775
dne 13776
intro 13777
gen 13778
intro 13779
gen 13780
mp 13737 13747 13781
mp 207 13728 13782
intro 13783
= 193 0
imp 13785 89
= 6 193
imp 13787 89
all 13788
imp 13789 89
imp 13786 13790
imp 198 13791
all 13792
= 0 0
imp 13794 89
= 0 193
imp 13796 89
all 13797
imp 13798 89
imp 13795 13799
ind 198
mp 13794 1287 13483
intro 13802
dne 13803
intro 13804
mp 13800 13801 13805
= 193 193
spec 13788 1 1287
refl 193
law 13809
mp 13807 13808 13810
intro 13811
intro 13812
intro 13813
gen 13814
mp 13793 13806 13815
mp 199 13784 13816
intro 13817
mp 186 13626 1287
spec 110 1 1287
spec 109 5 13820
subst 2457 5 1 1287 2465
mp 2311 13821 13822
mp 204 13819 13823
mp 2005 2006 13824
intro 13825
intro 13826
gen 13827
gen 13828
mp 190 13818 13829
intro 13830
nz 1
law 13832
+ 5 193
= 13834 11014
+ 1 6
= 13836 11044
= 6 0
imp 13837 13838
+ 1 168
= 13840 13
= 168 5
imp 13841 13842
all 13843
spec 46 193 1287
spec 13844 0 13845
spec 13839 5 13846
+ 17 6
= 13848 1
= 1 3134
refl 11014
law 13851
subst 13850 11014 5 11018 13852
subst 10994 5 11014 13853 1287
+ 17 8613
= 13855 1
+ 17 372
= 13857 11003
spec 8697 51 8698
spec 13858 1 13859
subst 13856 9903 10991 11001 13860
= 13848 25
refl 13834
law 13863
subst 13862 193 372 11058 13864
subst 13849 9902 10991 13861 13865
subst 13849 10991 7 11033 13866
subst 13849 7 11014 13854 13867
mp 13835 13847 13868
mp 13785 13833 13869
mp 89 1287 13870
intro 13871
gen 13872
mp 179 1287 13873
intro 13874
dne 13875
intro 13876
gen 13877
mp 182 13831 13878
intro 13879
spec 13154 1 1287
+ 303 5
= 13882 193
= 1 135
refl 25
law 13885
subst 13884 25 5 1287 13886
subst 2457 5 25 13887 2465
= 13882 1
+ 51 42
s 25
s 135
= 1 13892
= 13892 1
+ 42 51
+ 5 112
+ 13896 51
= 13897 1
+ 1 3372
spec 9904 17 9906
+ 1 3400
+ 5 3405
= 13902 8
refl 13901
law 13904
subst 13903 3400 3372 3404 13905
+ 13896 1
= 13907 8695
spec 22 17 8398
spec 13908 51 13909
subst 13898 13901 13899 13906 13910
subst 13898 13899 13890 13900 13911
s 42
= 1 13897
+ 42 0
s 13915
+ 13896 0
s 13917
= 13918 193
add0 42
law 13920
refl 13916
law 13922
subst 13919 13915 42 13921 13923
addS 42 0
law 13925
subst 13898 13916 13913 13924 13926
refl 13895
law 13928
subst 13914 13895 13913 13927 13929
= 13892 193
spec 3402 1 3403
refl 13891
law 13933
subst 13931 25 42 13932 13934
subst 13894 13913 13895 13930 13935
subst 13894 13895 13890 13912 13936
subst 13893 13891 13890 13937 13934
+ 3374 5
= 13939 1
+ 51 135
= 13941 372
refl 11003
law 13943
subst 13942 25 42 13932 13944
= 13680 3433
spec 10446 17 10447
spec 13946 1 13947
subst 13940 11003 13890 13945 13948
= 13882 13
refl 169
law 13951
subst 13950 168 3372 3420 13952
subst 13889 11002 13890 13949 13953
subst 13889 13890 13891 13938 13954
subst 13883 25 5 13888 13955
mp 170 13881 13956
intro 13957
mp 13156 1287 13958
intro 13959
gen 13960
mp 107 1287 13961
intro 13962
dne 13963
intro 13964
gen 13965
gen 13966
mp 176 13880 13967
intro 13968
spec 130 1 1287
+ 113 5
= 13971 18
= 3455 113
= 3454 112
imp 13973 13974
= 5880 8
= 5879 5
imp 13976 13977
all 13978
spec 40 113 1287
spec 13979 17 13980
spec 13975 5 13981
+ 3454 17
= 13983 1
+ 1 13896
+ 133 5
= 1 13986
= 13986 1
+ 3367 5
= 13989 1
+ 5 3401
spec 32 112 8713
+ 17 3454
= 13993 25
refl 8695
law 13995
subst 13994 113 3401 13664 13996
+ 3367 1
+ 17 128
= 13998 13999
spec 8355 112 8356
spec 14000 1 14001
subst 13990 8695 13991 13997 14002
subst 13990 13991 13985 13992 14003
= 13986 13
spec 8843 5 8844
refl 159
law 14007
subst 14005 135 13896 14006 14008
subst 13988 13907 13985 14004 14009
subst 13987 159 13985 14010 14008
+ 3401 5
+ 5 127
+ 14013 17
= 14014 1
+ 1 135
+ 5 133
= 14017 8
refl 14016
law 14019
subst 14018 135 13896 14006 14020
+ 14013 1
= 14022 3436
spec 22 112 8398
spec 14023 5 14024
subst 14015 14016 13985 14021 14025
= 13983 42
refl 13971
law 14028
subst 14027 113 3401 13664 14029
subst 13984 14012 13985 14026 14030
subst 13984 13985 159 14011 14031
subst 13984 159 18 1287 14032
mp 13972 13982 14033
mp 114 13970 14034
intro 14035
mp 132 1287 14036
intro 14037
gen 14038
mp 162 1287 14039
intro 14040
dne 14041
intro 14042
gen 14043
gen 14044
gen 14045
mp 167 13969 14046
intro 14047
+ 1159 1
= 14049 146
imp 14050 89
all 14051
imp 14052 89
+ 3217 1
= 14054 1159
imp 14055 89
all 14056
imp 14057 89
+ 9068 2503
+ 1159 14059
= 14060 146
spec 14056 14059 1287
+ 4852 64
+ 3217 14063
= 14064 1109
= 1 8242
refl 653
law 14067
subst 14066 653 127 1287 14068
subst 7210 127 653 14069 7212
* 8242 5
+ 4852 14071
+ 3217 14072
* 8242 1
= 14073 14074
= 1 3454
refl 113
law 14077
subst 14076 113 17 1287 14078
subst 2028 17 113 14079 2040
= 14073 1
+ 9068 948
+ 2443 14082
+ 64 14083
* 653 113
* 8242 3454
= 1 14086
= 14086 1
+ 5 337
* 14089 3401
+ 17 259
* 14091 14013
= 14092 1
+ 64 9068
+ 2443 948
+ 14094 14095
+ 9092 4852
+ 988 4760
+ 14097 14098
= 14099 1
+ 9068 14095
+ 64 14101
+ 4852 14098
+ 9092 14103
= 14104 9110
+ 4852 8325
+ 988 10431
= 14106 14107
spec 11465 2443 11466
spec 14108 948 14109
refl 14102
law 14111
subst 14105 14101 14083 14110 14112
+ 14097 1
+ 9092 10431
= 14114 14115
spec 9220 9068 9221
spec 14116 14095 14117
subst 14100 14102 14084 14113 14118
* 5 3401
* 337 3401
+ 14120 14121
* 17 14013
* 259 14013
+ 14123 14124
= 14125 1
+ 14094 14121
+ 14097 14124
= 14128 14114
= 14124 1
+ 2508 1159
+ 8920 3217
= 14132 1
+ 2443 1159
+ 988 3217
= 14135 8325
spec 8927 112 8928
refl 14134
law 14138
subst 14136 1159 948 14137 14139
+ 1 3217
= 14132 14141
refl 14131
law 14143
subst 14142 2508 2443 8929 14144
subst 14133 14134 14095 14140 14145
* 259 8
+ 8920 8926
= 14147 14148
* 696 8
* 696 5
+ 14151 11609
= 14150 14152
all 14153
spec 74 337 1287
spec 14154 1 14155
spec 14149 112 14156
subst 14130 14131 14095 14146 14157
refl 14127
law 14159
subst 14129 14121 14095 14158 14160
+ 1 14124
= 14125 14162
= 14123 1
+ 59 9068
+ 69 4852
= 14166 11302
refl 14165
law 14168
subst 14167 59 64 10491 14169
spec 8466 1 8467
spec 72 112 14171
subst 14164 14165 14094 14170 14172
refl 14122
law 14174
subst 14163 14120 14094 14173 14175
subst 14126 14127 14096 14161 14176
* 14091 1
+ 70 8926
= 14178 14179
* 135 1
+ 444 59
= 14181 14182
all 14183
spec 80 5 1287
spec 14184 337 14185
spec 14180 3401 14186
subst 14093 14122 14096 14177 14187
subst 14093 14096 14084 14119 14188
* 14089 113
* 14091 3454
= 14191 14178
refl 14190
law 14193
subst 14192 113 3401 13664 14194
* 1 3454
= 14086 14196
spec 8558 5 8559
refl 14085
law 14199
subst 14197 653 14089 14198 14200
subst 14088 14190 14090 14195 14201
subst 14088 14090 14084 14189 14202
subst 14087 14085 14084 14203 14200
+ 2443 9068
+ 64 14205
+ 948 14206
+ 988 4852
+ 9092 14208
+ 4760 14209
= 14210 1
+ 948 14205
+ 64 14212
+ 4760 14208
+ 9092 14214
= 14215 9110
= 14214 1
+ 948 9068
+ 2443 14218
+ 4760 4852
+ 988 14220
= 14221 8325
+ 4760 1
+ 1 4760
= 14223 14224
spec 15 948 1287
spec 14225 9068 14226
refl 14219
law 14228
subst 14222 14218 14082 14227 14229
+ 4760 8325
+ 988 14223
= 14231 14232
+ 4787 8
+ 4787 1
+ 5 14235
= 14234 14236
all 14237
spec 34 948 1287
spec 14238 2443 14239
spec 14233 9068 14240
subst 14217 14219 14083 14230 14241
refl 14213
law 14243
subst 14216 14212 14083 14242 14244
+ 4760 9110
+ 9092 14223
= 14246 14247
spec 14238 64 14239
spec 14248 14205 14249
subst 14211 14213 14084 14245 14250
* 653 1
+ 9068 14252
+ 948 14253
+ 4760 14072
= 14255 14223
= 14072 1
+ 64 2443
+ 9068 14258
+ 9092 988
+ 4852 14260
= 14261 1
+ 9068 2443
+ 64 14263
+ 4852 988
+ 9092 14265
= 14266 9110
spec 11303 2443 11304
refl 14264
law 14269
subst 14267 14263 14205 14268 14270
+ 4852 9110
= 14272 14115
spec 11465 64 11466
spec 14273 2443 14274
subst 14262 14264 14206 14271 14275
= 14072 10431
= 14071 1
* 14089 1
* 14091 5
= 14280 1
+ 59 2508
+ 69 8920
= 14283 1
+ 64 2508
+ 9092 8920
= 14286 9110
refl 14285
law 14288
subst 14287 2508 2443 8929 14289
= 14283 8933
refl 14282
law 14292
subst 14291 59 64 10491 14293
subst 14284 14285 14258 14290 14294
spec 14180 1 14186
subst 14281 14282 14258 14295 14296
= 14071 64
refl 14252
law 14299
subst 14298 653 14089 14198 14300
subst 14278 14279 14258 14297 14301
refl 14253
law 14303
subst 14277 14252 14258 14302 14304
subst 14257 14259 14206 14276 14305
refl 14254
law 14307
subst 14256 14253 14206 14306 14308
+ 1 14072
= 14073 14310
+ 1159 14253
refl 14312
law 14313
subst 14311 1159 948 14137 14314
subst 14081 14254 14207 14309 14315
subst 14081 14207 14084 14251 14316
subst 14081 14084 14085 14204 14317
subst 14075 113 17 14080 14318
subst 14065 653 127 14070 14319
mp 14061 14062 14320
intro 14321
mp 14058 1287 14322
intro 14323
gen 14324
mp 116 1287 14325
intro 14326
dne 14327
mp 14053 1287 14328
intro 14329
gen 14330
mp 131 1287 14331
intro 14332
dne 14333
intro 14334
intro 14335
gen 14336
gen 14337
gen 14338
gen 14339
mp 158 14048 14340
intro 14341
+ 3364 1
= 14343 133
imp 14344 89
all 14345
imp 14346 89
+ 1162 1
= 14348 3364
imp 14349 89
all 14350
imp 14351 89
+ 3364 8
= 14353 133
spec 14350 8 1287
+ 1162 18
= 14356 3401
+ 8242 1
= 14356 14358
= 14356 1
+ 5 3427
+ 1 14361
+ 653 113
+ 8242 3454
= 1 14364
= 14364 1
+ 14089 3401
+ 14091 14013
= 14368 1
+ 1 3427
+ 5 14370
spec 32 3427 8713
+ 337 3401
+ 5 14373
+ 259 14013
+ 17 14375
= 14376 25
= 14375 1
+ 1 3364
+ 5 1162
= 14380 8
spec 8558 112 8559
refl 14379
law 14383
subst 14381 3364 3427 14382 14384
+ 696 8
+ 5 1413
= 14386 14387
all 14388
spec 34 337 1287
spec 14389 1 14390
spec 3392 112 14391
subst 14378 14379 14370 14385 14392
refl 14374
law 14394
subst 14377 14373 14370 14393 14395
+ 14091 1
+ 17 1333
= 14397 14398
spec 8355 337 8356
spec 14399 3401 14400
subst 14369 14374 14371 14396 14401
subst 14369 14371 14362 14372 14402
+ 14089 113
+ 14091 3454
= 14405 14397
refl 14404
law 14407
subst 14406 113 3401 13664 14408
+ 1 3454
= 14364 14410
refl 14363
law 14412
subst 14411 653 14089 14198 14413
subst 14366 14404 14367 14409 14414
subst 14366 14367 14362 14403 14415
subst 14365 14363 14362 14416 14413
+ 3427 13
+ 127 259
+ 14419 8407
= 14420 1
+ 1 14089
+ 112 14422
+ 5 14091
+ 127 14424
= 14425 1
+ 112 14089
+ 1 14427
+ 127 14091
+ 5 14429
= 14430 8
+ 127 25
= 14432 13999
spec 8855 5 8856
spec 14433 337 14434
refl 14428
law 14436
subst 14431 14427 14361 14435 14437
spec 3437 14089 8863
subst 14426 14428 14362 14438 14439
+ 337 13
+ 112 14441
+ 259 8407
+ 127 14443
= 14444 128
= 14443 1
+ 1 653
+ 5 8242
= 14448 8
refl 14447
law 14450
subst 14449 653 14089 14198 14451
spec 3392 5 14391
subst 14446 14447 14422 14452 14453
refl 14442
law 14455
subst 14445 14441 14422 14454 14456
+ 14419 1
+ 127 1333
= 14458 14459
+ 653 1
= 14461 8852
all 14462
spec 23 112 1287
spec 14463 337 14464
spec 14460 13 14465
subst 14421 14442 14423 14457 14466
subst 14421 14423 14362 14440 14467
+ 3427 8
+ 14419 18
= 14470 14458
refl 14469
law 14472
subst 14471 8 13 8655 14473
+ 1 18
= 14356 14475
refl 14353
law 14477
subst 14476 3364 3427 14382 14478
subst 14360 14469 14418 14474 14479
subst 14360 14418 14362 14468 14480
subst 14360 14362 14363 14417 14481
subst 14359 113 17 14080 14482
subst 14357 653 127 14070 14483
mp 14354 14355 14484
intro 14485
mp 14352 1287 14486
intro 14487
gen 14488
mp 116 1287 14489
intro 14490
dne 14491
mp 14347 1287 14492
intro 14493
gen 14494
mp 131 1287 14495
intro 14496
dne 14497
intro 14498
intro 14499
gen 14500
gen 14501
gen 14502
gen 14503
mp 145 14342 14504
intro 14505
= 3435 17
spec 1614 8 1287
+ 337 18
= 14509 1
= 14509 13
= 1 5879
subst 14512 3454 112 1287 6009
refl 112
law 14514
subst 10237 112 3454 14513 14515
+ 1 14013
+ 5879 5
= 1 14518
= 14518 1
+ 6185 5
= 14521 1
+ 5 7243
spec 32 127 8713
+ 17 653
= 14525 25
spec 3381 1 3382
refl 3436
law 14528
subst 14526 128 7243 14527 14529
+ 6185 1
+ 17 1281
= 14531 14532
spec 8355 127 8356
spec 14533 1 14534
subst 14522 3436 14523 14530 14535
subst 14522 14523 14517 14524 14536
= 14518 13
spec 3381 5 3382
refl 3455
law 14540
subst 14538 3454 14013 14539 14541
subst 14520 14022 14517 14537 14542
subst 14519 3455 14517 14543 14541
+ 127 13
+ 337 8407
= 14546 1
+ 5 5879
= 14548 8
refl 14410
law 14550
subst 14549 3454 14013 14539 14551
spec 3393 1 3394
spec 8854 5 14553
subst 14547 14410 14517 14552 14554
= 14509 1281
refl 3435
law 14557
subst 14556 8 13 8655 14558
subst 14510 14545 14517 14555 14559
subst 14510 14517 3455 14544 14560
subst 14511 3454 112 14516 14561
subst 14510 113 17 14080 14562
mp 14507 14508 14563
intro 14564
mp 1616 1287 14565
intro 14566
gen 14567
mp 116 1287 14568
intro 14569
dne 14570
mp 1604 1287 14571
intro 14572
gen 14573
mp 116 1287 14574
intro 14575
dne 14576
intro 14577
intro 14578
gen 14579
gen 14580
gen 14581
mp 126 14506 14582
intro 14583
= 11014 1
spec 106 0 1287
= 3134 1
subst 14587 5 1 1287 11018
mp 14585 14586 14588
intro 14589
intro 14590
gen 14591
gen 14592
mp 111 14584 14593
intro 14594
= 11039 193
spec 100 51 1287
= 1 6
subst 14598 193 372 11058 13810
subst 11043 372 193 14599 11041
mp 14596 14597 14600
intro 14601
gen 14602
mp 103 14595 14603
intro 14604
spec 95 1 1287
spec 3 1 1287
mp 3 14606 14607
intro 14608
gen 14609
mp 98 14605 14610
intro 14611
= 11044 1
spec 90 0 1287
mp 14613 14614 11048
intro 14615
gen 14616
mp 93 14612 14617
intro 14618
* 69 193
* 5 193
* 17 14621
= 14620 14622
imp 84 14623
all 14624
* 59 0
* 1 0
* 5 14627
= 14626 14628
ind 84
* 69 0
= 14631 1
* 5 0
= 13498 70
= 1 14633
mul0 1
law 14636
refl 14627
law 14638
subst 14635 14627 0 14637 14639
refl 14633
law 14641
subst 14634 0 14627 14640 14642
= 1 13498
mul0 5
law 14645
subst 14644 14633 0 14646 14642
subst 2297 14633 14628 14643 14647
mul0 59
law 14649
subst 14632 0 14628 14648 14650
mp 14629 14630 14651
* 531 6
= 14653 1
+ 82 69
* 531 5
+ 14656 531
= 14657 1
+ 83 69
+ 11716 531
= 14660 1
+ 59 5
* 17 14662
+ 69 17
* 112 14664
= 14665 444
* 17 6
= 1 14667
mulS 5 1
law 14669
refl 14621
law 14671
subst 14668 14621 14662 14670 14672
refl 14663
law 14674
subst 14666 14662 14621 14673 14675
= 1 14665
+ 69 1
* 112 14678
+ 11716 444
= 14679 14680
spec 9286 59 9287
spec 14681 5 14682
subst 14677 14663 14659 14683 14675
subst 14661 14663 14622 14676 14684
= 14657 10796
refl 14655
law 14687
subst 14686 82 83 1287 14688
subst 14658 14659 14622 14685 14689
mulS 69 1
law 14691
subst 14654 14655 14622 14690 14692
intro 14693
gen 14694
mp 14625 14652 14695
gen 14696
gen 14697
mp 87 14619 14698
intro 14699
+ 112 17
* 14701 5
= 14702 1
* 1 18
* 5 14701
= 14705 1
+ 4683 64
+ 9068 9092
= 14708 1
+ 70 64
+ 148 9092
= 14711 13449
spec 66 1 1287
spec 65 5 14713
refl 14710
law 14715
subst 14712 64 59 14714 14716
+ 1 9092
= 14708 14718
spec 65 17 14713
refl 14707
law 14721
subst 14719 4683 70 14720 14722
subst 14709 14710 77 14717 14723
* 5 113
+ 9068 59
= 14725 14726
spec 73 17 8502
spec 14727 5 14728
subst 14706 14707 77 14724 14729
* 14701 1
* 1 14701
= 14731 14732
spec 66 18 1287
spec 14733 1 14734
subst 14703 14704 77 14730 14735
gen 14736
gen 14737
gen 14738
mp 81 14700 14739
intro 14740
* 17 13834
* 17 193
+ 69 14743
= 14742 14744
imp 72 14745
all 14746
* 5 11044
+ 59 14633
= 14748 14749
ind 72
* 17 11014
= 14752 1
= 69 1
+ 59 0
+ 69 0
= 14756 14678
refl 14755
law 14758
subst 14757 0 14633 14647 14759
= 1 14756
add0 59
law 14762
subst 14761 14755 59 14763 14759
subst 14754 14755 14749 14760 14764
= 14752 70
refl 14748
law 14767
subst 14766 11044 1 11048 14768
subst 14753 59 14749 14765 14769
mp 14750 14751 14770
* 112 13848
= 14772 1
* 17 9
s 18
* 112 14775
= 14776 1
+ 68 17
* 112 18
+ 14779 112
= 14780 1
+ 71 17
+ 531 148
+ 14783 112
= 14784 1
+ 70 17
+ 69 14786
+ 148 112
+ 531 14788
+ 531 1
= 14789 14790
* 112 6
= 1 14792
mulS 17 1
law 14794
refl 14743
law 14796
subst 14793 14743 14786 14795 14797
refl 14787
law 14799
subst 14791 14786 14743 14798 14800
+ 14783 1
+ 531 13449
= 14802 14803
+ 3009 5
+ 14805 1
+ 3009 8
= 14806 14807
all 14808
spec 23 69 1287
spec 14809 70 14810
spec 14804 17 14811
subst 14785 14787 14744 14801 14812
= 14780 3401
refl 14778
law 14815
subst 14814 68 71 1287 14816
subst 14781 14782 14744 14813 14817
mulS 17 8
law 14819
subst 14777 14778 14744 14818 14820
= 14772 444
addS 5 1
law 14823
refl 14742
law 14825
subst 14822 13834 9 14824 14826
subst 14773 14774 14744 14821 14827
intro 14828
gen 14829
mp 14747 14771 14830
gen 14831
gen 14832
mp 75 14741 14833
intro 14834
= 14621 12576
imp 65 14836
all 14837
= 14627 48
ind 65
= 14633 1
* 0 5
= 1 14842
spec 49 1 1287
refl 48
law 14845
subst 14843 48 0 14844 14846
subst 14841 0 48 14847 14637
mp 14839 14840 14848
= 14667 1
= 14664 1
+ 64 5
* 6 17
= 1 14853
spec 62 1 1287
spec 61 5 14855
refl 12576
law 14857
subst 14854 12576 14852 14856 14858
= 14664 42
refl 14662
law 14861
subst 14860 59 64 1287 14862
subst 14851 14852 12576 14859 14863
subst 14850 14662 12576 14864 14670
intro 14865
gen 14866
mp 14838 14849 14867
gen 14868
mp 67 14835 14869
intro 14870
* 6 193
+ 14621 193
= 14872 14873
imp 61 14874
all 14875
+ 14627 0
= 12700 14877
ind 61
= 12704 1
+ 14633 0
= 1 14881
add0 14627
law 14883
refl 14877
law 14885
subst 14882 14877 14627 14884 14886
subst 2297 14627 14877 14887 14640
subst 14880 0 14877 14888 12708
mp 14878 14879 14889
* 168 6
= 14891 1
+ 11267 168
= 14893 1
+ 60 6
+ 69 5
+ 14896 168
= 14897 1
+ 60 5
s 14899
+ 14896 17
s 14901
= 14902 1
+ 14662 1
s 14904
+ 14664 5
s 14906
= 14907 1
+ 14662 193
+ 14664 6
= 14910 13836
refl 14909
law 14912
subst 14911 14662 14621 14673 14913
= 1 14910
addS 14662 1
law 14916
subst 14915 14909 14905 14917 14913
subst 14908 14909 14873 14914 14918
= 14902 193
+ 14896 1
+ 14678 5
= 14921 14922
+ 623 1
+ 14790 5
= 14924 14925
all 14926
spec 29 59 1287
spec 14927 1 14928
spec 14923 5 14929
refl 14900
law 14931
subst 14920 14899 14904 14930 14932
subst 14903 14905 14873 14919 14933
addS 60 5
law 14935
subst 14898 14900 14873 14934 14936
= 14893 13840
subst 14938 58 60 1287 12825
subst 14894 14895 14873 14937 14939
mulS 6 1
law 14941
subst 14892 12823 14873 14940 14942
intro 14943
gen 14944
mp 14876 14890 14945
gen 14946
mp 63 14871 14947
intro 14948
* 51 193
= 14950 193
imp 56 14951
all 14952
* 51 0
= 14954 0
ind 56
mul0 51
law 14957
mp 14955 14956 14958
* 51 6
= 14960 1
+ 55 51
+ 244 51
= 14963 1
+ 55 0
s 14965
+ 244 0
s 14967
= 14968 1
s 55
= 245 193
refl 14970
law 14972
subst 14971 55 1 1287 14973
= 14968 193
add0 55
law 14976
refl 14966
law 14978
subst 14975 14965 55 14977 14979
subst 14969 14970 193 14974 14980
addS 55 0
law 14982
subst 14964 14966 193 14981 14983
mulS 51 1
law 14985
subst 14961 14962 193 14984 14986
intro 14987
gen 14988
mp 14953 14959 14989
mp 57 14949 14990
intro 14991
= 8449 1
+ 14627 1
+ 14633 5
= 14995 1
= 14995 13
refl 14994
law 14998
subst 14997 14627 0 14637 14999
subst 14996 2 1 14607 15000
mulS 1 0
law 15002
subst 14993 14994 1 15001 15003
gen 15004
mp 54 14992 15005
intro 15006
* 0 193
= 15008 0
imp 49 15009
all 15010
* 0 0
= 15012 0
ind 49
mul0 0
law 15015
mp 15013 15014 15016
* 0 6
= 15018 1
+ 48 0
+ 14842 0
= 15021 1
add0 48
law 15023
subst 15022 48 0 1287 15024
mulS 0 1
law 15026
subst 15019 15020 0 15025 15027
intro 15028
gen 15029
mp 15011 15017 15030
mp 50 15007 15031
intro 15032
= 113 25
imp 15034 3956
= 128 8
= 127 5
imp 15036 15037
all 15038
spec 40 17 1287
spec 15039 5 15040
spec 15035 1 15041
= 135 1
= 13896 1
spec 14 5 11040
subst 15044 13 8 15045 1287
subst 15043 42 8 15046 13932
mp 36 15042 15047
intro 15048
gen 15049
gen 15050
gen 15051
mp 47 15033 15052
intro 15053
+ 17 193
= 15055 13834
imp 15056 37
imp 38 15057
all 15058
= 11014 11044
imp 15060 104
ind 38
subst 14587 11044 1 11048 1287
subst 3760 11014 1 15063 13853
intro 15064
mp 15061 15062 15065
= 13891 9
inj 25 8
law 15068
+ 112 6
= 15070 1
subst 15071 13834 9 14824 1287
= 1 15070
addS 17 1
law 15074
refl 15055
law 15076
subst 15073 15055 13891 15075 15077
subst 13894 15055 9 15072 15078
mp 15067 15069 15079
mp 36 1287 15080
intro 15081
intro 15082
gen 15083
mp 15059 15066 15084
gen 15085
gen 15086
mp 41 15054 15087
intro 15088
+ 112 18
= 15090 1
+ 14701 5
= 15092 1
+ 8407 1
+ 17 112
+ 15095 1
= 15096 9137
spec 8355 17 8356
spec 15097 1 15098
= 15092 13
spec 3402 5 3403
refl 19
law 15102
subst 15100 18 8407 15101 15103
subst 15093 15094 31 15099 15104
= 1 15092
+ 14701 1
= 15107 9136
spec 3457 5 3458
spec 15108 1 15109
subst 15106 19 20 15110 15103
subst 15091 19 31 15105 15111
gen 15112
gen 15113
gen 15114
mp 35 15089 15115
intro 15116
+ 17 13
+ 135 17
= 1 15119
spec 3457 1 3458
spec 8354 5 15121
refl 26
law 15123
subst 15120 26 15118 15122 15124
= 15090 113
refl 20
law 15127
subst 15126 8 13 8655 15128
subst 15091 15118 26 15125 15129
subst 15093 20 26 15130 15110
gen 15131
gen 15132
gen 15133
mp 30 15117 15134
intro 15135
+ 18 193
+ 17 13834
= 15137 15138
imp 21 15139
all 15140
+ 8 0
+ 5 11044
= 15142 15143
ind 21
+ 18 0
= 15146 1
= 18 25
= 1 11014
refl 11044
law 15150
subst 15149 11044 1 11048 15151
refl 8
law 15153
subst 15148 1 11044 15152 15154
add0 8
law 15156
subst 15147 8 15143 15155 15157
mp 15144 15145 15158
+ 14701 6
= 15160 1
s 19
s 15092
= 15163 1
s 20
s 15090
= 15166 1
+ 17 9
+ 112 14775
= 15169 113
= 1 13848
subst 15171 13834 9 14824 13864
refl 15168
law 15173
subst 15170 9 13834 15172 15174
= 1 15169
addS 17 8
law 15177
subst 15176 15168 15165 15178 15174
subst 15167 15168 15138 15175 15179
= 15163 193
refl 15162
law 15182
subst 15181 19 20 1287 15183
subst 15164 15165 15138 15180 15184
addS 18 1
law 15186
subst 15161 15162 15138 15185 15187
intro 15188
gen 15189
mp 15141 15159 15190
gen 15191
gen 15192
mp 24 15136 15193
intro 15194
= 13834 10986
imp 14 15196
all 15197
= 11044 2
ind 14
+ 0 5
= 1 15201
refl 2
law 15203
subst 15202 2 1 14607 15204
subst 14585 1 2 15205 11048
mp 15199 15200 15206
= 14775 1
s 13
= 1 10989
spec 11 1 1287
spec 10 5 15211
subst 15210 10986 15209 15212 11060
= 14775 193
refl 9
law 15215
subst 15214 8 13 1287 15216
subst 15208 15209 10986 15213 15217
subst 13849 9 10986 15218 14824
intro 15219
gen 15220
mp 15198 15207 15221
gen 15222
mp 16 15195 15223
intro 15224
+ 6 193
s 13834
= 15226 15227
imp 10 15228
all 15229
+ 193 0
= 15231 11045
ind 10
+ 6 0
= 15234 1
subst 13787 1 11044 15152 13810
add0 193
law 15237
subst 15235 193 11045 15236 15238
mp 15232 15233 15239
+ 168 6
= 15241 1
s 7
s 10992
= 15244 1
s 9
s 14775
= 15247 193
refl 15246
law 15249
subst 15248 9 13834 15172 15250
= 15244 193
refl 15243
law 15253
subst 15252 7 9 1287 15254
subst 15245 15246 15227 15251 15255
addS 6 1
law 15257
subst 15242 15243 15227 15256 15258
intro 15259
gen 15260
mp 15230 15240 15261
gen 15262
mp 12 15225 15263
intro 15264
+ 0 193
= 15266 193
imp 3 15267
all 15268
+ 0 0
= 15270 0
ind 3
add0 0
law 15273
mp 15271 15272 15274
+ 0 6
= 15276 1
s 2
s 15201
= 15279 193
refl 15278
law 15281
subst 15280 2 1 1287 15282
addS 0 1
law 15284
subst 15277 15278 193 15283 15285
intro 15286
gen 15287
mp 15269 15275 15288
mp 4 15265 15289"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, ((n1 + n7) = (n6 * n0)))))))))))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)))))))))) :=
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
