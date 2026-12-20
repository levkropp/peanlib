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
v n7
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n9
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 39
+ 73 3
v n5
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 39
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n8
* 5 104
s 105
+ 106 3
= 107 55
imp 108 9
all 109
imp 110 9
+ 60 105
= 39 112
imp 113 9
all 114
imp 115 9
imp 116 9
imp 111 117
imp 118 9
imp 48 119
imp 29 120
all 121
all 122
s 32
+ 124 3
= 125 78
imp 126 9
all 127
imp 128 9
+ 83 32
= 13 130
imp 131 9
all 132
imp 133 9
imp 134 9
imp 129 135
imp 136 9
imp 137 9
imp 123 138
imp 139 9
imp 140 9
imp 22 141
imp 142 9
imp 143 9
all 144
imp 145 9
imp 146 9
all 147
imp 148 9
* 49 104
* 5 150
s 151
+ 152 3
= 153 55
imp 154 9
all 155
imp 156 9
+ 60 151
= 39 158
imp 159 9
all 160
imp 161 9
imp 162 9
imp 157 163
imp 164 9
imp 48 165
imp 29 166
all 167
all 168
* 39 32
s 170
+ 171 3
= 172 78
imp 173 9
all 174
imp 175 9
+ 83 170
= 13 177
imp 178 9
all 179
imp 180 9
imp 181 9
imp 176 182
imp 183 9
imp 184 9
imp 169 185
imp 186 9
imp 187 9
imp 22 188
imp 189 9
imp 190 9
all 191
imp 192 9
imp 193 9
all 194
imp 195 9
imp 149 196
imp 103 197
all 198
all 199
all 200
all 201
all 202"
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
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
* 5 225
s 415
+ 416 1
= 417 368
imp 418 89
all 419
imp 420 89
+ 373 415
= 127 422
imp 423 89
all 424
imp 425 89
imp 426 89
imp 421 427
imp 428 89
imp 292 429
imp 361 430
all 431
all 432
imp 357 89
imp 433 434
imp 435 89
imp 436 89
imp 357 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
+ 51 1
= 447 6
imp 448 89
all 449
imp 450 89
all 451
= 264 17
imp 453 89
all 454
imp 455 89
imp 456 89
imp 263 457
imp 458 89
imp 459 89
all 460
imp 461 89
all 462
all 463
imp 301 292
all 465
all 466
all 467
all 468
imp 292 89
all 470
imp 471 89
all 472
all 473
all 474
s 362
= 169 476
imp 477 89
all 478
imp 479 89
v n7
* 5 481
s 482
+ 483 1
= 484 368
imp 485 89
all 486
imp 487 89
+ 373 482
= 127 489
imp 490 89
all 491
imp 492 89
imp 493 89
imp 488 494
imp 495 89
imp 292 496
imp 480 497
all 498
all 499
s 223
* 501 5
s 502
= 386 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 500 517
imp 518 89
imp 519 89
imp 357 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
= 169 481
imp 529 89
all 530
imp 531 89
v n8
* 5 533
s 534
+ 535 1
= 536 368
imp 537 89
all 538
imp 539 89
+ 373 534
= 127 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 540 546
imp 547 89
imp 292 548
imp 532 549
all 550
all 551
* 226 5
s 553
= 386 554
imp 555 89
all 556
imp 557 89
* 1 554
+ 559 112
= 17 560
imp 561 89
all 562
imp 563 89
imp 564 89
imp 558 565
imp 566 89
imp 567 89
imp 552 568
imp 569 89
imp 570 89
imp 357 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
* 1 112
= 5 580
imp 581 89
imp 579 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 528 587
all 588
all 589
all 590
= 447 17
imp 592 89
all 593
imp 594 89
= 447 5
imp 596 89
all 597
imp 598 89
= 447 69
imp 600 89
all 601
imp 602 89
imp 599 603
imp 595 604
all 605
all 606
* 112 1
= 608 17
imp 609 89
all 610
imp 611 89
= 608 69
imp 613 89
all 614
imp 615 89
imp 612 616
all 617
all 618
all 619
imp 173 108
all 621
all 622
= 25 69
imp 624 89
all 625
imp 626 89
imp 599 627
all 628
all 629
= 8 112
imp 631 89
all 632
imp 633 89
= 59 17
imp 635 89
all 636
imp 637 89
imp 634 638
imp 599 639
all 640
imp 121 89
imp 641 642
imp 643 89
imp 644 89
imp 599 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
all 651
imp 599 197
all 653
* 5 5
* 5 655
s 656
= 58 657
imp 658 89
all 659
imp 660 89
imp 599 661
all 662
* 112 17
* 664 59
* 148 70
= 665 666
all 667
all 668
all 669
all 670
= 447 127
imp 672 89
all 673
imp 674 89
= 8 127
imp 676 89
all 677
imp 678 89
= 59 225
imp 680 89
all 681
imp 682 89
imp 679 683
imp 599 684
all 685
= 25 112
imp 687 89
all 688
imp 689 89
* 168 225
s 691
* 692 5
* 246 225
s 694
* 695 1
s 696
= 693 697
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 219 704
imp 690 705
imp 686 706
imp 675 707
all 708
all 709
all 710
all 711
s 70
* 5 713
+ 714 1
* 17 715
s 716
s 69
* 718 713
= 717 719
all 720
all 721
all 722
= 59 112
imp 724 89
all 725
imp 726 89
imp 204 727
imp 599 728
all 729
= 7 112
imp 731 89
all 732
imp 733 89
* 6 127
s 735
* 736 1
* 308 17
s 738
= 737 739
imp 740 89
all 741
imp 742 89
imp 734 743
all 744
imp 745 89
all 746
imp 747 89
imp 730 748
imp 595 749
all 750
all 751
s 251
+ 664 5
* 753 754
+ 17 755
* 1 754
+ 757 17
* 758 246
+ 759 5
= 756 760
all 761
all 762
all 763
all 764
* 308 1
= 766 5
imp 767 89
all 768
imp 769 89
+ 225 5
= 771 314
imp 772 89
all 773
imp 774 89
imp 775 89
imp 312 776
imp 777 89
imp 770 778
imp 321 779
all 780
all 781
all 782
all 783
all 784
= 447 112
imp 786 89
all 787
imp 788 89
= 59 127
imp 790 89
all 791
imp 792 89
imp 634 793
imp 599 794
all 795
= 5 314
imp 797 89
all 798
imp 799 89
imp 800 89
imp 312 801
imp 802 89
= 169 225
imp 804 89
all 805
imp 806 89
* 168 362
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 481 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
= 112 815
imp 823 89
all 824
imp 825 89
imp 826 89
imp 813 827
imp 828 89
imp 822 829
imp 807 830
all 831
all 832
imp 833 89
imp 803 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 634 839
imp 796 840
imp 789 841
all 842
all 843
all 844
all 845
imp 292 679
all 847
all 848
all 849
all 850
= 128 5
imp 852 89
all 853
imp 854 89
* 168 127
s 856
= 7 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 5
= 112 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 822 870
imp 807 871
all 872
all 873
imp 874 89
all 875
imp 876 89
imp 855 877
imp 641 878
imp 599 879
all 880
all 881
all 882
all 883
s 231
= 386 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 112
= 17 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
= 169 362
imp 899 89
all 900
imp 901 89
* 168 481
s 903
= 7 904
imp 905 89
all 906
imp 907 89
* 1 904
+ 909 5
= 533 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
imp 917 292
imp 902 918
all 919
all 920
imp 921 89
imp 898 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
all 930
all 931
all 932
all 933
* 168 533
s 935
= 7 936
imp 937 89
all 938
imp 939 89
v n9
* 1 936
+ 942 5
= 941 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 940 948
imp 949 89
imp 950 822
imp 807 951
all 952
all 953
= 169 112
imp 955 89
all 956
imp 957 89
= 225 863
imp 959 89
all 960
imp 961 89
imp 962 89
imp 861 963
imp 964 89
imp 965 822
imp 958 966
imp 954 967
all 968
all 969
all 970
all 971
all 972
all 973
all 974
imp 902 497
all 976
all 977
imp 898 89
imp 978 979
imp 980 89
imp 981 89
imp 357 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
* 112 225
s 991
+ 992 1
= 993 503
imp 994 89
all 995
imp 996 89
+ 508 991
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 500 1006
imp 1007 89
imp 1008 89
imp 357 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 990 1017
all 1018
all 1019
all 1020
* 5 941
s 1022
+ 1023 1
= 1024 368
imp 1025 89
all 1026
imp 1027 89
+ 373 1022
= 127 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 292 1036
imp 532 1037
all 1038
all 1039
= 224 554
imp 1041 89
all 1042
imp 1043 89
+ 559 127
= 17 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 1052 89
imp 1040 1053
imp 1054 89
imp 1055 89
imp 357 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
* 941 533
* 5 1065
s 1066
+ 1067 1
= 1068 368
imp 1069 89
all 1070
imp 1071 89
+ 373 1066
= 127 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 292 1080
imp 532 1081
all 1082
all 1083
* 127 112
s 1085
+ 1086 1
= 1087 554
imp 1088 89
all 1089
imp 1090 89
+ 559 1085
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1084 1100
imp 1101 89
imp 1102 89
imp 357 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 579 1111
imp 1064 1112
all 1113
all 1114
s 481
= 169 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 1037
all 1121
all 1122
s 226
* 1124 5
s 1125
= 224 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 127
= 17 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
imp 1139 89
imp 1123 1140
imp 1141 89
imp 1142 89
imp 357 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1120 549
all 1152
all 1153
= 386 1126
imp 1155 89
all 1156
imp 1157 89
+ 1131 112
= 17 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1158 1164
imp 1165 89
imp 1166 89
imp 1154 1167
imp 1168 89
imp 1169 89
imp 357 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1120 1081
all 1179
all 1180
= 1087 1126
imp 1182 89
all 1183
imp 1184 89
+ 1131 1085
= 17 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1192 89
imp 1193 89
imp 1181 1194
imp 1195 89
imp 1196 89
imp 357 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1178 1205
imp 1151 1206
all 1207
all 1208
imp 1115 1209
all 1210
imp 361 549
all 1212
all 1213
= 224 344
imp 1215 89
all 1216
imp 1217 89
+ 349 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 1226 89
imp 1214 1227
imp 1228 89
imp 1229 89
imp 357 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 361 497
all 1239
all 1240
imp 1241 399
imp 1242 89
imp 1243 89
imp 357 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
* 533 481
* 5 1253
s 1254
+ 1255 1
= 1256 368
imp 1257 89
all 1258
imp 1259 89
+ 373 1254
= 127 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 292 1268
imp 361 1269
all 1270
all 1271
= 1087 344
imp 1273 89
all 1274
imp 1275 89
+ 349 1085
= 17 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1276 1282
imp 1283 89
imp 1284 89
imp 1272 1285
imp 1286 89
imp 1287 89
imp 357 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1252 1296
imp 1238 1297
all 1298
all 1299
ind 1115
imp 361 1081
all 1302
all 1303
imp 1304 399
imp 1305 89
imp 1306 89
imp 357 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
= 1 69
= 64 51
= 1 17
imp 361 1037
all 1319
all 1320
imp 1321 399
imp 1322 89
imp 1323 89
imp 357 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 411
hyp
spec 413 112 1334
spec 1333 5 1335
mp 1238 1336 1334
refl 5
law 1338
subst 1318 5 51 1337 1339
= 55 51
= 1 5
imp 1214 399
imp 1343 89
imp 1344 89
imp 357 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 411
spec 413 17 1334
spec 1354 1 1355
mp 1252 1356 1334
refl 1
law 1358
subst 1342 1 51 1357 1359
spec 56 51 1334
subst 1341 51 1 1360 1361
subst 1317 51 5 1340 1362
refl 59
law 1364
subst 1316 59 51 1363 1365
spec 445 664 1334
subst 1315 51 59 1366 1367
intro 1368
intro 1369
gen 1370
gen 1371
mp 1300 1301 1372
= 169 533
imp 1374 89
all 1375
imp 1376 89
v n10
* 5 1378
s 1379
+ 1380 1
= 1381 368
imp 1382 89
all 1383
imp 1384 89
+ 373 1379
= 127 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1385 1391
imp 1392 89
imp 292 1393
imp 1377 1394
all 1395
all 1396
* 476 5
s 1398
= 386 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 112
= 17 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 89
imp 1397 1413
imp 1414 89
imp 1415 89
imp 357 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
* 1 225
= 17 1425
imp 1426 89
imp 1424 1427
imp 1428 89
imp 1429 89
all 1430
s 533
= 169 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 1394
all 1437
all 1438
s 476
* 1440 5
s 1441
= 386 1442
imp 1443 89
all 1444
imp 1445 89
* 1 1442
+ 1447 112
= 17 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1446 1453
imp 1454 89
imp 1455 89
imp 1439 1456
imp 1457 89
imp 1458 89
imp 357 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
= 169 941
imp 1468 89
all 1469
imp 1470 89
v n11
* 5 1472
s 1473
+ 1474 1
= 1475 368
imp 1476 89
all 1477
imp 1478 89
+ 373 1473
= 127 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1479 1485
imp 1486 89
imp 292 1487
imp 1471 1488
all 1489
all 1490
* 1116 5
s 1492
= 386 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 112
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1491 1507
imp 1508 89
imp 1509 89
imp 357 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
* 1 362
= 5 1519
imp 1520 89
imp 1518 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1467 1526
imp 480 1488
all 1528
all 1529
imp 1530 517
imp 1531 89
imp 1532 89
imp 357 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
v n12
* 5 1542
s 1543
+ 1544 1
= 1545 368
imp 1546 89
all 1547
imp 1548 89
+ 373 1543
= 127 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 292 1557
imp 532 1558
all 1559
all 1560
imp 1561 568
imp 1562 89
imp 1563 89
imp 357 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
* 1 481
= 5 1573
imp 1574 89
imp 1572 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1541 1580
all 1581
spec 590 127 1334
spec 1582 17 1583
spec 1527 5 1584
mp 1151 1585 1334
* 1378 941
* 5 1587
s 1588
+ 1589 1
= 1590 368
imp 1591 89
all 1592
imp 1593 89
+ 373 1588
= 127 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 292 1602
imp 1436 1603
all 1604
all 1605
* 225 127
s 1607
+ 1608 1
= 1609 1442
imp 1610 89
all 1611
imp 1612 89
+ 1447 1607
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1613 1619
imp 1620 89
imp 1621 89
imp 1606 1622
imp 1623 89
imp 1624 89
imp 357 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1471 1394
all 1634
all 1635
imp 1636 1507
imp 1637 89
imp 1638 89
imp 357 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 1427
imp 1648 89
imp 1649 89
all 1650
imp 1436 1037
all 1652
all 1653
= 224 1442
imp 1655 89
all 1656
imp 1657 89
+ 1447 127
= 17 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1658 1664
imp 1665 89
imp 1666 89
imp 1654 1667
imp 1668 89
imp 1669 89
imp 357 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
s 941
= 169 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 1394
all 1684
all 1685
s 1116
* 1687 5
s 1688
= 386 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 112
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
imp 357 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 169 1378
imp 1715 89
all 1716
imp 1717 89
imp 1718 1488
all 1719
all 1720
* 1432 5
s 1722
= 386 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 112
= 17 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1736 89
imp 1721 1737
imp 1738 89
imp 1739 89
imp 357 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 1521
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1714 1753
spec 1582 112 1583
spec 1754 5 1755
mp 1678 1756 1334
* 1472 1378
* 5 1758
s 1759
+ 1760 1
= 1761 368
imp 1762 89
all 1763
imp 1764 89
+ 373 1759
= 127 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1765 1771
imp 1772 89
imp 292 1773
imp 1683 1774
all 1775
all 1776
* 362 225
s 1778
+ 1779 1
= 1780 1689
imp 1781 89
all 1782
imp 1783 89
+ 1694 1778
= 17 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1784 1790
imp 1791 89
imp 1792 89
imp 1777 1793
imp 1794 89
imp 1795 89
imp 357 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
s 1378
= 169 1805
imp 1806 89
all 1807
imp 1808 89
* 1542 1472
* 5 1810
s 1811
+ 1812 1
= 1813 368
imp 1814 89
all 1815
imp 1816 89
+ 373 1811
= 127 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1817 1823
imp 1824 89
imp 292 1825
imp 1809 1826
all 1827
all 1828
s 1432
* 1830 5
s 1831
= 386 1832
imp 1833 89
all 1834
imp 1835 89
* 1 1832
+ 1837 112
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1836 1843
imp 1844 89
imp 1845 89
imp 1829 1846
imp 1847 89
imp 1848 89
imp 357 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
* 59 1778
= 1 1085
* 481 362
* 69 1860
= 580 1861
= 1 127
refl 112
law 1864
subst 1863 112 363 1334 1865
* 17 481
* 1867 1
= 1868 1861
= 1 112
refl 17
law 1871
subst 1870 17 1425 1334 1872
* 1867 363
= 1874 1
* 225 362
* 5 1876
* 1 1877
= 1 1861
= 1861 1
* 64 1876
* 5 17
* 1882 1
* 5 70
= 1883 1884
spec 86 1 1334
spec 85 5 1886
spec 1885 1876 1887
* 64 1778
* 1882 1860
= 1890 1883
* 481 1
= 1892 1573
spec 66 362 1334
spec 1893 225 1894
refl 1889
law 1896
subst 1891 1778 1876 1895 1897
* 1 1860
= 1861 1899
* 1 17
= 70 1901
spec 66 5 1334
spec 1902 1 1903
refl 1858
law 1905
subst 1900 59 64 1904 1906
subst 1880 1889 1881 1898 1907
subst 1880 1881 1878 1888 1908
subst 1879 1858 1878 1909 1906
* 1 1876
* 5 1911
* 362 481
* 5 1913
* 17 1914
= 1915 1
* 59 1876
* 69 1913
* 1 1913
= 1918 1919
refl 1917
law 1921
subst 1920 59 64 1904 1922
= 1 1918
* 148 1
* 112 59
= 1925 1926
all 1927
spec 86 5 1334
spec 1928 1 1929
spec 84 1876 1930
subst 1924 1917 1912 1931 1922
subst 1916 1917 1881 1923 1932
subst 1916 1881 1878 1888 1933
* 362 1425
* 5 1935
* 481 363
* 17 1937
= 1938 70
= 1937 1
* 1 1778
* 5 1860
= 1942 59
refl 1941
law 1944
subst 1943 1778 1876 1895 1945
* 1519 225
* 482 1
* 5 1892
= 1948 1949
spec 85 362 1886
spec 1950 225 1951
* 362 1
* 1953 225
* 481 5
* 1955 362
= 1956 1519
spec 1893 1 1894
refl 1954
law 1959
subst 1957 1953 1519 1958 1960
= 1 1956
* 1955 1
* 481 59
= 1963 1964
* 533 5
* 1966 1
* 533 59
= 1967 1968
all 1969
spec 86 362 1334
spec 1970 1 1971
spec 1965 225 1972
subst 1962 1954 1935 1973 1960
subst 1940 1954 1947 1961 1974
subst 1940 1947 1941 1952 1975
subst 1940 1941 1911 1946 1976
refl 1936
law 1978
subst 1939 1935 1911 1977 1979
* 17 1892
= 1868 1981
spec 1928 362 1929
spec 1982 1425 1983
subst 1875 1936 1912 1980 1984
subst 1875 1912 1878 1934 1985
subst 1875 1878 1858 1910 1986
subst 1869 1425 17 1873 1987
subst 1862 363 112 1866 1988
refl 664
law 1990
subst 1859 664 1858 1989 1991
imp 1471 1774
all 1993
all 1994
= 1087 1493
imp 1996 89
all 1997
imp 1998 89
+ 1498 1085
= 17 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1999 2005
imp 2006 89
imp 2007 89
imp 1995 2008
imp 2009 89
imp 2010 89
imp 357 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 1718 1826
all 2020
all 2021
imp 2022 1737
imp 2023 89
imp 2024 89
imp 357 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
* 112 1587
s 2034
+ 2035 1
= 2036 1832
imp 2037 89
all 2038
imp 2039 89
+ 1837 2034
= 17 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
imp 2048 89
imp 1829 2049
imp 2050 89
imp 2051 89
imp 357 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2033 2060
v n13
* 2062 1542
* 5 2063
s 2064
+ 2065 1
= 2066 368
imp 2067 89
all 2068
imp 2069 89
+ 373 2064
= 127 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 2070 2076
imp 2077 89
imp 292 2078
imp 902 2079
all 2080
all 2081
imp 2082 979
imp 2083 89
imp 2084 89
imp 357 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 480 2079
all 2094
all 2095
* 112 1758
s 2097
+ 2098 1
= 2099 503
imp 2100 89
all 2101
imp 2102 89
+ 508 2097
= 17 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2103 2109
imp 2110 89
imp 2111 89
imp 2096 2112
imp 2113 89
imp 2114 89
imp 357 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2093 2123
all 2124
spec 1020 1778 1334
spec 2125 127 2126
spec 2061 59 2127
= 224 1493
imp 2129 89
all 2130
imp 2131 89
+ 1498 127
= 17 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 2140 89
imp 1491 2141
imp 2142 89
imp 2143 89
imp 357 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 1718 1558
all 2153
all 2154
+ 226 1
= 2156 1723
imp 2157 89
all 2158
imp 2159 89
+ 1728 225
= 17 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2168 89
imp 2155 2169
imp 2170 89
imp 2171 89
imp 357 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
* 225 112
s 2181
+ 2182 1
= 2183 1723
imp 2184 89
all 2185
imp 2186 89
+ 1728 2181
= 17 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2187 2193
imp 2194 89
imp 2195 89
imp 2022 2196
imp 2197 89
imp 2198 89
imp 357 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 1748 2207
imp 2180 2208
= 169 1472
imp 2210 89
all 2211
imp 2212 89
* 5 2062
s 2214
+ 2215 1
= 2216 368
imp 2217 89
all 2218
imp 2219 89
+ 373 2214
= 127 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 292 2228
imp 2213 2229
all 2230
all 2231
* 1679 5
s 2233
= 224 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 127
= 17 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
imp 2247 89
imp 2232 2248
imp 2249 89
imp 2250 89
imp 357 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2213 1558
all 2260
all 2261
= 386 2234
imp 2263 89
all 2264
imp 2265 89
+ 2239 112
= 17 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 2274 89
imp 2262 2275
imp 2276 89
imp 2277 89
imp 357 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2213 2079
all 2287
all 2288
= 1087 2234
imp 2290 89
all 2291
imp 2292 89
+ 2239 1085
= 17 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2293 2299
imp 2300 89
imp 2301 89
imp 2289 2302
imp 2303 89
imp 2304 89
imp 357 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2286 2313
imp 2259 2314
all 2315
spec 2316 5 1334
spec 2209 1 2317
mp 2152 2318 1334
mp 1647 2319 1334
mp 2019 2128 2320
subst 1857 1858 664 1992 2321
intro 2322
mp 1426 1334 1334
intro 2324
intro 2325
mp 1648 1334 2326
intro 2327
dne 2328
mp 1426 2323 2329
intro 2330
mp 1647 1334 1334
intro 2332
intro 2333
mp 1648 1334 2334
intro 2335
dne 2336
mp 1647 2331 2337
intro 2338
mp 1649 2339 1334
mp 1804 1334 2340
intro 2341
gen 2342
mp 1651 1757 2343
intro 2344
dne 2345
intro 2346
mp 1428 1334 2326
intro 2348
dne 2349
mp 1426 2347 2350
intro 2351
mp 1424 1334 1334
intro 2353
intro 2354
mp 1428 1334 2355
intro 2356
dne 2357
mp 1424 2352 2358
intro 2359
mp 1429 2360 1334
mp 1633 1334 2361
intro 2362
gen 2363
mp 1431 1586 2364
intro 2365
dne 2366
intro 2367
intro 2368
gen 2369
gen 2370
intro 2371
gen 2372
mp 1211 1373 2373
gen 2374
gen 2375
intro 2376
* 127 362
s 2378
+ 2379 1
= 2380 1126
imp 2381 89
all 2382
imp 2383 89
+ 1131 2378
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2391 89
imp 2392 89
imp 1154 2393
imp 2394 89
imp 2395 89
imp 357 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
* 225 481
s 2405
+ 2406 1
= 2407 1442
imp 2408 89
all 2409
imp 2410 89
+ 1447 2405
= 17 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
imp 2419 89
imp 1654 2420
imp 2421 89
imp 2422 89
imp 357 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
= 7 692
imp 2432 89
all 2433
imp 2434 89
* 1 692
+ 2436 5
= 362 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 292
imp 1436 2445
all 2446
all 2447
imp 2448 89
imp 2419 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 822 292
imp 1683 2457
all 2458
all 2459
imp 2460 89
imp 1702 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
* 17 127
= 941 910
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 908 2475
imp 2476 89
imp 2477 292
imp 902 2478
all 2479
all 2480
imp 2481 89
imp 898 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
all 2490
all 2491
spec 933 5 1334
spec 2492 1 2493
spec 931 246 2494
spec 2469 2470 2495
* 362 533
s 2497
+ 2498 1
= 2499 1689
imp 2500 89
all 2501
imp 2502 89
+ 1694 2497
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 2511 89
imp 1686 2512
imp 2513 89
imp 2514 89
imp 357 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 1809 1488
all 2524
all 2525
* 481 941
s 2527
+ 2528 1
= 2529 1832
imp 2530 89
all 2531
imp 2532 89
+ 1837 2527
= 17 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 2541 89
imp 2526 2542
imp 2543 89
imp 2544 89
imp 357 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
= 112 350
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 348 2558
imp 2559 89
= 225 285
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 283 2565
imp 2566 89
= 225 1386
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 1385 2572
imp 2573 89
imp 2567 2574
imp 1683 2575
all 2576
all 2577
= 112 2504
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2503 2583
imp 2584 89
imp 2585 89
imp 2578 2586
imp 2587 89
imp 2588 89
imp 2560 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
spec 2551 5 1334
spec 2592 1 1334
* 51 112
s 2597
= 342 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 51
= 127 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
= 447 476
imp 2612 89
all 2613
imp 2614 89
= 447 1116
imp 2616 89
all 2617
imp 2618 89
* 51 127
s 2620
= 7 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 5
= 225 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
* 51 17
s 2635
= 7 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 5
= 112 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2634 2649
imp 2619 2650
spec 2447 0 1334
spec 2651 51 2652
spec 451 225 1334
mp 2615 2653 2654
mp 2611 2655 1334
mp 357 1334 2656
= 5 481
imp 2658 89
* 366 225
s 2660
= 1024 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 1022
= 362 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
+ 366 1
= 2675 1432
imp 2676 89
all 2677
imp 2678 89
s 246
+ 2680 1
= 2681 1679
imp 2682 89
all 2683
imp 2684 89
* 2680 362
s 2686
= 7 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 5
= 481 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
* 2680 127
s 2701
= 7 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 5
= 225 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2700 2715
imp 2685 2716
* 1 533
imp 917 2444
imp 1809 2719
all 2720
spec 2721 6 1334
spec 2717 2718 2722
= 386 5
imp 2724 89
all 2725
imp 2726 89
= 2681 6
imp 2728 89
all 2729
imp 2730 89
imp 2727 2731
spec 175 6 1334
spec 2732 481 2733
mp 1377 2734 1334
mp 2679 2723 2735
= 386 941
imp 2737 89
all 2738
imp 2739 89
* 246 362
s 2741
= 7 2742
imp 2743 89
all 2744
imp 2745 89
* 1 2742
+ 2747 5
= 481 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2746 2753
imp 2754 89
= 1381 2687
imp 2756 89
all 2757
imp 2758 89
+ 2692 1379
= 481 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 2755 2767
imp 2740 2768
* 366 481
s 2770
= 1475 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 1473
= 533 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 917 2784
imp 1718 2785
all 2786
spec 2787 5 1334
spec 2769 1 2788
mp 1377 2789 1334
all 2721
s 1472
= 169 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 951
all 2797
all 2798
= 386 1679
imp 2800 89
all 2801
imp 2802 89
imp 333 2755
imp 2803 2804
imp 2799 2805
s 1542
= 169 2807
imp 2808 89
all 2809
imp 2810 89
* 168 941
s 2812
= 7 2813
imp 2814 89
all 2815
imp 2816 89
* 1 2813
+ 2818 5
= 1378 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2817 2824
imp 2825 89
imp 2826 917
imp 2811 2827
all 2828
all 2829
imp 2444 917
imp 1809 2831
imp 2830 2832
all 2833
* 168 1378
s 2835
= 7 2836
imp 2837 89
all 2838
imp 2839 89
* 1 2836
+ 2841 5
= 1472 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2840 2847
imp 2848 89
imp 2849 950
imp 807 2850
all 2851
all 2852
imp 822 950
imp 958 2854
imp 2853 2855
all 2856
all 2857
* 168 1472
s 2859
= 7 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 5
= 1542 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
= 1378 815
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 813 2878
imp 2879 89
imp 2873 2880
imp 807 2881
all 2882
all 2883
= 533 863
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 861 2889
imp 2890 89
imp 2891 2826
imp 958 2892
imp 2884 2893
all 2894
all 2895
all 2896
* 168 1542
s 2898
= 7 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 5
= 2062 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 822
imp 807 2913
all 2914
all 2915
imp 965 2849
imp 958 2917
imp 2916 2918
all 2919
all 2920
all 2921
all 2922
v n14
= 2924 943
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 940 2929
imp 2930 89
imp 2931 822
imp 807 2932
all 2933
all 2934
= 1542 815
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 813 2940
imp 2941 89
imp 965 2942
imp 958 2943
imp 2935 2944
all 2945
all 2946
all 2947
all 2948
all 2949
spec 974 225 1334
spec 2950 127 2951
spec 2923 112 2952
spec 2897 17 2953
spec 2858 1116 2954
spec 2834 5 2955
spec 2806 1 2956
mp 2791 2957 1334
mp 1436 2958 1334
mp 292 2959 1334
mp 2444 2790 2960
mp 2674 2736 2961
intro 2962
= 25 533
imp 2964 89
all 2965
imp 2966 89
= 17 1
imp 2968 89
imp 2969 2727
imp 121 2970
spec 210 5 1334
spec 2971 481 2972
= 386 6
imp 2974 89
all 2975
imp 2976 89
imp 2977 121
spec 622 5 1334
spec 2978 481 2979
mp 1436 2980 1334
mp 2967 2973 2981
mp 2659 2982 1334
mp 1377 2963 2983
mp 1036 1334 2984
intro 2985
* 17 1378
s 2987
+ 2988 1
s 6
* 2990 127
s 2991
= 2989 2992
imp 2993 89
all 2994
imp 2995 89
* 1 2992
+ 2997 2987
= 225 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2996 3003
imp 3004 89
subst 1318 5 481 1334 1339
s 1679
* 3007 127
s 3008
= 1381 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 1379
= 225 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
* 1432 112
s 3023
= 7 3024
imp 3025 89
all 3026
imp 3027 89
* 1 3024
+ 3029 5
= 127 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3028 3035
imp 3036 89
+ 1116 1
= 3038 3024
imp 3039 89
all 3040
imp 3041 89
+ 3029 481
= 127 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
+ 1432 1
* 1679 127
s 3052
= 3051 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 533
= 225 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
= 7 3053
imp 3067 89
all 3068
imp 3069 89
+ 3058 5
= 225 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
= 481 1
imp 3078 3079
imp 3066 3080
* 1805 225
s 3082
= 169 3083
imp 3084 89
all 3085
imp 3086 89
* 1 3083
+ 3088 17
= 362 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3087 3094
imp 3095 89
= 7 3083
imp 3097 89
all 3098
imp 3099 89
+ 3088 5
= 362 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3100 3106
imp 3107 89
imp 3108 104
imp 3096 3109
all 3110
= 169 2742
imp 3112 89
all 3113
imp 3114 89
+ 2747 17
= 481 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3115 3121
imp 3122 89
imp 2755 104
imp 3123 3124
all 3125
all 3126
= 533 314
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 312 3132
imp 3133 89
= 533 326
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 325 3139
imp 3140 89
imp 3141 104
imp 3134 3142
all 3143
all 3144
all 3145
spec 339 112 1334
spec 3146 17 3147
spec 3127 481 3148
spec 3111 362 3149
spec 3081 1 3150
* 1432 225
s 3152
= 3038 3153
imp 3154 89
all 3155
imp 3156 89
* 1 3153
+ 3158 481
= 362 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
= 3051 1432
imp 3167 89
all 3168
imp 3169 89
+ 1679 1
= 3171 1679
imp 3172 89
all 3173
imp 3174 89
* 1679 362
s 3176
= 7 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 5
= 481 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
imp 3190 3078
imp 3175 3191
spec 2721 481 1334
spec 3192 362 3193
spec 92 1116 1334
mp 3170 3194 3195
mp 3166 3196 1334
mp 3050 3151 3197
= 169 736
imp 3199 89
all 3200
imp 3201 89
* 1 736
+ 3203 17
= 225 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3202 3209
imp 3210 89
subst 3211 5 481 1334 1334
mp 3037 3198 3212
subst 3022 362 1 3213 1334
subst 3005 481 5 3006 3214
mp 1036 1334 3215
intro 3216
mp 2659 2986 3217
intro 3218
dne 3219
intro 3220
intro 3221
gen 3222
gen 3223
mp 1654 1334 3224
mp 2419 3225 1334
intro 3226
mp 2422 2657 3227
intro 3228
mp 2425 2596 3229
intro 3230
mp 2594 2595 3231
intro 3232
intro 3233
mp 2448 1334 1334
intro 3235
intro 3236
mp 2450 1334 3237
intro 3238
dne 3239
mp 2448 3234 3240
intro 3241
mp 2419 1334 1334
intro 3243
intro 3244
mp 2450 1334 3245
intro 3246
dne 3247
mp 2419 3242 3248
intro 3249
mp 2451 3250 1334
mp 2553 1334 3251
intro 3252
gen 3253
mp 2453 1334 3254
intro 3255
dne 3256
mp 2523 1334 3257
intro 3258
gen 3259
mp 2456 2496 3260
intro 3261
dne 3262
intro 3263
mp 898 1334 1334
intro 3265
intro 3266
mp 980 1334 3267
intro 3268
dne 3269
mp 898 3264 3270
intro 3271
mp 978 1334 1334
intro 3273
intro 3274
mp 980 1334 3275
intro 3276
dne 3277
mp 978 3272 3278
intro 3279
mp 981 1334 1334
intro 3281
intro 3282
mp 983 1334 3283
intro 3284
dne 3285
mp 981 3280 3286
intro 3287
mp 357 1334 1334
intro 3289
intro 3290
mp 983 1334 3291
intro 3292
dne 3293
mp 357 3288 3294
intro 3295
mp 984 3296 1334
mp 2431 1334 3297
intro 3298
gen 3299
mp 986 1334 3300
intro 3301
dne 3302
mp 2404 1334 3303
intro 3304
gen 3305
mp 989 1334 3306
intro 3307
dne 3308
intro 3309
gen 3310
gen 3311
gen 3312
mp 1021 2377 3313
intro 3314
* 246 481
s 3316
= 7 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 5
= 533 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
imp 3330 89
all 3331
imp 950 89
all 3333
imp 3334 89
= 1378 285
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 283 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
all 3345
spec 474 362 1334
spec 3346 225 3347
spec 3335 5 3348
= 169 3317
imp 3350 89
all 3351
imp 3352 89
+ 3322 17
= 533 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
* 223 533
s 3362
= 7 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 5
= 941 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
= 169 695
imp 3377 89
all 3378
imp 3379 89
* 1 695
+ 3381 17
= 362 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3380 3387
imp 3388 89
= 7 695
imp 3390 89
all 3391
imp 3392 89
+ 3381 5
= 362 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
* 223 362
s 3402
= 169 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 17
= 481 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
= 7 3403
imp 3417 89
all 3418
imp 3419 89
+ 3408 5
= 481 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
imp 3428 104
imp 3416 3429
* 226 481
s 3431
= 169 3432
imp 3433 89
all 3434
imp 3435 89
* 1 3432
+ 3437 17
= 533 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3436 3443
imp 3444 89
= 7 3432
imp 3446 89
all 3447
imp 3448 89
+ 3437 5
= 533 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 104
imp 3445 3458
all 3459
* 246 533
s 3461
= 169 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 17
= 941 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
= 7 3462
imp 3476 89
all 3477
imp 3478 89
+ 3467 5
= 941 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3479 3485
imp 3486 89
imp 3487 104
imp 3475 3488
all 3489
all 3490
= 1378 314
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 312 3496
imp 3497 89
= 1378 326
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 325 3503
imp 3504 89
imp 3505 104
imp 3498 3506
all 3507
all 3508
all 3509
spec 339 225 1334
spec 3510 127 3511
spec 3491 17 3512
spec 3460 1 3513
spec 3430 5 3514
= 386 127
imp 3516 89
all 3517
imp 3518 89
= 224 225
imp 3520 89
all 3521
imp 3522 89
imp 3376 3428
imp 3523 3524
imp 902 2827
all 3526
spec 3527 17 1334
spec 3525 1 3528
mp 3519 3529 1334
mp 3330 3530 1334
mp 3401 3515 3531
mp 3389 3532 1334
subst 3376 1 5 3533 1334
mp 3361 1334 3534
intro 3535
gen 3536
mp 3332 3349 3537
intro 3538
dne 3539
intro 3540
intro 3541
intro 3542
gen 3543
gen 3544
gen 3545
gen 3546
gen 3547
gen 3548
gen 3549
mp 975 3315 3550
intro 3551
imp 679 638
imp 599 3553
all 3554
+ 225 17
+ 3556 1
= 3557 5
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
imp 3564 89
imp 599 3565
imp 3566 89
imp 3567 89
all 3568
+ 362 112
+ 3570 1
= 3571 5
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 641 3576
imp 3577 89
imp 3578 89
imp 599 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
spec 651 113 1334
spec 3584 5 3585
imp 950 292
imp 532 3587
all 3588
all 3589
imp 3590 89
imp 1052 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 917 870
imp 902 3600
all 3601
all 3602
imp 3603 89
all 3604
+ 225 1
= 3606 5
imp 3607 89
all 3608
imp 3609 89
= 8 225
imp 3611 89
all 3612
imp 3613 89
imp 3614 638
imp 599 3615
all 3616
+ 362 1
= 3618 5
imp 3619 89
all 3620
imp 3621 89
imp 950 870
imp 532 3623
all 3624
all 3625
imp 3626 89
all 3627
imp 3628 89
imp 3622 3629
imp 3617 3630
imp 599 3631
+ 481 1
= 3633 5
imp 3634 89
all 3635
imp 3636 89
imp 2826 870
imp 807 3638
all 3639
all 3640
imp 3641 89
all 3642
imp 3643 89
imp 3637 3644
imp 641 3645
imp 599 3646
all 3647
+ 533 1
= 3649 5
imp 3650 89
all 3651
imp 3652 89
= 1472 815
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 813 3658
imp 3659 89
imp 3660 870
imp 807 3661
all 3662
all 3663
imp 3664 89
all 3665
imp 3666 89
imp 3653 3667
imp 641 3668
imp 599 3669
all 3670
all 3671
spec 883 127 1334
spec 3672 112 3673
spec 3648 17 3674
spec 3632 1 3675
mp 599 3676 1334
mp 3555 3677 1334
= 3606 3556
imp 3679 89
all 3680
imp 3681 89
= 3618 3570
imp 3683 89
all 3684
imp 3685 89
imp 3575 3622
imp 3686 3687
= 3633 17
imp 3689 89
all 3690
imp 3691 89
imp 108 3637
imp 3692 3693
all 3694
+ 127 5
spec 125 127 1334
spec 3695 3696 3697
spec 3688 1 3698
= 3696 3696
spec 3680 5 1334
refl 3696
law 3702
mp 3700 3701 3703
intro 3704
mp 3682 3699 3705
mp 3561 3706 1334
mp 3610 3678 3707
= 2156 1399
imp 3709 89
all 3710
imp 3711 89
+ 1404 225
= 17 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
imp 2826 292
imp 1377 3721
all 3722
all 3723
imp 3724 89
imp 3720 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
* 226 112
s 3734
= 224 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 127
= 5 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
= 127 2437
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 2435 3753
imp 3754 89
= 112 2437
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 2435 3760
imp 3761 89
imp 3755 3762
imp 532 3763
all 3764
all 3765
imp 3766 89
imp 3748 3767
imp 3768 89
imp 3769 89
all 3770
imp 3614 727
imp 599 3772
all 3773
= 8 362
imp 3775 89
all 3776
imp 3777 89
imp 3778 793
imp 599 3779
all 3780
* 476 127
s 3782
= 169 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 17
= 5 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
= 225 815
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 813 3801
imp 3802 89
imp 3803 829
imp 1377 3804
all 3805
all 3806
imp 3807 89
imp 3796 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 634 3813
imp 3781 3814
imp 789 3815
imp 634 683
imp 599 3817
all 3818
= 5 3382
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3380 3824
imp 3825 89
= 362 910
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 908 3831
imp 3832 89
= 112 910
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 908 3838
imp 3839 89
imp 3833 3840
imp 807 3841
all 3842
all 3843
imp 3844 89
imp 3826 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 679 3850
imp 3819 3851
imp 675 3852
all 3853
spec 845 1 1334
spec 844 5 3855
spec 3854 112 3856
spec 3816 17 3857
mp 595 3858 1334
mp 3774 3859 1334
= 3571 17
imp 3861 89
all 3862
imp 3863 89
= 113 3570
imp 3865 89
all 3866
imp 3867 89
+ 481 127
= 128 3869
imp 3870 89
all 3871
imp 3872 89
+ 3869 1
= 3874 5
imp 3875 89
all 3876
imp 3877 89
imp 3878 855
imp 3873 3879
= 3606 17
imp 3881 89
all 3882
imp 3883 89
imp 108 3610
imp 3884 3885
all 3886
spec 125 17 1334
spec 3887 3556 3888
spec 3880 5 3889
+ 17 225
= 3891 3556
spec 3866 225 1334
+ 1 112
= 113 3894
spec 15 17 1334
spec 3895 225 3896
mp 3892 3893 3897
intro 3898
mp 3868 3890 3899
mp 3864 3900 1334
mp 117 3860 3901
+ 476 1
= 3903 1493
imp 3904 89
all 3905
imp 3906 89
+ 1498 362
= 17 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3907 3913
imp 3914 89
imp 2849 292
imp 1471 3916
all 3917
all 3918
imp 3919 89
imp 3915 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
spec 3926 1 1334
imp 950 3762
imp 532 3930
all 3931
all 3932
imp 3933 89
imp 3748 3934
imp 3935 89
spec 3728 17 1334
mp 3748 1334 1334
= 386 533
imp 3939 89
all 3940
imp 3941 89
= 225 2748
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 2746 3947
imp 3948 89
= 127 2748
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 2746 3954
imp 3955 89
imp 3949 3956
imp 3942 3957
= 225 910
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 908 3963
imp 3964 89
imp 3833 3965
imp 1471 3966
all 3967
spec 3968 5 1334
spec 3958 1 3969
mp 532 3970 1334
* 246 941
s 3972
= 7 3973
imp 3974 89
all 3975
imp 3976 89
* 1 3973
+ 3978 5
= 1378 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3977 3984
imp 3985 89
imp 3986 3949
imp 3942 3987
imp 2849 3833
imp 1471 3989
all 3990
spec 3991 5 1334
spec 3988 1 3992
mp 532 3993 1334
mp 950 3994 1334
mp 3755 3971 3995
intro 3996
intro 3997
gen 3998
gen 3999
mp 3933 3938 4000
intro 4001
mp 3936 3937 4002
intro 4003
mp 3730 3929 4004
intro 4005
intro 4006
mp 3766 1334 1334
intro 4008
intro 4009
mp 3768 1334 4010
intro 4011
dne 4012
mp 3766 4007 4013
intro 4014
intro 3938
intro 4016
mp 3768 1334 4017
intro 4018
dne 4019
mp 3748 4015 4020
intro 4021
mp 3769 4022 1334
mp 3928 1334 4023
intro 4024
gen 4025
mp 3771 3902 4026
intro 4027
dne 4028
mp 3733 1334 4029
intro 4030
gen 4031
mp 3605 3708 4032
intro 4033
dne 4034
intro 4035
mp 3561 1334 1334
intro 4037
intro 4038
mp 3563 1334 4039
intro 4040
dne 4041
mp 3561 4036 4042
intro 4043
mp 3555 1334 1334
intro 4045
intro 4046
mp 3563 1334 4047
intro 4048
dne 4049
mp 3555 4044 4050
intro 4051
mp 3564 1334 1334
intro 4053
intro 4054
mp 3566 1334 4055
intro 4056
dne 4057
mp 3564 4052 4058
intro 4059
mp 599 1334 1334
intro 4061
intro 4062
mp 3566 1334 4063
intro 4064
dne 4065
mp 599 4060 4066
intro 4067
mp 3567 4068 1334
mp 3599 1334 4069
intro 4070
gen 4071
mp 3569 3586 4072
intro 4073
dne 4074
gen 4075
gen 4076
gen 4077
gen 4078
mp 934 3552 4079
intro 4080
= 169 127
imp 4082 89
all 4083
imp 4084 89
imp 917 3762
imp 4085 4086
all 4087
all 4088
imp 4089 89
all 4090
imp 4091 89
imp 634 4092
all 4093
= 25 17
imp 4095 89
all 4096
imp 4097 89
spec 4093 5 1334
spec 92 5 1334
mp 4098 4099 4100
intro 4101
= 169 223
imp 4103 89
all 4104
imp 4105 89
imp 4106 4086
all 4107
all 4108
imp 4109 89
all 4110
imp 4111 89
imp 734 4112
imp 4093 4113
all 4114
= 2 17
imp 4116 89
all 4117
imp 4118 89
imp 361 871
all 4120
all 4121
imp 4122 89
all 4123
imp 4124 89
imp 4119 4125
ind 4093
= 0 285
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 283 4132
imp 4133 89
imp 2444 4134
imp 361 4135
all 4136
all 4137
spec 4123 0 1334
= 169 17
imp 4140 89
all 4141
imp 4142 89
spec 181 5 1334
= 386 0
imp 4145 89
all 4146
imp 4147 89
imp 97 2727
imp 4148 4149
= 224 17
imp 4151 89
all 4152
imp 4153 89
= 224 5
imp 4155 89
all 4156
imp 4157 89
imp 108 4158
imp 4154 4159
all 4160
spec 125 6 1334
spec 4161 0 4162
spec 4150 5 4163
mp 361 4164 1334
spec 97 5 1334
mp 4119 4165 4166
mp 4143 4144 4167
intro 4168
dne 4169
intro 4170
intro 4171
gen 4172
gen 4173
mp 4138 4139 4174
intro 4175
intro 4176
mp 4126 4127 4177
mp 634 1334 1334
= 169 226
imp 4180 89
all 4181
imp 4182 89
imp 950 829
imp 4183 4184
all 4185
all 4186
imp 4187 89
all 4188
imp 4189 89
imp 2755 89
all 4191
imp 917 89
all 4193
imp 4194 89
= 941 285
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 283 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
all 4205
spec 474 225 1334
spec 4206 127 4207
spec 4195 5 4208
imp 2826 3840
imp 480 4210
all 4211
all 4212
imp 4213 89
all 4214
imp 4215 89
* 223 225
s 4217
= 169 4218
imp 4219 89
all 4220
imp 4221 89
* 1 4218
+ 4223 17
= 5 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4222 4229
imp 4230 89
imp 3965 3840
imp 902 4232
all 4233
all 4234
imp 4235 89
imp 4231 4236
imp 4237 89
imp 4238 89
all 4239
= 447 225
imp 4241 89
all 4242
imp 4243 89
= 59 362
imp 4245 89
all 4246
imp 4247 89
imp 3614 4248
imp 599 4249
all 4250
* 226 362
s 4252
= 169 4253
imp 4254 89
all 4255
imp 4256 89
* 1 4253
+ 4258 17
= 5 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4257 4264
imp 4265 89
= 362 943
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 940 4271
imp 4272 89
= 112 943
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 940 4278
imp 4279 89
imp 4273 4280
imp 532 4281
all 4282
all 4283
imp 4284 89
imp 4266 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 3614 4290
imp 4251 4291
imp 4244 4292
= 447 362
imp 4294 89
all 4295
imp 4296 89
= 59 481
imp 4298 89
all 4299
imp 4300 89
imp 634 4301
imp 599 4302
all 4303
= 5 3354
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 3353 4309
imp 4310 89
= 481 2819
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 2817 4316
imp 4317 89
= 112 2819
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 2817 4323
imp 4324 89
imp 4318 4325
imp 807 4326
all 4327
all 4328
imp 4329 89
imp 4311 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 3778 4335
imp 4304 4336
imp 4297 4337
all 4338
= 533 815
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 813 4344
imp 4345 89
imp 4346 829
imp 807 4347
all 4348
all 4349
imp 4350 89
imp 803 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 634 4356
imp 796 4357
imp 789 4358
all 4359
all 4360
spec 845 5 1334
spec 4361 112 4362
spec 4339 17 4363
spec 4293 1 4364
mp 675 4365 1334
= 8 481
imp 4367 89
all 4368
imp 4369 89
imp 4370 4248
imp 599 4371
spec 4372 1 1334
mp 599 4373 1334
= 128 362
imp 4375 89
all 4376
imp 4377 89
= 25 225
imp 4379 89
all 4380
imp 4381 89
imp 3610 108
imp 4382 4383
spec 125 1 1334
spec 124 112 4385
spec 4384 225 4386
mp 679 4387 1334
mp 4378 4388 1334
mp 3778 4374 4389
intro 4390
intro 4391
gen 4392
mp 686 4366 4393
= 3633 127
imp 4395 89
all 4396
imp 4397 89
imp 3653 108
imp 2967 4399
spec 124 362 4385
spec 4400 112 4401
* 223 481
s 4403
= 7 4404
imp 4405 89
all 4406
imp 4407 89
* 1 4404
+ 4409 5
= 533 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
= 8 533
imp 4418 89
all 4419
imp 4420 89
imp 4417 4421
= 8 941
imp 4423 89
all 4424
imp 4425 89
imp 950 4426
all 4427
= 8 1378
imp 4429 89
all 4430
imp 4431 89
imp 3342 4432
all 4433
all 4434
spec 850 362 1334
spec 4435 225 4436
spec 4428 17 4437
spec 4422 1 4438
mp 2755 4439 1334
mp 4370 4402 4440
mp 4398 4441 1334
mp 679 4394 4442
imp 2849 4280
imp 1120 4444
all 4445
all 4446
imp 4447 89
all 4448
imp 4449 89
spec 4448 1 1334
= 5 225
imp 4452 89
= 386 481
imp 4454 89
all 4455
imp 4456 89
= 362 3480
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 3479 4462
imp 4463 89
= 127 3480
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 3479 4469
imp 4470 89
imp 4464 4471
imp 4457 4472
= 225 2819
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 2817 4478
imp 4479 89
imp 4318 4480
imp 1377 4481
all 4482
spec 4483 5 1334
spec 4473 1 4484
mp 902 4485 1334
* 246 1378
s 4487
= 7 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 5
= 1472 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 4501 4464
imp 4457 4502
imp 2873 4318
imp 1377 4504
all 4505
spec 4506 5 1334
spec 4503 1 4507
mp 902 4508 1334
mp 2826 4509 1334
mp 3965 4486 4510
intro 4511
= 25 362
imp 4513 89
all 4514
imp 4515 89
spec 2971 225 2972
spec 2978 225 2979
mp 480 4518 1334
mp 4516 4517 4519
mp 4453 4520 1334
mp 902 4512 4521
mp 3840 1334 4522
intro 4523
* 6 533
s 4525
= 169 4526
imp 4527 89
all 4528
imp 4529 89
* 1 4526
+ 4531 17
= 127 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4530 4537
imp 4538 89
subst 1318 5 225 1334 1339
* 476 941
s 4541
= 7 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 5
= 1378 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
* 1116 533
s 4556
= 7 4557
imp 4558 89
all 4559
imp 4560 89
* 1 4557
+ 4562 5
= 127 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4561 4568
imp 4569 89
= 224 4542
imp 4571 89
all 4572
imp 4573 89
+ 4547 127
= 1378 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4574 4580
imp 4581 89
* 1116 1378
s 4583
= 2156 4584
imp 4585 89
all 4586
imp 4587 89
* 1 4584
+ 4589 225
= 1472 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
= 7 4584
imp 4598 89
all 4599
imp 4600 89
+ 4589 5
= 1472 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 4601 4607
imp 4608 89
= 127 1
imp 4609 4610
imp 4597 4611
* 1432 1472
s 4613
= 169 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 17
= 1542 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
= 7 4614
imp 4628 89
all 4629
imp 4630 89
+ 4619 5
= 1542 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4631 4637
imp 4638 89
imp 4639 104
imp 4627 4640
all 4641
* 246 1542
s 4643
= 169 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 17
= 2062 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
= 7 4644
imp 4658 89
all 4659
imp 4660 89
+ 4649 5
= 2062 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4661 4667
imp 4668 89
imp 4669 104
imp 4657 4670
all 4671
all 4672
= 2924 314
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 312 4678
imp 4679 89
= 2924 326
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 325 4685
imp 4686 89
imp 4687 104
imp 4680 4688
all 4689
all 4690
all 4691
spec 339 941 1334
spec 4692 533 4693
spec 4673 225 4694
spec 4642 112 4695
spec 4612 1 4696
mp 4582 4697 1334
mp 4555 4698 1334
subst 4570 112 1 4699 1334
intro 4700
* 6 1378
s 4702
= 169 4703
imp 4704 89
all 4705
imp 4706 89
* 1 4703
+ 4708 17
= 1472 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4707 4714
imp 4715 89
= 1 362
refl 225
law 4718
subst 4717 225 5 4540 4719
subst 4716 5 225 4720 1334
mp 4555 4701 4721
subst 4539 225 5 4540 4722
mp 3840 1334 4723
intro 4724
mp 4453 4524 4725
intro 4726
dne 4727
intro 4728
intro 4729
gen 4730
gen 4731
mp 4213 4451 4732
intro 4733
intro 4734
mp 4235 1334 1334
intro 4736
intro 4737
mp 4237 1334 4738
intro 4739
dne 4740
mp 4235 4735 4741
intro 4742
mp 4231 1334 1334
intro 4744
intro 4745
mp 4237 1334 4746
intro 4747
dne 4748
mp 4231 4743 4749
intro 4750
mp 4238 4751 1334
mp 4450 1334 4752
intro 4753
gen 4754
mp 4240 4443 4755
intro 4756
dne 4757
mp 4216 1334 4758
intro 4759
gen 4760
mp 4192 4209 4761
intro 4762
dne 4763
mp 4190 1334 4764
intro 4765
gen 4766
mp 4091 4179 4767
intro 4768
dne 4769
intro 4770
= 25 168
imp 4772 89
all 4773
imp 4774 89
imp 186 108
imp 4775 4776
spec 124 193 4385
spec 4777 17 4778
spec 102 1 1334
mp 102 4779 4780
mp 734 4781 1334
mp 634 4771 4782
intro 4783
intro 4784
gen 4785
mp 4115 4178 4786
mp 4094 4102 4787
intro 4788
intro 4789
intro 4790
gen 4791
gen 4792
gen 4793
gen 4794
mp 884 4081 4795
intro 4796
mp 289 1334 1334
intro 4798
intro 4799
mp 291 1334 4800
intro 4801
dne 4802
+ 5 284
= 4804 127
spec 4380 284 1334
* 5 308
+ 17 4807
= 4808 1
= 1 225
refl 127
law 4811
subst 4810 127 285 1334 4812
= 25 42
spec 15 5 1334
spec 4814 284 4815
subst 4809 285 127 4813 4816
mp 4805 4806 4817
intro 4818
mp 4382 1334 4819
intro 4820
gen 4821
mp 288 4803 4822
intro 4823
dne 4824
intro 4825
gen 4826
gen 4827
gen 4828
gen 4829
mp 851 4797 4830
intro 4831
= 7 127
imp 4833 89
all 4834
imp 4835 89
* 6 225
s 4837
* 4838 1
* 4218 17
s 4840
= 4839 4841
imp 4842 89
all 4843
imp 4844 89
imp 4836 4845
all 4846
imp 4847 89
all 4848
imp 204 683
imp 599 4850
all 4851
* 6 362
s 4853
* 4854 1
* 2742 17
s 4856
= 4855 4857
imp 4858 89
all 4859
imp 4860 89
imp 734 4861
all 4862
imp 4863 89
all 4864
imp 4865 89
imp 4852 4866
imp 675 4867
spec 751 17 1334
spec 4868 5 4869
mp 789 4870 1334
mp 796 4871 1334
= 386 4218
imp 4873 89
all 4874
imp 4875 89
+ 4223 112
= 5 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4876 4882
imp 4883 89
imp 917 3840
imp 902 4885
all 4886
all 4887
imp 4888 89
imp 4884 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
* 308 5
s 4895
* 307 225
+ 4897 17
* 4896 4898
+ 225 4899
= 4900 314
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 312 4905
imp 4906 89
* 4253 112
s 4908
* 4252 481
+ 4910 127
* 4909 4911
+ 481 4912
= 4913 815
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 813 4918
imp 4919 89
imp 822 4920
imp 807 4921
all 4922
all 4923
imp 4924 89
imp 4907 4925
imp 4926 89
s 293
* 278 127
+ 4929 5
* 4928 4930
+ 127 4931
spec 4892 4932 1334
= 25 307
imp 4934 89
all 4935
imp 4936 89
imp 121 2977
spec 175 5 1334
spec 4938 278 4939
= 128 307
imp 4941 89
all 4942
imp 4943 89
= 25 127
imp 4945 89
all 4946
imp 4947 89
= 113 225
imp 4949 89
all 4950
imp 4951 89
imp 3610 121
imp 4952 4953
= 128 17
imp 4955 89
all 4956
imp 4957 89
imp 108 855
imp 4958 4959
all 4960
spec 125 5 1334
spec 4961 112 4962
spec 4954 278 4963
mp 4948 4964 1334
+ 2620 1
= 4966 307
imp 4967 89
all 4968
imp 4969 89
= 128 2620
imp 4971 89
all 4972
imp 4973 89
* 51 225
= 3606 4975
imp 4976 89
all 4977
imp 4978 89
+ 4975 1
= 4980 5
imp 4981 89
all 4982
imp 4983 89
imp 4984 3610
imp 4979 4985
= 3618 17
imp 4987 89
all 4988
imp 4989 89
imp 108 3622
imp 4990 4991
all 4992
spec 125 112 1334
spec 4993 2597 4994
spec 4986 278 4995
= 112 2597
imp 4610 3610
spec 110 112 1334
spec 4998 2597 4999
= 1 2620
spec 56 112 1334
refl 2597
law 5003
subst 5001 2597 112 5002 5004
mp 4997 5000 5005
mp 4974 4996 5006
= 128 127
imp 5008 89
all 5009
imp 5010 89
= 447 246
imp 5012 89
all 5013
imp 5014 89
= 447 223
imp 5016 89
all 5017
imp 5018 89
= 4980 231
imp 5020 89
all 5021
imp 5022 89
imp 3610 5023
imp 5019 5024
= 447 226
imp 5026 89
all 5027
imp 5028 89
+ 2635 1
= 5030 553
imp 5031 89
all 5032
imp 5033 89
imp 108 5034
imp 5029 5035
all 5036
= 5030 148
imp 5038 89
all 5039
imp 5040 89
imp 108 5041
imp 789 5042
all 5043
all 5044
spec 157 51 1334
spec 5045 168 5046
spec 5037 112 5047
spec 5025 112 5048
spec 451 17 1334
mp 5015 5049 5050
spec 92 112 1334
mp 5011 5051 5052
mp 4970 5007 5053
mp 4944 4965 5054
mp 4937 4940 5055
mp 312 1334 5056
* 1 4930
+ 5058 127
* 5059 279
+ 5060 5
= 4932 5061
spec 4902 5059 1334
s 766
* 5064 4898
+ 225 5065
* 1 4898
+ 5067 225
* 5068 308
+ 5069 17
= 5066 5070
* 4218 1
s 5072
* 4217 362
+ 5074 5
* 5073 5075
+ 362 5076
* 1 5075
+ 5078 362
* 5079 4218
+ 5080 5
= 5077 5081
all 5082
* 4253 1
s 5084
* 4252 17
+ 5086 5
* 5085 5087
+ 17 5088
* 1 5087
+ 5090 17
* 5091 4253
+ 5092 5
= 5089 5093
all 5094
all 5095
spec 764 278 1334
spec 5096 127 5097
spec 5083 5 5098
spec 5071 1 5099
mp 5062 5063 5100
intro 5101
mp 4904 5057 5102
intro 5103
mp 4907 1334 5104
* 809 1
= 5106 4912
imp 5107 89
all 5108
imp 5109 89
* 3317 1
= 5111 5
imp 5112 89
all 5113
imp 5114 89
+ 533 5
= 5116 3354
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 3353 5121
imp 5122 89
imp 5115 5123
imp 3361 5124
+ 5074 112
* 4841 5126
= 169 3363
imp 5128 89
all 5129
imp 5130 89
+ 3368 17
= 941 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
* 3363 1
= 5140 5
imp 5141 89
all 5142
imp 5143 89
+ 941 5
= 5145 5132
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5131 5150
imp 5151 89
imp 5144 5152
imp 5139 5153
all 5154
= 169 3973
imp 5156 89
all 5157
imp 5158 89
+ 3978 17
= 1378 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
* 3973 1
= 5168 5
imp 5169 89
all 5170
imp 5171 89
+ 1378 5
= 5173 5160
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5159 5178
imp 5179 89
imp 5172 5180
imp 5167 5181
all 5182
all 5183
= 1472 314
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 312 5189
imp 5190 89
+ 1472 5
= 5192 314
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 312 5197
imp 5198 89
imp 770 5199
imp 5191 5200
all 5201
all 5202
all 5203
spec 784 362 1334
spec 5204 225 5205
spec 5184 5 5206
spec 5155 1 5207
spec 5125 5127 5208
mp 822 5209 1334
= 5106 4909
imp 5211 89
all 5212
imp 5213 89
* 476 481
s 5215
* 5216 127
s 5217
= 5111 5218
imp 5219 89
all 5220
imp 5221 89
* 5218 5
= 5111 5223
imp 5224 89
all 5225
imp 5226 89
imp 5222 5227
= 5140 17
imp 5229 89
all 5230
imp 5231 89
= 5140 69
imp 5233 89
all 5234
imp 5235 89
imp 5232 5236
all 5237
spec 619 4838 1334
spec 5238 4841 5239
spec 5228 5126 5240
= 7 362
imp 5242 89
all 5243
imp 5244 89
* 6 481
s 5246
* 5247 1
= 5248 5218
imp 5249 89
all 5250
imp 5251 89
imp 5245 5252
spec 5253 5 1334
mp 807 5254 1334
mp 5214 5241 5255
mp 5110 5210 5256
intro 5257
intro 5258
gen 5259
gen 5260
mp 4924 5105 5261
intro 5262
mp 4927 4933 5263
intro 5264
mp 4894 1334 5265
intro 5266
gen 5267
mp 4849 4872 5268
intro 5269
dne 5270
intro 5271
intro 5272
intro 5273
gen 5274
gen 5275
gen 5276
gen 5277
mp 846 4832 5278
intro 5279
mp 312 1334 1334
intro 5281
intro 5282
mp 320 1334 5283
intro 5284
dne 5285
mp 312 1334 5286
mp 318 1334 1334
intro 5288
intro 5289
mp 320 1334 5290
intro 5291
dne 5292
+ 362 17
= 5294 4877
imp 5295 89
all 5296
imp 5297 89
= 5072 17
imp 5299 89
all 5300
+ 481 112
+ 4258 127
= 5302 5303
imp 5304 89
all 5305
imp 5306 89
* 8 4218
+ 5308 112
= 5294 5309
spec 5305 8 1334
* 18 4253
+ 5312 127
= 3894 5313
* 5 4218
+ 5315 112
= 1 481
refl 362
law 5318
subst 5317 362 5316 1334 5319
* 17 4253
+ 5321 127
+ 5322 1
= 5323 5313
* 4253 5
= 1 5325
refl 5072
law 5327
subst 5326 5072 17 1334 5328
subst 1870 17 5072 5329 1872
+ 5322 5325
= 5331 1
* 127 225
* 1 5333
* 5 5333
+ 415 112
+ 5335 5336
+ 5 5337
+ 1425 5338
+ 5334 5339
+ 1 5340
= 1 5313
= 5313 1
+ 5335 415
+ 5 5344
+ 1425 5345
+ 5334 5346
+ 1 5347
+ 5348 112
* 17 1876
* 17 362
+ 5350 5351
+ 17 5352
+ 363 5353
+ 1877 5354
+ 5 5355
+ 5356 127
= 5357 1
+ 5347 112
+ 1 5359
+ 5355 127
+ 5 5361
= 5362 8
= 5361 1
+ 5346 112
+ 5334 5365
+ 5354 127
+ 1877 5367
+ 1877 1
= 5368 5369
= 5367 1
+ 5345 112
+ 1425 5372
+ 5353 127
+ 363 5374
+ 363 1
= 5375 5376
= 5374 1
+ 5344 112
+ 5 5379
+ 5352 127
+ 17 5381
= 5382 25
+ 5352 1
+ 5351 1
+ 5350 5385
= 5384 5386
* 112 1913
+ 5388 5
+ 5389 1
+ 5388 8
= 5390 5391
all 5392
spec 23 5335 1334
spec 5393 415 5394
spec 5387 112 5395
refl 5380
law 5397
subst 5383 5379 5337 5396 5398
+ 5353 1
+ 17 5384
= 5400 5401
+ 112 8
= 159 5403
all 5404
spec 23 5 1334
spec 5405 5344 5406
spec 5402 112 5407
subst 5378 5380 5338 5399 5408
refl 5373
law 5410
subst 5377 5372 5338 5409 5411
+ 5354 1
+ 363 5400
= 5413 5414
+ 1867 5
+ 5416 1
+ 1867 8
= 5417 5418
all 5419
spec 23 1425 1334
spec 5420 5345 5421
spec 5415 112 5422
subst 5371 5373 5339 5412 5423
refl 5366
law 5425
subst 5370 5365 5339 5424 5426
+ 5355 1
+ 1877 5413
= 5428 5429
* 17 1913
+ 5431 5
+ 5432 1
+ 5431 8
= 5433 5434
all 5435
spec 23 5334 1334
spec 5436 5346 5437
spec 5430 112 5438
subst 5364 5366 5340 5427 5439
refl 5360
law 5441
subst 5363 5359 5340 5440 5442
+ 5356 1
+ 5 5428
= 5444 5445
spec 23 1 1334
spec 22 5347 5447
spec 5446 112 5448
subst 5358 5360 5341 5443 5449
+ 1 127
= 5313 5451
= 5312 1
+ 5333 225
+ 51 5454
* 13 5455
+ 5 17
+ 1876 362
+ 51 5458
* 5457 5459
= 5460 1
+ 5334 1425
+ 1 5462
+ 5463 5345
+ 1877 363
+ 5 5465
+ 5466 5353
= 5467 1
+ 5462 5345
+ 1 5469
+ 5465 5353
+ 5 5471
= 5472 8
+ 5465 1
+ 1877 5376
= 5474 5475
spec 5436 1425 5437
spec 5476 5345 5477
refl 5470
law 5479
subst 5473 5469 5347 5478 5480
+ 5466 1
+ 5 5474
= 5482 5483
spec 22 5462 5447
spec 5484 5345 5485
subst 5468 5470 5348 5481 5486
* 1 5455
* 5 5455
+ 5488 5489
* 5 5459
* 17 5459
+ 5491 5492
= 5493 1
+ 5463 5489
+ 5466 5492
= 5496 5482
= 5492 1
* 5 51
* 5 5454
+ 5499 5500
* 17 51
* 17 5458
+ 5502 5503
= 5504 1
+ 5 5500
+ 17 5503
= 5507 25
+ 1876 1
* 17 5509
+ 5350 70
= 5510 5511
* 112 8
+ 148 608
= 5513 5514
all 5515
spec 74 5 1334
spec 5516 5333 5517
spec 5512 225 5518
refl 5506
law 5520
subst 5508 5500 5344 5519 5521
+ 1 5503
= 5504 5523
spec 53 5 1334
refl 5501
law 5526
subst 5524 5499 5 5525 5527
subst 5505 5506 5345 5522 5528
* 17 447
+ 5502 70
= 5530 5531
spec 5516 51 5517
spec 5532 5454 5533
subst 5498 5501 5345 5529 5534
refl 5495
law 5536
subst 5497 5489 5345 5535 5537
+ 1 5492
= 5493 5539
= 5491 1
* 1 5454
+ 52 5542
* 5 5458
+ 5499 5544
= 5545 1
+ 1 5542
+ 5 5544
= 5548 8
* 5 5509
+ 1877 59
= 5550 5551
spec 74 1 1334
spec 73 5333 5553
spec 5552 225 5554
refl 5547
law 5556
subst 5549 5542 5462 5555 5557
+ 1 5544
= 5545 5559
spec 53 1 1334
refl 5543
law 5562
subst 5560 52 1 5561 5563
subst 5546 5547 5463 5558 5564
* 5 447
+ 5499 59
= 5566 5567
spec 73 51 5553
spec 5568 5454 5569
subst 5541 5543 5463 5565 5570
refl 5490
law 5572
subst 5540 5488 5463 5571 5573
subst 5494 5495 5464 5538 5574
* 5457 1
+ 59 70
= 5576 5577
spec 80 1 1334
spec 79 5 5579
spec 5578 5455 5580
subst 5461 5490 5464 5575 5581
subst 5461 5464 5348 5487 5582
* 13 4218
* 5457 4253
= 5585 5576
= 4253 1
+ 5454 51
+ 5458 51
= 5589 1
+ 51 225
+ 5333 5591
+ 1876 447
+ 51 5509
= 5593 5594
+ 1913 8
+ 1913 1
+ 5 5597
= 5596 5598
all 5599
spec 34 5333 1334
spec 5600 51 5601
spec 5595 225 5602
+ 225 51
+ 5333 5604
+ 362 51
+ 1876 5606
= 5607 5509
+ 1 362
= 3618 5609
spec 15 225 1334
spec 5610 51 5611
refl 5605
law 5613
subst 5608 5604 5591 5612 5614
+ 5458 1
+ 1876 3618
= 5616 5617
+ 1913 5
+ 5619 1
= 5620 5596
all 5621
spec 23 5333 1334
spec 5622 225 5623
spec 5618 51 5624
subst 5590 5605 5592 5615 5625
subst 5590 5592 5455 5603 5626
s 5454
= 1 5589
+ 5454 0
s 5630
+ 5458 0
s 5632
= 5633 193
add0 5454
law 5635
refl 5631
law 5637
subst 5634 5630 5454 5636 5638
addS 5454 0
law 5640
subst 5590 5631 5628 5639 5641
refl 5588
law 5643
subst 5629 5588 5628 5642 5644
= 4253 193
= 4252 1
+ 51 127
* 5648 225
* 5591 362
= 5650 1
+ 225 5333
spec 5610 5333 5611
+ 4975 5333
* 51 362
+ 5655 1876
+ 1 1876
= 5656 5657
spec 56 225 1334
refl 5654
law 5660
subst 5658 4975 225 5659 5661
* 5591 1
* 225 1
+ 55 5664
= 5663 5665
+ 51 5
* 5667 1
+ 55 59
= 5668 5669
all 5670
spec 80 51 1334
spec 5671 127 5672
spec 5666 225 5673
subst 5651 5654 5652 5662 5674
subst 5651 5652 5454 5653 5675
= 4252 1519
= 226 1
+ 127 51
+ 1 225
= 3606 5680
spec 15 127 1334
spec 5681 51 5682
= 1 5604
= 5604 1
+ 127 0
s 5686
+ 225 0
s 5688
= 5689 193
add0 127
law 5691
refl 5687
law 5693
subst 5690 5686 127 5692 5694
addS 127 0
law 5696
subst 5685 5687 223 5695 5697
refl 5679
law 5699
subst 5684 5679 223 5698 5700
subst 5678 5679 5648 5683 5701
refl 4217
law 5703
subst 5677 223 5648 5702 5704
subst 5647 5649 5454 5676 5705
refl 4218
law 5707
subst 5646 4217 5454 5706 5708
subst 5587 5628 5588 5645 5709
subst 5587 5588 5455 5627 5710
refl 5584
law 5712
subst 5586 4218 5455 5711 5713
= 5312 4258
spec 4814 1 4815
refl 5308
law 5717
subst 5715 8 13 5716 5718
subst 5453 5584 5456 5714 5719
subst 5453 5456 5348 5583 5720
refl 5309
law 5722
subst 5452 5308 5348 5721 5723
subst 5343 5349 5341 5450 5724
subst 5342 5309 5341 5725 5723
+ 5338 5463
+ 5351 127
+ 5350 5728
+ 17 5729
+ 5730 5466
= 5731 1
+ 1425 5337
+ 5334 5733
+ 1 5734
+ 5 5735
+ 363 5729
+ 1877 5737
+ 5 5738
+ 17 5739
= 5740 1
+ 5 5734
+ 1 5742
+ 17 5738
+ 5 5744
= 5745 8
= 5744 1
+ 5 5733
+ 5334 5748
+ 17 5737
+ 1877 5750
= 5751 5369
+ 17 5376
+ 363 25
= 5753 5754
+ 5 113
= 5403 5756
all 5757
spec 34 5 1334
spec 5758 1425 5759
spec 5755 5337 5760
refl 5749
law 5762
subst 5752 5748 5339 5761 5763
+ 17 5369
+ 1877 25
= 5765 5766
spec 5758 5334 5759
spec 5767 5733 5768
subst 5747 5749 5340 5764 5769
refl 5743
law 5771
subst 5746 5742 5340 5770 5772
spec 5758 1 5759
spec 32 5734 5774
subst 5741 5743 5341 5773 5775
+ 5337 5463
+ 5 5777
+ 5729 5466
+ 17 5779
= 5780 25
= 5779 1
+ 1425 5336
+ 5334 5783
+ 1 5784
+ 5335 5785
+ 363 5728
+ 1877 5787
+ 5 5788
+ 5350 5789
= 5790 1
+ 5335 5784
+ 1 5792
+ 5350 5788
+ 5 5794
= 5795 8
= 5794 1
+ 5335 5783
+ 5334 5798
+ 5350 5787
+ 1877 5800
= 5801 5369
+ 5350 5376
+ 5350 1
+ 363 5804
= 5803 5805
+ 5388 1
+ 5 5807
= 5391 5808
all 5809
spec 34 5335 1334
spec 5810 1425 5811
spec 5806 5336 5812
refl 5799
law 5814
subst 5802 5798 5733 5813 5815
+ 5350 5369
+ 1877 5804
= 5817 5818
spec 5810 5334 5811
spec 5819 5783 5820
subst 5797 5799 5734 5816 5821
refl 5793
law 5823
subst 5796 5792 5734 5822 5824
+ 5350 8
+ 5 5804
= 5826 5827
spec 5810 1 5811
spec 5828 5784 5829
subst 5791 5793 5735 5825 5830
+ 5336 5463
+ 5335 5832
+ 5728 5466
+ 5350 5834
= 5835 5804
= 5834 1
+ 1425 112
+ 5334 5838
+ 1 5839
+ 415 5840
+ 363 127
+ 1877 5842
+ 5 5843
+ 5351 5844
= 5845 1
+ 415 5839
+ 1 5847
+ 5351 5843
+ 5 5849
= 5850 8
= 5849 1
+ 415 5838
+ 5334 5853
+ 5351 5842
+ 1877 5855
= 5856 5369
+ 5351 5376
+ 363 5385
= 5858 5859
* 112 481
+ 5861 8
+ 5861 1
+ 5 5863
= 5862 5864
all 5865
spec 34 415 1334
spec 5866 1425 5867
spec 5860 112 5868
refl 5854
law 5870
subst 5857 5853 5783 5869 5871
+ 5351 5369
+ 1877 5385
= 5873 5874
spec 5866 5334 5867
spec 5875 5838 5876
subst 5852 5854 5784 5872 5877
refl 5848
law 5879
subst 5851 5847 5784 5878 5880
+ 5351 8
+ 5 5385
= 5882 5883
spec 5866 1 5867
spec 5884 5839 5885
subst 5846 5848 5785 5881 5886
+ 112 5463
+ 415 5888
+ 127 5466
+ 5351 5890
= 5891 5385
= 5890 1
+ 112 5462
+ 1 5894
+ 127 5465
+ 5 5896
= 5897 8
= 5896 1
+ 112 1425
+ 5334 5900
+ 127 363
+ 1877 5902
= 5903 5369
= 128 5451
spec 15 112 1334
spec 5905 1425 5906
refl 5901
law 5908
subst 5904 5900 5838 5907 5909
+ 127 5369
+ 1877 128
= 5911 5912
+ 225 8
+ 5 3606
= 5914 5915
all 5916
spec 34 112 1334
spec 5917 5334 5918
spec 5913 1425 5919
subst 5899 5901 5839 5910 5920
refl 5895
law 5922
subst 5898 5894 5839 5921 5923
+ 127 8
+ 5 128
= 5925 5926
spec 5917 1 5918
spec 5927 5462 5928
subst 5893 5895 5840 5924 5929
refl 5889
law 5931
subst 5892 5888 5840 5930 5932
+ 5728 1
+ 5351 128
= 5934 5935
+ 5861 5
+ 5937 1
= 5938 5862
all 5939
spec 23 415 1334
spec 5940 112 5941
spec 5936 5463 5942
subst 5837 5889 5841 5933 5943
subst 5837 5841 5785 5887 5944
refl 5833
law 5946
subst 5836 5832 5785 5945 5947
+ 5729 1
+ 5350 5934
= 5949 5950
spec 5393 5336 5394
spec 5951 5463 5952
subst 5782 5833 5786 5948 5953
subst 5782 5786 5735 5831 5954
refl 5778
law 5956
subst 5781 5777 5735 5955 5957
+ 5730 1
+ 17 5949
= 5959 5960
spec 5405 5337 5406
spec 5961 5463 5962
subst 5732 5778 5736 5958 5963
subst 5732 5736 5341 5776 5964
+ 5338 5072
+ 5730 5325
= 5967 5959
= 5325 1
* 5455 1
* 5459 5
= 5971 1
* 5454 1
+ 55 5973
* 5458 5
+ 343 5975
= 5976 1
+ 1 5973
+ 5 5975
= 5979 8
= 5975 1
* 5333 1
+ 5982 5664
* 1876 5
* 362 5
+ 5984 5985
= 5986 1
+ 5334 5664
+ 1877 5985
= 5989 5369
= 1953 1519
spec 66 225 1334
spec 5991 1 5992
refl 5988
law 5994
subst 5990 5664 1425 5993 5995
+ 1 5985
= 5986 5997
= 5984 1
* 127 1425
* 225 363
= 6001 1
* 1 127
* 6003 225
* 415 1
* 5 5664
= 6005 6006
spec 85 127 1886
spec 6007 225 6008
* 127 1
* 6010 225
* 225 5
* 6012 362
= 6013 1519
= 5664 1425
spec 66 127 1334
spec 6015 1 6016
refl 6011
law 6018
subst 6014 6010 6003 6017 6019
= 1 6013
* 6012 1
* 225 59
= 6022 6023
* 5985 1
* 362 59
= 6025 6026
all 6027
spec 86 127 1334
spec 6028 1 6029
spec 6024 225 6030
subst 6021 6011 6000 6031 6019
subst 6002 6011 6004 6020 6032
subst 6002 6004 5334 6009 6033
* 127 5664
* 225 5985
= 6036 5664
refl 6035
law 6038
subst 6037 5664 1425 5993 6039
* 1876 1
* 225 1953
= 6041 6042
spec 6028 225 6029
spec 6043 1 6044
subst 5999 6035 6000 6040 6045
subst 5999 6000 5334 6034 6046
refl 5983
law 6048
subst 5998 5982 5334 6047 6049
subst 5987 5988 5462 5996 6050
* 5458 1
+ 6041 1953
= 6052 6053
* 5619 1
* 1913 1
+ 6056 59
= 6055 6057
all 6058
spec 80 5333 1334
spec 6059 225 6060
spec 6054 1 6061
subst 5981 5983 5462 6051 6062
refl 5978
law 6064
subst 5980 5973 5462 6063 6065
+ 1 5975
= 5976 6067
spec 56 1 1334
refl 5974
law 6070
subst 6068 55 1 6069 6071
subst 5977 5978 5463 6066 6072
* 5459 1
+ 55 6052
= 6074 6075
spec 5671 5454 5672
spec 6076 1 6077
subst 5972 5974 5463 6073 6078
= 5325 64
subst 6080 4218 5455 5711 5328
subst 5969 5970 5463 6079 6081
refl 5966
law 6083
subst 5968 5072 5463 6082 6084
+ 1 5325
= 5331 6086
= 5322 1
= 5322 5451
= 5321 1
= 5321 70
refl 5315
law 6092
subst 6091 4218 5455 5711 6093
subst 6090 5489 5345 5535 6094
refl 5316
law 6096
subst 6089 5315 5345 6095 6097
subst 6088 5372 5338 5409 6098
+ 5316 5072
refl 6100
law 6101
subst 6087 5316 5338 6099 6102
subst 5332 5966 5727 6085 6103
subst 5332 5727 5341 5965 6104
subst 5332 5341 5309 5726 6105
subst 5324 5072 17 5330 6106
subst 5314 5316 362 5320 6107
mp 5310 5311 6108
intro 6109
mp 5307 1334 6110
intro 6111
gen 6112
mp 5301 1334 6113
intro 6114
dne 6115
mp 5298 1334 6116
intro 6117
gen 6118
mp 317 5293 6119
intro 6120
dne 6121
mp 775 5287 6122
intro 6123
intro 6124
intro 6125
gen 6126
gen 6127
gen 6128
gen 6129
gen 6130
mp 785 5280 6131
intro 6132
+ 1085 17
* 885 6134
+ 112 6135
= 6136 1
* 5 112
* 1 6138
* 17 112
* 1 6140
* 112 112
* 17 6142
* 1 6143
+ 17 6140
+ 5 6145
+ 6144 6146
+ 6141 6147
+ 6139 6148
+ 64 6149
* 5 6134
+ 6151 112
* 6152 223
+ 6153 17
= 1 6154
= 6154 1
+ 6144 6145
+ 6141 6157
+ 6139 6158
+ 64 6159
+ 6160 5
* 5 2470
* 112 127
* 5 6163
* 127 127
* 112 6165
* 5 6166
+ 112 6163
+ 6167 6168
+ 6164 6169
+ 6162 6170
+ 1882 6171
+ 6172 17
= 6173 1
+ 6159 5
+ 64 6175
+ 6171 17
+ 1882 6177
+ 1882 1
= 6178 6179
= 6177 1
+ 6158 5
+ 6139 6182
+ 6170 17
+ 6162 6184
+ 6162 1
= 6185 6186
= 6184 1
+ 6157 5
+ 6141 6189
+ 6169 17
+ 6164 6191
+ 6164 1
= 6192 6193
= 6191 1
+ 6145 5
+ 6144 6196
+ 6168 17
+ 6167 6198
+ 6167 1
= 6199 6200
= 6198 1
+ 5 6140
+ 17 6203
+ 112 25
+ 17 113
= 6205 6206
all 5927
spec 34 17 1334
spec 6208 5 6209
spec 6207 6140 6210
+ 6140 5
+ 17 6212
+ 6163 17
+ 112 6214
= 6215 113
+ 6163 1
+ 1 6163
= 6217 6218
spec 15 6140 1334
spec 6219 5 6220
refl 6213
law 6222
subst 6216 6212 6203 6221 6223
+ 6168 1
+ 112 6217
= 6225 6226
+ 3696 1
= 6228 5925
all 6229
spec 23 17 1334
spec 6230 6140 6231
spec 6227 5 6232
subst 6202 6213 6204 6224 6233
subst 6202 6204 6146 6211 6234
refl 6197
law 6236
subst 6201 6196 6146 6235 6237
+ 6169 1
+ 6167 6225
= 6239 6240
* 225 225
* 127 6242
* 17 6243
+ 6244 5
+ 6245 1
+ 6244 8
= 6246 6247
all 6248
spec 23 6144 1334
spec 6249 6145 6250
spec 6241 5 6251
subst 6195 6197 6147 6238 6252
refl 6190
law 6254
subst 6194 6189 6147 6253 6255
+ 6170 1
+ 6164 6239
= 6257 6258
* 17 5333
+ 6260 5
+ 6261 1
+ 6260 8
= 6262 6263
all 6264
spec 23 6141 1334
spec 6265 6157 6266
spec 6259 5 6267
subst 6188 6190 6148 6256 6268
refl 6183
law 6270
subst 6187 6182 6148 6269 6271
+ 6171 1
+ 6162 6257
= 6273 6274
* 17 991
+ 6276 5
+ 6277 1
+ 6276 8
= 6278 6279
all 6280
spec 23 6139 1334
spec 6281 6158 6282
spec 6275 5 6283
subst 6181 6183 6149 6272 6284
refl 6176
law 6286
subst 6180 6175 6149 6285 6287
+ 6172 1
+ 1882 6273
= 6289 6290
+ 6212 1
+ 6140 8
= 6292 6293
all 6294
spec 23 64 1334
spec 6295 6159 6296
spec 6291 5 6297
subst 6174 6176 6150 6288 6298
= 6154 42
= 6153 1
+ 6141 17
+ 64 6302
+ 51 112
* 6303 6304
+ 6164 112
+ 1882 6306
* 6307 5648
= 6308 1
+ 64 6139
+ 6310 6158
+ 1882 6162
+ 6312 1
+ 1882 6186
= 6313 6314
spec 6295 6139 6296
spec 6315 6158 6316
* 64 6304
* 6302 6304
+ 6318 6319
* 1882 5648
* 6306 5648
+ 6321 6322
= 6323 1
+ 6310 6319
+ 6312 6322
= 6326 6313
= 6322 1
+ 6141 6144
+ 6329 6145
+ 6164 6167
+ 6331 1
+ 6164 6200
= 6332 6333
spec 6265 6144 6266
spec 6334 6145 6335
* 6141 6304
* 17 6304
+ 6337 6338
* 6164 5648
* 112 5648
+ 6340 6341
= 6342 1
+ 6329 6338
+ 6331 6341
= 6345 6332
= 6341 1
+ 5502 6140
* 112 51
+ 6349 6163
= 6350 6218
spec 53 17 1334
refl 6348
law 6353
subst 6351 5502 17 6352 6354
* 112 447
+ 6349 608
= 6356 6357
* 127 8
* 127 5
+ 6360 6010
= 6359 6361
all 6362
spec 74 17 1334
spec 6363 51 6364
spec 6358 112 6365
subst 6347 6348 6145 6355 6366
refl 6344
law 6368
subst 6346 6338 6145 6367 6369
+ 1 6341
= 6342 6371
= 6340 1
* 6141 51
* 6141 112
+ 6374 6375
* 6164 51
* 6164 127
+ 6377 6378
= 6379 1
+ 6141 6375
+ 6164 6378
= 6382 6193
= 6378 1
* 6140 112
* 1 6385
* 6163 127
* 5 6387
= 6388 59
* 6163 1
* 112 6010
= 6390 6391
* 6360 1
* 127 59
= 6393 6394
all 6395
spec 86 17 1334
spec 6396 112 6397
spec 6392 112 6398
refl 6386
law 6400
subst 6389 6385 6143 6399 6401
* 6164 1
* 5 6390
= 6403 6404
spec 85 6140 1886
spec 6405 112 6406
subst 6384 6386 6144 6402 6407
refl 6381
law 6409
subst 6383 6375 6144 6408 6410
+ 1 6378
= 6379 6412
spec 53 6141 1334
refl 6376
law 6415
subst 6413 6374 6141 6414 6416
subst 6380 6381 6329 6411 6417
* 6164 447
+ 6377 6403
= 6419 6420
* 6260 8
* 6260 5
* 6260 1
+ 6423 6424
= 6422 6425
all 6426
spec 74 6141 1334
spec 6427 51 6428
spec 6421 112 6429
subst 6373 6376 6329 6418 6430
refl 6339
law 6432
subst 6372 6337 6329 6431 6433
subst 6343 6344 6330 6370 6434
* 6306 1
+ 6403 608
= 6436 6437
* 6261 1
+ 6424 59
= 6439 6440
all 6441
spec 80 6141 1334
spec 6442 17 6443
spec 6438 6304 6444
subst 6328 6339 6330 6435 6445
subst 6328 6330 6158 6336 6446
refl 6325
law 6448
subst 6327 6319 6158 6447 6449
+ 1 6322
= 6323 6451
= 6321 1
* 64 51
* 64 112
+ 6454 6455
* 1882 51
* 1882 127
+ 6457 6458
= 6459 1
+ 64 6455
+ 1882 6458
= 6462 6179
spec 1885 112 1887
refl 6461
law 6465
subst 6463 6455 6139 6464 6466
+ 1 6458
= 6459 6468
spec 53 64 1334
refl 6456
law 6471
subst 6469 6454 64 6470 6472
subst 6460 6461 6310 6467 6473
* 1882 447
+ 6457 1883
= 6475 6476
* 6140 8
* 6140 5
* 6140 1
+ 6479 6480
= 6478 6481
all 6482
spec 74 64 1334
spec 6483 51 6484
spec 6477 112 6485
subst 6453 6456 6310 6474 6486
refl 6320
law 6488
subst 6452 6318 6310 6487 6489
subst 6324 6325 6311 6450 6490
* 6307 1
+ 1883 6436
= 6492 6493
* 6212 1
+ 6480 59
= 6495 6496
all 6497
spec 80 64 1334
spec 6498 6302 6499
spec 6494 6304 6500
subst 6309 6320 6311 6491 6501
subst 6309 6311 6160 6317 6502
* 6303 246
* 6307 223
= 6505 6492
= 223 1
+ 112 51
spec 5905 51 5906
= 1 5679
= 5679 1
+ 112 0
s 6512
= 5687 193
add0 112
law 6515
refl 6513
law 6517
subst 6514 6512 112 6516 6518
addS 112 0
law 6520
subst 6511 6513 246 6519 6521
refl 6508
law 6523
subst 6510 6508 246 6522 6524
subst 6507 6508 6304 6509 6525
refl 6504
law 6527
subst 6506 246 6304 6526 6528
* 1 223
= 6153 6530
= 6152 1
+ 64 6141
+ 6533 17
+ 1882 6164
+ 6535 1
+ 1882 6193
= 6536 6537
spec 6295 6141 6296
spec 6538 17 6539
= 6152 3894
= 6151 1
* 1 6203
* 5 25
+ 1882 59
= 6544 6545
spec 73 5 5553
spec 6546 6140 6547
= 6151 59
= 6134 1
= 6134 42
= 6010 6003
spec 66 112 1334
spec 6552 17 6553
refl 754
law 6555
subst 6551 664 6140 6554 6556
subst 6550 6212 6203 6221 6557
refl 757
law 6559
subst 6549 754 6203 6558 6560
subst 6542 6543 6533 6548 6561
refl 758
law 6563
subst 6541 757 6533 6562 6564
subst 6532 6534 6303 6540 6565
refl 759
law 6567
subst 6531 758 6303 6566 6568
subst 6301 6504 6305 6529 6569
subst 6301 6305 6160 6503 6570
refl 760
law 6572
subst 6300 759 6160 6571 6573
subst 6156 6161 6150 6299 6574
subst 6155 760 6150 6575 6573
+ 6144 6203
+ 6141 6577
+ 6139 6578
+ 64 6579
+ 17 6580
+ 17 6163
+ 6167 6582
+ 6164 6583
+ 6162 6584
+ 1882 6585
+ 112 6586
= 6587 1
+ 17 6579
+ 64 6589
+ 112 6585
+ 1882 6591
= 6592 6179
= 6591 1
+ 17 6578
+ 6139 6595
+ 112 6584
+ 6162 6597
= 6598 6186
= 6597 1
+ 17 6577
+ 6141 6601
+ 112 6583
+ 6164 6603
= 6604 6193
= 6603 1
+ 6144 6204
+ 112 6582
+ 6167 6608
= 6609 6200
refl 6607
law 6611
subst 6610 6204 6146 6211 6612
+ 112 6200
+ 6167 113
= 6614 6615
spec 6208 6144 6209
spec 6616 6203 6617
subst 6606 6607 6147 6613 6618
refl 6602
law 6620
subst 6605 6601 6147 6619 6621
+ 112 6193
+ 6164 113
= 6623 6624
spec 6208 6141 6209
spec 6625 6577 6626
subst 6600 6602 6148 6622 6627
refl 6596
law 6629
subst 6599 6595 6148 6628 6630
+ 112 6186
+ 6162 113
= 6632 6633
spec 6208 6139 6209
spec 6634 6578 6635
subst 6594 6596 6149 6631 6636
refl 6590
law 6638
subst 6593 6589 6149 6637 6639
+ 112 6179
+ 1882 113
= 6641 6642
spec 6208 64 6209
spec 6643 6579 6644
subst 6588 6590 6150 6640 6645
= 6136 113
= 6135 1
+ 1 580
+ 51 6649
* 6650 6203
* 5 127
+ 5 6652
+ 51 6653
* 6654 6582
= 6655 1
+ 6139 6329
+ 64 6657
+ 6203 6658
+ 6162 6331
+ 1882 6660
+ 6582 6661
= 6662 1
+ 6144 6140
+ 6141 6664
+ 6139 6665
+ 64 6666
+ 5 6667
+ 6167 6163
+ 6164 6669
+ 6162 6670
+ 1882 6671
+ 17 6672
= 6673 1
+ 5 6666
+ 64 6675
+ 17 6671
+ 1882 6677
= 6678 6179
= 6677 1
+ 5 6665
+ 6139 6681
+ 17 6670
+ 6162 6683
= 6684 6186
= 6683 1
+ 5 6664
+ 6141 6687
+ 17 6669
+ 6164 6689
= 6690 6193
+ 17 6200
+ 6167 25
= 6692 6693
spec 5758 6144 5759
spec 6694 6140 6695
refl 6688
law 6697
subst 6691 6687 6577 6696 6698
+ 17 6193
+ 6164 25
= 6700 6701
spec 5758 6141 5759
spec 6702 6664 6703
subst 6686 6688 6578 6699 6704
refl 6682
law 6706
subst 6685 6681 6578 6705 6707
+ 17 6186
+ 6162 25
= 6709 6710
spec 5758 6139 5759
spec 6711 6665 6712
subst 6680 6682 6579 6708 6713
refl 6676
law 6715
subst 6679 6675 6579 6714 6716
+ 17 6179
+ 1882 25
= 6718 6719
spec 5758 64 5759
spec 6720 6666 6721
subst 6674 6676 6580 6717 6722
+ 6140 6658
+ 5 6724
+ 6163 6661
+ 17 6726
= 6727 25
= 6726 1
+ 6140 6657
+ 64 6730
+ 6163 6660
+ 1882 6732
= 6733 6179
= 6732 1
+ 6140 6329
+ 6139 6736
+ 6163 6331
+ 6162 6738
= 6739 6186
= 6738 1
+ 6140 6144
+ 6141 6742
+ 6163 6167
+ 6164 6744
= 6745 6193
spec 6219 6144 6220
refl 6743
law 6748
subst 6746 6742 6664 6747 6749
+ 6163 6193
+ 6164 6217
= 6751 6752
+ 5333 8
+ 5333 1
+ 5 6755
= 6754 6756
all 6757
spec 34 6140 1334
spec 6758 6141 6759
spec 6753 6144 6760
subst 6741 6743 6665 6750 6761
refl 6737
law 6763
subst 6740 6736 6665 6762 6764
+ 6163 6186
+ 6162 6217
= 6766 6767
spec 6758 6139 6759
spec 6768 6329 6769
subst 6735 6737 6666 6765 6770
refl 6731
law 6772
subst 6734 6730 6666 6771 6773
+ 6163 6179
+ 1882 6217
= 6775 6776
spec 6758 64 6759
spec 6777 6657 6778
subst 6729 6731 6667 6774 6779
refl 6725
law 6781
subst 6728 6724 6667 6780 6782
+ 6582 1
+ 17 6217
= 6784 6785
spec 5405 6140 5406
spec 6786 6658 6787
subst 6663 6725 6668 6783 6788
subst 6663 6668 6580 6723 6789
* 51 6203
* 6649 6203
+ 6791 6792
* 51 6582
* 6653 6582
+ 6794 6795
= 6796 1
+ 6203 6792
+ 6582 6795
= 6799 6784
= 6795 1
+ 6139 6144
+ 6533 6802
+ 6162 6167
+ 6535 6804
= 6805 1
+ 6141 6802
+ 64 6807
+ 6164 6804
+ 1882 6809
= 6810 6179
+ 6164 6186
+ 6162 6193
= 6812 6813
+ 6260 1
+ 5 6815
= 6263 6816
all 6817
spec 34 6141 1334
spec 6818 6139 6819
spec 6814 6144 6820
refl 6808
law 6822
subst 6811 6807 6657 6821 6823
spec 6538 6802 6539
subst 6806 6808 6658 6824 6825
* 580 6203
+ 6543 6827
* 5 6582
* 6652 6582
+ 6829 6830
= 6831 1
+ 6533 6827
+ 6535 6830
= 6834 6536
= 6830 1
* 580 5
* 580 6140
+ 6837 6838
* 6652 17
* 6652 6163
+ 6840 6841
= 6842 1
+ 6139 6838
+ 6162 6841
= 6845 6186
= 6841 1
* 112 6140
* 1 6848
* 127 6163
* 5 6850
= 6851 59
= 6850 1
* 664 112
* 1085 127
= 6855 6003
refl 6854
law 6857
subst 6856 664 6140 6554 6858
= 1 6855
* 1085 1
* 127 608
= 6861 6862
all 6024
spec 86 112 1334
spec 6864 17 6865
spec 6863 112 6866
subst 6860 6854 6848 6867 6858
subst 6853 6854 6385 6859 6868
subst 6853 6385 6143 6399 6869
refl 6849
law 6871
subst 6852 6848 6143 6870 6872
* 6652 1
* 5 6010
= 6874 6875
spec 85 112 1886
spec 6876 6140 6877
subst 6847 6849 6144 6873 6878
refl 6844
law 6880
subst 6846 6838 6144 6879 6881
+ 1 6841
= 6842 6883
= 6840 1
* 1 148
* 5 146
= 6887 59
spec 6552 5 6553
refl 6886
law 6890
subst 6888 148 6138 6889 6891
spec 6876 5 6877
subst 6885 6886 6139 6892 6893
refl 6839
law 6895
subst 6884 6837 6139 6894 6896
subst 6843 6844 6802 6882 6897
* 6652 25
+ 6840 6874
= 6899 6900
* 17 225
* 6902 8
* 6902 5
* 6902 1
+ 6904 6905
= 6903 6906
all 6907
spec 74 580 1334
spec 6908 5 6909
spec 6901 6140 6910
subst 6836 6839 6802 6898 6911
refl 6833
law 6913
subst 6835 6827 6802 6912 6914
+ 1 6830
= 6831 6916
refl 6828
law 6918
subst 6917 6543 6533 6548 6919
subst 6832 6833 6803 6915 6920
* 6653 1
+ 59 6874
= 6922 6923
spec 79 580 5579
spec 6924 6203 6925
subst 6801 6828 6803 6921 6926
subst 6801 6803 6658 6826 6927
refl 6798
law 6929
subst 6800 6792 6658 6928 6930
+ 1 6795
= 6796 6932
= 6794 1
* 51 6140
+ 343 6935
* 51 6163
+ 2635 6937
= 6938 1
+ 5 6935
+ 17 6937
= 6941 25
spec 56 6140 1334
refl 6940
law 6944
subst 6942 6935 6140 6943 6945
+ 1 6937
= 6938 6947
spec 56 5 1334
refl 6936
law 6950
subst 6948 343 5 6949 6951
subst 6939 6940 6203 6946 6952
* 51 25
+ 2635 55
= 6954 6955
* 51 8
+ 343 55
= 6957 6958
all 6959
spec 74 51 1334
spec 6960 5 6961
spec 6956 6140 6962
subst 6934 6936 6203 6953 6963
refl 6793
law 6965
subst 6933 6791 6203 6964 6966
subst 6797 6798 6659 6931 6967
* 6654 1
+ 55 6922
= 6969 6970
spec 5671 6649 5672
spec 6971 6203 6972
subst 6656 6793 6659 6968 6973
subst 6656 6659 6580 6790 6974
* 6650 754
* 6654 6134
= 6977 6969
refl 6976
law 6979
subst 6978 754 6203 6558 6980
* 1 6134
= 6135 6982
= 885 1
+ 6649 51
+ 6653 51
= 6986 1
+ 51 580
+ 1 6988
+ 5 447
+ 51 8
= 6990 6991
spec 34 1 1334
spec 33 51 6993
spec 6992 580 6994
+ 580 51
+ 1 6996
+ 6652 51
+ 5 6998
= 6999 8
+ 6652 1
+ 1 6652
= 7001 7002
spec 15 580 1334
spec 7003 51 7004
refl 6997
law 7006
subst 7000 6996 6988 7005 7007
+ 6653 1
+ 5 7001
= 7009 7010
spec 22 580 5447
spec 7011 51 7012
subst 6987 6997 6989 7008 7013
subst 6987 6989 6650 6995 7014
s 6649
= 1 6986
+ 6649 0
s 7018
+ 6653 0
s 7020
= 7021 193
add0 6649
law 7023
refl 7019
law 7025
subst 7022 7018 6649 7024 7026
addS 6649 0
law 7028
subst 6987 7019 7016 7027 7029
refl 6985
law 7031
subst 7017 6985 7016 7030 7032
= 885 193
= 231 1
* 6304 1
* 5648 5
= 7037 1
+ 55 608
+ 343 6360
= 7040 1
+ 1 608
+ 5 6360
= 7043 8
spec 6552 1 6553
refl 7042
law 7046
subst 7044 608 580 7045 7047
+ 1 6360
= 7040 7049
refl 7039
law 7051
subst 7050 55 1 6069 7052
subst 7041 7042 6649 7048 7053
* 5648 1
+ 55 6010
= 7055 7056
spec 5671 112 5672
spec 7057 1 7058
subst 7038 7039 6649 7054 7059
= 231 64
refl 251
law 7062
subst 7061 246 6304 6526 7063
subst 7035 7036 6649 7060 7064
refl 753
law 7066
subst 7034 251 6649 7065 7067
subst 6984 7016 6985 7033 7068
subst 6984 6985 6650 7015 7069
refl 755
law 7071
subst 6983 753 6650 7070 7072
subst 6648 6976 6651 6981 7073
subst 6648 6651 6580 6975 7074
refl 756
law 7076
subst 6647 755 6580 7075 7077
subst 6137 6581 6150 6646 7078
subst 6137 6150 760 6576 7079
gen 7080
gen 7081
gen 7082
gen 7083
mp 765 6133 7084
intro 7085
imp 734 4845
all 7087
imp 7088 89
all 7089
imp 7090 89
imp 204 7091
all 7092
spec 7092 1 1334
spec 92 1 1334
mp 92 7094 7095
intro 7096
imp 263 4845
all 7098
imp 7099 89
all 7100
imp 7101 89
imp 219 7102
imp 7092 7103
all 7104
= 7 0
imp 7106 89
all 7107
imp 7108 89
imp 7109 743
all 7110
imp 7111 89
all 7112
imp 7113 89
imp 97 7114
ind 7092
* 6 112
s 7117
* 7118 1
* 279 0
s 7120
= 7119 7121
imp 7122 89
all 7123
imp 7124 89
imp 7109 7125
all 7126
spec 7112 0 1334
spec 181 1 1334
imp 97 186
imp 361 7130
= 386 17
imp 7132 89
all 7133
imp 7134 89
imp 108 2727
imp 7135 7136
all 7137
spec 125 193 1334
spec 7138 0 7139
spec 7131 1 7140
mp 7109 7141 1334
spec 97 1 1334
mp 97 7142 7143
mp 180 7129 7144
intro 7145
dne 7146
intro 7147
gen 7148
mp 7127 7128 7149
intro 7150
intro 7151
mp 7115 7116 7152
spec 4777 5 4778
mp 102 7154 4780
mp 219 7155 1334
mp 204 1334 7156
= 7 223
imp 7158 89
all 7159
imp 7160 89
* 4253 17
s 7162
= 4855 7163
imp 7164 89
all 7165
imp 7166 89
imp 7161 7167
all 7168
imp 7169 89
all 7170
imp 7171 89
* 695 5
= 7173 5073
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
= 113 112
imp 7180 89
all 7181
imp 7182 89
* 809 5
= 7184 5085
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 4836 7191
imp 5011 7192
imp 4251 7193
imp 4244 7194
imp 3778 4301
imp 599 7196
all 7197
* 904 5
s 5111
= 7199 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 219 7207
imp 4382 7208
imp 7198 7209
imp 4297 7210
all 7211
= 447 481
imp 7213 89
all 7214
imp 7215 89
= 59 533
imp 7217 89
all 7218
imp 7219 89
imp 679 7220
imp 599 7221
all 7222
* 936 5
* 3462 1
s 7225
= 7224 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 219 7233
imp 690 7234
imp 7223 7235
imp 7216 7236
all 7237
all 7238
spec 711 112 1334
spec 7239 17 7240
spec 7212 17 7241
spec 7195 5 7242
mp 675 7243 1334
mp 686 7244 1334
spec 92 17 1334
mp 7183 7245 7246
mp 958 7247 1334
= 7 226
imp 7249 89
all 7250
imp 7251 89
* 5216 17
s 7253
= 5248 7254
imp 7255 89
all 7256
imp 7257 89
imp 7252 7258
all 7259
imp 7260 89
all 7261
imp 7262 89
= 7 476
imp 7264 89
all 7265
imp 7266 89
* 4526 1
* 4557 17
s 7269
= 7268 7270
imp 7271 89
all 7272
imp 7273 89
imp 7267 7274
all 7275
imp 7276 89
all 7277
imp 7278 89
* 127 7254
+ 7280 17
* 5216 7281
s 7282
= 5248 7283
imp 7284 89
all 7285
imp 7286 89
imp 7252 7287
all 7288
* 17 5073
+ 7290 1
spec 7277 7291 1334
* 936 1
= 7293 5
imp 7294 89
all 7295
imp 7296 89
s 5325
* 4909 7298
* 112 7298
+ 7300 5
* 4253 7301
s 7302
= 1 7283
* 5216 1
s 7305
* 127 7306
+ 7307 1
* 5216 7308
s 7309
* 5218 7306
= 7310 7311
* 4557 1
s 7313
* 5 7314
+ 7315 1
* 4557 7316
s 7317
* 4557 5
s 7319
* 7320 7314
= 7318 7321
all 7322
spec 722 4253 1334
spec 7323 112 7324
spec 7312 5 7325
refl 7303
law 7327
subst 7304 7303 7299 7326 7328
imp 1863 89
* 5218 7254
= 5248 7331
imp 7332 89
all 7333
imp 7334 89
* 4557 225
s 7336
= 7293 7337
imp 7338 89
all 7339
imp 7340 89
* 7337 5
= 7293 7342
imp 7343 89
all 7344
imp 7345 89
imp 7341 7346
= 5168 17
imp 7348 89
all 7349
imp 7350 89
= 5168 69
imp 7352 89
all 7353
imp 7354 89
imp 7351 7355
all 7356
* 193 362
s 7358
spec 619 7359 1334
spec 7357 4909 7360
spec 7347 7298 7361
= 7 225
imp 7363 89
all 7364
imp 7365 89
= 7268 7337
imp 7367 89
all 7368
imp 7369 89
imp 5245 7370
spec 7371 1 1334
spec 210 1 1334
spec 209 127 7373
spec 622 1 1334
spec 621 127 7375
mp 7252 7376 1334
mp 3614 7374 7377
mp 7330 7378 1334
mp 7366 7372 7379
mp 5252 7362 7380
mp 7335 1334 7381
intro 7382
* 4557 112
s 7384
* 7337 7385
= 7268 7386
imp 7387 89
all 7388
imp 7389 89
subst 1342 1 127 1334 1359
* 476 533
s 7392
* 7393 1
= 7394 5
imp 7395 89
all 7396
imp 7397 89
* 7298 4909
= 1 7331
* 5218 1
* 1 5218
= 7401 7402
spec 66 4909 1334
spec 7403 7298 7404
refl 7299
law 7406
subst 7400 7299 7399 7405 7407
* 3432 1
= 7409 7254
imp 7410 89
all 7411
imp 7412 89
= 7394 7385
imp 7414 89
all 7415
imp 7416 89
* 7385 5
= 7394 7418
imp 7419 89
all 7420
imp 7421 89
imp 7417 7422
* 1116 941
s 7424
* 7425 1
= 7426 17
imp 7427 89
all 7428
imp 7429 89
= 7426 69
imp 7431 89
all 7432
imp 7433 89
imp 7430 7434
all 7435
spec 619 3403 1334
spec 7436 7298 7437
spec 7423 4909 7438
* 3403 17
= 7440 7298
spec 7411 17 1334
mp 7441 7442 1334
intro 7443
mp 7413 7439 7444
subst 7398 7399 7299 7408 7445
subst 7390 127 1 7391 7446
mp 7335 1334 7447
intro 7448
mp 7330 7383 7449
intro 7450
dne 7451
subst 7297 7299 7303 7329 7452
intro 7453
gen 7454
mp 7289 7292 7455
intro 7456
mp 7279 1334 7457
intro 7458
gen 7459
mp 7176 1334 7460
intro 7461
dne 7462
mp 7263 1334 7463
intro 7464
gen 7465
mp 7179 7248 7466
intro 7467
dne 7468
mp 7172 1334 7469
intro 7470
gen 7471
mp 7090 7157 7472
intro 7473
dne 7474
intro 7475
intro 7476
gen 7477
mp 7105 7153 7478
mp 7093 7097 7479
intro 7480
intro 7481
gen 7482
gen 7483
mp 752 7086 7484
intro 7485
s 148
* 17 7487
+ 7488 5
* 112 7489
s 7490
= 7491 1
* 17 17
* 5 7493
* 1 7494
+ 1901 1882
+ 7495 7496
+ 51 7497
s 664
* 7499 7487
= 1 7500
= 7500 1
+ 51 1882
+ 51 1901
* 7503 7504
+ 51 6140
+ 51 6138
* 7506 7507
= 7508 1
+ 7495 1882
+ 7504 7510
* 5 6143
+ 7512 6140
+ 7507 7513
= 7514 1
+ 1901 7510
+ 51 7516
+ 6138 7513
+ 51 7518
= 7519 447
+ 7512 1
+ 6138 7521
+ 6138 1
+ 7512 7523
= 7522 7524
+ 2470 8
+ 2470 1
+ 5 7527
= 7526 7528
all 7529
spec 34 1901 1334
spec 7530 7495 7531
spec 7525 1882 7532
refl 7517
law 7534
subst 7520 7516 7497 7533 7535
+ 7507 1
+ 51 7523
= 7537 7538
+ 5667 1
= 7540 6991
all 7541
spec 23 51 1334
spec 7542 1901 7543
spec 7539 7510 7544
subst 7515 7517 7498 7536 7545
* 51 7504
* 1882 7504
+ 7547 7548
* 51 7507
* 6140 7507
+ 7550 7551
= 7552 1
+ 7504 7548
+ 7507 7551
= 7555 7537
= 7551 1
+ 1882 7495
+ 6140 1
+ 1 6140
= 7559 7560
spec 15 1882 1334
spec 7561 7495 7562
* 1882 1901
+ 6457 7564
* 6140 51
* 6140 6138
+ 7566 7567
= 7568 1
+ 1882 7564
+ 6140 7567
= 7571 7559
= 7567 1
* 1 7493
* 5 7574
* 5 6142
* 17 7576
= 7577 1
* 64 7493
spec 1885 7493 1887
* 59 7493
* 69 6142
* 1 6142
= 7582 7583
refl 7581
law 7585
subst 7584 59 64 1904 7586
= 1 7582
spec 84 7493 1930
subst 7588 7581 7575 7589 7586
subst 7578 7581 7579 7587 7590
subst 7578 7579 7495 7580 7591
* 17 1901
* 5 7593
* 112 6138
* 17 7595
= 7596 70
= 7595 1
* 1901 17
* 6138 1
* 5 608
= 7600 7601
spec 85 17 1886
spec 7602 17 7603
* 70 17
* 148 112
= 7606 580
= 608 580
spec 66 17 1334
spec 7608 1 7609
refl 7605
law 7611
subst 7607 70 1901 7610 7612
= 1 7606
spec 6396 1 6397
spec 1927 17 7615
subst 7614 7605 7593 7616 7612
subst 7598 7605 7599 7613 7617
subst 7598 7599 7574 7604 7618
refl 7594
law 7620
subst 7597 7593 7574 7619 7621
* 17 608
= 6480 7623
spec 1928 17 1929
spec 7624 1901 7625
subst 7573 7594 7575 7622 7626
subst 7573 7575 7495 7592 7627
refl 7570
law 7629
subst 7572 7564 7495 7628 7630
+ 1 7567
= 7568 7632
spec 53 1882 1334
refl 7565
law 7635
subst 7633 6457 1882 7634 7636
subst 7569 7570 7558 7631 7637
* 6140 447
+ 7566 6480
= 7639 7640
* 6163 8
* 6163 5
+ 7643 6390
= 7642 7644
all 7645
spec 74 1882 1334
spec 7646 51 7647
spec 7641 1901 7648
subst 7557 7565 7558 7638 7649
subst 7557 7558 7510 7563 7650
refl 7554
law 7652
subst 7556 7548 7510 7651 7653
+ 1 7551
= 7552 7655
= 7550 1
* 51 51
* 51 1901
+ 7658 7659
* 51 6138
+ 7658 7661
= 7662 1
+ 51 7659
+ 51 7661
= 7665 447
spec 56 1901 1334
refl 7664
law 7668
subst 7666 7659 1901 7667 7669
+ 1 7661
= 7662 7671
refl 7660
law 7673
subst 7672 7658 51 1361 7674
subst 7663 7664 7504 7670 7675
* 51 447
+ 7658 55
= 7677 7678
spec 6960 51 6961
spec 7679 1901 7680
subst 7657 7660 7504 7676 7681
refl 7549
law 7683
subst 7656 7547 7504 7682 7684
subst 7553 7554 7511 7654 7685
* 7506 1
+ 55 6480
= 7687 7688
spec 5671 1882 5672
spec 7689 7504 7690
subst 7509 7549 7511 7686 7691
subst 7509 7511 7498 7546 7692
* 7503 713
* 7506 7487
= 7695 7687
= 7487 1
+ 1901 51
+ 1 6138
= 7523 7699
spec 15 1901 1334
spec 7700 51 7701
s 1901
+ 6138 51
= 1 7704
= 7704 1
+ 1901 0
s 7707
+ 6138 0
s 7709
= 7710 193
add0 1901
law 7712
refl 7708
law 7714
subst 7711 7707 1901 7713 7715
addS 1901 0
law 7717
subst 7706 7708 7703 7716 7718
refl 7698
law 7720
subst 7705 7698 7703 7719 7721
= 7487 193
refl 713
law 7724
subst 7723 70 1901 7610 7725
subst 7697 7703 7698 7722 7726
subst 7697 7698 7504 7702 7727
refl 7694
law 7729
subst 7696 713 7504 7728 7730
* 1 7487
= 7500 7732
= 7499 1
+ 1882 51
spec 7561 51 7562
s 1882
+ 6140 51
= 1 7738
= 7738 1
+ 1882 0
s 7741
+ 6140 0
s 7743
= 7744 193
add0 1882
law 7746
refl 7742
law 7748
subst 7745 7741 1882 7747 7749
addS 1882 0
law 7751
subst 7740 7742 7737 7750 7752
refl 7735
law 7754
subst 7739 7735 7737 7753 7755
= 7499 193
spec 7608 5 7609
refl 718
law 7759
subst 7757 69 1882 7758 7760
subst 7734 7737 7735 7756 7761
subst 7734 7735 7503 7736 7762
refl 719
law 7764
subst 7733 718 7503 7763 7765
subst 7502 7694 7505 7731 7766
subst 7502 7505 7498 7693 7767
subst 7501 719 7498 7768 7765
+ 7497 51
+ 6138 6140
+ 7512 7771
+ 7772 51
= 7773 1
+ 51 7496
+ 7495 7775
+ 7512 447
+ 51 7521
= 7777 7778
* 17 6166
+ 7780 8
+ 7780 1
+ 5 7782
= 7781 7783
all 7784
spec 34 7495 1334
spec 7785 51 7786
spec 7779 7496 7787
+ 7496 51
+ 7495 7789
+ 7771 51
+ 7512 7791
= 7792 7521
= 7791 1
+ 1901 7503
+ 6138 447
= 7796 7538
spec 7530 51 7531
spec 7797 1882 7798
+ 1901 7735
+ 6138 7738
= 7801 7523
refl 7800
law 7803
subst 7802 7735 7503 7736 7804
+ 7771 1
+ 6138 7559
= 7806 7807
+ 2470 5
+ 7809 1
= 7810 7526
all 7811
spec 23 1901 1334
spec 7812 1882 7813
spec 7808 51 7814
subst 7794 7800 7795 7805 7815
subst 7794 7795 7775 7799 7816
refl 7790
law 7818
subst 7793 7789 7775 7817 7819
+ 7772 1
+ 7512 7806
= 7821 7822
+ 7780 5
+ 7824 1
= 7825 7781
all 7826
spec 23 7495 1334
spec 7827 7496 7828
spec 7823 51 7829
subst 7774 7790 7776 7820 7830
subst 7774 7776 7498 7788 7831
s 7497
= 1 7773
+ 7497 0
s 7835
+ 7772 0
s 7837
= 7838 193
add0 7497
law 7840
refl 7836
law 7842
subst 7839 7835 7497 7841 7843
addS 7497 0
law 7845
subst 7774 7836 7833 7844 7846
refl 7770
law 7848
subst 7834 7770 7833 7847 7849
= 7491 193
= 7490 1
* 1 1882
+ 7853 5
+ 1 7854
* 17 7855
* 5 6140
+ 7857 17
+ 5 7858
* 112 7859
= 7860 1
* 17 7854
+ 70 7862
* 112 7858
+ 148 7864
= 7865 1
+ 1901 7862
+ 6138 7864
= 7868 7523
= 7864 1
* 17 7853
+ 7871 69
* 112 7857
+ 7873 664
= 7874 1
+ 7495 69
+ 7512 664
= 7877 7521
refl 7876
law 7879
subst 7878 69 1882 7758 7880
+ 1 664
= 7874 7882
= 7873 1
* 17 1882
* 1 7885
* 5 6848
= 7887 59
= 6848 1
* 1882 17
spec 7624 17 7625
* 69 17
= 6854 580
refl 7892
law 7894
subst 7893 69 1882 7758 7895
= 1 6854
* 664 1
* 112 70
= 7898 7899
spec 6396 5 6397
spec 7900 17 7901
subst 7897 7892 7885 7902 7895
subst 7889 7892 7890 7896 7903
subst 7889 7890 7494 7891 7904
refl 7886
law 7906
subst 7888 7885 7494 7905 7907
* 1901 1882
spec 7602 1882 7603
* 70 1882
* 148 6140
= 7912 6141
refl 7911
law 7914
subst 7913 70 1901 7610 7915
= 1 7912
spec 1927 1882 7615
subst 7917 7911 7871 7918 7915
subst 7884 7911 7909 7916 7919
subst 7884 7909 7886 7910 7920
subst 7884 7886 7495 7908 7921
refl 7872
law 7923
subst 7883 7871 7495 7922 7924
subst 7875 7876 7510 7881 7925
+ 7857 1
* 112 7927
+ 7873 608
= 7928 7929
spec 6363 7853 6364
spec 7930 5 7931
subst 7870 7872 7510 7926 7932
refl 7867
law 7934
subst 7869 7862 7510 7933 7935
+ 1 7864
= 7865 7937
refl 7863
law 7939
subst 7938 70 1901 7610 7940
subst 7866 7867 7516 7936 7941
spec 6363 1 6364
spec 5515 7854 7943
subst 7861 7863 7516 7942 7944
subst 7861 7516 7497 7533 7945
= 7490 608
= 7489 1
+ 7854 1
+ 7858 5
= 7950 1
+ 7853 13
+ 7857 8
+ 5 7927
= 7953 7954
* 17 6163
+ 7956 8
+ 7956 1
+ 5 7958
= 7957 7959
all 7960
spec 34 7853 1334
spec 7961 1 7962
spec 7955 5 7963
+ 7853 8
+ 7857 18
= 7966 7927
refl 7965
law 7968
subst 7967 8 13 5716 7969
+ 7858 1
+ 7857 25
= 7971 7972
+ 7956 5
+ 7974 1
= 7975 7957
all 7976
spec 23 7853 1334
spec 7977 5 7978
spec 7973 1 7979
subst 7951 7965 7952 7970 7980
subst 7951 7952 7855 7964 7981
= 7489 13
= 7488 1
* 5 7504
* 17 7507
= 7986 1
+ 5 7853
spec 4814 7853 4815
* 5 1901
+ 5499 7990
* 17 6138
+ 5502 7992
= 7993 1
+ 5 7990
+ 17 7992
= 7996 25
= 7992 1
* 64 17
spec 1885 17 1887
* 59 17
* 69 112
= 8002 580
refl 8001
law 8004
subst 8003 59 64 1904 8005
= 1 8002
spec 84 17 1930
subst 8007 8001 7990 8008 8005
subst 7998 8001 7999 8006 8009
subst 7998 7999 7853 8000 8010
refl 7995
law 8012
subst 7997 7990 7853 8011 8013
+ 1 7992
= 7993 8015
refl 7991
law 8017
subst 8016 5499 5 5525 8018
subst 7994 7995 7988 8014 8019
spec 5532 1901 5533
subst 7987 7991 7988 8020 8021
subst 7987 7988 7854 7989 8022
= 7488 70
refl 714
law 8025
subst 8024 713 7504 7728 8026
subst 7984 7985 7854 8023 8027
refl 715
law 8029
subst 7983 714 7854 8028 8030
subst 7948 7949 7855 7982 8031
refl 716
law 8033
subst 7947 715 7855 8032 8034
subst 7852 7856 7497 7946 8035
refl 717
law 8037
subst 7851 716 7497 8036 8038
subst 7492 7833 7770 7850 8039
subst 7492 7770 7498 7832 8040
subst 7492 7498 719 7769 8041
gen 8042
gen 8043
gen 8044
mp 723 7486 8045
intro 8046
* 2742 5
* 3403 1
s 8049
= 8048 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
= 58 225
imp 8058 89
all 8059
spec 4250 193 1334
spec 451 1 1334
mp 451 8061 8062
= 113 127
imp 8064 89
all 8065
imp 8066 89
imp 855 186
imp 4085 8068
spec 7138 17 7139
spec 8069 112 8070
+ 193 5
= 8072 17
spec 732 5 1334
+ 6 17
= 8075 1
+ 51 13
+ 168 5
= 1 8078
= 8078 1
+ 51 17
+ 8081 5
= 8082 1
+ 51 18
= 8084 447
refl 6991
law 8086
subst 8085 8 13 5716 8087
+ 8081 1
+ 51 25
= 8089 8090
spec 7542 5 7543
spec 8091 1 8092
subst 8083 6991 8077 8088 8093
= 8078 13
= 168 1
+ 5 51
spec 4814 51 4815
+ 17 51
= 1 8099
= 8099 1
+ 5 0
s 8102
+ 17 0
s 8104
= 8105 193
add0 5
law 8107
refl 8103
law 8109
subst 8106 8102 5 8108 8110
addS 5 0
law 8112
subst 8101 8103 6 8111 8113
refl 8097
law 8115
subst 8100 8097 6 8114 8116
subst 8096 8097 5667 8098 8117
refl 7
law 8119
subst 8095 6 5667 8118 8120
subst 8080 7540 8077 8094 8121
subst 8079 7 8077 8122 8120
+ 447 5
spec 7542 1 7543
spec 7541 5 8125
= 8075 42
= 6 1
+ 1 51
spec 15 1 1334
spec 14 51 8130
= 1 8097
= 8097 1
+ 1 0
s 8134
= 8103 193
add0 1
law 8137
refl 8135
law 8139
subst 8136 8134 1 8138 8140
addS 1 0
law 8142
subst 8133 8135 193 8141 8143
refl 8129
law 8145
subst 8132 8129 193 8144 8146
subst 8128 8129 447 8131 8147
refl 8072
law 8149
subst 8127 193 447 8148 8150
subst 8076 8124 8077 8126 8151
subst 8076 8077 7 8123 8152
subst 8076 7 17 1334 8153
mp 8073 8074 8154
intro 8155
mp 734 8071 8156
mp 8067 8157 1334
mp 4836 8063 8158
* 4404 5
s 7409
= 8160 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
* 2742 1
* 2741 2741
* 2741 8170
s 8171
= 8169 8172
imp 8173 89
all 8174
= 447 2741
imp 8176 89
all 8177
imp 8178 89
spec 662 691 1334
= 447 231
imp 8181 89
all 8182
imp 8183 89
imp 599 8184
imp 5019 8185
spec 606 168 1334
spec 8186 225 8187
mp 5015 8188 5050
mp 4297 8189 1334
mp 8179 8180 8190
* 226 533
s 8192
* 8193 5
s 7394
= 8194 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
* 223 17
* 223 4403
* 8203 8204
+ 8205 5
* 4404 8206
= 8207 8161
imp 8208 89
all 8209
imp 8210 89
* 246 5
* 246 2741
* 8212 8213
+ 8214 1
spec 8200 8215 1334
* 2742 8215
* 3403 8214
s 8218
= 8217 8219
spec 8209 8214 1334
= 8207 1
* 2742 8214
+ 8223 8169
* 4404 8205
+ 8225 8160
= 8226 1
+ 8223 8172
* 4403 4403
* 4403 8229
s 8230
+ 8225 8231
= 8232 1
* 808 8214
s 8234
+ 8223 8235
* 3316 8205
s 8237
+ 8225 8238
= 8239 1
+ 2742 808
* 8241 8214
s 8242
+ 4404 3316
* 8244 8205
s 8245
* 1 8205
s 8247
= 8246 8248
= 1 3432
= 3432 1
+ 246 168
* 8252 362
s 8253
+ 223 246
* 8255 481
s 8256
= 8257 1
+ 2741 808
s 8259
= 1 8244
+ 4404 1
+ 4403 1
s 8263
= 8262 8264
spec 11 2741 1334
spec 8265 808 8266
refl 8241
law 8268
subst 8261 8241 8260 8267 8269
= 8257 193
* 8255 1
+ 234 251
= 8272 8273
+ 226 5
* 8275 1
* 226 1
+ 8277 59
= 8276 8278
all 8279
spec 80 246 1334
spec 8280 168 8281
spec 8274 362 8282
refl 8254
law 8284
subst 8271 8253 8259 8283 8285
subst 8258 8260 8241 8270 8286
s 1573
= 3432 8288
+ 246 17
s 8290
= 1 8255
addS 246 17
law 8293
refl 8252
law 8295
subst 8292 8252 8291 8294 8296
= 226 193
+ 223 112
= 1 8299
refl 8290
law 8301
subst 8300 8290 127 1334 8302
refl 223
law 8304
subst 8298 127 8290 8303 8305
subst 5678 8291 8252 8297 8306
refl 3403
law 8308
subst 8289 223 8252 8307 8309
subst 8251 8254 8241 8287 8310
subst 8250 3403 8241 8311 8309
refl 8243
law 8313
subst 8249 8241 3403 8312 8314
+ 8223 8234
s 8316
+ 8225 8237
s 8318
= 8319 193
= 1 8245
* 8244 1
* 4404 1
* 3316 1
+ 8323 8324
= 8322 8325
+ 8193 5
* 8327 1
* 8193 1
+ 8329 59
= 8328 8330
all 8331
spec 80 2742 1334
spec 8332 808 8333
spec 8326 8214 8334
refl 8242
law 8336
subst 8321 8242 8316 8335 8337
refl 8317
law 8339
subst 8320 8316 8242 8338 8340
addS 8223 8234
law 8342
subst 8240 8317 8243 8341 8343
subst 8240 8243 8219 8315 8344
+ 8225 193
= 8232 8346
= 1 8237
= 8237 1
* 168 8212
* 362 8213
* 8350 8351
* 481 8204
* 1 8353
= 8354 8230
* 246 8203
= 1 8356
= 8356 1
* 168 5
* 246 8359
* 246 17
* 223 8361
= 8362 234
refl 8360
law 8364
subst 8363 8359 362 1334 8365
+ 7857 6138
+ 1882 8367
+ 5 8368
= 1 8362
= 8362 1
+ 5 1882
* 6304 8372
* 5648 6145
= 8374 1
+ 8372 8367
+ 6145 1
+ 17 7559
= 8377 8378
spec 5405 1882 5406
spec 8379 8367 8380
* 51 8372
* 112 8372
+ 8382 8383
* 51 6145
* 127 6145
+ 8385 8386
= 8387 1
+ 8372 8383
+ 6145 8386
= 8390 8377
= 8386 1
+ 6138 7857
+ 1 2470
= 7527 8394
spec 15 6138 1334
spec 8395 7857 8396
* 112 1882
+ 148 8398
* 127 6140
+ 146 8400
= 8401 1
+ 6138 8398
+ 2470 8400
= 8404 7527
= 8400 1
* 5 664
* 17 1085
= 8408 70
refl 8407
law 8410
subst 8409 664 6140 6554 8411
* 6138 17
* 2470 1
* 17 6010
= 8414 8415
spec 1928 112 1929
spec 8416 17 8417
* 148 17
* 146 112
= 8420 580
refl 8419
law 8422
subst 8421 148 6138 6889 8423
= 1 8420
* 146 1
* 127 70
= 8426 8427
spec 6864 5 6865
spec 8428 17 8429
subst 8425 8419 8398 8430 8423
subst 8406 8419 8413 8424 8431
subst 8406 8413 8407 8418 8432
subst 8406 8407 7857 8412 8433
refl 8403
law 8435
subst 8405 8398 7857 8434 8436
+ 1 8400
= 8401 8438
refl 8399
law 8440
subst 8439 148 6138 6889 8441
subst 8402 8403 8393 8437 8442
* 127 25
+ 146 6010
= 8444 8445
* 225 8
+ 6012 5664
= 8447 8448
all 8449
spec 74 112 1334
spec 8450 5 8451
spec 8446 1882 8452
subst 8392 8399 8393 8443 8453
subst 8392 8393 8367 8397 8454
refl 8389
law 8456
subst 8391 8383 8367 8455 8457
+ 1 8386
= 8387 8459
= 8385 1
* 51 1882
+ 343 8462
+ 2635 6935
= 8464 1
+ 5 8462
+ 17 6935
= 8467 25
spec 56 1882 1334
refl 8466
law 8470
subst 8468 8462 1882 8469 8471
+ 1 6935
= 8464 8473
refl 8463
law 8475
subst 8474 343 5 6949 8476
subst 8465 8466 8372 8472 8477
spec 6956 1882 6962
subst 8461 8463 8372 8478 8479
refl 8384
law 8481
subst 8460 8382 8372 8480 8482
subst 8388 8389 8376 8458 8483
spec 7057 8372 7058
subst 8375 8384 8376 8484 8485
subst 8375 8376 8369 8381 8486
* 6304 8359
* 5648 8361
= 8489 7055
= 8361 1
* 8081 5
* 6304 17
= 8493 1
+ 343 69
+ 2635 664
= 8496 1
+ 5 69
+ 17 664
= 8499 25
refl 8498
law 8501
subst 8500 69 1882 7758 8502
= 8496 7882
refl 8495
law 8505
subst 8504 343 5 6949 8506
subst 8497 8498 8372 8503 8507
= 7036 7039
spec 5671 17 5672
spec 8509 5 8510
subst 8494 8495 8372 8508 8511
= 8361 1901
= 246 1
spec 3895 51 3896
= 1 6508
= 6508 1
= 6513 193
add0 17
law 8519
refl 8105
law 8521
subst 8518 8104 17 8520 8522
addS 17 0
law 8524
subst 8517 8105 168 8523 8525
refl 8099
law 8527
subst 8516 8099 168 8526 8528
subst 8514 8099 8081 8515 8529
refl 8359
law 8531
subst 8513 168 8081 8530 8532
subst 8491 8492 8372 8512 8533
refl 8488
law 8535
subst 8490 8359 8372 8534 8536
* 1 8361
= 8362 8538
subst 8539 246 6304 6526 8365
subst 8371 8488 8373 8537 8540
subst 8371 8373 8369 8487 8541
subst 8370 8360 8369 8542 8365
+ 5 6138
* 8081 8544
+ 17 2470
* 6304 8546
= 8547 1
+ 1882 7857
+ 8544 8549
+ 6140 7956
+ 8546 8551
= 8552 1
+ 6138 8549
+ 5 8554
+ 2470 8551
+ 17 8556
= 8557 25
= 8556 1
+ 1882 8393
+ 2470 7956
+ 6140 8561
= 8562 7559
refl 8560
law 8564
subst 8563 8393 8367 8397 8565
+ 2470 7559
+ 6140 7527
= 8567 8568
+ 991 8
+ 991 1
+ 5 8571
= 8570 8572
all 8573
spec 34 6138 1334
spec 8574 1882 8575
spec 8569 7857 8576
subst 8559 8560 8368 8566 8577
refl 8555
law 8579
subst 8558 8554 8368 8578 8580
+ 8546 1
+ 17 7527
= 8582 8583
spec 5405 6138 5406
spec 8584 8549 8585
subst 8553 8555 8369 8581 8586
* 51 8544
* 17 8544
+ 8588 8589
* 51 8546
* 112 8546
+ 8591 8592
= 8593 1
+ 8544 8589
+ 8546 8592
= 8596 8582
= 8592 1
+ 69 7992
* 112 2470
+ 664 8600
= 8601 1
+ 1882 7992
+ 6140 8600
= 8604 7559
= 8600 1
* 1882 112
spec 7624 112 7625
* 664 127
= 8609 6003
refl 8002
law 8611
subst 8610 69 1882 7758 8612
= 1 8609
spec 7900 112 7901
subst 8614 8002 7992 8615 8612
subst 8606 8002 8607 8613 8616
subst 8606 8607 7857 8608 8617
refl 8603
law 8619
subst 8605 7992 7857 8618 8620
+ 1 8600
= 8601 8622
refl 8599
law 8624
subst 8623 69 1882 7758 8625
subst 8602 8603 8549 8621 8626
* 112 25
+ 664 608
= 8628 8629
spec 6363 5 6364
spec 8630 6138 8631
subst 8598 8599 8549 8627 8632
refl 8595
law 8634
subst 8597 8589 8549 8633 8635
+ 1 8592
= 8593 8637
= 8591 1
+ 343 7661
* 51 2470
+ 2635 8641
= 8642 1
+ 5 7661
+ 17 8641
= 8645 25
spec 56 6138 1334
refl 8644
law 8648
subst 8646 7661 6138 8647 8649
+ 1 8641
= 8642 8651
refl 8640
law 8653
subst 8652 343 5 6949 8654
subst 8643 8644 8544 8650 8655
spec 6956 6138 6962
subst 8639 8640 8544 8656 8657
refl 8590
law 8659
subst 8638 8588 8544 8658 8660
subst 8594 8595 8550 8636 8661
spec 8509 8544 8510
subst 8548 8590 8550 8662 8663
subst 8548 8550 8369 8587 8664
* 8081 8212
* 6304 8203
= 8667 7036
= 8203 1
* 6304 5
* 5648 17
= 8671 1
+ 343 148
+ 2635 146
= 8674 1
+ 5 148
+ 17 146
= 8677 25
refl 8676
law 8679
subst 8678 148 6138 6889 8680
+ 1 146
= 8674 8682
refl 8673
law 8684
subst 8683 343 5 6949 8685
subst 8675 8676 8544 8681 8686
spec 7057 5 7058
subst 8672 8673 8544 8687 8688
= 8203 1901
refl 8212
law 8691
subst 8690 246 6304 6526 8692
subst 8669 8670 8544 8689 8693
refl 8666
law 8695
subst 8668 8212 8544 8694 8696
* 1 8203
= 8356 8698
refl 8350
law 8700
subst 8699 168 8081 8530 8701
subst 8358 8666 8545 8697 8702
subst 8358 8545 8369 8665 8703
subst 8358 8369 8360 8543 8704
subst 8358 8360 2741 8366 8705
subst 8357 8350 2741 8706 8701
* 4403 1
= 8708 8230
= 1 8353
= 8353 1
* 362 246
* 8712 2741
* 481 223
* 8714 4403
* 1 4403
= 8715 8716
spec 1893 246 1894
refl 8713
law 8719
subst 8717 8712 2741 8718 8720
= 1 8715
* 8714 1
* 481 234
= 8723 8724
spec 1970 246 1971
spec 8725 2741 8726
subst 8722 8713 8351 8727 8720
subst 8711 8713 8170 8721 8728
refl 8351
law 8730
subst 8710 8351 8170 8729 8731
refl 8171
law 8733
subst 8709 8170 8351 8732 8734
subst 8355 2741 8350 8707 8735
* 8203 1
* 3316 8737
* 8356 1892
= 8738 8739
* 3362 59
* 533 1
* 231 8742
= 8741 8743
all 8744
* 226 17
* 8746 59
* 553 70
= 8747 8748
all 8749
all 8750
spec 670 168 1334
spec 8751 362 8752
spec 8745 8212 8753
spec 8740 8213 8754
subst 8349 8352 8171 8736 8755
refl 8234
law 8757
subst 8348 8234 8171 8756 8758
refl 8228
law 8760
subst 8347 8171 8234 8759 8761
subst 8233 8236 8219 8345 8762
+ 8225 1
= 8226 8764
refl 8224
law 8766
subst 8765 8169 8172 1334 8767
subst 8227 8228 8219 8763 8768
+ 8205 1
* 4404 8770
+ 8225 8323
= 8771 8772
* 8193 8
+ 8194 8329
= 8774 8775
all 8776
spec 74 2742 1334
spec 8777 8214 8778
spec 8773 1 8779
subst 8222 8224 8219 8769 8780
mp 8220 8221 8781
intro 8782
mp 8211 8216 8783
intro 8784
mp 8202 1334 8785
intro 8786
gen 8787
mp 8175 8191 8788
intro 8789
dne 8790
mp 8168 1334 8791
intro 8792
gen 8793
mp 8060 8159 8794
intro 8795
dne 8796
mp 8057 1334 8797
intro 8798
gen 8799
mp 218 1334 8800
intro 8801
dne 8802
intro 8803
intro 8804
intro 8805
intro 8806
gen 8807
gen 8808
gen 8809
gen 8810
mp 712 8047 8811
intro 8812
* 1085 69
= 8814 1
* 112 83
* 112 69
* 127 8817
= 8818 1
* 112 1884
* 146 148
= 1 8821
spec 8428 70 8429
refl 666
law 8824
subst 8822 666 8820 8823 8825
= 8818 6010
= 8817 1
* 17 148
= 1 8829
= 8829 1
= 8829 70
refl 1884
law 8833
subst 8832 70 1901 7610 8834
subst 8831 7990 7853 8011 8835
subst 8830 1884 7853 8836 8834
* 17 64
= 8398 1
* 1 69
= 8407 59
refl 8840
law 8842
subst 8841 69 1882 7758 8843
* 1901 5
spec 7602 5 7603
* 70 5
= 8419 1901
refl 8847
law 8849
subst 8848 70 1901 7610 8850
= 1 8419
spec 1927 5 7615
subst 8852 8847 8838 8853 8850
subst 8839 8847 8845 8851 8854
subst 8839 8845 8840 8846 8855
subst 8839 8840 7853 8844 8856
= 8817 608
refl 83
law 8859
subst 8858 59 64 1904 8860
subst 8828 8838 7853 8857 8861
subst 8828 7853 1884 8837 8862
refl 8816
law 8864
subst 8827 83 1884 8863 8865
subst 8819 8820 666 8826 8866
spec 6863 59 6866
subst 8815 8816 666 8867 8868
gen 8869
gen 8870
gen 8871
gen 8872
mp 671 8813 8873
intro 8874
spec 653 1 1334
mp 599 8876 1334
* 168 1
* 17 7493
s 8879
= 8878 8880
imp 8881 89
all 8882
imp 8883 89
s 59
* 6 8885
= 8886 657
spec 8882 8885 1334
s 64
* 193 8889
* 1 1
* 1 8891
s 8892
= 8890 8893
subst 1318 5 193 1334 1339
* 6 5
s 8896
* 2990 8897
= 8898 1
+ 8891 8892
+ 8891 8900
+ 8891 8901
+ 1 8902
+ 1 8903
+ 1 8904
+ 51 8905
+ 51 8906
* 193 193
* 193 8908
s 8909
* 6 6
* 6 8911
s 8912
= 1 8913
= 8913 1
+ 8906 51
+ 655 656
+ 655 8917
+ 655 8918
+ 5 8919
+ 5 8920
+ 5 8921
+ 51 8922
+ 8923 51
= 8924 1
+ 8905 51
+ 51 8926
+ 8922 51
+ 51 8928
= 8929 447
= 8928 1
+ 51 8904
+ 1 8932
spec 6992 8904 6994
+ 8904 51
+ 1 8935
+ 8921 51
+ 5 8937
= 8938 8
= 8937 1
+ 51 8903
+ 1 8941
spec 6992 8903 6994
+ 8903 51
+ 1 8944
+ 8920 51
+ 5 8946
= 8947 8
= 8946 1
+ 51 8902
+ 1 8950
spec 6992 8902 6994
+ 8902 51
+ 1 8953
+ 8919 51
+ 5 8955
= 8956 8
= 8955 1
+ 51 8901
+ 8891 8959
+ 655 447
+ 655 1
+ 51 8962
= 8961 8963
+ 7493 8
+ 7493 1
+ 5 8966
= 8965 8967
all 8968
spec 34 8891 1334
spec 8969 51 8970
spec 8964 8901 8971
+ 8901 51
+ 8891 8973
+ 8918 51
+ 655 8975
= 8976 8962
= 8975 1
+ 51 8900
+ 8891 8979
spec 8964 8900 8971
+ 8900 51
+ 8891 8982
+ 8917 51
+ 655 8984
= 8985 8962
= 8984 1
+ 51 8892
+ 8891 8988
spec 8964 8892 8971
+ 8892 51
+ 8891 8991
+ 656 51
+ 655 8993
= 8994 8962
+ 656 1
+ 1 656
= 8996 8997
spec 15 8892 1334
spec 8998 51 8999
refl 8992
law 9001
subst 8995 8991 8988 9000 9002
+ 8917 1
+ 655 8996
= 9004 9005
+ 7493 5
+ 9007 1
= 9008 8965
all 9009
spec 23 8891 1334
spec 9010 8892 9011
spec 9006 51 9012
subst 8987 8992 8989 9003 9013
subst 8987 8989 8979 8990 9014
refl 8983
law 9016
subst 8986 8982 8979 9015 9017
+ 8918 1
+ 655 9004
= 9019 9020
spec 9010 8900 9011
spec 9021 51 9022
subst 8978 8983 8980 9018 9023
subst 8978 8980 8959 8981 9024
refl 8974
law 9026
subst 8977 8973 8959 9025 9027
+ 8919 1
+ 655 9019
= 9029 9030
spec 9010 8901 9011
spec 9031 51 9032
subst 8958 8974 8960 9028 9033
subst 8958 8960 8950 8972 9034
refl 8954
law 9036
subst 8957 8953 8950 9035 9037
+ 8920 1
+ 5 9029
= 9039 9040
spec 22 8902 5447
spec 9041 51 9042
subst 8949 8954 8951 9038 9043
subst 8949 8951 8941 8952 9044
refl 8945
law 9046
subst 8948 8944 8941 9045 9047
+ 8921 1
+ 5 9039
= 9049 9050
spec 22 8903 5447
spec 9051 51 9052
subst 8940 8945 8942 9048 9053
subst 8940 8942 8932 8943 9054
refl 8936
law 9056
subst 8939 8935 8932 9055 9057
+ 8922 1
+ 5 9049
= 9059 9060
spec 22 8904 5447
spec 9061 51 9062
subst 8931 8936 8933 9058 9063
subst 8931 8933 8906 8934 9064
refl 8927
law 9066
subst 8930 8926 8906 9065 9067
+ 8923 1
+ 51 9059
= 9069 9070
spec 7542 8905 7543
spec 9071 51 9072
subst 8925 8927 8907 9068 9073
s 8906
= 1 8924
+ 8906 0
s 9077
+ 8923 0
s 9079
= 9080 193
add0 8906
law 9082
refl 9078
law 9084
subst 9081 9077 8906 9083 9085
addS 8906 0
law 9087
subst 8925 9078 9075 9086 9088
refl 8916
law 9090
subst 9076 8916 9075 9089 9091
= 8913 193
= 8912 1
+ 1 8891
+ 1 9095
+ 51 9096
* 447 9097
+ 5 655
+ 5 9099
+ 51 9100
* 5667 9101
= 9102 1
+ 1 8901
+ 9097 9104
+ 5 8918
+ 9101 9106
= 9107 1
+ 9096 9104
+ 51 9109
+ 9100 9106
+ 51 9111
= 9112 447
= 9111 1
+ 9095 9104
+ 1 9115
+ 9099 9106
+ 5 9117
= 9118 8
= 9117 1
+ 8891 9104
+ 1 9121
+ 655 9106
+ 5 9123
= 9124 8
+ 655 8
+ 5 8962
= 9126 9127
spec 8969 1 8970
spec 9128 8901 9129
refl 9122
law 9131
subst 9125 9121 8903 9130 9132
+ 9099 1
= 9134 9127
spec 22 8891 5447
spec 9135 9104 9136
subst 9120 9122 8904 9133 9137
refl 9116
law 9139
subst 9119 9115 8904 9138 9140
+ 9100 1
+ 5 9134
= 9142 9143
spec 22 9095 5447
spec 9144 9104 9145
subst 9114 9116 8905 9141 9146
refl 9110
law 9148
subst 9113 9109 8905 9147 9149
+ 9101 1
+ 51 9142
= 9151 9152
spec 7542 9096 7543
spec 9153 9104 9154
subst 9108 9110 8906 9150 9155
* 51 9097
* 1 9097
+ 9157 9158
* 51 9101
* 5 9101
+ 9160 9161
= 9162 1
+ 9097 9158
+ 9101 9161
= 9165 9151
= 9161 1
* 1 9096
+ 52 9168
* 5 9100
+ 5499 9170
= 9171 1
+ 1 9168
+ 5 9170
= 9174 8
= 9170 1
* 1 9095
+ 8891 9177
* 5 9099
+ 655 9179
= 9180 8962
* 5 8
+ 655 59
= 9182 9183
spec 73 1 5553
spec 9184 8891 9185
refl 9178
law 9187
subst 9181 9177 8900 9186 9188
spec 9184 9095 9185
subst 9176 9178 8901 9189 9190
refl 9173
law 9192
subst 9175 9168 8901 9191 9193
+ 1 9170
= 9171 9195
refl 9169
law 9197
subst 9196 52 1 5561 9198
subst 9172 9173 9104 9194 9199
spec 5568 9096 5569
subst 9167 9169 9104 9200 9201
refl 9164
law 9203
subst 9166 9158 9104 9202 9204
+ 1 9161
= 9162 9206
= 9160 1
* 51 9096
+ 7658 9209
* 51 9100
+ 7658 9211
= 9212 1
+ 51 9209
+ 51 9211
= 9215 447
= 9211 1
* 51 9095
+ 55 9218
* 51 9099
+ 343 9220
= 9221 1
+ 1 9218
+ 5 9220
= 9224 8
= 9220 1
* 51 8891
+ 55 9227
* 51 655
+ 343 9229
= 9230 1
+ 1 9227
+ 5 9229
= 9233 8
spec 56 8891 1334
refl 9232
law 9236
subst 9234 9227 8891 9235 9237
+ 1 9229
= 9230 9239
refl 9228
law 9241
subst 9240 55 1 6069 9242
subst 9231 9232 9095 9238 9243
spec 6960 1 6961
spec 6959 8891 9245
subst 9226 9228 9095 9244 9246
refl 9223
law 9248
subst 9225 9218 9095 9247 9249
+ 1 9220
= 9221 9251
refl 9219
law 9253
subst 9252 55 1 6069 9254
subst 9222 9223 9096 9250 9255
spec 6959 9095 9245
subst 9217 9219 9096 9256 9257
refl 9214
law 9259
subst 9216 9209 9096 9258 9260
+ 1 9211
= 9212 9262
refl 9210
law 9264
subst 9263 7658 51 1361 9265
subst 9213 9214 9097 9261 9266
spec 7679 9096 7680
subst 9208 9210 9097 9267 9268
refl 9159
law 9270
subst 9207 9157 9097 9269 9271
subst 9163 9164 9105 9205 9272
spec 5671 1 5672
spec 5670 9097 9274
subst 9103 9159 9105 9273 9275
subst 9103 9105 8906 9156 9276
* 447 8908
* 5667 8911
= 9279 5668
= 8911 1
* 447 447
* 5667 5667
= 9283 1
+ 447 9095
spec 7541 9095 8125
* 1 447
+ 7677 9287
* 51 5667
* 5 5667
+ 9289 9290
= 9291 1
+ 447 9287
+ 5667 9290
= 9294 7540
= 9290 1
+ 52 8891
+ 5499 655
+ 1 655
= 9298 9299
refl 9297
law 9301
subst 9300 52 1 5561 9302
spec 5568 1 5569
subst 9296 9297 9095 9303 9304
refl 9293
law 9306
subst 9295 9287 9095 9305 9307
+ 1 9290
= 9291 9309
= 9289 1
+ 7658 343
= 9312 1
+ 51 55
+ 51 343
= 9315 447
refl 9314
law 9317
subst 9316 55 1 6069 9318
+ 1 343
= 9312 9320
refl 7678
law 9322
subst 9321 7658 51 1361 9323
subst 9313 9314 447 9319 9324
spec 7679 1 7680
subst 9311 7678 447 9325 9326
refl 9288
law 9328
subst 9310 7677 447 9327 9329
subst 9292 9293 9285 9308 9330
spec 5670 447 9274
subst 9284 9288 9285 9331 9332
subst 9284 9285 9097 9286 9333
* 447 193
* 5667 6
= 9336 5668
refl 9335
law 9338
subst 9337 193 447 8148 9339
* 1 6
= 8911 9341
refl 8908
law 9343
subst 9342 193 447 8148 9344
subst 9281 9335 9282 9340 9345
subst 9281 9282 9097 9334 9346
refl 9278
law 9348
subst 9280 8908 9097 9347 9349
* 1 8911
= 8912 9351
refl 8909
law 9353
subst 9352 193 447 8148 9354
subst 9094 9278 9098 9350 9355
subst 9094 9098 8906 9277 9356
refl 8910
law 9358
subst 9093 8909 8906 9357 9359
subst 8915 9075 8916 9092 9360
subst 8915 8916 8907 9074 9361
subst 8914 8910 8907 9362 9359
+ 51 447
+ 51 9095
* 9364 9365
+ 51 5667
+ 51 9099
* 9367 9368
= 9369 1
+ 1 9104
+ 51 9371
+ 9365 9372
+ 5 9106
+ 51 9374
+ 9368 9375
= 9376 1
+ 9095 9372
+ 51 9378
+ 9099 9375
+ 51 9380
= 9381 447
= 9380 1
+ 8891 9372
+ 1 9384
+ 655 9375
+ 5 9386
= 9387 8
= 9386 1
+ 8891 9371
+ 51 9390
+ 655 9374
+ 51 9392
= 9393 447
= 9392 1
spec 9128 9104 9129
subst 9395 9122 8904 9133 9396
refl 9391
law 9398
subst 9394 9390 8904 9397 9399
spec 8964 9371 8971
subst 9389 9391 8932 9400 9401
refl 9385
law 9403
subst 9388 9384 8932 9402 9404
spec 9135 9372 9136
subst 9383 9385 8933 9405 9406
subst 9383 8933 8906 8934 9407
refl 9379
law 9409
subst 9382 9378 8906 9408 9410
+ 9368 1
+ 51 9134
= 9412 9413
spec 7542 9095 7543
spec 9414 9372 9415
subst 9377 9379 8907 9411 9416
* 51 9365
* 447 9365
+ 9418 9419
* 51 9368
* 5667 9368
+ 9421 9422
= 9423 1
+ 9365 9419
+ 9368 9422
= 9426 9412
= 9422 1
+ 1 8900
+ 9365 9429
+ 5 8917
+ 9368 9431
= 9432 1
+ 9095 9429
+ 51 9434
+ 9099 9431
+ 51 9436
= 9437 447
= 9436 1
+ 8891 9429
+ 1 9440
+ 655 9431
+ 5 9442
= 9443 8
spec 9128 8900 9129
refl 9441
law 9446
subst 9444 9440 9104 9445 9447
spec 9135 9429 9136
subst 9439 9441 9371 9448 9449
refl 9435
law 9451
subst 9438 9434 9371 9450 9452
spec 9414 9429 9415
subst 9433 9435 9372 9453 9454
* 1 9365
+ 9418 9456
* 5 9368
+ 9421 9458
= 9459 1
+ 9365 9456
+ 9368 9458
= 9462 9412
= 9458 1
+ 52 9177
+ 5499 9179
= 9466 1
+ 1 9177
+ 5 9179
= 9469 8
refl 9468
law 9471
subst 9470 9177 8900 9186 9472
+ 1 9179
= 9466 9474
refl 9465
law 9476
subst 9475 52 1 5561 9477
subst 9467 9468 9429 9473 9478
spec 5568 9095 5569
subst 9464 9465 9429 9479 9480
refl 9461
law 9482
subst 9463 9456 9429 9481 9483
+ 1 9458
= 9459 9485
= 9421 1
+ 7658 9218
+ 7658 9220
= 9489 1
+ 51 9218
+ 51 9220
= 9492 447
refl 9491
law 9494
subst 9493 9218 9095 9247 9495
= 9489 9251
refl 9488
law 9498
subst 9497 7658 51 1361 9499
subst 9490 9491 9365 9496 9500
spec 7679 9095 7680
subst 9487 9488 9365 9501 9502
refl 9457
law 9504
subst 9486 9418 9365 9503 9505
subst 9460 9461 9430 9484 9506
spec 5670 9365 9274
subst 9428 9457 9430 9507 9508
subst 9428 9430 9372 9455 9509
refl 9425
law 9511
subst 9427 9419 9372 9510 9512
+ 1 9422
= 9423 9514
refl 9420
law 9516
subst 9515 9418 9365 9503 9517
subst 9424 9425 9373 9513 9518
* 9367 1
+ 55 5668
= 9520 9521
spec 5671 447 5672
spec 9522 9365 9523
subst 9370 9420 9373 9519 9524
subst 9370 9373 8907 9417 9525
* 193 1
s 9527
* 9364 9528
* 9367 8897
= 9530 9520
= 8897 1
+ 9095 51
+ 9099 51
= 9534 1
+ 51 8891
+ 1 9536
spec 6992 8891 6994
+ 8891 51
+ 1 9539
+ 655 51
+ 5 9541
= 9542 8
= 8962 9299
spec 15 8891 1334
spec 9544 51 9545
refl 9540
law 9547
subst 9543 9539 9536 9546 9548
spec 9135 51 9136
subst 9535 9540 9537 9549 9550
subst 9535 9537 9365 9538 9551
s 9095
= 1 9534
+ 9095 0
s 9555
+ 9099 0
s 9557
= 9558 193
add0 9095
law 9560
refl 9556
law 9562
subst 9559 9555 9095 9561 9563
addS 9095 0
law 9565
subst 9535 9556 9553 9564 9566
refl 9533
law 9568
subst 9554 9533 9553 9567 9569
= 8897 193
= 8896 1
* 447 1
* 5667 5
= 9574 1
+ 55 8891
+ 343 655
= 9577 9299
refl 9576
law 9579
subst 9578 55 1 6069 9580
spec 5670 1 9274
subst 9575 9576 9095 9581 9582
= 8896 64
refl 9527
law 9585
subst 9584 193 447 8148 9586
subst 9572 9573 9095 9583 9587
refl 9528
law 9589
subst 9571 9527 9095 9588 9590
subst 9532 9553 9533 9570 9591
subst 9532 9533 9365 9552 9592
refl 9529
law 9594
subst 9531 9528 9365 9593 9595
* 1 8897
= 8898 9597
s 193
= 2990 1
+ 447 51
+ 5667 51
= 9602 1
+ 51 8129
+ 51 8097
= 9605 447
refl 9604
law 9607
subst 9606 8129 447 8131 9608
spec 7541 51 8125
subst 9603 9604 9364 9609 9610
s 447
= 1 9602
+ 447 0
s 9614
+ 5667 0
s 9616
= 9617 193
add0 447
law 9619
refl 9615
law 9621
subst 9618 9614 447 9620 9622
addS 447 0
law 9624
subst 9603 9615 9612 9623 9625
refl 9601
law 9627
subst 9613 9601 9612 9626 9628
= 2990 193
refl 9599
law 9631
subst 9630 193 447 8148 9632
subst 9600 9612 9601 9629 9633
subst 9600 9601 9364 9611 9634
* 9599 9528
refl 9636
law 9637
subst 9598 9599 9364 9635 9638
subst 8899 9529 9366 9596 9639
subst 8899 9366 8907 9526 9640
subst 8899 8907 8910 9363 9641
subst 8894 193 5 8895 9642
mp 8887 8888 9643
intro 9644
mp 8884 1334 9645
intro 9646
gen 9647
mp 196 8877 9648
intro 9649
dne 9650
intro 9651
gen 9652
mp 663 8875 9653
intro 9654
spec 198 1 1334
= 0 1
imp 9657 89
imp 599 9658
spec 189 0 1334
spec 9659 1 9660
mp 599 9661 1334
subst 1342 1 0 1334 1359
mp 9657 9662 9663
intro 9664
mp 192 9656 9665
intro 9666
gen 9667
mp 654 9655 9668
intro 9669
= 8 246
imp 9671 89
all 9672
imp 9673 89
imp 9674 638
imp 599 9675
all 9676
imp 9677 642
imp 9678 89
imp 9679 89
imp 599 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 650 9685
all 9686
= 8 0
imp 9688 89
all 9689
imp 9690 89
imp 9691 638
imp 599 9692
all 9693
imp 9694 200
imp 9695 89
imp 9696 89
imp 599 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
ind 650
= 59 168
imp 9704 89
all 9705
imp 9706 89
imp 9691 9707
imp 599 9708
all 9709
imp 102 89
imp 9710 9711
imp 9712 89
imp 9713 89
imp 451 9714
imp 9715 89
spec 9700 193 1334
mp 451 1334 8062
= 447 0
imp 9719 89
all 9720
imp 9721 89
spec 181 0 1334
imp 108 599
imp 595 9724
all 9725
spec 125 51 1334
spec 9726 1 9727
spec 9725 0 9728
mp 599 9729 1334
mp 9691 9730 1334
mp 9722 9723 9731
intro 9732
dne 9733
intro 9734
intro 9735
gen 9736
mp 9710 1334 9737
mp 102 9738 4780
intro 9739
mp 9713 9718 9740
intro 9741
mp 9716 9717 9742
intro 9743
mp 9702 9703 9744
= 8 223
imp 9746 89
all 9747
imp 9748 89
imp 9749 638
imp 599 9750
all 9751
imp 855 89
imp 9752 9753
imp 9754 89
imp 9755 89
imp 599 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
* 5 168
= 447 9762
imp 9763 89
all 9764
imp 9765 89
* 17 246
= 59 9767
imp 9768 89
all 9769
imp 9770 89
imp 9674 9771
imp 599 9772
all 9773
= 113 9762
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9774 9779
imp 9780 89
imp 9781 89
imp 9766 9782
imp 9783 89
spec 9759 9341 1334
= 447 168
imp 9786 89
all 9787
imp 9788 89
spec 606 1 1334
spec 605 6 9790
mp 599 9791 1334
spec 451 5 1334
mp 9789 9792 9793
mp 9766 1334 9794
= 1 168
imp 9796 89
= 70 112
imp 9798 89
all 9799
imp 9800 89
= 70 148
imp 9802 89
all 9803
imp 9804 89
imp 9801 9805
spec 619 1 1334
spec 618 5 9807
spec 9806 168 9808
imp 679 727
imp 599 9810
spec 9811 1 1334
mp 599 9812 1334
spec 621 17 7375
spec 209 168 7373
mp 9674 9815 1334
mp 9797 9816 1334
mp 263 9814 9817
mp 634 9813 9818
mp 638 9809 9819
mp 9771 1334 9820
intro 9821
= 64 9762
spec 9769 5 1334
= 1901 9767
subst 1342 1 168 1334 1359
* 1 246
= 251 9827
spec 66 168 1334
spec 9828 5 9829
subst 9825 168 1 9826 9830
mp 9823 9824 9831
intro 9832
mp 9771 1334 9833
intro 9834
mp 9797 9822 9835
intro 9836
dne 9837
intro 9838
intro 9839
gen 9840
mp 9774 1334 9841
= 8 9762
imp 9843 89
all 9844
imp 9845 89
spec 3887 1 3888
spec 4960 9341 9847
mp 121 9848 1334
spec 629 1 1334
spec 628 6 9850
mp 9789 9851 9793
mp 9846 9849 9852
mp 9778 9842 9853
intro 9854
mp 9781 9795 9855
intro 9856
mp 9784 9785 9857
intro 9858
intro 9859
mp 121 1334 1334
intro 9861
intro 9862
mp 643 1334 9863
intro 9864
dne 9865
mp 121 9860 9866
intro 9867
mp 641 1334 1334
intro 9869
intro 9870
mp 643 1334 9871
intro 9872
dne 9873
mp 641 9868 9874
intro 9875
mp 644 1334 1334
intro 9877
intro 9878
mp 646 1334 9879
intro 9880
dne 9881
mp 644 9876 9882
intro 9883
mp 646 1334 4063
intro 9885
dne 9886
mp 599 9884 9887
intro 9888
mp 647 9889 1334
mp 9761 1334 9890
intro 9891
gen 9892
mp 649 1334 9893
intro 9894
dne 9895
intro 9896
gen 9897
mp 9687 9745 9898
gen 9899
mp 652 9670 9900
intro 9901
+ 5502 1
= 9903 69
imp 9904 89
all 9905
imp 9906 89
= 25 5502
imp 9908 89
all 9909
imp 9910 89
= 113 6349
imp 9912 89
all 9913
imp 9914 89
+ 6349 1
= 9916 5
imp 9917 89
all 9918
imp 9919 89
imp 9920 121
imp 9915 9921
spec 4961 5499 4962
spec 9922 59 9923
= 5 5499
imp 2968 121
spec 110 5 1334
spec 9926 5499 9927
= 1 5502
refl 5499
law 9930
subst 9929 5499 5 5525 9931
mp 9925 9928 9932
mp 9911 9924 9933
= 9916 148
imp 9935 89
all 9936
imp 9937 89
imp 599 9938
imp 7183 9939
= 147 6360
imp 9941 89
all 9942
imp 9943 89
imp 108 9944
imp 5011 9945
all 9946
= 3606 112
imp 9948 89
all 9949
imp 9950 89
* 225 17
+ 9952 1
= 9953 148
imp 9954 89
all 9955
imp 9956 89
imp 108 9957
imp 9951 9958
all 9959
all 9960
spec 157 5 1334
spec 9961 5 9962
spec 9947 51 9963
spec 9940 1 9964
mp 4098 9965 4100
mp 599 9966 1334
mp 9907 9934 9967
intro 9968
gen 9969
gen 9970
mp 630 9902 9971
intro 9972
+ 8099 1
= 9974 8097
imp 9975 89
all 9976
imp 9977 89
= 6228 18
imp 9979 89
all 9980
imp 9981 89
imp 9982 4958
all 9983
spec 166 5 1334
spec 9984 1 9985
spec 164 51 9986
= 169 8097
imp 9988 89
all 9989
imp 9990 89
= 9974 168
imp 9992 89
all 9993
imp 9994 89
+ 6508 1
= 9996 246
imp 9997 89
all 9998
imp 9999 89
= 9996 5
imp 10001 89
all 10002
imp 10003 89
imp 2727 10004
imp 10000 10005
+ 5679 1
= 10007 17
imp 10008 89
all 10009
imp 10010 89
= 10007 5
imp 10012 89
all 10013
imp 10014 89
imp 108 10015
imp 10011 10016
all 10017
spec 125 8097 1334
spec 10018 6 10019
spec 10006 8129 10020
= 8097 6
imp 8101 10004
spec 110 8097 1334
spec 10023 6 10024
refl 6
law 10026
subst 9796 6 5667 8118 10027
subst 8101 5667 6 10028 8098
mp 10022 10025 10029
mp 9995 10021 10030
= 7 8097
imp 10032 89
all 10033
imp 10034 89
= 386 168
imp 10036 89
all 10037
imp 10038 89
imp 186 2727
imp 10039 10040
spec 4161 193 4162
spec 10041 8129 10042
mp 173 10043 1334
= 193 8129
imp 8128 186
spec 110 193 1334
spec 10046 8129 10047
subst 8132 8129 447 8131 8146
subst 8128 447 8129 10049 8148
mp 10045 10048 10050
mp 10035 10044 10051
mp 9991 10031 10052
mp 9978 9987 10053
intro 10054
gen 10055
gen 10056
mp 623 9973 10057
intro 10058
= 6010 664
imp 10060 89
all 10061
imp 10062 89
* 112 64
= 10064 69
spec 10061 64 1334
* 127 1882
= 10067 1
* 608 5
* 6360 17
= 10070 1901
refl 10069
law 10072
subst 10071 608 17 1334 10073
= 1 10070
spec 6864 1 6865
spec 6395 5 10076
subst 10075 10069 10064 10077 10073
subst 10068 10069 69 10074 10078
mp 10065 10066 10079
intro 10080
mp 10063 1334 10081
intro 10082
gen 10083
mp 611 1334 10084
intro 10085
dne 10086
intro 10087
gen 10088
gen 10089
gen 10090
mp 620 10059 10091
intro 10092
+ 7658 1
= 10094 69
imp 10095 89
all 10096
imp 10097 89
= 447 7658
imp 10099 89
all 10100
imp 10101 89
= 10094 5
imp 10103 89
all 10104
imp 10105 89
imp 10106 599
imp 10102 10107
spec 9726 7658 9727
spec 10108 59 10109
= 51 7658
= 51 1
imp 10112 599
spec 110 51 1334
spec 10113 7658 10114
= 1 7658
refl 7658
law 10117
subst 10116 7658 51 1361 10118
mp 10111 10115 10119
mp 10102 10110 10120
= 10094 148
imp 10122 89
all 10123
imp 10124 89
imp 599 10125
imp 789 10126
= 5030 6360
imp 10128 89
all 10129
imp 10130 89
imp 108 10131
imp 675 10132
all 10133
spec 5045 5 5046
spec 10134 51 10135
spec 10127 1 10136
mp 595 10137 1334
mp 599 10138 1334
mp 10098 10121 10139
intro 10140
intro 10141
gen 10142
gen 10143
mp 607 10093 10144
intro 10145
imp 1377 1037
all 10147
all 10148
imp 10149 1413
imp 10150 89
imp 10151 89
imp 357 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
= 17 6003
imp 10161 89
imp 10160 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
= 112 1425
imp 10168 89
imp 1647 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
s 8746
= 7 10175
imp 10176 89
all 10177
imp 10178 89
* 1 10175
+ 10180 5
= 112 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10179 10186
imp 10187 89
imp 10188 89
all 10189
imp 2567 89
all 10191
imp 10192 89
all 10193
spec 474 5 1334
spec 10194 1 10195
spec 472 112 10196
= 127 1519
imp 10198 89
imp 1748 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
spec 10202 1 1334
= 127 350
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 348 10210
imp 10211 89
= 362 285
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 283 10217
imp 10218 89
= 362 1029
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 1028 10224
imp 10225 89
imp 10219 10226
imp 1377 10227
all 10228
all 10229
= 169 1399
imp 10231 89
all 10232
imp 10233 89
+ 1404 17
= 127 10235
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
imp 10234 10240
imp 10241 89
imp 10242 89
imp 10230 10243
imp 10244 89
imp 10245 89
imp 10212 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
spec 1645 17 1334
= 342 2636
imp 10253 89
all 10254
imp 10255 89
+ 2641 51
= 112 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 10256 10262
imp 10263 89
* 366 127
s 10265
= 536 10266
imp 10267 89
all 10268
imp 10269 89
* 1 10266
+ 10271 534
= 225 10272
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 10270 10277
imp 10278 89
imp 965 10279
imp 532 10280
all 10281
all 10282
imp 10283 10189
imp 10284 89
imp 10285 89
imp 10264 10286
imp 10287 89
spec 10249 5 1334
mp 10264 1334 1334
= 386 1432
imp 10291 89
all 10292
imp 10293 89
* 2680 225
s 10295
= 1024 10296
imp 10297 89
all 10298
imp 10299 89
* 1 10296
+ 10301 1022
= 362 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 10300 10307
imp 10308 89
imp 3401 10309
imp 10294 10310
* 366 362
s 10312
= 1381 10313
imp 10314 89
all 10315
imp 10316 89
* 1 10313
+ 10318 1379
= 481 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10317 10324
imp 10325 89
imp 822 10326
imp 1683 10327
all 10328
spec 10329 5 1334
spec 10311 1 10330
= 3633 1116
imp 10332 89
all 10333
imp 10334 89
imp 3653 2727
imp 3942 10336
spec 4161 362 4162
spec 10337 476 10338
mp 532 10339 1334
spec 102 362 1334
mp 10335 10340 10341
mp 1120 10331 10342
mp 965 10343 1334
intro 10344
intro 10345
gen 10346
gen 10347
mp 10283 1334 10348
mp 10188 10349 1334
intro 10350
mp 10285 10290 10351
intro 10352
mp 10288 10289 10353
intro 10354
mp 10251 10252 10355
intro 10356
mp 1647 1334 10357
* 1124 17
s 10359
= 365 10360
imp 10361 89
all 10362
imp 10363 89
* 1 10360
+ 10365 363
= 112 10366
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 10364 10371
imp 10372 89
= 224 10360
imp 10374 89
all 10375
imp 10376 89
+ 10365 127
= 112 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10377 10383
imp 10384 89
* 1440 112
s 10386
= 2156 10387
imp 10388 89
all 10389
imp 10390 89
* 1 10387
+ 10392 225
= 127 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 10391 10398
imp 10399 89
= 7 10387
imp 10401 89
all 10402
imp 10403 89
+ 10392 5
= 127 10405
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10404 10410
imp 10411 89
imp 10412 4610
imp 10400 10413
* 1687 127
s 10415
= 169 10416
imp 10417 89
all 10418
imp 10419 89
* 1 10416
+ 10421 17
= 225 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10420 10427
imp 10428 89
= 7 10416
imp 10430 89
all 10431
imp 10432 89
+ 10421 5
= 225 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10433 10439
imp 10440 89
imp 10441 104
imp 10429 10442
all 10443
imp 3401 104
imp 3389 10445
all 10446
all 10447
= 481 314
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 312 10453
imp 10454 89
= 481 326
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 325 10460
imp 10461 89
imp 10462 104
imp 10455 10463
all 10464
all 10465
all 10466
spec 339 17 1334
spec 10467 5 10468
spec 10448 223 10469
spec 10444 112 10470
spec 10414 1425 10471
mp 10385 10472 1334
= 2156 226
imp 10474 89
all 10475
imp 10476 89
= 3903 476
imp 10478 89
all 10479
imp 10480 89
* 476 112
s 10482
= 7 10483
imp 10484 89
all 10485
imp 10486 89
* 1 10483
+ 10488 5
= 127 10489
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 10487 10494
imp 10495 89
= 484 10387
imp 10497 89
all 10498
imp 10499 89
+ 10392 482
= 127 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 10500 10506
imp 10507 89
imp 10496 10508
imp 10481 10509
imp 1120 10280
all 10511
spec 10512 127 1334
spec 10510 1 10513
spec 92 223 1334
mp 10477 10514 10515
mp 10188 10516 1334
mp 10373 10473 10517
mp 10168 10358 10518
intro 10519
mp 10171 10205 10520
intro 10521
mp 10204 1334 10522
intro 10523
gen 10524
mp 10190 10197 10525
intro 10526
dne 10527
intro 10528
mp 516 1334 1334
intro 10530
intro 10531
mp 518 1334 10532
intro 10533
dne 10534
mp 516 10529 10535
intro 10536
mp 500 1334 1334
intro 10538
intro 10539
mp 518 1334 10540
intro 10541
dne 10542
mp 500 10537 10543
intro 10544
mp 519 1334 1334
intro 10546
intro 10547
mp 521 1334 10548
intro 10549
dne 10550
mp 519 10545 10551
intro 10552
mp 521 1334 3291
intro 10554
dne 10555
mp 357 10553 10556
intro 10557
mp 522 10558 1334
mp 10174 1334 10559
intro 10560
gen 10561
mp 524 1334 10562
intro 10563
dne 10564
mp 10167 1334 10565
intro 10566
gen 10567
mp 527 1334 10568
intro 10569
dne 10570
intro 10571
gen 10572
gen 10573
gen 10574
mp 591 10146 10575
intro 10576
imp 301 89
all 10578
+ 766 5
= 10580 17
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 325 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
* 193 5
spec 463 10591 1334
spec 10590 17 10592
imp 333 89
all 10594
imp 10595 89
spec 10594 1 1334
= 10580 225
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 325 10602
imp 10603 89
imp 10604 333
* 692 1
+ 10606 5
= 10607 362
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 2435 10612
imp 10613 89
imp 10614 2444
all 10615
= 294 481
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 283 10621
imp 10622 89
= 481 285
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 283 10628
imp 10629 89
imp 10623 10630
all 10631
all 10632
spec 468 112 1334
spec 10633 17 10634
spec 10616 5 10635
spec 10605 1 10636
mp 301 10637 1334
mp 292 10597 10638
intro 10639
mp 10596 1334 10640
intro 10641
gen 10642
mp 10579 10593 10643
intro 10644
dne 10645
gen 10646
gen 10647
gen 10648
mp 475 10577 10649
intro 10650
mp 283 1334 1334
intro 10652
intro 10653
mp 300 1334 10654
intro 10655
dne 10656
mp 283 1334 10657
mp 298 1334 1334
intro 10659
intro 10660
mp 300 1334 10661
intro 10662
dne 10663
spec 316 1 1334
= 225 1
+ 4895 17
= 10667 42
= 766 313
spec 66 279 1334
spec 10669 1 10670
refl 294
law 10672
subst 10668 293 284 10671 10673
= 1 10667
subst 10675 294 127 1334 10673
subst 10666 294 285 10674 10676
mp 286 10665 10677
intro 10678
mp 318 1334 10679
intro 10680
gen 10681
mp 297 10664 10682
intro 10683
dne 10684
mp 289 10658 10685
intro 10686
intro 10687
gen 10688
gen 10689
gen 10690
gen 10691
mp 469 10651 10692
intro 10693
= 264 168
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
imp 263 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 462 10704
all 10705
= 7 168
imp 10707 89
all 10708
imp 10709 89
+ 8878 5
= 10711 0
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 10710 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
ind 462
+ 58 0
= 10723 0
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 451 10728
imp 10729 89
spec 10719 0 1334
* 193 0
+ 10732 0
= 10733 0
spec 10725 0 1334
* 6 0
+ 10736 0
= 10737 1
mul0 193
law 10739
add0 10732
law 10741
subst 10738 10732 0 10740 10742
mp 10734 10735 10743
intro 10744
mp 10727 9718 10745
intro 10746
mp 10730 10731 10747
intro 10748
mp 10721 10722 10749
+ 234 5
= 10751 246
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 7161 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
mp 456 1334 1334
intro 10762
intro 10763
mp 458 1334 10764
intro 10765
dne 10766
+ 8277 5
= 10768 223
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 7252 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
= 6 246
imp 10779 89
= 2675 223
imp 10781 89
all 10782
imp 10783 89
+ 234 168
= 10785 246
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 10784 10790
imp 10791 89
spec 10776 6 1334
imp 8096 89
= 2681 5
imp 10795 89
all 10796
imp 10797 89
imp 10794 10798
imp 2727 10799
spec 210 6 1334
spec 10800 246 10801
mp 4106 10802 1334
mp 10780 10803 1334
mp 10784 1334 10804
+ 251 6
= 10806 168
spec 10787 1 1334
+ 231 168
= 10809 1
s 264
+ 231 17
s 10812
= 10813 193
refl 10811
law 10815
subst 10814 264 17 1334 10816
addS 251 5
law 10818
subst 10810 10811 168 10817 10819
mp 10807 10808 10820
intro 10821
mp 10789 10805 10822
intro 10823
mp 10792 10793 10824
intro 10825
mp 10778 1334 10826
intro 10827
+ 234 0
= 10829 246
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 5019 10834
imp 10835 89
spec 10776 0 1334
spec 451 112 1334
mp 5019 1334 10838
* 246 193
+ 10840 0
= 10841 168
spec 10831 193 1334
* 223 6
+ 10844 0
= 10845 1
+ 251 246
+ 231 223
= 10848 1
+ 64 1
+ 64 168
= 10850 10851
= 1 223
subst 9796 6 246 1334 10027
refl 246
law 10855
subst 10853 246 6 10854 10856
+ 58 6
refl 10858
law 10859
subst 10852 6 246 10857 10860
subst 10849 10806 168 10820 10861
mulS 246 1
law 10863
add0 10840
law 10865
subst 10846 10840 10847 10864 10866
subst 10846 10847 168 10862 10867
mp 10842 10843 10868
intro 10869
mp 10833 10839 10870
intro 10871
mp 10836 10837 10872
intro 10873
mp 10778 1334 10874
intro 10875
mp 10780 10828 10876
intro 10877
dne 10878
mp 10778 1334 10879
intro 10880
gen 10881
mp 455 10767 10882
intro 10883
dne 10884
intro 10885
mp 263 1334 1334
intro 10887
intro 10888
mp 458 1334 10889
intro 10890
dne 10891
mp 263 10886 10892
mp 10761 1334 10893
intro 10894
gen 10895
mp 461 1334 10896
intro 10897
dne 10898
intro 10899
gen 10900
mp 10706 10750 10901
gen 10902
mp 464 10694 10903
intro 10904
imp 97 451
spec 175 0 1334
spec 10906 1 10907
mp 97 10908 7143
gen 10909
mp 452 10905 10910
intro 10911
= 51 350
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 348 10917
imp 10918 89
= 51 285
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 283 10924
imp 10925 89
s 6652
+ 10927 1
= 10928 368
imp 10929 89
all 10930
imp 10931 89
+ 373 6652
= 51 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10932 10938
imp 10939 89
imp 10926 10940
imp 361 10941
all 10942
all 10943
imp 10919 89
imp 10944 10945
imp 10946 89
imp 10947 89
imp 10919 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
spec 443 51 1334
s 7658
= 342 10955
imp 10956 89
all 10957
imp 10958 89
* 1 10955
+ 10960 51
= 51 10961
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 10959 10966
imp 10967 89
* 168 51
s 10969
= 7 10970
imp 10971 89
all 10972
imp 10973 89
* 1 10970
+ 10975 5
= 51 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10974 10981
imp 10982 89
s 6138
+ 10984 1
* 366 51
s 10986
= 10985 10987
imp 10988 89
all 10989
imp 10990 89
* 1 10987
+ 10992 6138
= 51 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10991 10998
imp 10999 89
imp 10983 11000
imp 361 11001
all 11002
all 11003
imp 10968 89
imp 11004 11005
imp 11006 89
imp 11007 89
imp 10968 11008
imp 11009 89
spec 10951 51 1334
+ 341 0
= 11012 10955
spec 10957 0 1334
= 11012 1
+ 51 51
= 1 10955
= 10955 1
= 1 11016
= 11016 1
+ 51 0
s 11021
= 11022 193
add0 51
law 11024
refl 11022
law 11026
subst 11023 11021 51 11025 11027
addS 51 0
law 11029
subst 11020 11022 341 11028 11030
refl 11016
law 11032
subst 11019 11016 341 11031 11033
= 10955 193
refl 10955
law 11036
subst 11035 7658 51 1361 11037
subst 11018 341 11016 11034 11038
subst 11017 10955 11016 11039 11037
+ 11016 0
add0 11016
law 11042
= 11012 8134
refl 11012
law 11045
subst 11044 341 11016 11034 11046
subst 11015 11041 11016 11043 11047
subst 11015 11016 10955 11040 11048
mp 11013 11014 11049
intro 11050
mp 10959 1334 11051
* 0 10955
+ 11053 51
= 51 11054
spec 10963 0 1334
= 1 11054
= 11054 1
+ 0 51
spec 3 51 1334
= 11054 8129
= 11053 1
* 0 11016
spec 49 11016 1334
= 11053 48
refl 11053
law 11066
subst 11065 10955 11016 11039 11067
subst 11062 11063 0 11064 11068
refl 11054
law 11070
subst 11061 11053 0 11069 11071
subst 11058 11059 51 11060 11072
subst 11057 11054 51 11073 11071
mp 11055 11056 11074
intro 11075
mp 10965 11052 11076
intro 11077
mp 10968 1334 11078
mp 11004 1334 4174
mp 10968 11080 11078
intro 11081
mp 11007 11079 11082
intro 11083
mp 11010 11011 11084
intro 11085
mp 10953 10954 11086
intro 11087
gen 11088
mp 446 10912 11089
intro 11090
= 5 51
= 17 51
= 224 2636
imp 11094 89
all 11095
imp 11096 89
+ 2641 127
= 112 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11097 11103
imp 11104 89
= 112 1
imp 2649 11106
imp 11105 11107
= 169 2598
imp 11109 89
all 11110
imp 11111 89
+ 2603 17
= 127 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11112 11118
imp 11119 89
= 7 2598
imp 11121 89
all 11122
imp 11123 89
+ 2603 5
= 127 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11124 11130
imp 11131 89
imp 11132 104
imp 11120 11133
all 11134
= 362 314
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
imp 312 11140
imp 11141 89
= 362 326
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 325 11147
imp 11148 89
imp 11149 104
imp 11142 11150
all 11151
all 11152
all 11153
spec 339 5 1334
spec 11154 1 11155
spec 337 0 11156
spec 11135 17 11157
spec 11108 51 11158
mp 398 11159 1334
mp 357 11160 1334
intro 11161
mp 398 1334 1334
intro 11163
intro 11164
mp 400 1334 11165
intro 11166
dne 11167
mp 398 11162 11168
intro 11169
mp 385 1334 1334
intro 11171
intro 11172
mp 400 1334 11173
intro 11174
dne 11175
mp 385 11170 11176
intro 11177
mp 401 1334 1334
intro 11179
intro 11180
mp 403 1334 11181
intro 11182
dne 11183
mp 401 11178 11184
intro 11185
mp 403 1334 3291
intro 11187
dne 11188
mp 357 11186 11189
intro 11190
mp 404 11191 1334
mp 11093 1334 11192
intro 11193
gen 11194
mp 406 1334 11195
intro 11196
dne 11197
mp 11092 1334 11198
intro 11199
gen 11200
mp 409 1334 11201
intro 11202
dne 11203
intro 11204
gen 11205
gen 11206
mp 414 11091 11207
intro 11208
+ 766 17
= 11210 225
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 312 11215
imp 11216 89
+ 5072 112
= 11218 362
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 4876 11223
imp 11224 89
= 7 4218
imp 11226 89
all 11227
imp 11228 89
+ 5072 5
= 11230 362
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 11229 11235
imp 11236 89
imp 11237 2968
imp 11225 11238
+ 5084 17
= 11240 481
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 4257 11245
imp 11246 89
= 7 4253
imp 11248 89
all 11249
imp 11250 89
+ 5084 5
= 11252 481
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 11251 11257
imp 11258 89
imp 11259 104
imp 11247 11260
all 11261
= 252 533
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 250 11267
imp 11268 89
= 264 533
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 263 11274
imp 11275 89
imp 11276 104
imp 11269 11277
all 11278
all 11279
spec 276 127 1334
spec 11280 278 11281
spec 11262 5 11282
spec 11239 1 11283
+ 4223 5
= 362 11285
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 11229 11290
imp 11291 89
imp 11292 11237
+ 5106 5
= 11294 481
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 813 11299
imp 11300 89
imp 822 11301
all 11302
= 533 285
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 283 11308
imp 11309 89
= 294 533
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 283 11315
imp 11316 89
imp 11310 11317
all 11318
all 11319
spec 305 127 1334
spec 11320 112 11321
spec 11303 17 11322
spec 11293 5 11323
mp 321 11324 1334
mp 11217 11284 11325
spec 11293 1 11323
mp 333 11327 1334
mp 10604 11326 11328
intro 11329
intro 11330
gen 11331
gen 11332
gen 11333
gen 11334
gen 11335
mp 340 11209 11336
intro 11337
mp 291 1334 10654
intro 11339
dne 11340
mp 283 1334 11341
spec 11212 1 1334
= 10667 1
subst 11344 285 127 4813 10674
mp 295 11343 11345
intro 11346
mp 11214 1334 11347
intro 11348
gen 11349
mp 288 4803 11350
intro 11351
dne 11352
mp 298 11342 11353
intro 11354
intro 11355
gen 11356
gen 11357
gen 11358
gen 11359
mp 306 11338 11360
intro 11361
imp 236 89
all 11363
= 112 17
= 232 10812
= 5451 3894
= 127 112
imp 11367 11368
= 5680 13
= 225 5
imp 11370 11371
all 11372
spec 46 112 1334
spec 11373 17 11374
spec 11369 231 11375
+ 8746 127
= 11377 1
= 362 1
+ 8277 112
+ 8746 112
= 11380 11381
imp 634 2968
imp 121 11383
spec 214 5 1334
spec 11384 1 11385
= 386 226
imp 11387 89
all 11388
imp 11389 89
= 224 476
imp 11391 89
all 11392
imp 11393 89
+ 553 112
= 11395 362
+ 8277 127
= 11397 362
imp 11398 204
imp 11396 11399
imp 11394 11400
= 2156 1116
imp 11402 89
all 11403
imp 11404 89
+ 1398 127
= 11406 481
* 476 1
+ 11408 225
= 11409 481
imp 11410 204
imp 11407 11411
imp 11405 11412
all 11413
= 3903 1432
imp 11415 89
all 11416
imp 11417 89
+ 1492 225
= 11419 533
* 1116 1
+ 11421 17
= 11422 533
imp 11423 204
imp 11420 11424
imp 11418 11425
all 11426
all 11427
= 224 1679
imp 11429 89
all 11430
imp 11431 89
+ 1722 112
= 11433 941
* 1432 1
+ 11435 17
= 11436 941
imp 11437 204
imp 11434 11438
imp 11432 11439
all 11440
all 11441
all 11442
= 232 1378
= 235 1378
imp 11445 204
imp 11444 11446
imp 230 11447
all 11448
all 11449
all 11450
all 11451
spec 244 225 1334
spec 11452 127 11453
spec 11443 17 11454
spec 11428 112 11455
spec 11414 1 11456
spec 11401 5 11457
mp 11390 11458 1334
mp 236 11459 1334
mp 233 11460 1334
mp 108 11386 11461
= 2156 476
imp 11463 89
all 11464
imp 11465 89
= 11377 362
= 11380 362
imp 11468 634
imp 11467 11469
imp 11466 11470
= 3903 1116
imp 11472 89
all 11473
imp 11474 89
+ 1398 225
= 11476 481
+ 11408 127
= 11478 481
imp 11479 204
imp 11477 11480
imp 11475 11481
all 11482
= 3038 1432
imp 11484 89
all 11485
imp 11486 89
+ 1492 362
= 11488 533
imp 11489 11424
imp 11487 11490
all 11491
all 11492
spec 11443 112 11454
spec 11493 17 11494
spec 11483 5 11495
spec 11471 1 11496
mp 230 11497 1334
mp 233 11498 1334
mp 236 11499 1334
mp 204 11462 11500
subst 1318 5 1 11501 1339
subst 1342 1 5 11502 1359
refl 10812
law 11504
subst 11382 5 1 11503 11505
= 1 11395
refl 235
law 11508
subst 11507 235 225 1334 11509
subst 11379 235 10812 11506 11510
subst 11378 225 10812 11511 1334
mp 11366 11376 11512
mp 11365 1334 11513
intro 11514
gen 11515
mp 11364 1334 11516
intro 11517
dne 11518
mp 37 1334 11519
intro 11520
gen 11521
mp 255 1334 11522
intro 11523
dne 11524
intro 11525
mp 268 1334 1334
intro 11527
intro 11528
mp 270 1334 11529
intro 11530
dne 11531
mp 268 11526 11532
intro 11533
mp 270 1334 10889
intro 11535
dne 11536
mp 263 11534 11537
intro 11538
mp 271 11539 1334
intro 11540
mp 256 1334 1334
intro 11542
intro 11543
mp 258 1334 11544
intro 11545
dne 11546
mp 256 11541 11547
intro 11548
mp 250 1334 1334
intro 11550
intro 11551
mp 258 1334 11552
intro 11553
dne 11554
mp 250 11549 11555
intro 11556
mp 259 11557 1334
intro 11558
intro 11559
gen 11560
gen 11561
gen 11562
gen 11563
mp 277 11362 11564
intro 11565
s 11377
+ 11567 1
= 11568 11377
imp 11569 89
all 11570
imp 11571 89
spec 181 232 1334
+ 11395 1
= 11574 11377
imp 11575 89
all 11576
imp 11577 89
= 11568 11395
imp 11579 89
all 11580
imp 11581 89
+ 10482 225
s 11583
+ 11584 1
* 476 17
+ 11586 127
= 11585 11587
imp 11588 89
all 11589
imp 11590 89
+ 11587 1
= 11592 5
imp 11593 89
all 11594
imp 11595 89
= 11585 5
imp 11597 89
all 11598
imp 11599 89
imp 11596 11600
imp 11591 11601
* 1116 127
+ 11603 362
s 11604
+ 11605 1
= 11606 17
imp 11607 89
all 11608
imp 11609 89
= 11606 5
imp 11611 89
all 11612
imp 11613 89
imp 108 11614
imp 11610 11615
all 11616
s 232
spec 125 11618 1334
spec 11617 235 11619
spec 11602 232 11620
+ 8746 226
+ 11622 1
= 11623 11395
imp 11624 89
all 11625
imp 11626 89
= 11568 11622
imp 11628 89
all 11629
imp 11630 89
+ 10482 476
= 11585 11632
imp 11633 89
all 11634
imp 11635 89
+ 11632 1
= 11637 5
imp 11638 89
all 11639
imp 11640 89
imp 11641 11600
imp 11636 11642
spec 11617 10848 11619
spec 11643 235 11644
+ 8746 223
+ 11646 1
= 11647 11622
imp 11648 89
all 11649
imp 11650 89
= 11568 11646
imp 11652 89
all 11653
imp 11654 89
+ 10482 226
= 11585 11656
imp 11657 89
all 11658
imp 11659 89
+ 11656 1
= 11661 5
imp 11662 89
all 11663
imp 11664 89
imp 11665 11600
imp 11660 11666
+ 231 246
spec 11617 11668 11619
spec 11667 10848 11669
= 11618 11668
= 11567 1
imp 11672 11600
spec 110 11618 1334
spec 11673 11668 11674
= 1 11646
addS 231 112
law 11677
refl 11668
law 11679
subst 11676 11668 11618 11678 11680
mp 11671 11675 11681
mp 11655 11670 11682
+ 8746 1
= 11684 8746
imp 11685 89
all 11686
imp 11687 89
+ 10482 1
= 11689 10482
imp 11690 89
all 11691
imp 11692 89
= 2156 5
imp 11694 89
all 11695
imp 11696 89
+ 10482 5
= 11661 11698
imp 11699 89
all 11700
imp 11701 89
imp 11697 11702
imp 11693 11703
+ 11603 1
= 11705 11603
imp 11706 89
all 11707
imp 11708 89
+ 11603 17
+ 11710 1
+ 11603 5
= 11711 11712
imp 11713 89
all 11714
imp 11715 89
imp 108 11716
imp 11709 11717
all 11718
+ 3152 1
= 11720 112
imp 11721 89
all 11722
imp 11723 89
+ 3152 17
+ 11725 1
= 11726 135
imp 11727 89
all 11728
imp 11729 89
imp 108 11730
imp 11724 11731
all 11732
all 11733
spec 144 231 1334
spec 11734 231 11735
spec 11719 246 11736
spec 11704 223 11737
spec 92 231 1334
mp 11688 11738 11739
mp 230 11740 1334
mp 11651 11683 11741
mp 11631 11645 11742
+ 553 1
= 11744 11395
imp 11745 89
all 11746
imp 11747 89
= 11623 553
imp 11749 89
all 11750
imp 11751 89
= 11637 11586
imp 11753 89
all 11754
imp 11755 89
+ 11586 1
= 11757 5
imp 11758 89
all 11759
imp 11760 89
imp 11761 11641
imp 11756 11762
+ 11603 1116
+ 11764 1
= 11765 17
imp 11766 89
all 11767
imp 11768 89
= 11765 5
imp 11770 89
all 11771
imp 11772 89
imp 108 11773
imp 11769 11774
all 11775
spec 125 10848 1334
spec 11776 234 11777
spec 11763 235 11778
* 226 168
+ 11780 1
= 11781 553
imp 11782 89
all 11783
imp 11784 89
= 11623 11780
imp 11786 89
all 11787
imp 11788 89
* 476 246
= 11637 11790
imp 11791 89
all 11792
imp 11793 89
+ 11790 1
= 11795 5
imp 11796 89
all 11797
imp 11798 89
imp 11799 11641
imp 11794 11800
spec 11776 10844 11777
spec 11801 234 11802
= 10848 10844
= 11622 1
imp 11805 11641
spec 110 10848 1334
spec 11806 10844 11807
= 1 11780
mulS 223 5
law 11810
refl 10844
law 11812
subst 11809 10844 10848 11811 11813
mp 11804 11808 11814
mp 11789 11803 11815
= 11795 1398
imp 11817 89
all 11818
imp 11819 89
imp 2727 11820
imp 10481 11821
= 3038 1116
imp 11823 89
all 11824
imp 11825 89
* 1116 17
+ 11827 1
= 11828 1492
imp 11829 89
all 11830
imp 11831 89
imp 108 11832
imp 11826 11833
all 11834
= 3051 112
imp 11836 89
all 11837
imp 11838 89
* 1432 17
+ 11840 1
= 11841 148
imp 11842 89
all 11843
imp 11844 89
imp 108 11845
imp 11839 11846
all 11847
all 11848
spec 157 223 1334
spec 11849 223 11850
spec 11835 6 11851
spec 11822 1 11852
mp 10477 11853 10515
mp 186 11854 1334
mp 11785 11816 11855
mp 11752 11779 11856
= 235 235
spec 11746 17 1334
mp 11858 11859 11509
intro 11860
mp 11748 11857 11861
mp 11627 11743 11862
mp 11582 11621 11863
= 235 232
= 11395 1
imp 11866 11596
spec 110 235 1334
spec 11867 232 11868
= 1 11377
refl 232
law 11871
subst 11870 232 225 1334 11872
subst 11866 225 232 11873 1334
mp 11865 11869 11874
mp 11578 11864 11875
mp 11572 11573 11876
intro 11877
imp 204 89
spec 221 1 1334
spec 220 5 11880
mp 11879 11881 1334
mp 186 11878 11882
intro 11883
dne 11884
intro 11885
intro 11886
intro 11887
gen 11888
gen 11889
gen 11890
gen 11891
gen 11892
gen 11893
mp 245 11566 11894
intro 11895
imp 1342 89
spec 209 5 7373
imp 642 634
spec 206 5 1334
spec 11899 1 11900
mp 200 11901 1334
mp 204 11898 11902
spec 9926 1 9927
subst 1342 1 5 1334 1359
mp 104 11904 11905
mp 108 1334 11906
intro 11907
mp 11897 11903 11908
intro 11909
gen 11910
gen 11911
mp 222 11896 11912
intro 11913
spec 4161 1 4162
spec 7137 5 11915
spec 2971 1 2972
mp 108 11917 1334
mp 187 11918 1334
mp 186 11916 11919
mp 204 11920 1334
mp 4143 4144 11921
intro 11922
dne 11923
intro 11924
intro 11925
gen 11926
gen 11927
mp 215 11914 11928
intro 11929
mp 192 9656 1334
= 224 112
imp 11932 89
all 11933
imp 11934 89
spec 11933 1 1334
+ 223 5
= 11937 1
= 1 133
refl 135
law 11940
subst 11939 135 17 1334 11941
subst 1870 17 135 11942 1872
= 11937 128
+ 51 3894
+ 112 193
+ 127 6
= 1 11947
= 11947 1
+ 112 447
+ 127 5667
= 11951 1
+ 51 113
+ 51 3696
= 11954 447
spec 5905 1 5906
refl 11953
law 11957
subst 11955 113 3894 11956 11958
+ 127 447
+ 51 128
= 11960 11961
spec 5917 51 5918
spec 11962 1 11963
subst 11952 11953 11945 11959 11964
= 11947 128
refl 11946
law 11967
subst 11966 193 447 8148 11968
subst 11949 11950 11945 11965 11969
subst 11948 11946 11945 11970 11968
+ 6304 1
+ 5648 5
= 11973 1
+ 5648 1
= 11975 11961
spec 7542 112 7543
spec 11976 1 11977
subst 11974 11953 11945 11959 11978
= 11937 13
refl 386
law 11981
subst 11980 246 6304 6526 11982
subst 11938 11972 11945 11979 11983
subst 11938 11945 11946 11971 11984
subst 11944 193 5 8895 11985
subst 11938 135 17 11943 11986
mp 7132 11936 11987
intro 11988
mp 11935 1334 11989
intro 11990
gen 11991
mp 196 11931 11992
intro 11993
dne 11994
mp 7135 1334 11995
intro 11996
= 112 113
= 1 6512
refl 8104
law 12000
subst 11999 8104 17 8520 12001
subst 11998 0 1 9663 12002
subst 11106 25 5 1334 12003
mp 37 1334 12004
intro 12005
dne 12006
mp 7135 1334 12007
intro 12008
mp 192 11997 12009
intro 12010
dne 12011
mp 7135 1334 12012
intro 12013
gen 12014
mp 107 1334 12015
intro 12016
dne 12017
intro 12018
intro 12019
gen 12020
gen 12021
mp 211 11930 12022
intro 12023
imp 186 89
= 8 168
imp 12026 89
all 12027
imp 12028 89
imp 12025 12029
all 12030
imp 206 12031
all 12032
imp 97 89
imp 12034 9691
all 12035
ind 206
mp 97 1334 7143
intro 12038
dne 12039
intro 12040
gen 12041
mp 12036 12037 12042
= 25 246
imp 12044 89
all 12045
imp 12046 89
spec 175 1 1334
spec 174 17 12048
imp 9753 679
spec 12050 1 1334
= 224 6
imp 12052 89
all 12053
imp 12054 89
imp 855 12055
spec 175 17 1334
spec 12056 1 12057
mp 121 12058 1334
subst 4158 193 5 8895 12059
mp 7135 1334 12060
intro 12061
mp 642 12051 12062
mp 634 12049 12063
subst 9749 193 5 8895 12064
mp 12047 1334 12065
intro 12066
gen 12067
mp 196 11931 12068
intro 12069
dne 12070
mp 12029 1334 12071
intro 12072
spec 97 6 1334
subst 9674 0 1 9663 12074
mp 12029 1334 12075
intro 12076
mp 192 12073 12077
intro 12078
dne 12079
intro 12080
gen 12081
intro 12082
gen 12083
mp 12033 12043 12084
mp 207 12024 12085
intro 12086
= 193 0
imp 12088 89
= 6 193
imp 12090 89
all 12091
imp 12092 89
imp 12089 12093
imp 198 12094
all 12095
= 0 0
imp 12097 89
= 0 193
imp 12099 89
all 12100
imp 12101 89
imp 12098 12102
ind 198
refl 0
law 12105
mp 12097 1334 12106
intro 12107
dne 12108
intro 12109
mp 12103 12104 12110
= 193 193
spec 12091 1 1334
refl 193
law 12114
mp 12112 12113 12115
intro 12116
intro 12117
intro 12118
gen 12119
mp 12096 12111 12120
mp 199 12087 12121
intro 12122
mp 186 11916 1334
spec 110 1 1334
spec 109 5 12125
subst 1318 5 1 1334 1339
mp 1342 12126 12127
mp 204 12124 12128
mp 4143 4144 12129
intro 12130
intro 12131
gen 12132
gen 12133
mp 190 12123 12134
intro 12135
nz 1
law 12137
+ 5 193
= 12139 8102
+ 1 6
= 12141 8134
= 6 0
imp 12142 12143
+ 1 168
= 12145 13
= 168 5
imp 12146 12147
all 12148
spec 46 193 1334
spec 12149 0 12150
spec 12144 5 12151
+ 17 6
= 12153 1
= 1 8104
refl 8102
law 12156
subst 12155 8102 5 8108 12157
subst 8080 5 8102 12158 1334
+ 17 5667
= 12160 1
+ 17 447
= 12162 8090
spec 5758 51 5759
spec 12163 1 12164
subst 12161 6991 8077 8088 12165
= 12153 25
refl 12139
law 12168
subst 12167 193 447 8148 12169
subst 12154 6990 8077 12166 12170
subst 12154 8077 7 8123 12171
subst 12154 7 8102 12159 12172
mp 12140 12152 12173
mp 12088 12138 12174
mp 89 1334 12175
intro 12176
gen 12177
mp 179 1334 12178
intro 12179
dne 12180
intro 12181
gen 12182
mp 182 12136 12183
intro 12184
spec 10037 1 1334
+ 246 5
= 12187 193
= 1 135
refl 25
law 12190
subst 12189 25 5 1334 12191
subst 1318 5 25 12192 1339
= 12187 1
+ 51 42
s 25
s 135
= 1 12197
= 12197 1
+ 42 51
+ 5 112
+ 12201 51
= 12202 1
+ 1 8081
spec 6992 17 6994
+ 1 8099
+ 5 6508
= 12207 8
refl 12206
law 12209
subst 12208 8099 8081 8515 12210
+ 12201 1
= 12212 5756
spec 22 17 5447
spec 12213 51 12214
subst 12203 12206 12204 12211 12215
subst 12203 12204 12195 12205 12216
s 42
= 1 12202
+ 42 0
s 12220
+ 12201 0
s 12222
= 12223 193
add0 42
law 12225
refl 12221
law 12227
subst 12224 12220 42 12226 12228
addS 42 0
law 12230
subst 12203 12221 12218 12229 12231
refl 12200
law 12233
subst 12219 12200 12218 12232 12234
= 12197 193
spec 3895 1 3896
refl 12196
law 12238
subst 12236 25 42 12237 12239
subst 12199 12218 12200 12235 12240
subst 12199 12200 12195 12217 12241
subst 12198 12196 12195 12242 12239
+ 6304 5
= 12244 1
+ 51 135
= 12246 447
refl 8090
law 12248
subst 12247 25 42 12237 12249
= 11972 11953
spec 7542 17 7543
spec 12251 1 12252
subst 12245 8090 12195 12250 12253
= 12187 13
refl 169
law 12256
subst 12255 168 8081 8530 12257
subst 12194 8089 12195 12254 12258
subst 12194 12195 12196 12243 12259
subst 12188 25 5 12193 12260
mp 170 12186 12261
intro 12262
mp 10039 1334 12263
intro 12264
gen 12265
mp 107 1334 12266
intro 12267
dne 12268
intro 12269
gen 12270
gen 12271
mp 176 12185 12272
intro 12273
spec 130 1 1334
+ 113 5
= 12276 18
= 6228 113
= 3696 112
imp 12278 12279
= 3557 8
= 3556 5
imp 12281 12282
all 12283
spec 40 113 1334
spec 12284 17 12285
spec 12280 5 12286
+ 3696 17
= 12288 1
+ 1 12201
+ 133 5
= 1 12291
= 12291 1
+ 17 127
+ 12294 5
= 12295 1
+ 5 3894
spec 32 112 5774
+ 17 3696
= 12299 25
refl 5756
law 12301
subst 12300 113 3894 11956 12302
+ 12294 1
+ 17 128
= 12304 12305
spec 5405 112 5406
spec 12306 1 12307
subst 12296 5756 12297 12303 12308
subst 12296 12297 12290 12298 12309
= 12291 13
spec 5905 5 5906
refl 159
law 12313
subst 12311 135 12201 12312 12314
subst 12293 12212 12290 12310 12315
subst 12292 159 12290 12316 12314
+ 3894 5
+ 5 127
+ 12319 17
= 12320 1
+ 1 135
+ 5 133
= 12323 8
refl 12322
law 12325
subst 12324 135 12201 12312 12326
+ 12319 1
= 12328 5926
spec 22 112 5447
spec 12329 5 12330
subst 12321 12322 12290 12327 12331
= 12288 42
refl 12276
law 12334
subst 12333 113 3894 11956 12335
subst 12289 12318 12290 12332 12336
subst 12289 12290 159 12317 12337
subst 12289 159 18 1334 12338
mp 12277 12287 12339
mp 114 12275 12340
intro 12341
mp 132 1334 12342
intro 12343
gen 12344
mp 162 1334 12345
intro 12346
dne 12347
intro 12348
gen 12349
gen 12350
gen 12351
mp 167 12274 12352
intro 12353
+ 2181 1
= 12355 146
imp 12356 89
all 12357
imp 12358 89
* 362 127
+ 12360 1
= 12361 2181
imp 12362 89
all 12363
imp 12364 89
+ 6138 6010
+ 2181 12366
= 12367 146
spec 12363 12366 1334
+ 2470 64
+ 12360 12370
= 12371 580
= 1 5294
refl 771
law 12374
subst 12373 771 127 1334 12375
subst 4810 127 771 12376 4812
* 5294 5
+ 2470 12378
+ 12360 12379
* 5294 1
= 12380 12381
= 1 3696
refl 113
law 12384
subst 12383 113 17 1334 12385
subst 1870 17 113 12386 1872
= 12380 1
+ 6138 991
+ 1425 12389
+ 64 12390
* 771 113
* 5294 3696
= 1 12393
= 12393 1
+ 5 225
* 12396 3894
+ 17 362
* 12398 12319
= 12399 1
+ 64 6138
+ 1425 991
+ 12401 12402
+ 1882 2470
+ 363 2378
+ 12404 12405
= 12406 1
+ 6138 12402
+ 64 12408
+ 2470 12405
+ 1882 12410
= 12411 6179
+ 2470 5376
+ 363 7527
= 12413 12414
spec 8574 1425 8575
spec 12415 991 12416
refl 12409
law 12418
subst 12412 12408 12390 12417 12419
+ 12404 1
+ 1882 7527
= 12421 12422
spec 6295 6138 6296
spec 12423 12402 12424
subst 12407 12409 12391 12420 12425
* 5 3894
* 225 3894
+ 12427 12428
* 17 12319
* 362 12319
+ 12430 12431
= 12432 1
+ 12401 12428
+ 12404 12431
= 12435 12421
= 12431 1
+ 5664 2181
+ 5985 12360
= 12439 1
+ 1425 2181
+ 363 12360
= 12442 5376
spec 5991 112 5992
refl 12441
law 12445
subst 12443 2181 991 12444 12446
+ 1 12360
= 12439 12448
refl 12438
law 12450
subst 12449 5664 1425 5993 12451
subst 12440 12441 12402 12447 12452
* 362 8
+ 5985 1953
= 12454 12455
* 481 8
+ 1955 1892
= 12457 12458
all 12459
spec 74 225 1334
spec 12460 1 12461
spec 12456 112 12462
subst 12437 12438 12402 12453 12463
refl 12434
law 12465
subst 12436 12428 12402 12464 12466
+ 1 12431
= 12432 12468
= 12430 1
+ 59 6138
+ 69 2470
= 12472 8394
refl 12471
law 12474
subst 12473 59 64 1904 12475
spec 5516 1 5517
spec 72 112 12477
subst 12470 12471 12401 12476 12478
refl 12429
law 12480
subst 12469 12427 12401 12479 12481
subst 12433 12434 12403 12467 12482
* 12398 1
+ 70 1953
= 12484 12485
* 135 1
+ 608 59
= 12487 12488
all 12489
spec 80 5 1334
spec 12490 225 12491
spec 12486 3894 12492
subst 12400 12429 12403 12483 12493
subst 12400 12403 12391 12426 12494
* 12396 113
* 12398 3696
= 12497 12484
refl 12496
law 12499
subst 12498 113 3894 11956 12500
* 1 3696
= 12393 12502
spec 5610 5 5611
refl 12392
law 12505
subst 12503 771 12396 12504 12506
subst 12395 12496 12397 12501 12507
subst 12395 12397 12391 12495 12508
subst 12394 12392 12391 12509 12506
+ 1425 6138
+ 64 12511
+ 991 12512
+ 363 2470
+ 1882 12514
+ 2378 12515
= 12516 1
+ 991 12511
+ 64 12518
+ 2378 12514
+ 1882 12520
= 12521 6179
= 12520 1
+ 991 6138
+ 1425 12524
+ 2378 2470
+ 363 12526
= 12527 5376
+ 2378 1
+ 1 2378
= 12529 12530
spec 15 991 1334
spec 12531 6138 12532
refl 12525
law 12534
subst 12528 12524 12389 12533 12535
+ 2378 5376
+ 363 12529
= 12537 12538
+ 2405 8
+ 2405 1
+ 5 12541
= 12540 12542
all 12543
spec 34 991 1334
spec 12544 1425 12545
spec 12539 6138 12546
subst 12523 12525 12390 12536 12547
refl 12519
law 12549
subst 12522 12518 12390 12548 12550
+ 2378 6179
+ 1882 12529
= 12552 12553
spec 12544 64 12545
spec 12554 12511 12555
subst 12517 12519 12391 12551 12556
* 771 1
+ 6138 12558
+ 991 12559
+ 2378 12379
= 12561 12529
= 12379 1
+ 64 1425
+ 6138 12564
+ 1882 363
+ 2470 12566
= 12567 1
+ 6138 1425
+ 64 12569
+ 2470 363
+ 1882 12571
= 12572 6179
spec 8395 1425 8396
refl 12570
law 12575
subst 12573 12569 12511 12574 12576
+ 2470 6179
= 12578 12422
spec 8574 64 8575
spec 12579 1425 12580
subst 12568 12570 12512 12577 12581
= 12379 7527
= 12378 1
* 12396 1
* 12398 5
= 12586 1
+ 59 5664
+ 69 5985
= 12589 1
+ 64 5664
+ 1882 5985
= 12592 6179
refl 12591
law 12594
subst 12593 5664 1425 5993 12595
= 12589 5997
refl 12588
law 12598
subst 12597 59 64 1904 12599
subst 12590 12591 12564 12596 12600
spec 12486 1 12492
subst 12587 12588 12564 12601 12602
= 12378 64
refl 12558
law 12605
subst 12604 771 12396 12504 12606
subst 12584 12585 12564 12603 12607
refl 12559
law 12609
subst 12583 12558 12564 12608 12610
subst 12563 12565 12512 12582 12611
refl 12560
law 12613
subst 12562 12559 12512 12612 12614
+ 1 12379
= 12380 12616
+ 2181 12559
refl 12618
law 12619
subst 12617 2181 991 12444 12620
subst 12388 12560 12513 12615 12621
subst 12388 12513 12391 12557 12622
subst 12388 12391 12392 12510 12623
subst 12382 113 17 12387 12624
subst 12372 771 127 12377 12625
mp 12368 12369 12626
intro 12627
mp 12365 1334 12628
intro 12629
gen 12630
mp 116 1334 12631
intro 12632
dne 12633
mp 12359 1334 12634
intro 12635
gen 12636
mp 131 1334 12637
intro 12638
dne 12639
intro 12640
intro 12641
gen 12642
gen 12643
gen 12644
gen 12645
mp 158 12354 12646
intro 12647
+ 225 112
+ 12649 1
= 12650 133
imp 12651 89
all 12652
imp 12653 89
+ 362 127
+ 12655 1
= 12656 12649
imp 12657 89
all 12658
imp 12659 89
+ 12649 8
= 12661 133
spec 12658 8 1334
+ 12655 18
= 12664 3894
+ 5294 1
= 12664 12666
= 12664 1
+ 112 225
+ 5 12669
+ 1 12670
+ 771 113
+ 5294 3696
= 1 12673
= 12673 1
+ 12396 3894
+ 12398 12319
= 12677 1
+ 1 12669
+ 5 12679
spec 32 12669 5774
+ 225 3894
+ 5 12682
+ 362 12319
+ 17 12684
= 12685 25
= 12684 1
+ 1 12649
+ 5 12655
= 12689 8
spec 5610 112 5611
refl 12688
law 12692
subst 12690 12649 12669 12691 12693
+ 362 8
+ 5 3618
= 12695 12696
+ 481 8
+ 5 3633
= 12698 12699
all 12700
spec 34 225 1334
spec 12701 1 12702
spec 12697 112 12703
subst 12687 12688 12679 12694 12704
refl 12683
law 12706
subst 12686 12682 12679 12705 12707
+ 12398 1
+ 17 3618
= 12709 12710
spec 5405 225 5406
spec 12711 3894 12712
subst 12678 12683 12680 12708 12713
subst 12678 12680 12671 12681 12714
+ 12396 113
+ 12398 3696
= 12717 12709
refl 12716
law 12719
subst 12718 113 3894 11956 12720
+ 1 3696
= 12673 12722
refl 12672
law 12724
subst 12723 771 12396 12504 12725
subst 12675 12716 12676 12721 12726
subst 12675 12676 12671 12715 12727
subst 12674 12672 12671 12728 12725
+ 12669 13
+ 127 362
+ 12731 5457
= 12732 1
+ 1 12396
+ 112 12734
+ 5 12398
+ 127 12736
= 12737 1
+ 112 12396
+ 1 12739
+ 127 12398
+ 5 12741
= 12742 8
+ 127 25
= 12744 12305
spec 5917 5 5918
spec 12745 225 12746
refl 12740
law 12748
subst 12743 12739 12670 12747 12749
spec 5927 12396 5928
subst 12738 12740 12671 12750 12751
+ 225 13
+ 112 12753
+ 362 5457
+ 127 12755
= 12756 128
= 12755 1
+ 1 771
+ 5 5294
= 12760 8
refl 12759
law 12762
subst 12761 771 12396 12504 12763
spec 12697 5 12703
subst 12758 12759 12734 12764 12765
refl 12754
law 12767
subst 12757 12753 12734 12766 12768
+ 12731 1
+ 127 3618
= 12770 12771
+ 771 1
= 12773 5914
all 12774
spec 23 112 1334
spec 12775 225 12776
spec 12772 13 12777
subst 12733 12754 12735 12769 12778
subst 12733 12735 12671 12752 12779
+ 12669 8
+ 12731 18
= 12782 12770
refl 12781
law 12784
subst 12783 8 13 5716 12785
+ 1 18
= 12664 12787
refl 12661
law 12789
subst 12788 12649 12669 12691 12790
subst 12668 12781 12730 12786 12791
subst 12668 12730 12671 12780 12792
subst 12668 12671 12672 12729 12793
subst 12667 113 17 12387 12794
subst 12665 771 127 12377 12795
mp 12662 12663 12796
intro 12797
mp 12660 1334 12798
intro 12799
gen 12800
mp 116 1334 12801
intro 12802
dne 12803
mp 12654 1334 12804
intro 12805
gen 12806
mp 131 1334 12807
intro 12808
dne 12809
intro 12810
intro 12811
gen 12812
gen 12813
gen 12814
gen 12815
mp 145 12648 12816
intro 12817
= 5925 17
spec 9949 8 1334
+ 225 18
= 12821 1
= 12821 13
= 1 3556
subst 12824 3696 112 1334 3703
subst 1863 112 3696 12825 1865
+ 1 12319
+ 3556 5
= 1 12828
= 12828 1
+ 3891 5
= 12831 1
+ 5 5451
spec 32 127 5774
+ 17 771
= 12835 25
spec 5681 1 5682
refl 5926
law 12838
subst 12836 128 5451 12837 12839
+ 3891 1
+ 17 3606
= 12841 12842
spec 5405 127 5406
spec 12843 1 12844
subst 12832 5926 12833 12840 12845
subst 12832 12833 12827 12834 12846
= 12828 13
spec 5681 5 5682
refl 6228
law 12850
subst 12848 3696 12319 12849 12851
subst 12830 12328 12827 12847 12852
subst 12829 6228 12827 12853 12851
+ 127 13
+ 225 5457
= 12856 1
+ 5 3556
= 12858 8
refl 12722
law 12860
subst 12859 3696 12319 12849 12861
all 12697
spec 34 127 1334
spec 12863 1 12864
spec 5916 5 12865
subst 12857 12722 12827 12862 12866
= 12821 3606
refl 5925
law 12869
subst 12868 8 13 5716 12870
subst 12822 12855 12827 12867 12871
subst 12822 12827 6228 12854 12872
subst 12823 3696 112 12826 12873
subst 12822 113 17 12387 12874
mp 12819 12820 12875
intro 12876
mp 9951 1334 12877
intro 12878
gen 12879
mp 116 1334 12880
intro 12881
dne 12882
mp 4958 1334 12883
intro 12884
gen 12885
mp 116 1334 12886
intro 12887
dne 12888
intro 12889
intro 12890
gen 12891
gen 12892
gen 12893
mp 126 12818 12894
intro 12895
= 8102 1
spec 106 0 1334
= 8104 1
subst 12899 5 1 1334 8108
mp 12897 12898 12900
intro 12901
intro 12902
gen 12903
gen 12904
mp 111 12896 12905
intro 12906
= 8129 193
spec 100 51 1334
= 1 6
subst 12910 193 447 8148 12115
subst 8133 447 193 12911 8131
mp 12908 12909 12912
intro 12913
gen 12914
mp 103 12907 12915
intro 12916
spec 95 1 1334
spec 3 1 1334
mp 3 12918 12919
intro 12920
gen 12921
mp 98 12917 12922
intro 12923
= 8134 1
spec 90 0 1334
mp 12925 12926 8138
intro 12927
gen 12928
mp 93 12924 12929
intro 12930
* 69 193
* 5 193
* 17 12933
= 12932 12934
imp 84 12935
all 12936
* 59 0
* 1 0
* 5 12939
= 12938 12940
ind 84
* 69 0
= 12943 1
* 5 0
* 17 0
= 12946 70
= 1 12945
mul0 1
law 12949
refl 12939
law 12951
subst 12948 12939 0 12950 12952
refl 12945
law 12954
subst 12947 0 12939 12953 12955
= 1 12946
mul0 5
law 12958
subst 12957 12945 0 12959 12955
subst 9657 12945 12940 12956 12960
mul0 59
law 12962
subst 12944 0 12940 12961 12963
mp 12941 12942 12964
* 664 6
= 12966 1
+ 82 69
* 664 5
+ 12969 664
= 12970 1
+ 83 69
+ 8817 664
= 12973 1
+ 59 5
* 17 12975
+ 69 17
* 112 12977
= 12978 608
* 17 6
= 1 12980
mulS 5 1
law 12982
refl 12933
law 12984
subst 12981 12933 12975 12983 12985
refl 12976
law 12987
subst 12979 12975 12933 12986 12988
= 1 12978
+ 69 1
* 112 12991
+ 8817 608
= 12992 12993
spec 6363 59 6364
spec 12994 5 12995
subst 12990 12976 12972 12996 12988
subst 12974 12976 12934 12989 12997
= 12970 7882
refl 12968
law 13000
subst 12999 82 83 1334 13001
subst 12971 12972 12934 12998 13002
mulS 69 1
law 13004
subst 12967 12968 12934 13003 13005
intro 13006
gen 13007
mp 12937 12965 13008
gen 13009
gen 13010
mp 87 12931 13011
intro 13012
+ 112 17
* 13014 5
= 13015 1
* 1 18
* 5 13014
= 13018 1
+ 1901 64
+ 6138 1882
= 13021 1
+ 70 64
+ 148 1882
+ 148 1
= 13024 13025
spec 66 1 1334
spec 65 5 13027
refl 13023
law 13029
subst 13026 64 59 13028 13030
+ 1 1882
= 13021 13032
spec 65 17 13027
refl 13020
law 13035
subst 13033 1901 70 13034 13036
subst 13022 13023 77 13031 13037
* 5 113
+ 6138 59
= 13039 13040
spec 73 17 5553
spec 13041 5 13042
subst 13019 13020 77 13038 13043
* 13014 1
* 1 13014
= 13045 13046
spec 66 18 1334
spec 13047 1 13048
subst 13016 13017 77 13044 13049
gen 13050
gen 13051
gen 13052
mp 81 13013 13053
intro 13054
* 17 12139
* 17 193
+ 69 13057
= 13056 13058
imp 72 13059
all 13060
* 5 8134
+ 59 12945
= 13062 13063
ind 72
* 17 8102
= 13066 1
= 69 1
+ 59 0
+ 69 0
= 13070 12991
refl 13069
law 13072
subst 13071 0 12945 12960 13073
= 1 13070
add0 59
law 13076
subst 13075 13069 59 13077 13073
subst 13068 13069 13063 13074 13078
= 13066 70
refl 13062
law 13081
subst 13080 8134 1 8138 13082
subst 13067 59 13063 13079 13083
mp 13064 13065 13084
* 112 12153
= 13086 1
* 17 9
s 18
* 112 13089
= 13090 1
+ 68 17
* 112 18
+ 13093 112
= 13094 1
+ 71 17
+ 664 148
+ 13097 112
= 13098 1
+ 70 17
+ 69 13100
+ 148 112
+ 664 13102
+ 664 1
= 13103 13104
* 112 6
= 1 13106
mulS 17 1
law 13108
refl 13057
law 13110
subst 13107 13057 13100 13109 13111
refl 13101
law 13113
subst 13105 13100 13057 13112 13114
+ 13097 1
+ 664 13025
= 13116 13117
+ 1085 5
+ 13119 1
+ 1085 8
= 13120 13121
all 13122
spec 23 69 1334
spec 13123 70 13124
spec 13118 17 13125
subst 13099 13101 13058 13115 13126
= 13094 3894
refl 13092
law 13129
subst 13128 68 71 1334 13130
subst 13095 13096 13058 13127 13131
mulS 17 8
law 13133
subst 13091 13092 13058 13132 13134
= 13086 608
addS 5 1
law 13137
refl 13056
law 13139
subst 13136 12139 9 13138 13140
subst 13087 13088 13058 13135 13141
intro 13142
gen 13143
mp 13061 13085 13144
gen 13145
gen 13146
mp 75 13055 13147
intro 13148
= 12933 10591
imp 65 13150
all 13151
= 12939 48
ind 65
= 12945 1
* 0 5
= 1 13156
spec 49 1 1334
refl 48
law 13159
subst 13157 48 0 13158 13160
subst 13155 0 48 13161 12950
mp 13153 13154 13162
= 12980 1
= 12977 1
+ 64 5
* 6 17
= 1 13167
spec 62 1 1334
spec 61 5 13169
refl 10591
law 13171
subst 13168 10591 13166 13170 13172
= 12977 42
refl 12975
law 13175
subst 13174 59 64 1334 13176
subst 13165 13166 10591 13173 13177
subst 13164 12975 10591 13178 12983
intro 13179
gen 13180
mp 13152 13163 13181
gen 13182
mp 67 13149 13183
intro 13184
* 6 193
+ 12933 193
= 13186 13187
imp 61 13188
all 13189
+ 12939 0
= 10732 13191
ind 61
= 10736 1
+ 12945 0
= 1 13195
add0 12939
law 13197
refl 13191
law 13199
subst 13196 13191 12939 13198 13200
subst 9657 12939 13191 13201 12953
subst 13194 0 13191 13202 10740
mp 13192 13193 13203
* 168 6
= 13205 1
+ 8359 168
= 13207 1
+ 60 6
+ 69 5
+ 13210 168
= 13211 1
+ 60 5
s 13213
+ 13210 17
s 13215
= 13216 1
+ 12975 1
s 13218
+ 12977 5
s 13220
= 13221 1
+ 12975 193
+ 12977 6
= 13224 12141
refl 13223
law 13226
subst 13225 12975 12933 12986 13227
= 1 13224
addS 12975 1
law 13230
subst 13229 13223 13219 13231 13227
subst 13222 13223 13187 13228 13232
= 13216 193
+ 13210 1
+ 12991 5
= 13235 13236
+ 754 1
+ 13104 5
= 13238 13239
all 13240
spec 29 59 1334
spec 13241 1 13242
spec 13237 5 13243
refl 13214
law 13245
subst 13234 13213 13218 13244 13246
subst 13217 13219 13187 13233 13247
addS 60 5
law 13249
subst 13212 13214 13187 13248 13250
= 13207 12145
subst 13252 58 60 1334 10860
subst 13208 13209 13187 13251 13253
mulS 6 1
law 13255
subst 13206 10858 13187 13254 13256
intro 13257
gen 13258
mp 13190 13204 13259
gen 13260
mp 63 13185 13261
intro 13262
* 51 193
= 13264 193
imp 56 13265
all 13266
* 51 0
= 13268 0
ind 56
mul0 51
law 13271
mp 13269 13270 13272
* 51 6
= 13274 1
+ 55 51
+ 343 51
= 13277 1
+ 55 0
s 13279
+ 343 0
s 13281
= 13282 1
s 55
= 344 193
refl 13284
law 13286
subst 13285 55 1 1334 13287
= 13282 193
add0 55
law 13290
refl 13280
law 13292
subst 13289 13279 55 13291 13293
subst 13283 13284 193 13288 13294
addS 55 0
law 13296
subst 13278 13280 193 13295 13297
mulS 51 1
law 13299
subst 13275 13276 193 13298 13300
intro 13301
gen 13302
mp 13267 13273 13303
mp 57 13263 13304
intro 13305
= 5499 1
+ 12939 1
+ 12945 5
= 13309 1
= 13309 13
refl 13308
law 13312
subst 13311 12939 0 12950 13313
subst 13310 2 1 12919 13314
mulS 1 0
law 13316
subst 13307 13308 1 13315 13317
gen 13318
mp 54 13306 13319
intro 13320
* 0 193
= 13322 0
imp 49 13323
all 13324
* 0 0
= 13326 0
ind 49
mul0 0
law 13329
mp 13327 13328 13330
* 0 6
= 13332 1
+ 48 0
+ 13156 0
= 13335 1
add0 48
law 13337
subst 13336 48 0 1334 13338
mulS 0 1
law 13340
subst 13333 13334 0 13339 13341
intro 13342
gen 13343
mp 13325 13331 13344
mp 50 13321 13345
intro 13346
= 113 25
imp 13348 11365
= 128 8
= 127 5
imp 13350 13351
all 13352
spec 40 17 1334
spec 13353 5 13354
spec 13349 1 13355
= 135 1
= 12201 1
spec 14 5 8130
subst 13358 13 8 13359 1334
subst 13357 42 8 13360 12237
mp 36 13356 13361
intro 13362
gen 13363
gen 13364
gen 13365
mp 47 13347 13366
intro 13367
+ 17 193
= 13369 12139
imp 13370 37
imp 38 13371
all 13372
= 8102 8134
imp 13374 104
ind 38
subst 12899 8134 1 8138 1334
subst 2968 8102 1 13377 12158
intro 13378
mp 13375 13376 13379
= 12196 9
inj 25 8
law 13382
+ 112 6
= 13384 1
subst 13385 12139 9 13138 1334
= 1 13384
addS 17 1
law 13388
refl 13369
law 13390
subst 13387 13369 12196 13389 13391
subst 12199 13369 9 13386 13392
mp 13381 13383 13393
mp 36 1334 13394
intro 13395
intro 13396
gen 13397
mp 13373 13380 13398
gen 13399
gen 13400
mp 41 13368 13401
intro 13402
+ 112 18
= 13404 1
+ 13014 5
= 13406 1
+ 5457 1
+ 17 112
+ 13409 1
= 13410 6206
spec 5405 17 5406
spec 13411 1 13412
= 13406 13
spec 3895 5 3896
refl 19
law 13416
subst 13414 18 5457 13415 13417
subst 13407 13408 31 13413 13418
= 1 13406
+ 13014 1
= 13421 6205
spec 6230 5 6231
spec 13422 1 13423
subst 13420 19 20 13424 13417
subst 13405 19 31 13419 13425
gen 13426
gen 13427
gen 13428
mp 35 13403 13429
intro 13430
+ 17 13
+ 135 17
= 1 13433
spec 6230 1 6231
spec 5404 5 13435
refl 26
law 13437
subst 13434 26 13432 13436 13438
= 13404 113
refl 20
law 13441
subst 13440 8 13 5716 13442
subst 13405 13432 26 13439 13443
subst 13407 20 26 13444 13424
gen 13445
gen 13446
gen 13447
mp 30 13431 13448
intro 13449
+ 18 193
+ 17 12139
= 13451 13452
imp 21 13453
all 13454
+ 8 0
+ 5 8134
= 13456 13457
ind 21
+ 18 0
= 13460 1
= 18 25
= 1 8102
refl 8134
law 13464
subst 13463 8134 1 8138 13465
refl 8
law 13467
subst 13462 1 8134 13466 13468
add0 8
law 13470
subst 13461 8 13457 13469 13471
mp 13458 13459 13472
+ 13014 6
= 13474 1
s 19
s 13406
= 13477 1
s 20
s 13404
= 13480 1
+ 17 9
+ 112 13089
= 13483 113
= 1 12153
subst 13485 12139 9 13138 12169
refl 13482
law 13487
subst 13484 9 12139 13486 13488
= 1 13483
addS 17 8
law 13491
subst 13490 13482 13479 13492 13488
subst 13481 13482 13452 13489 13493
= 13477 193
refl 13476
law 13496
subst 13495 19 20 1334 13497
subst 13478 13479 13452 13494 13498
addS 18 1
law 13500
subst 13475 13476 13452 13499 13501
intro 13502
gen 13503
mp 13455 13473 13504
gen 13505
gen 13506
mp 24 13450 13507
intro 13508
= 12139 8072
imp 14 13510
all 13511
= 8134 2
ind 14
+ 0 5
= 1 13515
refl 2
law 13517
subst 13516 2 1 12919 13518
subst 12897 1 2 13519 8138
mp 13513 13514 13520
= 13089 1
s 13
= 1 8075
spec 11 1 1334
spec 10 5 13525
subst 13524 8072 13523 13526 8150
= 13089 193
refl 9
law 13529
subst 13528 8 13 1334 13530
subst 13522 13523 8072 13527 13531
subst 12154 9 8072 13532 13138
intro 13533
gen 13534
mp 13512 13521 13535
gen 13536
mp 16 13509 13537
intro 13538
+ 6 193
s 12139
= 13540 13541
imp 10 13542
all 13543
+ 193 0
= 13545 8135
ind 10
+ 6 0
= 13548 1
subst 12090 1 8134 13466 12115
add0 193
law 13551
subst 13549 193 8135 13550 13552
mp 13546 13547 13553
+ 168 6
= 13555 1
s 7
s 8078
= 13558 1
s 9
s 13089
= 13561 193
refl 13560
law 13563
subst 13562 9 12139 13486 13564
= 13558 193
refl 13557
law 13567
subst 13566 7 9 1334 13568
subst 13559 13560 13541 13565 13569
addS 6 1
law 13571
subst 13556 13557 13541 13570 13572
intro 13573
gen 13574
mp 13544 13554 13575
gen 13576
mp 12 13539 13577
intro 13578
+ 0 193
= 13580 193
imp 3 13581
all 13582
+ 0 0
= 13584 0
ind 3
add0 0
law 13587
mp 13585 13586 13588
+ 0 6
= 13590 1
s 2
s 13515
= 13593 193
refl 13592
law 13595
subst 13594 2 1 1334 13596
addS 0 1
law 13598
subst 13591 13592 193 13597 13599
intro 13600
gen 13601
mp 13583 13589 13602
mp 4 13579 13603"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (n0 * n1))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 * n1)))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (n3 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (n0 * n1))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 * n1)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (n3 * n4)))))))))))))))) :=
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
