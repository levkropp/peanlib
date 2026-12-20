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
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
* 1 4
s 12
= 11 13
imp 14 6
all 15
imp 16 6
v n2
* 2 13
+ 19 1
= 18 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 17 25
imp 26 6
s 18
+ 28 2
v n6
= 29 30
imp 31 6
all 32
imp 33 6
s 4
+ 35 2
v n3
* 28 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 4
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
v n7
* 4 54
s 55
+ 56 2
s 28
* 58 37
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 44 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 53 73
imp 34 74
all 75
all 76
s 37
+ 78 2
s 44
* 80 4
s 81
= 79 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 37
= 18 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 77 96
imp 97 6
imp 98 6
imp 27 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
imp 107 9
all 108
all 109
imp 9 110
all 111"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
v n6
* 5 350
s 351
+ 352 1
s 159
* 354 112
s 355
= 353 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 351
= 127 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 280 369
imp 349 370
all 371
all 372
+ 234 1
= 374 332
imp 375 89
all 376
imp 377 89
+ 337 112
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 89
imp 373 387
imp 388 89
imp 389 89
imp 345 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
= 1 51
imp 398 399
all 400
all 401
+ 51 1
= 403 6
imp 404 89
all 405
imp 406 89
all 407
= 252 17
imp 409 89
all 410
imp 411 89
imp 412 89
imp 251 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
imp 289 280
all 421
all 422
all 423
all 424
imp 280 89
all 426
imp 427 89
all 428
all 429
all 430
s 350
= 160 432
imp 433 89
all 434
imp 435 89
v n7
* 5 437
s 438
+ 439 1
= 440 356
imp 441 89
all 442
imp 443 89
+ 361 438
= 127 445
imp 446 89
all 447
imp 448 89
imp 449 89
imp 444 450
imp 451 89
imp 280 452
imp 436 453
all 454
all 455
s 211
* 457 5
s 458
= 374 459
imp 460 89
all 461
imp 462 89
* 1 459
+ 464 112
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
imp 472 89
imp 456 473
imp 474 89
imp 475 89
imp 345 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
= 160 437
imp 485 89
all 486
imp 487 89
v n8
* 5 489
s 490
+ 491 1
= 492 356
imp 493 89
all 494
imp 495 89
+ 361 490
= 127 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 496 502
imp 503 89
imp 280 504
imp 488 505
all 506
all 507
* 214 5
s 509
= 374 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 112
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 508 524
imp 525 89
imp 526 89
imp 345 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
* 1 112
= 5 536
imp 537 89
imp 535 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 484 543
all 544
all 545
all 546
= 403 17
imp 548 89
all 549
imp 550 89
= 403 5
imp 552 89
all 553
imp 554 89
= 403 69
imp 556 89
all 557
imp 558 89
imp 555 559
imp 551 560
all 561
all 562
= 160 350
imp 564 89
all 565
imp 566 89
imp 567 453
all 568
all 569
s 219
= 374 571
imp 572 89
all 573
imp 574 89
* 1 571
+ 576 112
= 17 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 575 582
imp 583 89
imp 584 89
imp 570 585
imp 586 89
imp 587 89
imp 345 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 555
all 597
imp 484 555
all 599
imp 598 600
all 601
imp 398 555
all 603
ind 598
= 1 5
imp 349 453
all 607
all 608
imp 609 387
imp 610 89
imp 611 89
imp 345 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
imp 620 399
hyp
spec 401 5 622
spec 621 1 623
mp 398 624 622
refl 1
law 626
subst 606 1 51 625 627
spec 92 51 622
subst 555 51 1 628 629
intro 630
gen 631
mp 604 605 632
s 437
= 160 634
imp 635 89
all 636
imp 637 89
imp 638 505
all 639
all 640
s 214
* 642 5
s 643
= 374 644
imp 645 89
all 646
imp 647 89
* 1 644
+ 649 112
= 17 650
imp 651 89
all 652
imp 653 89
imp 654 89
imp 648 655
imp 656 89
imp 657 89
imp 641 658
imp 659 89
imp 660 89
imp 345 661
imp 662 89
imp 663 89
all 664
imp 665 89
imp 666 89
all 667
imp 668 89
= 160 489
imp 670 89
all 671
imp 672 89
v n9
* 5 674
s 675
+ 676 1
= 677 356
imp 678 89
all 679
imp 680 89
+ 361 675
= 127 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
imp 280 689
imp 673 690
all 691
all 692
* 432 5
s 694
= 374 695
imp 696 89
all 697
imp 698 89
* 1 695
+ 700 112
= 17 701
imp 702 89
all 703
imp 704 89
imp 705 89
imp 699 706
imp 707 89
imp 708 89
imp 693 709
imp 710 89
imp 711 89
imp 345 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
* 1 127
= 5 721
imp 722 89
imp 720 723
imp 724 89
imp 725 89
all 726
imp 727 89
imp 669 728
imp 436 690
all 730
all 731
imp 732 473
imp 733 89
imp 734 89
imp 345 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 740 89
all 741
imp 742 89
v n10
* 5 744
s 745
+ 746 1
= 747 356
imp 748 89
all 749
imp 750 89
+ 361 745
= 127 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 751 757
imp 758 89
imp 280 759
imp 488 760
all 761
all 762
imp 763 524
imp 764 89
imp 765 89
imp 345 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
* 1 213
= 5 775
imp 776 89
imp 774 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 743 782
all 783
spec 546 17 622
spec 784 5 785
spec 729 1 786
mp 484 787 622
= 1 17
mp 537 622 622
intro 790
intro 791
mp 539 622 792
intro 793
dne 794
refl 5
law 796
subst 789 5 536 795 797
= 403 127
imp 799 89
all 800
imp 801 89
spec 562 1 622
spec 561 112 803
imp 720 555
spec 805 1 622
mp 535 622 622
intro 807
intro 808
mp 539 622 809
intro 810
dne 811
mp 535 806 812
mp 555 804 813
mp 802 814 622
subst 555 536 5 798 815
mp 551 622 816
intro 817
gen 818
mp 542 788 819
intro 820
dne 821
intro 822
gen 823
intro 824
gen 825
mp 602 633 826
intro 827
gen 828
intro 829
* 51 51
+ 831 1
= 832 69
imp 833 89
all 834
imp 835 89
= 403 831
imp 837 89
all 838
imp 839 89
= 832 5
imp 841 89
all 842
imp 843 89
imp 844 555
imp 840 845
imp 108 555
imp 551 847
all 848
spec 125 51 622
spec 849 831 850
spec 846 59 851
= 51 831
= 51 1
imp 854 555
spec 110 51 622
spec 855 831 856
= 1 831
spec 56 51 622
refl 831
law 860
subst 858 831 51 859 861
mp 853 857 862
mp 840 852 863
= 403 112
imp 865 89
all 866
imp 867 89
= 832 148
imp 869 89
all 870
imp 871 89
imp 555 872
imp 868 873
* 51 17
+ 875 1
* 127 5
= 876 877
imp 878 89
all 879
imp 880 89
imp 108 881
imp 802 882
all 883
= 876 148
imp 885 89
all 886
imp 887 89
imp 108 888
imp 868 889
all 890
all 891
spec 157 51 622
spec 892 5 893
spec 884 51 894
spec 874 1 895
mp 551 896 622
mp 555 897 622
mp 836 864 898
intro 899
intro 900
gen 901
gen 902
mp 563 830 903
intro 904
= 17 721
imp 906 89
imp 720 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 160 674
imp 913 89
all 914
imp 915 89
imp 916 760
all 917
all 918
* 634 5
s 920
= 374 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 112
= 17 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 934 89
imp 919 935
imp 936 89
imp 937 89
imp 345 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
= 112 775
imp 947 89
imp 946 948
imp 949 89
imp 950 89
all 951
imp 952 89
* 214 17
s 954
= 7 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 5
= 112 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 968 89
all 969
= 213 273
imp 971 89
all 972
imp 973 89
imp 974 89
imp 271 975
imp 976 89
imp 977 89
all 978
imp 979 89
all 980
spec 430 5 622
spec 981 1 982
spec 428 112 983
= 160 744
imp 985 89
all 986
imp 987 89
v n11
* 5 989
s 990
+ 991 1
= 992 356
imp 993 89
all 994
imp 995 89
+ 361 990
= 127 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 280 1004
imp 988 1005
all 1006
all 1007
s 489
* 1009 5
s 1010
= 374 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 112
= 17 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
imp 1024 89
imp 1008 1025
imp 1026 89
imp 1027 89
imp 345 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
* 1 350
= 127 1037
imp 1038 89
imp 1036 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
spec 1042 1 622
= 127 338
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 336 1050
imp 1051 89
= 350 273
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 271 1057
imp 1058 89
= 350 682
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 681 1064
imp 1065 89
imp 1059 1066
imp 673 1067
all 1068
all 1069
= 160 695
imp 1071 89
all 1072
imp 1073 89
+ 700 17
= 127 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 1070 1083
imp 1084 89
imp 1085 89
imp 1052 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
spec 944 17 622
s 875
= 330 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 51
= 112 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
* 159 127
s 1107
= 7 1108
imp 1109 89
all 1110
imp 1111 89
* 1 1108
+ 1113 5
= 213 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1112 1119
imp 1120 89
* 354 127
s 1122
= 492 1123
imp 1124 89
all 1125
imp 1126 89
* 1 1123
+ 1128 490
= 213 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1127 1134
imp 1135 89
imp 1121 1136
imp 488 1137
all 1138
all 1139
imp 1140 969
imp 1141 89
imp 1142 89
imp 1106 1143
imp 1144 89
spec 1089 5 622
mp 1106 622 622
= 374 1009
imp 1148 89
all 1149
imp 1150 89
* 234 213
s 1152
= 7 1153
imp 1154 89
all 1155
imp 1156 89
* 1 1153
+ 1158 5
= 350 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1157 1164
imp 1165 89
s 234
* 1167 213
s 1168
= 677 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 675
= 350 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1166 1182
imp 1151 1183
s 674
= 160 1185
imp 1186 89
all 1187
imp 1188 89
* 159 350
s 1190
= 7 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 5
= 437 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
* 354 350
s 1205
= 747 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 745
= 437 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1204 1219
imp 1189 1220
all 1221
spec 1222 5 622
spec 1184 1 1223
+ 437 1
= 1225 634
imp 1226 89
all 1227
imp 1228 89
= 374 489
imp 1230 89
all 1231
imp 1232 89
+ 489 1
= 1234 5
imp 1235 89
all 1236
imp 1237 89
= 374 5
imp 1239 89
all 1240
imp 1241 89
imp 1238 1242
imp 1233 1243
= 212 17
imp 1245 89
all 1246
imp 1247 89
= 212 5
imp 1249 89
all 1250
imp 1251 89
imp 108 1252
imp 1248 1253
all 1254
spec 125 6 622
spec 1255 350 1256
spec 1244 432 1257
mp 488 1258 622
spec 102 350 622
mp 1229 1259 1260
mp 638 1224 1261
mp 1121 1262 622
intro 1263
intro 1264
gen 1265
gen 1266
mp 1140 622 1267
mp 968 1268 622
intro 1269
mp 1142 1147 1270
intro 1271
mp 1145 1146 1272
intro 1273
mp 1091 1092 1274
intro 1275
mp 946 622 1276
* 642 17
s 1278
= 353 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 351
= 112 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
= 212 1279
imp 1293 89
all 1294
imp 1295 89
+ 1284 127
= 112 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1296 1302
imp 1303 89
+ 214 1
s 432
* 1306 112
s 1307
= 1305 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 213
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
= 7 1308
imp 1322 89
all 1323
imp 1324 89
+ 1313 5
= 127 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
= 127 1
imp 1333 1334
imp 1321 1335
s 634
* 1337 127
s 1338
= 160 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 17
= 213 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
= 7 1339
imp 1353 89
all 1354
imp 1355 89
+ 1344 5
= 213 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1356 1362
imp 1363 89
imp 1364 104
imp 1352 1365
all 1366
= 160 1153
imp 1368 89
all 1369
imp 1370 89
+ 1158 17
= 350 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1166 104
imp 1379 1380
all 1381
all 1382
= 437 302
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 300 1388
imp 1389 89
= 437 314
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 313 1395
imp 1396 89
imp 1397 104
imp 1390 1398
all 1399
all 1400
all 1401
spec 327 17 622
spec 1402 5 1403
spec 1383 211 1404
spec 1367 112 1405
spec 1336 775 1406
mp 1304 1407 622
= 1305 214
imp 1409 89
all 1410
imp 1411 89
+ 432 1
= 1413 432
imp 1414 89
all 1415
imp 1416 89
* 432 112
s 1418
= 7 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 5
= 127 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
= 440 1308
imp 1433 89
all 1434
imp 1435 89
+ 1313 438
= 127 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1436 1442
imp 1443 89
imp 1432 1444
imp 1417 1445
imp 638 1137
all 1447
spec 1448 127 622
spec 1446 1 1449
spec 92 211 622
mp 1412 1450 1451
mp 968 1452 622
mp 1292 1408 1453
mp 947 1277 1454
intro 1455
mp 950 1045 1456
intro 1457
mp 1044 622 1458
intro 1459
gen 1460
mp 970 984 1461
intro 1462
dne 1463
intro 1464
mp 472 622 622
intro 1466
intro 1467
mp 474 622 1468
intro 1469
dne 1470
mp 472 1465 1471
intro 1472
mp 456 622 622
intro 1474
intro 1475
mp 474 622 1476
intro 1477
dne 1478
mp 456 1473 1479
intro 1480
mp 475 622 622
intro 1482
intro 1483
mp 477 622 1484
intro 1485
dne 1486
mp 475 1481 1487
intro 1488
mp 345 622 622
intro 1490
intro 1491
mp 477 622 1492
intro 1493
dne 1494
mp 345 1489 1495
intro 1496
mp 478 1497 622
mp 953 622 1498
intro 1499
gen 1500
mp 480 622 1501
intro 1502
dne 1503
mp 912 622 1504
intro 1505
gen 1506
mp 483 622 1507
intro 1508
dne 1509
intro 1510
gen 1511
gen 1512
gen 1513
mp 547 905 1514
intro 1515
imp 289 89
all 1517
* 296 1
+ 1519 5
= 1520 17
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 313 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
* 176 5
spec 419 1531 622
spec 1530 17 1532
imp 321 89
all 1534
imp 1535 89
spec 1534 1 622
= 1520 213
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 313 1542
imp 1543 89
imp 1544 321
* 159 213
s 1546
= 7 1547
imp 1548 89
all 1549
imp 1550 89
* 1547 1
+ 1552 5
= 1553 350
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
* 1 1547
+ 1561 5
= 350 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1551 1567
imp 1568 89
imp 1560 1569
all 1570
= 282 437
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 271 1576
imp 1577 89
= 437 273
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 271 1583
imp 1584 89
imp 1578 1585
all 1586
all 1587
spec 424 112 622
spec 1588 17 1589
spec 1571 5 1590
spec 1545 1 1591
mp 289 1592 622
mp 280 1537 1593
intro 1594
mp 1536 622 1595
intro 1596
gen 1597
mp 1518 1533 1598
intro 1599
dne 1600
gen 1601
gen 1602
gen 1603
mp 431 1516 1604
intro 1605
mp 271 622 622
intro 1607
intro 1608
mp 288 622 1609
intro 1610
dne 1611
mp 271 622 1612
mp 286 622 622
intro 1614
intro 1615
mp 288 622 1616
intro 1617
dne 1618
spec 304 1 622
= 213 1
* 296 5
+ 1622 17
= 1623 42
= 1519 301
spec 66 267 622
spec 1625 1 1626
refl 282
law 1628
subst 1624 281 272 1627 1629
= 1 1623
subst 1631 282 127 622 1629
subst 1621 282 273 1630 1632
mp 274 1620 1633
intro 1634
mp 306 622 1635
intro 1636
gen 1637
mp 285 1619 1638
intro 1639
dne 1640
mp 277 1613 1641
intro 1642
intro 1643
gen 1644
gen 1645
gen 1646
gen 1647
mp 425 1606 1648
intro 1649
= 252 159
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 251 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 418 1660
all 1661
= 7 159
imp 1663 89
all 1664
imp 1665 89
* 159 1
+ 1667 5
= 1668 0
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1666 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
ind 418
+ 58 0
= 1680 0
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 407 1685
imp 1686 89
spec 1676 0 622
spec 407 1 622
mp 407 622 1689
* 176 0
+ 1691 0
= 1692 0
spec 1682 0 622
* 6 0
+ 1695 0
= 1696 1
mul0 176
law 1698
add0 1691
law 1700
subst 1697 1691 0 1699 1701
mp 1693 1694 1702
intro 1703
mp 1684 1690 1704
intro 1705
mp 1687 1688 1706
intro 1707
mp 1678 1679 1708
= 7 211
imp 1710 89
all 1711
imp 1712 89
+ 222 5
= 1714 234
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
mp 412 622 622
intro 1725
intro 1726
mp 414 622 1727
intro 1728
dne 1729
= 7 214
imp 1731 89
all 1732
imp 1733 89
* 214 1
+ 1735 5
= 1736 211
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
= 6 234
imp 1747 89
+ 354 1
= 1749 211
imp 1750 89
all 1751
imp 1752 89
+ 222 159
= 1754 234
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
spec 1744 6 622
= 160 211
imp 1763 89
all 1764
imp 1765 89
= 159 1
imp 1767 89
+ 1167 1
= 1769 5
imp 1770 89
all 1771
imp 1772 89
imp 1768 1773
imp 1242 1774
spec 198 6 622
spec 1775 234 1776
mp 1766 1777 622
mp 1748 1778 622
mp 1753 622 1779
+ 239 6
= 1781 159
spec 1756 1 622
+ 219 159
= 1784 1
s 252
+ 219 17
s 1787
= 1788 176
refl 1786
law 1790
subst 1789 252 17 622 1791
addS 239 5
law 1793
subst 1785 1786 159 1792 1794
mp 1782 1783 1795
intro 1796
mp 1758 1780 1797
intro 1798
mp 1761 1762 1799
intro 1800
mp 1746 622 1801
intro 1802
= 403 211
imp 1804 89
all 1805
imp 1806 89
+ 222 0
= 1808 234
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
spec 1744 0 622
spec 407 112 622
mp 1807 622 1817
* 234 176
+ 1819 0
= 1820 159
spec 1810 176 622
* 211 6
+ 1823 0
= 1824 1
+ 239 234
+ 219 211
= 1827 1
+ 64 1
+ 64 159
= 1829 1830
= 1 211
= 1 159
refl 6
law 1834
subst 1833 6 234 622 1835
refl 234
law 1837
subst 1832 234 6 1836 1838
+ 58 6
refl 1840
law 1841
subst 1831 6 234 1839 1842
subst 1828 1781 159 1795 1843
mulS 234 1
law 1845
add0 1819
law 1847
subst 1825 1819 1826 1846 1848
subst 1825 1826 159 1844 1849
mp 1821 1822 1850
intro 1851
mp 1812 1818 1852
intro 1853
mp 1815 1816 1854
intro 1855
mp 1746 622 1856
intro 1857
mp 1748 1803 1858
intro 1859
dne 1860
mp 1746 622 1861
intro 1862
gen 1863
mp 411 1730 1864
intro 1865
dne 1866
intro 1867
mp 251 622 622
intro 1869
intro 1870
mp 414 622 1871
intro 1872
dne 1873
mp 251 1868 1874
mp 1724 622 1875
intro 1876
gen 1877
mp 417 622 1878
intro 1879
dne 1880
intro 1881
gen 1882
mp 1662 1709 1883
gen 1884
mp 420 1650 1885
intro 1886
imp 97 407
spec 166 0 622
spec 1888 1 1889
spec 97 1 622
mp 97 1890 1891
gen 1892
mp 408 1887 1893
intro 1894
= 5 51
= 17 51
= 212 1093
imp 1898 89
all 1899
imp 1900 89
+ 1098 127
= 112 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1901 1907
imp 1908 89
= 7 1093
imp 1910 89
all 1911
imp 1912 89
+ 1098 5
= 112 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1913 1919
imp 1920 89
= 112 1
imp 1921 1922
imp 1909 1923
* 51 112
s 1925
= 160 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 17
= 127 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
= 7 1926
imp 1940 89
all 1941
imp 1942 89
+ 1931 5
= 127 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 1951 104
imp 1939 1952
all 1953
= 350 302
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 300 1959
imp 1960 89
= 350 314
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 313 1966
imp 1967 89
imp 1968 104
imp 1961 1969
all 1970
all 1971
all 1972
spec 327 5 622
spec 1973 1 1974
spec 325 0 1975
spec 1954 17 1976
spec 1924 51 1977
mp 386 1978 622
mp 345 1979 622
intro 1980
mp 386 622 622
intro 1982
intro 1983
mp 388 622 1984
intro 1985
dne 1986
mp 386 1981 1987
intro 1988
mp 373 622 622
intro 1990
intro 1991
mp 388 622 1992
intro 1993
dne 1994
mp 373 1989 1995
intro 1996
mp 389 622 622
intro 1998
intro 1999
mp 391 622 2000
intro 2001
dne 2002
mp 389 1997 2003
intro 2004
mp 391 622 1492
intro 2006
dne 2007
mp 345 2005 2008
intro 2009
mp 392 2010 622
mp 1897 622 2011
intro 2012
gen 2013
mp 394 622 2014
intro 2015
dne 2016
mp 1896 622 2017
intro 2018
gen 2019
mp 397 622 2020
intro 2021
dne 2022
intro 2023
gen 2024
gen 2025
mp 402 1895 2026
intro 2027
+ 1519 17
= 2029 213
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 300 2034
imp 2035 89
* 211 213
s 2037
= 374 2038
imp 2039 89
all 2040
imp 2041 89
* 2038 1
+ 2043 112
= 2044 350
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
= 7 2038
imp 2052 89
all 2053
imp 2054 89
+ 2043 5
= 2056 350
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
= 17 1
imp 2063 2064
imp 2051 2065
* 214 350
s 2067
= 160 2068
imp 2069 89
all 2070
imp 2071 89
* 2068 1
+ 2073 17
= 2074 437
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
= 7 2068
imp 2082 89
all 2083
imp 2084 89
+ 2073 5
= 2086 437
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2085 2091
imp 2092 89
imp 2093 104
imp 2081 2094
all 2095
= 240 489
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 238 2101
imp 2102 89
= 252 489
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 251 2108
imp 2109 89
imp 2110 104
imp 2103 2111
all 2112
all 2113
spec 264 127 622
spec 2114 266 2115
spec 2096 5 2116
spec 2066 1 2117
* 1 2038
+ 2119 5
= 350 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2055 2125
imp 2126 89
imp 2127 2063
* 1191 1
+ 2129 5
= 2130 437
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 1195 2135
imp 2136 89
imp 1204 2137
all 2138
= 489 273
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 271 2144
imp 2145 89
= 282 489
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 271 2151
imp 2152 89
imp 2146 2153
all 2154
all 2155
spec 293 127 622
spec 2156 112 2157
spec 2139 17 2158
spec 2128 5 2159
mp 309 2160 622
mp 2036 2118 2161
spec 2128 1 2159
mp 321 2163 622
mp 1544 2162 2164
intro 2165
intro 2166
gen 2167
gen 2168
gen 2169
gen 2170
gen 2171
mp 328 2028 2172
intro 2173
mp 279 622 1609
intro 2175
dne 2176
mp 271 622 2177
mp 277 622 622
intro 2179
intro 2180
mp 279 622 2181
intro 2182
dne 2183
spec 2031 1 622
= 1623 1
= 1 213
refl 127
law 2188
subst 2187 127 273 622 2189
subst 2186 273 127 2190 1630
mp 283 2185 2191
intro 2192
mp 2033 622 2193
intro 2194
gen 2195
mp 276 2184 2196
intro 2197
dne 2198
mp 286 2178 2199
intro 2200
intro 2201
gen 2202
gen 2203
gen 2204
gen 2205
mp 294 2174 2206
intro 2207
imp 224 89
all 2209
= 112 17
= 220 1787
+ 1 127
+ 1 112
= 2213 2214
= 127 112
imp 2215 2216
+ 1 213
= 2218 13
= 213 5
imp 2219 2220
all 2221
spec 46 112 622
spec 2222 17 2223
spec 2217 219 2224
+ 954 127
= 2226 1
= 350 1
+ 1735 112
+ 954 112
= 2229 2230
= 8 112
imp 2232 89
all 2233
imp 2234 89
imp 2235 2064
imp 121 2236
spec 202 5 622
spec 2237 1 2238
= 374 214
imp 2240 89
all 2241
imp 2242 89
= 212 432
imp 2244 89
all 2245
imp 2246 89
+ 509 112
= 2248 350
+ 1735 127
= 2250 350
imp 2251 187
imp 2249 2252
imp 2247 2253
= 1305 634
imp 2255 89
all 2256
imp 2257 89
+ 694 127
= 2259 437
* 432 1
+ 2261 213
= 2262 437
imp 2263 187
imp 2260 2264
imp 2258 2265
all 2266
= 1413 1009
imp 2268 89
all 2269
imp 2270 89
+ 920 213
= 2272 489
* 634 1
+ 2274 17
= 2275 489
imp 2276 187
imp 2273 2277
imp 2271 2278
all 2279
all 2280
= 212 1185
imp 2282 89
all 2283
imp 2284 89
+ 1010 112
= 2286 674
* 1009 1
+ 2288 17
= 2289 674
imp 2290 187
imp 2287 2291
imp 2285 2292
all 2293
all 2294
all 2295
= 220 744
= 223 744
imp 2298 187
imp 2297 2299
imp 218 2300
all 2301
all 2302
all 2303
all 2304
spec 232 213 622
spec 2305 127 2306
spec 2296 17 2307
spec 2281 112 2308
spec 2267 1 2309
spec 2254 5 2310
mp 2243 2311 622
mp 224 2312 622
mp 221 2313 622
mp 108 2239 2314
= 1305 432
imp 2316 89
all 2317
imp 2318 89
= 2226 350
= 2229 350
imp 2321 2235
imp 2320 2322
imp 2319 2323
= 1413 634
imp 2325 89
all 2326
imp 2327 89
+ 694 213
= 2329 437
+ 2261 127
= 2331 437
imp 2332 187
imp 2330 2333
imp 2328 2334
all 2335
+ 634 1
= 2337 1009
imp 2338 89
all 2339
imp 2340 89
+ 920 350
= 2342 489
imp 2343 2277
imp 2341 2344
all 2345
all 2346
spec 2296 112 2307
spec 2347 17 2348
spec 2336 5 2349
spec 2324 1 2350
mp 218 2351 622
mp 221 2352 622
mp 224 2353 622
mp 187 2315 2354
subst 789 5 1 2355 797
subst 606 1 5 2356 627
refl 1787
law 2358
subst 2231 5 1 2357 2359
= 1 2248
refl 223
law 2362
subst 2361 223 213 622 2363
subst 2228 223 1787 2360 2364
subst 2227 213 1787 2365 622
mp 2212 2225 2366
mp 2211 622 2367
intro 2368
gen 2369
mp 2210 622 2370
intro 2371
dne 2372
mp 37 622 2373
intro 2374
gen 2375
mp 243 622 2376
intro 2377
dne 2378
intro 2379
mp 256 622 622
intro 2381
intro 2382
mp 258 622 2383
intro 2384
dne 2385
mp 256 2380 2386
intro 2387
mp 258 622 1871
intro 2389
dne 2390
mp 251 2388 2391
intro 2392
mp 259 2393 622
intro 2394
mp 244 622 622
intro 2396
intro 2397
mp 246 622 2398
intro 2399
dne 2400
mp 244 2395 2401
intro 2402
mp 238 622 622
intro 2404
intro 2405
mp 246 622 2406
intro 2407
dne 2408
mp 238 2403 2409
intro 2410
mp 247 2411 622
intro 2412
intro 2413
gen 2414
gen 2415
gen 2416
gen 2417
mp 265 2208 2418
intro 2419
s 2226
+ 2421 1
= 2422 2226
imp 2423 89
all 2424
imp 2425 89
spec 172 220 622
+ 2248 1
= 2428 2226
imp 2429 89
all 2430
imp 2431 89
= 2422 2248
imp 2433 89
all 2434
imp 2435 89
+ 1418 213
s 2437
+ 2438 1
* 432 17
+ 2440 127
= 2439 2441
imp 2442 89
all 2443
imp 2444 89
+ 2441 1
= 2446 5
imp 2447 89
all 2448
imp 2449 89
= 2439 5
imp 2451 89
all 2452
imp 2453 89
imp 2450 2454
imp 2445 2455
* 634 127
+ 2457 350
s 2458
+ 2459 1
= 2460 17
imp 2461 89
all 2462
imp 2463 89
= 2460 5
imp 2465 89
all 2466
imp 2467 89
imp 108 2468
imp 2464 2469
all 2470
s 220
spec 125 2472 622
spec 2471 223 2473
spec 2456 220 2474
+ 954 214
+ 2476 1
= 2477 2248
imp 2478 89
all 2479
imp 2480 89
= 2422 2476
imp 2482 89
all 2483
imp 2484 89
+ 1418 432
= 2439 2486
imp 2487 89
all 2488
imp 2489 89
+ 2486 1
= 2491 5
imp 2492 89
all 2493
imp 2494 89
imp 2495 2454
imp 2490 2496
spec 2471 1827 2473
spec 2497 223 2498
+ 954 211
+ 2500 1
= 2501 2476
imp 2502 89
all 2503
imp 2504 89
= 2422 2500
imp 2506 89
all 2507
imp 2508 89
+ 1418 214
= 2439 2510
imp 2511 89
all 2512
imp 2513 89
+ 2510 1
= 2515 5
imp 2516 89
all 2517
imp 2518 89
imp 2519 2454
imp 2514 2520
+ 219 234
spec 2471 2522 2473
spec 2521 1827 2523
= 2472 2522
= 2421 1
imp 2526 2454
spec 110 2472 622
spec 2527 2522 2528
= 1 2500
addS 219 112
law 2531
refl 2522
law 2533
subst 2530 2522 2472 2532 2534
mp 2525 2529 2535
mp 2509 2524 2536
+ 954 1
= 2538 954
imp 2539 89
all 2540
imp 2541 89
+ 1418 1
= 2543 1418
imp 2544 89
all 2545
imp 2546 89
= 1305 5
imp 2548 89
all 2549
imp 2550 89
+ 1418 5
= 2515 2552
imp 2553 89
all 2554
imp 2555 89
imp 2551 2556
imp 2547 2557
+ 2457 1
= 2559 2457
imp 2560 89
all 2561
imp 2562 89
+ 2457 17
+ 2564 1
+ 2457 5
= 2565 2566
imp 2567 89
all 2568
imp 2569 89
imp 108 2570
imp 2563 2571
all 2572
* 1009 213
+ 2574 1
= 2575 112
imp 2576 89
all 2577
imp 2578 89
+ 2574 17
+ 2580 1
= 2581 135
imp 2582 89
all 2583
imp 2584 89
imp 108 2585
imp 2579 2586
all 2587
all 2588
spec 144 219 622
spec 2589 219 2590
spec 2573 234 2591
spec 2558 211 2592
spec 92 219 622
mp 2542 2593 2594
mp 218 2595 622
mp 2505 2537 2596
mp 2485 2499 2597
+ 509 1
= 2599 2248
imp 2600 89
all 2601
imp 2602 89
= 2477 509
imp 2604 89
all 2605
imp 2606 89
= 2491 2440
imp 2608 89
all 2609
imp 2610 89
+ 2440 1
= 2612 5
imp 2613 89
all 2614
imp 2615 89
imp 2616 2495
imp 2611 2617
+ 2457 634
+ 2619 1
= 2620 17
imp 2621 89
all 2622
imp 2623 89
= 2620 5
imp 2625 89
all 2626
imp 2627 89
imp 108 2628
imp 2624 2629
all 2630
spec 125 1827 622
spec 2631 222 2632
spec 2618 223 2633
* 214 159
+ 2635 1
= 2636 509
imp 2637 89
all 2638
imp 2639 89
= 2477 2635
imp 2641 89
all 2642
imp 2643 89
* 432 234
= 2491 2645
imp 2646 89
all 2647
imp 2648 89
+ 2645 1
= 2650 5
imp 2651 89
all 2652
imp 2653 89
imp 2654 2495
imp 2649 2655
spec 2631 1823 2632
spec 2656 222 2657
= 1827 1823
= 2476 1
imp 2660 2495
spec 110 1827 622
spec 2661 1823 2662
= 1 2635
mulS 211 5
law 2665
refl 1823
law 2667
subst 2664 1823 1827 2666 2668
mp 2659 2663 2669
mp 2644 2658 2670
= 2650 694
imp 2672 89
all 2673
imp 2674 89
imp 1242 2675
imp 1417 2676
= 2337 634
imp 2678 89
all 2679
imp 2680 89
* 634 17
+ 2682 1
= 2683 920
imp 2684 89
all 2685
imp 2686 89
imp 108 2687
imp 2681 2688
all 2689
+ 1009 1
= 2691 112
imp 2692 89
all 2693
imp 2694 89
* 1009 17
+ 2696 1
= 2697 148
imp 2698 89
all 2699
imp 2700 89
imp 108 2701
imp 2695 2702
all 2703
all 2704
spec 157 211 622
spec 2705 211 2706
spec 2690 6 2707
spec 2677 1 2708
mp 1412 2709 1451
mp 195 2710 622
mp 2640 2671 2711
mp 2607 2634 2712
= 223 223
spec 2601 17 622
mp 2714 2715 2363
intro 2716
mp 2603 2713 2717
mp 2481 2598 2718
mp 2436 2475 2719
= 223 220
= 2248 1
imp 2722 2450
spec 110 223 622
spec 2723 220 2724
= 1 2226
refl 220
law 2727
subst 2726 220 213 622 2728
subst 2722 213 220 2729 622
mp 2721 2725 2730
mp 2432 2720 2731
mp 2426 2427 2732
intro 2733
imp 187 89
spec 209 1 622
spec 208 5 2736
mp 2735 2737 622
mp 195 2734 2738
intro 2739
dne 2740
intro 2741
intro 2742
intro 2743
gen 2744
gen 2745
gen 2746
gen 2747
gen 2748
gen 2749
mp 233 2420 2750
intro 2751
imp 606 89
spec 198 1 622
spec 197 5 2754
imp 121 89
imp 2756 2235
spec 189 5 622
spec 2757 1 2758
mp 183 2759 622
mp 187 2755 2760
imp 2064 121
spec 110 5 622
spec 2762 1 2763
subst 606 1 5 622 627
mp 104 2764 2765
mp 108 622 2766
intro 2767
mp 2753 2761 2768
intro 2769
gen 2770
gen 2771
mp 210 2752 2772
intro 2773
= 160 17
imp 2775 89
all 2776
imp 2777 89
spec 172 5 622
= 374 17
imp 2780 89
all 2781
imp 2782 89
imp 108 1242
imp 2783 2784
spec 1255 1 1256
spec 2785 5 2786
imp 2064 89
imp 2788 1242
imp 121 2789
spec 198 5 622
spec 2790 1 2791
mp 108 2792 622
mp 191 2793 622
mp 195 2787 2794
mp 187 2795 622
mp 2778 2779 2796
intro 2797
dne 2798
intro 2799
intro 2800
gen 2801
gen 2802
mp 203 2774 2803
intro 2804
spec 181 1 622
mp 175 2806 622
= 212 112
imp 2808 89
all 2809
imp 2810 89
spec 2809 1 622
+ 211 5
= 2813 1
= 1 112
= 1 133
refl 135
law 2817
subst 2816 135 17 622 2818
refl 17
law 2820
subst 2815 17 135 2819 2821
= 2813 128
subst 789 5 176 622 797
+ 51 2214
+ 112 176
+ 127 6
= 1 2827
= 2827 1
+ 112 403
+ 51 5
+ 127 2831
= 2832 1
+ 51 113
+ 127 5
+ 51 2835
= 2836 403
= 128 2213
spec 15 112 622
spec 2838 1 2839
refl 2834
law 2841
subst 2837 113 2214 2840 2842
+ 127 403
+ 51 128
= 2844 2845
+ 213 8
+ 213 1
+ 5 2848
= 2847 2849
all 2850
spec 34 112 622
spec 2851 51 2852
spec 2846 1 2853
subst 2833 2834 2825 2843 2854
= 2827 128
= 6 1
+ 1 51
spec 15 1 622
spec 14 51 2859
+ 5 51
= 1 2861
= 2861 1
+ 1 0
s 2864
+ 5 0
s 2866
= 2867 176
add0 1
law 2869
refl 2865
law 2871
subst 2868 2864 1 2870 2872
addS 1 0
law 2874
subst 2863 2865 176 2873 2875
refl 2858
law 2877
subst 2862 2858 176 2876 2878
subst 2857 2858 403 2860 2879
refl 2826
law 2881
subst 2856 176 403 2880 2882
subst 2829 2830 2825 2855 2883
subst 2828 2826 2825 2884 2882
+ 51 112
+ 2886 1
+ 51 127
+ 2888 5
= 2889 1
+ 2888 1
= 2891 2845
+ 2831 1
+ 51 8
= 2893 2894
all 2895
spec 23 51 622
spec 2896 112 2897
spec 2892 1 2898
subst 2890 2834 2825 2843 2899
= 2813 13
= 211 1
+ 112 51
spec 2838 51 2839
+ 127 51
= 1 2905
= 2905 1
+ 112 0
s 2908
+ 127 0
s 2910
= 2911 176
add0 112
law 2913
refl 2909
law 2915
subst 2912 2908 112 2914 2916
addS 112 0
law 2918
subst 2907 2909 234 2917 2919
refl 2903
law 2921
subst 2906 2903 234 2920 2922
subst 2902 2903 2886 2904 2923
refl 374
law 2925
subst 2901 234 2886 2924 2926
subst 2814 2887 2825 2900 2927
subst 2814 2825 2826 2885 2928
subst 2823 176 5 2824 2929
subst 2814 135 17 2822 2930
mp 2780 2812 2931
intro 2932
mp 2811 622 2933
intro 2934
gen 2935
mp 179 2807 2936
intro 2937
dne 2938
mp 2783 622 2939
intro 2940
= 112 113
subst 606 1 0 622 627
= 1 2908
+ 17 0
add0 17
law 2946
refl 2945
law 2948
subst 2944 2945 17 2947 2949
subst 2942 0 1 2943 2950
subst 1922 25 5 622 2951
mp 37 622 2952
intro 2953
dne 2954
mp 2783 622 2955
intro 2956
mp 175 2941 2957
intro 2958
dne 2959
mp 2783 622 2960
intro 2961
gen 2962
mp 107 622 2963
intro 2964
dne 2965
intro 2966
intro 2967
gen 2968
gen 2969
mp 199 2805 2970
intro 2971
imp 195 89
= 8 159
imp 2974 89
all 2975
imp 2976 89
imp 2973 2977
all 2978
imp 189 2979
all 2980
imp 97 89
= 8 0
imp 2983 89
all 2984
imp 2985 89
imp 2982 2986
all 2987
ind 189
mp 97 622 1891
intro 2990
dne 2991
intro 2992
gen 2993
mp 2988 2989 2994
= 25 234
imp 2996 89
all 2997
imp 2998 89
= 8 211
imp 3000 89
all 3001
imp 3002 89
spec 166 1 622
spec 165 17 3004
= 128 5
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
= 8 127
imp 3011 89
all 3012
imp 3013 89
imp 3010 3014
spec 3015 1 622
= 212 6
imp 3017 89
all 3018
imp 3019 89
imp 3009 3020
spec 166 17 622
spec 3021 1 3022
mp 121 3023 622
subst 1252 176 5 2824 3024
mp 2783 622 3025
intro 3026
mp 2756 3016 3027
mp 2235 3005 3028
subst 3003 176 5 2824 3029
mp 2999 622 3030
intro 3031
gen 3032
mp 179 2807 3033
intro 3034
dne 3035
mp 2977 622 3036
intro 3037
= 8 234
imp 3039 89
all 3040
imp 3041 89
spec 97 6 622
subst 3042 0 1 2943 3043
mp 2977 622 3044
intro 3045
mp 175 3038 3046
intro 3047
dne 3048
intro 3049
gen 3050
intro 3051
gen 3052
mp 2981 2995 3053
mp 190 2972 3054
intro 3055
= 176 0
imp 3057 89
= 6 176
imp 3059 89
all 3060
imp 3061 89
imp 3058 3062
imp 181 3063
all 3064
= 0 0
imp 3066 89
= 0 176
imp 3068 89
all 3069
imp 3070 89
imp 3067 3071
ind 181
refl 0
law 3074
mp 3066 622 3075
intro 3076
dne 3077
intro 3078
mp 3072 3073 3079
= 176 176
spec 3060 1 622
refl 176
law 3083
mp 3081 3082 3084
intro 3085
intro 3086
intro 3087
gen 3088
mp 3065 3080 3089
mp 182 3056 3090
intro 3091
nz 1
law 3093
+ 5 176
= 3095 2866
+ 1 6
= 3097 2864
= 6 0
imp 3098 3099
+ 1 159
= 3101 13
= 159 5
imp 3102 3103
all 3104
spec 46 176 622
spec 3105 0 3106
spec 3100 5 3107
+ 17 6
= 3109 1
+ 159 5
= 3111 1
= 1 2945
add0 5
law 3114
refl 2866
law 3116
subst 3113 2866 5 3115 3117
subst 3112 5 2866 3118 622
+ 51 13
= 1 3111
+ 51 17
+ 3122 5
= 3123 1
+ 51 18
= 3125 403
= 25 42
spec 15 5 622
spec 3127 1 3128
refl 2894
law 3130
subst 3126 8 13 3129 3131
+ 3122 1
+ 51 25
= 3133 3134
spec 2896 5 2897
spec 3135 1 3136
subst 3124 2894 3120 3132 3137
= 3111 13
spec 3127 51 3128
+ 17 51
= 1 3141
= 3141 1
s 2945
= 3144 176
refl 2867
law 3146
subst 3145 2866 5 3115 3147
addS 5 0
law 3149
subst 3143 2867 6 3148 3150
refl 2861
law 3152
subst 3142 2861 6 3151 3153
subst 1767 2861 2831 3140 3154
refl 7
law 3156
subst 3139 6 2831 3155 3157
subst 3112 2893 3120 3138 3158
subst 3121 7 3120 3159 3157
+ 5 403
+ 17 2831
= 3162 1
+ 17 403
= 3164 3134
+ 112 8
+ 5 113
= 3166 3167
all 3168
spec 34 5 622
spec 3169 51 3170
spec 3165 1 3171
subst 3163 2894 3120 3132 3172
= 3109 25
refl 3095
law 3175
subst 3174 176 403 2880 3176
subst 3110 3161 3120 3173 3177
subst 3110 3120 7 3160 3178
subst 3110 7 2866 3119 3179
mp 3096 3108 3180
mp 3057 3094 3181
mp 89 622 3182
intro 3183
gen 3184
mp 170 622 3185
intro 3186
dne 3187
intro 3188
gen 3189
mp 173 3092 3190
intro 3191
= 374 159
imp 3193 89
all 3194
imp 3195 89
spec 3194 1 622
+ 234 5
= 3198 176
= 1 135
refl 25
law 3201
subst 3200 25 5 622 3202
subst 789 5 25 3203 797
= 3198 1
+ 51 42
s 25
s 135
= 1 3208
= 3208 1
+ 42 51
+ 5 112
+ 3212 51
= 3213 1
+ 1 3122
= 3161 2894
spec 34 1 622
spec 33 51 3217
spec 3216 17 3218
+ 1 3141
+ 5 2903
= 3221 8
= 113 2214
spec 15 17 622
spec 3223 51 3224
refl 3220
law 3226
subst 3222 3141 3122 3225 3227
+ 3212 1
= 3229 3167
spec 23 1 622
spec 22 17 3231
spec 3230 51 3232
subst 3214 3220 3215 3228 3233
subst 3214 3215 3206 3219 3234
s 42
= 1 3213
+ 42 0
s 3238
+ 3212 0
s 3240
= 3241 176
add0 42
law 3243
refl 3239
law 3245
subst 3242 3238 42 3244 3246
addS 42 0
law 3248
subst 3214 3239 3236 3247 3249
refl 3211
law 3251
subst 3237 3211 3236 3250 3252
= 3208 176
spec 3223 1 3224
refl 3207
law 3256
subst 3254 25 42 3255 3257
subst 3210 3236 3211 3253 3258
subst 3210 3211 3206 3235 3259
subst 3209 3207 3206 3260 3257
+ 2886 5
= 3262 1
+ 51 135
= 3264 403
refl 3134
law 3266
subst 3265 25 42 3255 3267
= 2887 2834
spec 2896 17 2897
spec 3269 1 3270
subst 3263 3134 3206 3268 3271
= 3198 13
= 234 1
= 1 2903
= 2903 1
= 2909 176
refl 3144
law 3278
subst 3277 2945 17 2947 3279
addS 17 0
law 3281
subst 3276 3144 159 3280 3282
refl 3141
law 3284
subst 3275 3141 159 3283 3285
subst 3274 3141 3122 3225 3286
refl 160
law 3288
subst 3273 159 3122 3287 3289
subst 3205 3133 3206 3272 3290
subst 3205 3206 3207 3261 3291
subst 3199 25 5 3204 3292
mp 161 3197 3293
intro 3294
mp 3196 622 3295
intro 3296
gen 3297
mp 107 622 3298
intro 3299
dne 3300
intro 3301
gen 3302
gen 3303
mp 167 3192 3304
intro 3305
* 213 112
+ 3307 1
= 3308 146
imp 3309 89
all 3310
imp 3311 89
* 350 127
+ 3313 1
= 3314 3307
imp 3315 89
all 3316
imp 3317 89
* 5 112
* 127 1
+ 3319 3320
+ 3307 3321
= 3322 146
spec 3316 3321 622
* 17 127
+ 3325 64
+ 3313 3326
= 3327 536
+ 213 5
+ 350 17
= 1 3330
refl 3329
law 3332
subst 3331 3329 127 622 3333
subst 2187 127 3329 3334 2189
* 3330 5
+ 3325 3336
+ 3313 3337
* 3330 1
= 3338 3339
= 1 2835
refl 113
law 3342
subst 3341 113 17 622 3343
subst 2815 17 113 3344 2821
= 3338 1
* 112 213
+ 3319 3347
+ 775 3348
+ 64 3349
* 3329 113
* 3330 2835
= 1 3352
= 3352 1
+ 5 213
* 3355 2214
+ 17 350
+ 5 127
* 3357 3358
= 3359 1
+ 64 3319
+ 775 3347
+ 3361 3362
* 5 17
+ 3364 3325
* 127 350
+ 351 3366
+ 3365 3367
= 3368 1
+ 3319 3362
+ 64 3370
+ 3325 3367
+ 3364 3372
+ 3364 1
= 3373 3374
+ 351 1
+ 3325 3376
+ 3325 1
+ 351 3378
= 3377 3379
+ 3347 8
+ 3347 1
+ 5 3382
= 3381 3383
all 3384
spec 34 3319 622
spec 3385 775 3386
spec 3380 3347 3387
refl 3371
law 3389
subst 3375 3370 3349 3388 3390
+ 3365 1
+ 3364 3378
= 3392 3393
* 17 112
+ 3395 5
+ 3396 1
+ 3395 8
= 3397 3398
all 3399
spec 23 64 622
spec 3400 3319 3401
spec 3394 3362 3402
subst 3369 3371 3350 3391 3403
* 5 2214
* 213 2214
+ 3405 3406
* 17 3358
* 350 3358
+ 3408 3409
= 3410 1
+ 3361 3406
+ 3365 3409
= 3413 3392
= 3409 1
* 213 1
+ 3416 3307
* 350 5
+ 3418 3313
= 3419 1
+ 775 3307
+ 351 3313
= 3422 3376
* 350 1
= 3424 1037
spec 66 213 622
spec 3425 112 3426
refl 3421
law 3428
subst 3423 3307 3347 3427 3429
+ 1 3313
= 3419 3431
spec 3425 1 3426
refl 3417
law 3434
subst 3432 3416 775 3433 3435
subst 3420 3421 3362 3430 3436
* 350 8
+ 3418 3424
= 3438 3439
* 437 8
* 437 5
* 437 1
+ 3442 3443
= 3441 3444
all 3445
spec 74 213 622
spec 3446 1 3447
spec 3440 112 3448
subst 3415 3417 3362 3437 3449
refl 3412
law 3451
subst 3414 3406 3362 3450 3452
+ 1 3409
= 3410 3454
= 3408 1
+ 59 3319
+ 69 3325
+ 1 3325
= 3458 3459
* 1 17
= 70 3461
spec 66 5 622
spec 3462 1 3463
refl 3457
law 3465
subst 3460 59 64 3464 3466
* 112 8
* 112 1
+ 148 3469
= 3468 3470
all 3471
spec 74 5 622
spec 3472 1 3473
spec 72 112 3474
subst 3456 3457 3361 3467 3475
refl 3407
law 3477
subst 3455 3405 3361 3476 3478
subst 3411 3412 3363 3453 3479
* 3357 1
+ 70 3424
= 3481 3482
* 135 1
+ 3469 59
= 3484 3485
all 3486
spec 80 5 622
spec 3487 213 3488
spec 3483 2214 3489
subst 3360 3407 3363 3480 3490
subst 3360 3363 3350 3404 3491
* 3355 113
* 3357 2835
= 3494 3481
refl 3493
law 3496
subst 3495 113 2214 2840 3497
* 1 2835
= 3352 3499
+ 350 1
+ 1 350
= 3501 3502
spec 15 213 622
spec 3503 5 3504
refl 3351
law 3506
subst 3500 3329 3355 3505 3507
subst 3354 3493 3356 3498 3508
subst 3354 3356 3350 3492 3509
subst 3353 3351 3350 3510 3507
+ 775 3319
+ 64 3512
+ 3347 3513
+ 351 3325
+ 3364 3515
+ 3366 3516
= 3517 1
+ 3347 3512
+ 64 3519
+ 3366 3515
+ 3364 3521
= 3522 3374
= 3521 1
+ 3347 3319
+ 775 3525
+ 3366 3325
+ 351 3527
= 3528 3376
+ 3366 1
+ 1 3366
= 3530 3531
spec 15 3347 622
spec 3532 3319 3533
refl 3526
law 3535
subst 3529 3525 3348 3534 3536
+ 3366 3376
+ 351 3530
= 3538 3539
* 213 437
+ 3541 8
+ 3541 1
+ 5 3543
= 3542 3544
all 3545
spec 34 3347 622
spec 3546 775 3547
spec 3540 3319 3548
subst 3524 3526 3349 3537 3549
refl 3520
law 3551
subst 3523 3519 3349 3550 3552
+ 3366 3374
+ 3364 3530
= 3554 3555
spec 3546 64 3547
spec 3556 3512 3557
subst 3518 3520 3350 3553 3558
* 3329 1
+ 3319 3560
+ 3347 3561
+ 3366 3337
= 3563 3530
= 3337 1
+ 64 775
+ 3319 3566
+ 3364 351
+ 3325 3568
= 3569 1
+ 3319 775
+ 64 3571
+ 3325 351
+ 3364 3573
= 3574 3374
= 3378 3459
spec 15 3319 622
spec 3576 775 3577
refl 3572
law 3579
subst 3575 3571 3512 3578 3580
+ 3325 3374
= 3582 3393
spec 3385 64 3386
spec 3583 775 3584
subst 3570 3572 3513 3581 3585
= 3337 3378
= 3336 1
* 3355 1
* 3357 5
= 3590 1
+ 59 3416
+ 69 3418
= 3593 1
+ 64 3416
+ 3364 3418
= 3596 3374
refl 3595
law 3598
subst 3597 3416 775 3433 3599
+ 1 3418
= 3593 3601
refl 3592
law 3603
subst 3602 59 64 3464 3604
subst 3594 3595 3566 3600 3605
spec 3483 1 3489
subst 3591 3592 3566 3606 3607
= 3336 64
refl 3560
law 3610
subst 3609 3329 3355 3505 3611
subst 3588 3589 3566 3608 3612
refl 3561
law 3614
subst 3587 3560 3566 3613 3615
subst 3565 3567 3513 3586 3616
refl 3562
law 3618
subst 3564 3561 3513 3617 3619
+ 1 3337
= 3338 3621
+ 3307 3561
refl 3623
law 3624
subst 3622 3307 3347 3427 3625
subst 3346 3562 3514 3620 3626
subst 3346 3514 3350 3559 3627
subst 3346 3350 3351 3511 3628
subst 3340 113 17 3345 3629
subst 3328 3329 127 3335 3630
mp 3323 3324 3631
intro 3632
mp 3318 622 3633
intro 3634
gen 3635
mp 116 622 3636
intro 3637
dne 3638
mp 3312 622 3639
intro 3640
gen 3641
mp 131 622 3642
intro 3643
dne 3644
intro 3645
intro 3646
gen 3647
gen 3648
gen 3649
gen 3650
mp 158 3306 3651
intro 3652
+ 213 112
+ 3654 1
= 3655 133
imp 3656 89
all 3657
imp 3658 89
+ 350 127
+ 3660 1
= 3661 3654
imp 3662 89
all 3663
imp 3664 89
+ 3654 8
= 3666 133
spec 3663 8 622
+ 3660 18
= 3669 2214
+ 3330 1
= 3669 3671
= 3669 1
+ 112 213
+ 5 3674
+ 1 3675
+ 3329 113
+ 3330 2835
= 1 3678
= 3678 1
+ 3355 2214
+ 3357 3358
= 3682 1
+ 1 3674
+ 5 3684
spec 3169 1 3170
spec 32 3674 3686
+ 213 2214
+ 5 3688
+ 350 3358
+ 17 3690
= 3691 25
= 3690 1
+ 1 3654
+ 5 3660
= 3695 8
spec 3503 112 3504
refl 3694
law 3698
subst 3696 3654 3674 3697 3699
+ 350 8
+ 5 3501
= 3701 3702
+ 437 8
+ 5 1225
= 3704 3705
all 3706
spec 34 213 622
spec 3707 1 3708
spec 3703 112 3709
subst 3693 3694 3684 3700 3710
refl 3689
law 3712
subst 3692 3688 3684 3711 3713
+ 3357 1
+ 17 3501
= 3715 3716
+ 135 1
= 3718 3166
all 3719
spec 23 5 622
spec 3720 213 3721
spec 3717 2214 3722
subst 3683 3689 3685 3714 3723
subst 3683 3685 3676 3687 3724
+ 3355 113
+ 3357 2835
= 3727 3715
refl 3726
law 3729
subst 3728 113 2214 2840 3730
+ 1 2835
= 3678 3732
refl 3677
law 3734
subst 3733 3329 3355 3505 3735
subst 3680 3726 3681 3731 3736
subst 3680 3681 3676 3725 3737
subst 3679 3677 3676 3738 3735
+ 3674 13
+ 127 350
+ 5 17
+ 3741 3742
= 3743 1
+ 1 3355
+ 112 3745
+ 5 3357
+ 127 3747
= 3748 1
+ 112 3355
+ 1 3750
+ 127 3357
+ 5 3752
= 3753 8
+ 127 25
+ 17 128
= 3755 3756
spec 2851 5 2852
spec 3757 213 3758
refl 3751
law 3760
subst 3754 3750 3675 3759 3761
+ 127 8
+ 5 128
= 3763 3764
spec 2851 1 2852
spec 3765 3355 3766
subst 3749 3751 3676 3762 3767
+ 213 13
+ 112 3769
+ 350 3742
+ 127 3771
= 3772 128
= 3771 1
+ 1 3329
+ 5 3330
= 3776 8
refl 3775
law 3778
subst 3777 3329 3355 3505 3779
spec 3703 5 3709
subst 3774 3775 3745 3780 3781
refl 3770
law 3783
subst 3773 3769 3745 3782 3784
+ 3741 1
+ 127 3501
= 3786 3787
+ 3329 1
= 3789 2847
all 3790
spec 23 112 622
spec 3791 213 3792
spec 3788 13 3793
subst 3744 3770 3746 3785 3794
subst 3744 3746 3676 3768 3795
+ 3674 8
+ 3741 18
= 3798 3786
refl 3797
law 3800
subst 3799 8 13 3129 3801
+ 1 18
= 3669 3803
refl 3666
law 3805
subst 3804 3654 3674 3697 3806
subst 3673 3797 3740 3802 3807
subst 3673 3740 3676 3796 3808
subst 3673 3676 3677 3739 3809
subst 3672 113 17 3345 3810
subst 3670 3329 127 3335 3811
mp 3667 3668 3812
intro 3813
mp 3665 622 3814
intro 3815
gen 3816
mp 116 622 3817
intro 3818
dne 3819
mp 3659 622 3820
intro 3821
gen 3822
mp 131 622 3823
intro 3824
dne 3825
intro 3826
intro 3827
gen 3828
gen 3829
gen 3830
gen 3831
mp 145 3653 3832
intro 3833
= 128 17
imp 3835 89
all 3836
imp 3837 89
= 2848 112
imp 3839 89
all 3840
imp 3841 89
= 3763 17
spec 3840 8 622
+ 213 18
= 3845 1
= 3845 13
= 1 127
+ 213 17
= 1 3849
refl 2835
law 3851
subst 3850 2835 112 622 3852
refl 112
law 3854
subst 3848 112 2835 3853 3855
+ 1 3358
+ 2835 1
+ 3849 5
= 1 3859
= 3859 1
+ 3358 1
+ 17 213
+ 3863 5
= 3864 1
+ 5 2213
spec 32 127 3686
+ 17 3329
= 3868 25
= 2848 2218
spec 15 127 622
spec 3870 1 3871
refl 3764
law 3873
subst 3869 128 2213 3872 3874
+ 3863 1
+ 17 2848
= 3876 3877
spec 3720 127 3721
spec 3878 1 3879
subst 3865 3764 3866 3875 3880
subst 3865 3866 3857 3867 3881
= 3859 13
spec 3870 5 3871
refl 3858
law 3885
subst 3883 2835 3358 3884 3886
subst 3861 3862 3857 3882 3887
subst 3860 3858 3857 3888 3886
+ 127 13
+ 213 3742
= 3891 1
+ 5 3849
= 3893 8
refl 3732
law 3895
subst 3894 2835 3358 3884 3896
all 3703
spec 34 127 622
spec 3898 1 3899
spec 2850 5 3900
subst 3892 3732 3857 3897 3901
= 3845 2848
refl 3763
law 3904
subst 3903 8 13 3129 3905
subst 3846 3890 3857 3902 3906
subst 3846 3857 3858 3889 3907
subst 3847 2835 112 3856 3908
subst 3846 113 17 3345 3909
mp 3843 3844 3910
intro 3911
mp 3842 622 3912
intro 3913
gen 3914
mp 116 622 3915
intro 3916
dne 3917
mp 3838 622 3918
intro 3919
gen 3920
mp 116 622 3921
intro 3922
dne 3923
intro 3924
intro 3925
gen 3926
gen 3927
gen 3928
mp 126 3834 3929
intro 3930
= 2866 1
spec 106 0 622
= 2945 1
subst 3934 5 1 622 3115
mp 3932 3933 3935
intro 3936
intro 3937
gen 3938
gen 3939
mp 111 3931 3940
intro 3941
= 2858 176
spec 100 51 622
= 1 6
subst 3945 176 403 2880 3084
subst 2863 403 176 3946 2860
mp 3943 3944 3947
intro 3948
gen 3949
mp 103 3942 3950
intro 3951
spec 95 1 622
spec 3 1 622
mp 3 3953 3954
intro 3955
gen 3956
mp 98 3952 3957
intro 3958
= 2864 1
spec 90 0 622
mp 3960 3961 2870
intro 3962
gen 3963
mp 93 3959 3964
intro 3965
* 69 176
* 5 176
* 17 3968
= 3967 3969
imp 84 3970
all 3971
* 59 0
* 1 0
* 5 3974
= 3973 3975
ind 84
* 69 0
= 3978 1
= 0 1
* 5 0
* 17 0
= 3982 70
= 1 3981
mul0 1
law 3985
refl 3974
law 3987
subst 3984 3974 0 3986 3988
refl 3981
law 3990
subst 3983 0 3974 3989 3991
= 1 3982
mul0 5
law 3994
subst 3993 3981 0 3995 3991
subst 3980 3981 3975 3992 3996
mul0 59
law 3998
subst 3979 0 3975 3997 3999
mp 3976 3977 4000
* 112 17
* 4002 6
= 4003 1
+ 82 69
* 4002 5
+ 4006 4002
= 4007 1
+ 83 69
* 112 69
+ 4010 4002
= 4011 1
+ 59 5
* 17 4013
+ 69 17
* 112 4015
= 4016 3469
* 17 6
= 1 4018
mulS 5 1
law 4020
refl 3968
law 4022
subst 4019 3968 4013 4021 4023
refl 4014
law 4025
subst 4017 4013 3968 4024 4026
= 1 4016
+ 69 1
* 112 4029
+ 4010 3469
= 4030 4031
* 127 8
+ 877 3320
= 4033 4034
all 4035
spec 74 17 622
spec 4036 59 4037
spec 4032 5 4038
subst 4028 4014 4009 4039 4026
subst 4012 4014 3969 4027 4040
+ 1 4002
= 4007 4042
refl 4005
law 4044
subst 4043 82 83 622 4045
subst 4008 4009 3969 4041 4046
mulS 69 1
law 4048
subst 4004 4005 3969 4047 4049
intro 4050
gen 4051
mp 3972 4001 4052
gen 4053
gen 4054
mp 87 3966 4055
intro 4056
+ 112 17
* 4058 5
= 4059 1
* 1 18
* 5 4058
= 4062 1
+ 3461 64
+ 3319 3364
= 4065 1
+ 70 64
+ 148 3364
+ 148 1
= 4068 4069
spec 66 1 622
spec 65 5 4071
refl 4067
law 4073
subst 4070 64 59 4072 4074
+ 1 3364
= 4065 4076
spec 65 17 4071
refl 4064
law 4079
subst 4077 3461 70 4078 4080
subst 4066 4067 77 4075 4081
* 5 113
+ 3319 59
= 4083 4084
spec 74 1 622
spec 73 17 4086
spec 4085 5 4087
subst 4063 4064 77 4082 4088
* 4058 1
* 1 4058
= 4090 4091
spec 66 18 622
spec 4092 1 4093
subst 4060 4061 77 4089 4094
gen 4095
gen 4096
gen 4097
mp 81 4057 4098
intro 4099
* 17 3095
* 17 176
+ 69 4102
= 4101 4103
imp 72 4104
all 4105
* 5 2864
+ 59 3981
= 4107 4108
ind 72
* 17 2866
= 4111 1
= 69 1
+ 59 0
+ 69 0
= 4115 4029
refl 4114
law 4117
subst 4116 0 3981 3996 4118
= 1 4115
add0 59
law 4121
subst 4120 4114 59 4122 4118
subst 4113 4114 4108 4119 4123
= 4111 70
refl 4107
law 4126
subst 4125 2864 1 2870 4127
subst 4112 59 4108 4124 4128
mp 4109 4110 4129
* 112 3109
= 4131 1
* 17 9
s 18
* 112 4134
= 4135 1
+ 68 17
* 112 18
+ 4138 112
= 4139 1
+ 71 17
+ 4002 148
+ 4142 112
= 4143 1
+ 70 17
+ 69 4145
+ 148 112
+ 4002 4147
+ 4002 1
= 4148 4149
* 112 6
= 1 4151
mulS 17 1
law 4153
refl 4102
law 4155
subst 4152 4102 4145 4154 4156
refl 4146
law 4158
subst 4150 4145 4102 4157 4159
+ 4142 1
+ 4002 4069
= 4161 4162
* 127 112
+ 4164 5
+ 4165 1
+ 4164 8
= 4166 4167
all 4168
spec 23 69 622
spec 4169 70 4170
spec 4163 17 4171
subst 4144 4146 4103 4160 4172
= 4139 2214
refl 4137
law 4175
subst 4174 68 71 622 4176
subst 4140 4141 4103 4173 4177
mulS 17 8
law 4179
subst 4136 4137 4103 4178 4180
= 4131 3469
addS 5 1
law 4183
refl 4101
law 4185
subst 4182 3095 9 4184 4186
subst 4132 4133 4103 4181 4187
intro 4188
gen 4189
mp 4106 4130 4190
gen 4191
gen 4192
mp 75 4100 4193
intro 4194
= 3968 1531
imp 65 4196
all 4197
= 3974 48
ind 65
= 3981 1
* 0 5
= 1 4202
spec 49 1 622
refl 48
law 4205
subst 4203 48 0 4204 4206
subst 4201 0 48 4207 3986
mp 4199 4200 4208
= 4018 1
= 4015 1
+ 64 5
* 6 17
= 1 4213
spec 62 1 622
spec 61 5 4215
refl 1531
law 4217
subst 4214 1531 4212 4216 4218
= 4015 42
refl 4013
law 4221
subst 4220 59 64 622 4222
subst 4211 4212 1531 4219 4223
subst 4210 4013 1531 4224 4021
intro 4225
gen 4226
mp 4198 4209 4227
gen 4228
mp 67 4195 4229
intro 4230
* 6 176
+ 3968 176
= 4232 4233
imp 61 4234
all 4235
+ 3974 0
= 1691 4237
ind 61
= 1695 1
+ 3981 0
= 1 4241
add0 3974
law 4243
refl 4237
law 4245
subst 4242 4237 3974 4244 4246
subst 3980 3974 4237 4247 3989
subst 4240 0 4237 4248 1699
mp 4238 4239 4249
* 159 6
= 4251 1
* 159 5
+ 4253 159
= 4254 1
+ 60 6
+ 69 5
+ 4257 159
= 4258 1
+ 60 5
s 4260
+ 4257 17
s 4262
= 4263 1
+ 4013 1
s 4265
+ 4015 5
s 4267
= 4268 1
+ 4013 176
+ 4015 6
= 4271 3097
refl 4270
law 4273
subst 4272 4013 3968 4024 4274
= 1 4271
addS 4013 1
law 4277
subst 4276 4270 4266 4278 4274
subst 4269 4270 4233 4275 4279
= 4263 176
+ 4257 1
+ 4029 5
= 4282 4283
+ 4002 5
+ 4285 1
+ 4149 5
= 4286 4287
all 4288
spec 29 59 622
spec 4289 1 4290
spec 4284 5 4291
refl 4261
law 4293
subst 4281 4260 4265 4292 4294
subst 4264 4266 4233 4280 4295
addS 60 5
law 4297
subst 4259 4261 4233 4296 4298
= 4254 3101
subst 4300 58 60 622 1842
subst 4255 4256 4233 4299 4301
mulS 6 1
law 4303
subst 4252 1840 4233 4302 4304
intro 4305
gen 4306
mp 4236 4250 4307
gen 4308
mp 63 4231 4309
intro 4310
* 51 176
= 4312 176
imp 56 4313
all 4314
* 51 0
= 4316 0
ind 56
mul0 51
law 4319
mp 4317 4318 4320
* 51 6
= 4322 1
+ 55 51
+ 331 51
= 4325 1
+ 55 0
s 4327
+ 331 0
s 4329
= 4330 1
s 55
= 332 176
refl 4332
law 4334
subst 4333 55 1 622 4335
= 4330 176
add0 55
law 4338
refl 4328
law 4340
subst 4337 4327 55 4339 4341
subst 4331 4332 176 4336 4342
addS 55 0
law 4344
subst 4326 4328 176 4343 4345
mulS 51 1
law 4347
subst 4323 4324 176 4346 4348
intro 4349
gen 4350
mp 4315 4321 4351
mp 57 4311 4352
intro 4353
* 5 51
= 4355 1
+ 3974 1
+ 3981 5
= 4358 1
= 4358 13
refl 4357
law 4361
subst 4360 3974 0 3986 4362
subst 4359 2 1 3954 4363
mulS 1 0
law 4365
subst 4356 4357 1 4364 4366
gen 4367
mp 54 4354 4368
intro 4369
* 0 176
= 4371 0
imp 49 4372
all 4373
* 0 0
= 4375 0
ind 49
mul0 0
law 4378
mp 4376 4377 4379
* 0 6
= 4381 1
+ 48 0
+ 4202 0
= 4384 1
add0 48
law 4386
subst 4385 48 0 622 4387
mulS 0 1
law 4389
subst 4382 4383 0 4388 4390
intro 4391
gen 4392
mp 4374 4380 4393
mp 50 4370 4394
intro 4395
= 113 25
imp 4397 2211
= 128 8
= 127 5
imp 4399 4400
all 4401
spec 40 17 622
spec 4402 5 4403
spec 4398 1 4404
= 135 1
= 3212 1
spec 14 5 2859
subst 4407 13 8 4408 622
subst 4406 42 8 4409 3255
mp 36 4405 4410
intro 4411
gen 4412
gen 4413
gen 4414
mp 47 4396 4415
intro 4416
+ 17 176
= 4418 3095
imp 4419 37
imp 38 4420
all 4421
= 2866 2864
imp 4423 104
ind 38
subst 3934 2864 1 2870 622
subst 2064 2866 1 4426 3118
intro 4427
mp 4424 4425 4428
= 3207 9
inj 25 8
law 4431
+ 112 6
= 4433 1
subst 4434 3095 9 4184 622
= 1 4433
addS 17 1
law 4437
refl 4418
law 4439
subst 4436 4418 3207 4438 4440
subst 3210 4418 9 4435 4441
mp 4430 4432 4442
mp 36 622 4443
intro 4444
intro 4445
gen 4446
mp 4422 4429 4447
gen 4448
gen 4449
mp 41 4417 4450
intro 4451
+ 112 18
= 4453 1
+ 4058 5
= 4455 1
+ 3742 1
+ 17 112
+ 4458 1
+ 17 113
= 4459 4460
spec 3720 17 3721
spec 4461 1 4462
= 4455 13
spec 3223 5 3224
refl 19
law 4466
subst 4464 18 3742 4465 4467
subst 4456 4457 31 4463 4468
= 1 4455
+ 4058 1
+ 112 25
= 4471 4472
= 3858 3763
all 4474
spec 23 17 622
spec 4475 5 4476
spec 4473 1 4477
subst 4470 19 20 4478 4467
subst 4454 19 31 4469 4479
gen 4480
gen 4481
gen 4482
mp 35 4452 4483
intro 4484
+ 17 13
+ 135 17
= 1 4487
spec 4475 1 4476
spec 3719 5 4489
refl 26
law 4491
subst 4488 26 4486 4490 4492
= 4453 113
refl 20
law 4495
subst 4494 8 13 3129 4496
subst 4454 4486 26 4493 4497
subst 4456 20 26 4498 4478
gen 4499
gen 4500
gen 4501
mp 30 4485 4502
intro 4503
+ 18 176
+ 17 3095
= 4505 4506
imp 21 4507
all 4508
+ 8 0
+ 5 2864
= 4510 4511
ind 21
+ 18 0
= 4514 1
= 18 25
= 1 2866
refl 2864
law 4518
subst 4517 2864 1 2870 4519
refl 8
law 4521
subst 4516 1 2864 4520 4522
add0 8
law 4524
subst 4515 8 4511 4523 4525
mp 4512 4513 4526
+ 4058 6
= 4528 1
s 19
s 4455
= 4531 1
s 20
s 4453
= 4534 1
+ 17 9
+ 112 4134
= 4537 113
= 1 3109
subst 4539 3095 9 4184 3176
refl 4536
law 4541
subst 4538 9 3095 4540 4542
= 1 4537
addS 17 8
law 4545
subst 4544 4536 4533 4546 4542
subst 4535 4536 4506 4543 4547
= 4531 176
refl 4530
law 4550
subst 4549 19 20 622 4551
subst 4532 4533 4506 4548 4552
addS 18 1
law 4554
subst 4529 4530 4506 4553 4555
intro 4556
gen 4557
mp 4509 4527 4558
gen 4559
gen 4560
mp 24 4504 4561
intro 4562
+ 176 5
= 3095 4564
imp 14 4565
all 4566
= 2864 2
ind 14
+ 0 5
= 1 4570
refl 2
law 4572
subst 4571 2 1 3954 4573
subst 3932 1 2 4574 2870
mp 4568 4569 4575
= 4134 1
s 13
+ 6 17
= 1 4579
spec 11 1 622
spec 10 5 4581
refl 4564
law 4583
subst 4580 4564 4578 4582 4584
= 4134 176
refl 9
law 4587
subst 4586 8 13 622 4588
subst 4577 4578 4564 4585 4589
subst 3110 9 4564 4590 4184
intro 4591
gen 4592
mp 4567 4576 4593
gen 4594
mp 16 4563 4595
intro 4596
+ 6 176
s 3095
= 4598 4599
imp 10 4600
all 4601
+ 176 0
= 4603 2865
ind 10
+ 6 0
= 4606 1
subst 3059 1 2864 4520 3084
add0 176
law 4609
subst 4607 176 2865 4608 4610
mp 4604 4605 4611
+ 159 6
= 4613 1
s 7
s 3111
= 4616 1
s 9
s 4134
= 4619 176
refl 4618
law 4621
subst 4620 9 3095 4540 4622
= 4616 176
refl 4615
law 4625
subst 4624 7 9 622 4626
subst 4617 4618 4599 4623 4627
addS 6 1
law 4629
subst 4614 4615 4599 4628 4630
intro 4631
gen 4632
mp 4602 4612 4633
gen 4634
mp 12 4597 4635
intro 4636
+ 0 176
= 4638 176
imp 3 4639
all 4640
+ 0 0
= 4642 0
ind 3
add0 0
law 4645
mp 4643 4644 4646
+ 0 6
= 4648 1
s 2
s 4570
= 4651 176
refl 4650
law 4653
subst 4652 2 1 622 4654
addS 0 1
law 4656
subst 4649 4650 176 4655 4657
intro 4658
gen 4659
mp 4641 4647 4660
mp 4 4637 4661"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) :=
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
