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
v n4
s 11
+ 12 3
v n3
= 13 14
imp 15 7
all 16
imp 17 7
v n1
* 1 19
s 20
= 4 21
imp 22 7
all 23
imp 24 7
v n2
* 3 21
+ 27 1
= 26 28
imp 29 7
all 30
imp 31 7
imp 32 7
imp 25 33
imp 34 7
s 26
+ 36 3
v n8
= 37 38
imp 39 7
all 40
imp 41 7
s 19
+ 43 3
* 36 14
s 45
= 44 46
imp 47 7
all 48
imp 49 7
* 3 46
+ 51 19
= 11 52
imp 53 7
all 54
imp 55 7
imp 56 7
imp 50 57
imp 58 7
v n9
* 19 60
s 61
+ 62 3
s 36
* 64 14
s 65
= 63 66
imp 67 7
all 68
imp 69 7
* 3 66
+ 71 61
= 11 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 70 77
imp 78 7
imp 59 79
imp 42 80
all 81
all 82
v n6
s 84
* 85 19
s 86
= 13 87
imp 88 7
all 89
imp 90 7
* 3 87
+ 92 11
= 26 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
imp 100 7
imp 83 101
imp 102 7
imp 103 7
imp 35 104
imp 105 7
imp 106 7
all 107
imp 108 7
imp 109 7
all 110
imp 111 7
v n7
= 37 113
imp 114 7
all 115
imp 116 7
imp 117 80
all 118
all 119
s 14
+ 121 3
s 5
* 123 19
s 124
= 122 125
imp 126 7
all 127
imp 128 7
* 3 125
+ 130 14
= 26 131
imp 132 7
all 133
imp 134 7
imp 135 7
imp 129 136
imp 137 7
imp 138 7
imp 120 139
imp 140 7
imp 141 7
imp 35 142
imp 143 7
imp 144 7
all 145
imp 146 7
imp 147 7
all 148
imp 149 7
= 37 19
imp 151 7
all 152
imp 153 7
imp 150 154
imp 112 155
imp 18 156
imp 10 157
all 158
all 159
all 160
all 161
all 162"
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
s 127
+ 216 1
= 217 112
imp 218 89
all 219
imp 220 89
+ 51 1
= 222 17
imp 223 89
all 224
imp 225 89
s 146
+ 227 1
= 228 148
imp 229 89
all 230
imp 231 89
imp 108 232
imp 226 233
imp 221 234
all 235
all 236
all 237
all 238
= 7 17
imp 240 89
all 241
imp 242 89
imp 200 243
all 244
all 245
v n5
s 247
= 217 248
imp 249 89
all 250
imp 251 89
* 216 5
+ 253 112
= 254 247
* 216 1
+ 256 17
= 257 247
imp 258 204
imp 255 259
imp 252 260
all 261
all 262
all 263
all 264
all 265
all 266
s 112
= 169 268
imp 269 89
all 270
imp 271 89
* 268 1
+ 273 17
= 274 127
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
= 7 268
imp 282 89
all 283
imp 284 89
+ 273 5
= 286 127
imp 287 89
all 288
imp 289 89
imp 290 89
imp 285 291
imp 292 89
imp 293 104
imp 281 294
all 295
all 296
all 297
all 298
* 168 112
s 300
= 7 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 5
= 127 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
* 301 1
+ 315 5
= 316 127
imp 317 89
all 318
imp 319 89
imp 320 89
imp 305 321
imp 322 89
imp 314 323
all 324
all 325
all 326
all 327
* 268 127
s 329
= 169 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 17
= 247 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
= 7 330
imp 344 89
all 345
imp 346 89
+ 335 5
= 247 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 347 353
imp 354 89
imp 355 104
imp 343 356
all 357
all 358
all 359
all 360
all 361
s 51
+ 363 1
* 51 5
s 365
= 364 366
imp 367 89
all 368
imp 369 89
* 1 366
+ 371 51
= 17 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
= 169 0
imp 380 89
all 381
imp 382 89
v n6
* 5 384
s 385
+ 386 1
s 168
* 388 112
s 389
= 387 390
imp 391 89
all 392
imp 393 89
* 1 390
+ 395 385
= 127 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 394 401
imp 402 89
imp 314 403
imp 383 404
all 405
all 406
+ 268 1
= 408 366
imp 409 89
all 410
imp 411 89
+ 371 112
= 17 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 420 89
imp 407 421
imp 422 89
imp 423 89
imp 379 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
= 1 51
imp 432 433
all 434
all 435
= 222 6
imp 437 89
all 438
imp 439 89
all 440
= 286 17
imp 442 89
all 443
imp 444 89
imp 445 89
imp 285 446
imp 447 89
imp 448 89
all 449
imp 450 89
all 451
all 452
imp 323 314
all 454
all 455
all 456
all 457
imp 314 89
all 459
imp 460 89
all 461
all 462
all 463
s 384
= 169 465
imp 466 89
all 467
imp 468 89
v n7
* 5 470
s 471
+ 472 1
= 473 390
imp 474 89
all 475
imp 476 89
+ 395 471
= 127 478
imp 479 89
all 480
imp 481 89
imp 482 89
imp 477 483
imp 484 89
imp 314 485
imp 469 486
all 487
all 488
s 216
* 490 5
s 491
= 408 492
imp 493 89
all 494
imp 495 89
* 1 492
+ 497 112
= 17 498
imp 499 89
all 500
imp 501 89
imp 502 89
imp 496 503
imp 504 89
imp 505 89
imp 489 506
imp 507 89
imp 508 89
imp 379 509
imp 510 89
imp 511 89
all 512
imp 513 89
imp 514 89
all 515
imp 516 89
= 169 470
imp 518 89
all 519
imp 520 89
v n8
* 5 522
s 523
+ 524 1
= 525 390
imp 526 89
all 527
imp 528 89
+ 395 523
= 127 530
imp 531 89
all 532
imp 533 89
imp 534 89
imp 529 535
imp 536 89
imp 314 537
imp 521 538
all 539
all 540
* 248 5
s 542
= 408 543
imp 544 89
all 545
imp 546 89
* 1 543
+ 548 112
= 17 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
imp 556 89
imp 541 557
imp 558 89
imp 559 89
imp 379 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
* 1 112
= 5 569
imp 570 89
imp 568 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 517 576
all 577
all 578
all 579
= 222 5
imp 581 89
all 582
imp 583 89
= 222 69
imp 585 89
all 586
imp 587 89
imp 584 588
imp 226 589
all 590
all 591
= 169 384
imp 593 89
all 594
imp 595 89
imp 596 486
all 597
all 598
s 253
= 408 600
imp 601 89
all 602
imp 603 89
* 1 600
+ 605 112
= 17 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 604 611
imp 612 89
imp 613 89
imp 599 614
imp 615 89
imp 616 89
imp 379 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 584
all 626
all 627
imp 584 628
all 629
= 25 69
imp 631 89
all 632
imp 633 89
imp 584 634
all 635
all 636
= 70 5
imp 638 89
all 639
imp 640 89
imp 192 108
imp 641 642
all 643
all 644
* 5 247
s 646
+ 647 1
= 648 390
imp 649 89
all 650
imp 651 89
+ 395 646
= 127 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 652 658
imp 659 89
imp 314 660
imp 383 661
all 662
all 663
imp 379 89
imp 664 665
imp 666 89
imp 667 89
imp 379 668
imp 669 89
imp 670 89
all 671
imp 672 89
imp 673 89
all 674
imp 675 89
all 676
* 112 1
= 678 17
imp 679 89
all 680
imp 681 89
= 678 69
imp 683 89
all 684
imp 685 89
imp 682 686
all 687
all 688
all 689
imp 173 108
all 691
all 692
= 8 112
imp 694 89
all 695
imp 696 89
= 59 17
imp 698 89
all 699
imp 700 89
imp 697 701
imp 584 702
all 703
imp 121 89
imp 704 705
imp 706 89
imp 707 89
imp 584 708
imp 709 89
imp 710 89
all 711
imp 712 89
all 713
all 714
imp 584 197
all 716
* 5 5
* 5 718
s 719
= 58 720
imp 721 89
all 722
imp 723 89
imp 584 724
all 725
* 112 17
* 727 59
* 148 70
= 728 729
all 730
all 731
all 732
all 733
= 222 127
imp 735 89
all 736
imp 737 89
= 8 127
imp 739 89
all 740
imp 741 89
= 59 247
imp 743 89
all 744
imp 745 89
imp 742 746
imp 584 747
all 748
= 25 112
imp 750 89
all 751
imp 752 89
* 168 247
s 754
* 755 5
* 268 247
s 757
* 758 1
s 759
= 756 760
imp 761 89
all 762
imp 763 89
imp 764 89
all 765
imp 766 89
imp 243 767
imp 753 768
imp 749 769
imp 738 770
all 771
all 772
all 773
all 774
s 70
* 5 776
+ 777 1
* 17 778
s 779
s 69
* 781 776
= 780 782
all 783
all 784
all 785
= 59 112
imp 787 89
all 788
imp 789 89
imp 204 790
imp 584 791
all 792
= 7 112
imp 794 89
all 795
imp 796 89
* 6 127
s 798
* 799 1
* 330 17
s 801
= 800 802
imp 803 89
all 804
imp 805 89
imp 797 806
all 807
imp 808 89
all 809
imp 810 89
imp 793 811
imp 226 812
all 813
all 814
s 273
+ 727 5
* 816 817
+ 17 818
* 1 817
+ 820 17
* 821 268
+ 822 5
= 819 823
all 824
all 825
all 826
all 827
* 330 1
= 829 5
imp 830 89
all 831
imp 832 89
+ 247 5
= 834 336
imp 835 89
all 836
imp 837 89
imp 838 89
imp 334 839
imp 840 89
imp 833 841
imp 343 842
all 843
all 844
all 845
all 846
all 847
= 222 112
imp 849 89
all 850
imp 851 89
= 59 127
imp 853 89
all 854
imp 855 89
imp 697 856
imp 584 857
all 858
= 5 336
imp 860 89
all 861
imp 862 89
imp 863 89
imp 334 864
imp 865 89
= 169 247
imp 867 89
all 868
imp 869 89
* 168 384
s 871
= 7 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 5
= 470 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
= 112 878
imp 886 89
all 887
imp 888 89
imp 889 89
imp 876 890
imp 891 89
imp 885 892
imp 870 893
all 894
all 895
imp 896 89
imp 866 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 697 902
imp 859 903
imp 852 904
all 905
all 906
all 907
all 908
imp 314 742
all 910
all 911
all 912
all 913
= 128 5
imp 915 89
all 916
imp 917 89
* 168 127
s 919
= 7 920
imp 921 89
all 922
imp 923 89
* 1 920
+ 925 5
= 112 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 924 931
imp 932 89
imp 885 933
imp 870 934
all 935
all 936
imp 937 89
all 938
imp 939 89
imp 918 940
imp 704 941
imp 584 942
all 943
all 944
all 945
all 946
* 168 470
s 948
= 7 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 5
= 522 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 314
imp 596 963
all 964
all 965
imp 966 89
imp 613 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
all 975
all 976
all 977
all 978
* 168 522
s 980
= 7 981
imp 982 89
all 983
imp 984 89
v n9
* 1 981
+ 987 5
= 986 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 985 993
imp 994 89
imp 995 885
imp 870 996
all 997
all 998
= 169 112
imp 1000 89
all 1001
imp 1002 89
= 247 926
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 924 1008
imp 1009 89
imp 1010 885
imp 1003 1011
imp 999 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
* 112 247
s 1021
+ 1022 1
= 1023 492
imp 1024 89
all 1025
imp 1026 89
+ 497 1021
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1027 1033
imp 1034 89
imp 1035 89
imp 489 1036
imp 1037 89
imp 1038 89
imp 379 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 625 1047
all 1048
all 1049
all 1050
imp 625 89
all 1052
imp 1053 89
all 1054
all 1055
= 217 543
imp 1057 89
all 1058
imp 1059 89
+ 548 127
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 541 1069
imp 1070 89
imp 1071 89
imp 379 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 568 104
imp 1080 1081
all 1082
all 1083
all 1084
all 1085
* 5 986
s 1087
+ 1088 1
= 1089 390
imp 1090 89
all 1091
imp 1092 89
+ 395 1087
= 127 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 314 1101
imp 596 1102
all 1103
all 1104
imp 1105 614
imp 1106 89
imp 1107 89
imp 379 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 522 384
= 169 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1102
all 1122
all 1123
* 247 112
s 1125
+ 1126 1
+ 384 127
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 379 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 625 1159
all 1160
all 1161
all 1162
= 169 522
imp 1164 89
all 1165
imp 1166 89
imp 1167 1102
all 1168
all 1169
* 465 5
s 1171
= 217 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 379 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 521 1102
all 1198
all 1199
imp 1200 557
imp 1201 89
imp 1202 89
imp 379 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 641
imp 1197 1212
imp 132 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 222 247
imp 1220 89
all 1221
imp 1222 89
imp 1211 108
imp 1197 1224
imp 132 1225
imp 1223 1226
all 1227
all 1228
all 1229
all 1230
all 1231
* 17 247
+ 1233 1
= 1234 5
imp 1235 89
all 1236
imp 1237 89
= 169 1233
imp 1239 89
all 1240
imp 1241 89
* 112 384
= 408 1243
imp 1244 89
all 1245
imp 1246 89
+ 1243 1
= 1248 5
imp 1249 89
all 1250
imp 1251 89
= 408 5
imp 1253 89
all 1254
imp 1255 89
imp 1252 1256
imp 1247 1257
= 217 17
imp 1259 89
all 1260
imp 1261 89
= 217 5
imp 1263 89
all 1264
imp 1265 89
imp 108 1266
imp 1262 1267
all 1268
* 5 127
hyp
spec 125 6 1271
spec 1269 1270 1272
spec 1258 1 1273
* 51 17
s 1275
+ 1276 1
= 1277 1233
imp 1278 89
all 1279
imp 1280 89
= 169 1276
imp 1282 89
all 1283
imp 1284 89
* 51 112
s 1286
= 408 1287
imp 1288 89
all 1289
imp 1290 89
+ 1287 1
= 1292 5
imp 1293 89
all 1294
imp 1295 89
imp 1296 1256
imp 1291 1297
spec 1269 366 1272
spec 1298 1270 1299
= 6 366
= 168 1
imp 1302 1256
spec 110 6 1271
spec 1303 366 1304
+ 51 5
= 1 1276
= 1276 1
+ 5 51
= 25 42
spec 15 5 1271
spec 1310 51 1311
+ 17 51
= 1 1313
= 1313 1
+ 5 0
s 1316
+ 17 0
s 1318
= 1319 193
add0 5
law 1321
refl 1317
law 1323
subst 1320 1316 5 1322 1324
addS 5 0
law 1326
subst 1315 1317 6 1325 1327
refl 1309
law 1329
subst 1314 1309 6 1328 1330
= 1276 193
spec 56 5 1271
refl 366
law 1334
subst 1332 365 5 1333 1335
subst 1308 6 1309 1331 1336
subst 1308 1309 1306 1312 1337
subst 1307 366 1306 1338 1335
subst 1302 1309 1306 1312 1331
subst 1302 1306 366 1339 1340
mp 1301 1305 1341
mp 1285 1300 1342
* 247 17
+ 1344 1
= 1345 1233
imp 1346 89
all 1347
imp 1348 89
= 1277 1344
imp 1350 89
all 1351
imp 1352 89
* 384 112
= 1292 1354
imp 1355 89
all 1356
imp 1357 89
+ 1354 1
= 1359 5
imp 1360 89
all 1361
imp 1362 89
imp 1363 1296
imp 1358 1364
* 51 127
s 1366
+ 1367 1
= 1368 17
imp 1369 89
all 1370
imp 1371 89
= 1368 5
imp 1373 89
all 1374
imp 1375 89
imp 108 1376
imp 1372 1377
all 1378
* 127 5
spec 125 366 1271
spec 1379 1380 1381
spec 1365 1270 1382
= 25 17
imp 1384 89
all 1385
imp 1386 89
= 364 247
imp 1388 89
all 1389
imp 1390 89
= 364 384
imp 1392 89
all 1393
imp 1394 89
* 384 5
= 1292 1396
imp 1397 89
all 1398
imp 1399 89
imp 121 1400
imp 852 1401
imp 1395 1402
= 364 470
imp 1404 89
all 1405
imp 1406 89
* 470 5
= 1277 1408
imp 1409 89
all 1410
imp 1411 89
imp 108 1412
imp 226 1413
imp 1407 1414
all 1415
= 364 112
imp 1417 89
all 1418
imp 1419 89
= 1277 148
imp 1421 89
all 1422
imp 1423 89
imp 108 1424
imp 226 1425
imp 1420 1426
all 1427
all 1428
spec 238 51 1271
spec 1429 127 1430
spec 1416 5 1431
spec 1403 5 1432
mp 1391 1433 1271
= 169 986
imp 1435 89
all 1436
imp 1437 89
v n10
* 5 1439
s 1440
+ 1441 1
= 1442 390
imp 1443 89
all 1444
imp 1445 89
+ 395 1440
= 127 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1446 1452
imp 1453 89
imp 314 1454
imp 1438 1455
all 1456
all 1457
s 470
* 1459 5
s 1460
= 408 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 112
= 17 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
imp 1474 89
imp 1458 1475
imp 1476 89
imp 1477 89
imp 379 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 584
v n11
* 5 1488
s 1489
+ 1490 1
= 1491 390
imp 1492 89
all 1493
imp 1494 89
+ 395 1489
= 127 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 314 1503
imp 596 1504
all 1505
all 1506
imp 1507 614
imp 1508 89
imp 1509 89
imp 379 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 584
all 1519
spec 629 127 1271
= 222 363
imp 1522 89
all 1523
imp 1524 89
= 364 5
imp 1526 89
all 1527
imp 1528 89
imp 1529 584
imp 1525 1530
imp 108 584
imp 226 1532
all 1533
spec 125 51 1271
spec 1534 363 1535
spec 1531 127 1536
spec 102 51 1271
mp 1525 1537 1538
mp 1391 1539 1271
mp 1223 1521 1540
spec 1520 112 1541
spec 1487 5 1542
mp 1197 1543 1271
mp 226 1434 1544
spec 92 5 1271
mp 1387 1545 1546
mp 1353 1383 1547
= 1380 1270
= 1344 1
imp 1550 1363
spec 110 1380 1271
spec 1551 1270 1552
* 247 1
* 1 247
= 1554 1555
spec 66 127 1271
spec 1556 5 1557
mp 1549 1553 1558
mp 1349 1548 1559
mp 1281 1343 1560
mp 1242 1274 1561
s 522
= 169 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 1102
all 1568
all 1569
* 127 470
s 1571
+ 1572 1
s 465
* 1574 5
s 1575
= 1573 1576
imp 1577 89
all 1578
imp 1579 89
* 1 1576
+ 1581 1571
= 17 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1580 1587
imp 1588 89
imp 1589 89
imp 1570 1590
imp 1591 89
imp 1592 89
imp 379 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
= 222 384
imp 1602 89
all 1603
imp 1604 89
+ 248 1
= 1606 127
imp 1607 89
all 1608
imp 1609 89
s 986
= 169 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 1455
all 1616
all 1617
* 247 522
s 1619
+ 1620 1
s 1459
* 1622 5
s 1623
= 1621 1624
imp 1625 89
all 1626
imp 1627 89
* 1 1624
+ 1629 1619
= 17 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1628 1635
imp 1636 89
imp 1637 89
imp 1618 1638
imp 1639 89
imp 1640 89
imp 379 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1167 1455
all 1650
all 1651
= 408 1172
imp 1653 89
all 1654
imp 1655 89
+ 1177 112
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 1652 1665
imp 1666 89
imp 1667 89
imp 379 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 1252
imp 1649 1677
imp 1610 1678
imp 1605 1679
= 222 470
imp 1681 89
all 1682
imp 1683 89
+ 465 1
= 1685 247
imp 1686 89
all 1687
imp 1688 89
s 1439
= 169 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 1504
all 1695
all 1696
s 1563
* 1698 5
s 1699
= 217 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 127
= 17 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
imp 1713 89
imp 1697 1714
imp 1715 89
imp 1716 89
imp 379 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1438 1504
all 1726
all 1727
imp 1728 1475
imp 1729 89
imp 1730 89
imp 379 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 108
imp 1725 1740
imp 1689 1741
imp 1684 1742
all 1743
= 222 522
imp 1745 89
all 1746
imp 1747 89
+ 1459 1
= 1749 112
imp 1750 89
all 1751
imp 1752 89
s 1488
= 169 1754
imp 1755 89
all 1756
imp 1757 89
v n12
* 5 1759
s 1760
+ 1761 1
= 1762 390
imp 1763 89
all 1764
imp 1765 89
+ 395 1760
= 127 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
imp 314 1774
imp 1758 1775
all 1776
all 1777
s 1611
* 1779 5
s 1780
= 217 1781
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
imp 379 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 521 1775
all 1807
all 1808
imp 1809 557
imp 1810 89
imp 1811 89
imp 379 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 108
imp 1806 1821
imp 1753 1822
imp 1748 1823
all 1824
all 1825
= 222 986
imp 1827 89
all 1828
imp 1829 89
v n13
* 5 1831
s 1832
+ 1833 1
= 1834 390
imp 1835 89
all 1836
imp 1837 89
+ 395 1832
= 127 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 314 1846
imp 1167 1847
all 1848
all 1849
imp 1850 1186
imp 1851 89
imp 1852 89
imp 379 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 521 1847
all 1862
all 1863
imp 1864 557
imp 1865 89
imp 1866 89
imp 379 1867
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
spec 1231 127 1271
spec 1882 268 1883
spec 1826 17 1884
spec 1744 1270 1885
spec 1680 1 1886
mp 1223 1887 1540
mp 221 1888 1271
* 112 522
s 1890
+ 1891 1
= 1892 1624
imp 1893 89
all 1894
imp 1895 89
+ 1629 1890
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
imp 1904 89
imp 1618 1905
imp 1906 89
imp 1907 89
imp 379 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1486 1916
imp 469 1504
all 1918
all 1919
* 112 986
s 1921
+ 1922 1
= 1923 492
imp 1924 89
all 1925
imp 1926 89
+ 497 1921
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 1935 89
imp 1920 1936
imp 1937 89
imp 1938 89
imp 379 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1518 1947
all 1948
spec 1050 127 1271
spec 1949 112 1950
spec 1917 5 1951
mp 1197 1952 1271
mp 1601 1889 1953
mp 1211 1954 1271
mp 1238 1562 1955
intro 1956
intro 1957
intro 1958
intro 1959
gen 1960
gen 1961
gen 1962
gen 1963
gen 1964
intro 1965
= 678 5
imp 1967 89
all 1968
imp 1969 89
imp 192 121
imp 1970 1971
spec 644 5 1271
spec 1972 1 1973
+ 247 1
= 1975 127
imp 1976 89
all 1977
imp 1978 89
= 1606 1461
imp 1980 89
all 1981
imp 1982 89
+ 1466 247
= 17 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
imp 1991 89
imp 1458 1992
imp 1993 89
imp 1994 89
imp 379 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 1676 1970
imp 2003 2004
imp 1979 2005
+ 384 1
= 2007 247
imp 2008 89
all 2009
imp 2010 89
= 169 1439
imp 2012 89
all 2013
imp 2014 89
imp 2015 1504
all 2016
all 2017
* 1563 5
s 2019
= 217 2020
imp 2021 89
all 2022
imp 2023 89
* 1 2020
+ 2025 127
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2024 2031
imp 2032 89
imp 2033 89
imp 2018 2034
imp 2035 89
imp 2036 89
imp 379 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 1739 641
imp 2045 2046
imp 2011 2047
all 2048
+ 470 1
= 2050 112
imp 2051 89
all 2052
imp 2053 89
= 169 1488
imp 2055 89
all 2056
imp 2057 89
imp 2058 1775
all 2059
all 2060
* 1611 5
s 2062
= 217 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 127
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
imp 2061 2077
imp 2078 89
imp 2079 89
imp 379 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 1820 641
imp 2088 2089
imp 2054 2090
all 2091
all 2092
imp 1875 641
imp 1861 2094
imp 132 2095
all 2096
all 2097
all 2098
spec 1218 127 1271
spec 2099 112 2100
spec 2093 17 2101
spec 2049 5 2102
spec 2006 1 2103
mp 132 2104 1271
mp 1197 2105 1271
mp 1211 2106 1271
mp 641 1974 2107
= 0 1
imp 2109 89
imp 584 2110
spec 189 0 1271
spec 2111 1 2112
imp 1676 584
mp 1223 1521 1271
spec 1520 17 2115
spec 2114 1 2116
mp 1211 2117 1271
mp 584 2113 2118
= 1 5
refl 1
law 2121
subst 2120 1 0 1271 2122
mp 2109 2119 2123
intro 2124
mp 192 2108 2125
intro 2126
intro 2127
intro 2128
intro 2129
gen 2130
gen 2131
gen 2132
gen 2133
gen 2134
mp 1232 1966 2135
intro 2136
imp 1518 89
all 2138
imp 596 1775
all 2140
all 2141
imp 2142 614
imp 2143 89
imp 2144 89
imp 379 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
spec 1055 247 1271
spec 2156 1 2157
* 127 1
= 2159 112
imp 2160 89
all 2161
imp 2162 89
= 1554 5
imp 2164 89
all 2165
imp 2166 89
imp 1728 1992
imp 2168 89
imp 2169 89
imp 379 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
s 1354
+ 2179 1
= 2180 1461
imp 2181 89
all 2182
imp 2183 89
+ 1466 1354
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 89
imp 1728 2193
imp 2194 89
imp 2195 89
imp 379 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2015 1775
all 2205
all 2206
* 470 127
s 2208
+ 2209 1
= 2210 2020
imp 2211 89
all 2212
imp 2213 89
+ 2025 2208
= 17 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2221 89
imp 2222 89
imp 2207 2223
imp 2224 89
imp 2225 89
imp 379 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
= 408 2020
imp 2235 89
all 2236
imp 2237 89
+ 2025 112
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2238 2244
imp 2245 89
imp 2246 89
imp 2207 2247
imp 2248 89
imp 2249 89
imp 379 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
= 1380 1
imp 2258 2259
imp 2234 2260
imp 2058 1847
all 2262
all 2263
imp 2264 2077
imp 2265 89
imp 2266 89
imp 379 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
= 408 2063
imp 2276 89
all 2277
imp 2278 89
+ 2068 112
= 17 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
imp 2287 89
imp 2264 2288
imp 2289 89
imp 2290 89
imp 379 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 104
imp 2275 2300
all 2301
v n14
* 5 2303
s 2304
+ 2305 1
= 2306 390
imp 2307 89
all 2308
imp 2309 89
+ 395 2304
= 127 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2310 2316
imp 2317 89
imp 314 2318
imp 521 2319
all 2320
all 2321
imp 2322 1069
imp 2323 89
imp 2324 89
imp 379 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2322 557
imp 2334 89
imp 2335 89
imp 379 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 104
imp 2333 2345
all 2346
all 2347
spec 1085 384 1271
spec 2348 127 2349
spec 2302 678 2350
spec 2261 17 2351
imp 870 1775
all 2353
all 2354
* 268 5
s 2356
= 2210 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 2208
= 17 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
imp 2370 89
imp 2355 2371
imp 2372 89
imp 2373 89
imp 379 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
+ 1488 470
= 169 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 1775
all 2388
all 2389
* 470 112
s 2391
+ 2392 1
+ 986 247
s 2394
* 2395 5
s 2396
= 2393 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 2391
= 17 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
imp 2410 89
imp 2390 2411
imp 2412 89
imp 2413 89
imp 379 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 1820 2422
imp 596 1847
all 2424
all 2425
imp 2426 614
imp 2427 89
imp 2428 89
imp 379 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
+ 1759 384
= 169 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 1847
all 2443
all 2444
* 522 112
s 2446
+ 2447 1
+ 1439 127
s 2449
* 2450 5
s 2451
= 2448 2452
imp 2453 89
all 2454
imp 2455 89
* 1 2452
+ 2457 2446
= 17 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2456 2463
imp 2464 89
imp 2465 89
imp 2445 2466
imp 2467 89
imp 2468 89
imp 379 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2437 2477
all 2478
= 1685 2020
imp 2480 89
all 2481
imp 2482 89
+ 2025 384
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2483 2489
imp 2490 89
imp 2491 89
imp 2018 2492
imp 2493 89
imp 2494 89
imp 379 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2061 2288
imp 2504 89
imp 2505 89
imp 379 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 596 2319
all 2515
all 2516
imp 2517 614
imp 2518 89
imp 2519 89
imp 379 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
+ 1831 384
= 169 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 2319
all 2534
all 2535
+ 1488 127
s 2537
* 2538 5
s 2539
= 1127 2540
imp 2541 89
all 2542
imp 2543 89
* 1 2540
+ 2545 1125
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2544 2551
imp 2552 89
imp 2553 89
imp 2536 2554
imp 2555 89
imp 2556 89
imp 379 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2528 2565
all 2566
all 2567
imp 2514 2568
v n15
* 5 2570
s 2571
+ 2572 1
= 2573 390
imp 2574 89
all 2575
imp 2576 89
+ 395 2571
= 127 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 314 2585
imp 596 2586
all 2587
all 2588
imp 2589 614
imp 2590 89
imp 2591 89
imp 379 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 1121 2586
all 2601
all 2602
imp 2603 1145
imp 2604 89
imp 2605 89
imp 379 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2600 2614
all 2615
all 2616
imp 2437 2617
all 2618
spec 1162 384 1271
spec 2619 247 2620
spec 2569 112 2621
mp 2503 2622 1271
spec 2479 5 2623
spec 2423 1 2624
mp 1518 2625 1271
subst 2382 834 127 1271 2626
mp 2204 2352 2627
mp 2178 2628 1271
= 678 678
= 2159 1380
imp 2631 89
spec 2632 1 1271
refl 678
law 2634
mp 2630 2633 2635
intro 2636
subst 2167 678 17 2629 2637
mp 2163 1271 2638
intro 2639
gen 2640
mp 2139 2158 2641
intro 2642
dne 2643
mp 682 1271 2644
intro 2645
gen 2646
mp 131 1271 2647
intro 2648
dne 2649
intro 2650
intro 2651
intro 2652
gen 2653
gen 2654
gen 2655
gen 2656
gen 2657
mp 1219 2137 2658
intro 2659
imp 469 1102
all 2661
all 2662
imp 2663 506
imp 2664 89
imp 2665 89
imp 379 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
+ 522 465
= 169 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 1102
all 2680
all 2681
+ 384 216
s 2683
* 2684 5
s 2685
= 1127 2686
imp 2687 89
all 2688
imp 2689 89
* 1 2686
+ 2691 1125
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2690 2697
imp 2698 89
imp 2699 89
imp 2682 2700
imp 2701 89
imp 2702 89
imp 379 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2674 2711
all 2712
imp 1158 2713
all 2714
imp 383 538
all 2716
all 2717
imp 2718 421
imp 2719 89
imp 2720 89
imp 379 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
+ 470 0
= 169 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 538
all 2735
all 2736
* 127 112
s 2738
+ 2739 1
+ 247 0
s 2741
* 2742 5
s 2743
= 2740 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 2738
= 17 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
imp 2757 89
imp 2737 2758
imp 2759 89
imp 2760 89
imp 379 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2729 2769
all 2770
ind 1158
+ 522 0
= 169 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 1102
all 2778
all 2779
+ 384 0
s 2781
* 2782 5
s 2783
= 408 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 112
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 2797 89
imp 2780 2798
imp 2799 89
imp 2800 89
imp 379 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
= 1 69
= 70 17
imp 383 1102
all 2812
all 2813
imp 2814 421
imp 2815 89
imp 2816 89
imp 379 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 433
spec 435 112 1271
spec 2826 1 2827
mp 2729 2828 1271
subst 2120 1 51 2829 2122
spec 53 5 1271
subst 2811 51 1 2830 2831
refl 59
law 2833
subst 2810 59 5 2832 2834
imp 870 1102
all 2836
all 2837
= 1606 2357
imp 2839 89
all 2840
imp 2841 89
+ 2362 247
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
imp 2850 89
imp 2838 2851
imp 2852 89
imp 2853 89
imp 379 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
+ 112 0
= 1 2863
add0 17
law 2865
refl 1318
law 2867
subst 2864 1318 17 2866 2868
subst 2862 17 1318 2869 1271
subst 2809 5 59 2835 2870
intro 2871
gen 2872
mp 2771 2772 2873
imp 521 1455
all 2875
all 2876
imp 2877 557
imp 2878 89
imp 2879 89
imp 379 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
= 5 1555
imp 2889 89
imp 2888 2890
imp 2891 89
imp 2892 89
all 2893
= 169 1459
imp 2895 89
all 2896
imp 2897 89
imp 2898 1455
all 2899
all 2900
s 248
* 2902 5
s 2903
= 408 2904
imp 2905 89
all 2906
imp 2907 89
* 1 2904
+ 2909 112
= 17 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
imp 2917 89
imp 2901 2918
imp 2919 89
imp 2920 89
imp 379 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 1167 1504
all 2930
all 2931
imp 2932 1665
imp 2933 89
imp 2934 89
imp 379 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
* 1 384
= 5 2944
imp 2945 89
imp 2943 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2929 2951
imp 1920 506
imp 2953 89
imp 2954 89
imp 379 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
* 1 470
= 5 2964
imp 2965 89
imp 1820 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2963 2971
all 2972
spec 579 127 1271
spec 2973 5 2974
spec 2952 1 2975
mp 2674 2976 1271
+ 986 1459
= 169 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 1455
all 2983
all 2984
* 384 127
s 2986
+ 2987 1
+ 470 248
s 2989
* 2990 5
s 2991
= 2988 2992
imp 2993 89
all 2994
imp 2995 89
* 1 2992
+ 2997 2986
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2996 3003
imp 3004 89
imp 3005 89
imp 2985 3006
imp 3007 89
imp 3008 89
imp 379 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
+ 1439 1563
= 169 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 1504
all 3023
all 3024
s 2675
* 3026 5
s 3027
= 408 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 112
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
imp 3041 89
imp 3025 3042
imp 3043 89
imp 3044 89
imp 379 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
* 678 247
* 1380 384
= 3055 1
* 112 1555
* 127 385
= 3058 2159
= 1 17
refl 5
law 3061
subst 3060 5 1555 1271 3062
refl 3057
law 3064
subst 3059 1555 5 3063 3065
* 1 1021
= 1 3058
= 3058 1
* 569 247
* 1270 1
* 5 2159
= 3071 3072
spec 86 1 1271
spec 85 112 3074
spec 3073 247 3075
= 3055 2944
* 1 127
= 2159 3078
spec 66 112 1271
spec 3079 1 3080
refl 3054
law 3082
subst 3077 678 569 3081 3083
= 1 3055
* 1380 1
* 127 59
= 3086 3087
* 247 5
* 3089 1
* 247 59
= 3090 3091
all 3092
spec 86 112 1271
spec 3093 1 3094
spec 3088 247 3095
subst 3085 3054 3057 3096 3083
subst 3069 3054 3070 3084 3097
subst 3069 3070 3067 3076 3098
subst 3068 3057 3067 3099 3065
subst 3056 3070 3067 3076 3084
subst 3056 3067 3057 3100 3101
subst 3056 3057 148 3066 3102
imp 870 1504
all 3104
all 3105
* 2208 986
s 3107
+ 3108 1
= 3109 2357
imp 3110 89
all 3111
imp 3112 89
+ 2362 3107
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3113 3119
imp 3120 89
imp 3121 89
imp 3106 3122
imp 3123 89
imp 3124 89
imp 379 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
s 133
+ 127 168
+ 247 112
s 3136
= 3137 1
+ 17 127
+ 51 3139
+ 247 268
= 1 3141
= 3141 1
+ 51 17
+ 127 3144
+ 51 112
+ 247 3146
= 3147 1
+ 51 133
+ 51 3136
= 3150 222
+ 1 247
= 1975 3152
spec 15 127 1271
spec 3153 17 3154
refl 3149
law 3156
subst 3151 133 3139 3155 3157
+ 247 222
+ 51 1975
= 3159 3160
+ 384 8
+ 5 2007
= 3162 3163
all 3164
spec 34 127 1271
spec 3165 51 3166
spec 3161 17 3167
subst 3148 3149 3140 3158 3168
= 3141 1975
= 268 1
+ 1 112
= 113 3172
spec 15 17 1271
spec 3173 51 3174
+ 112 51
= 1 3176
= 3176 1
s 2863
= 3179 193
refl 1319
law 3181
subst 3180 1318 17 2866 3182
addS 17 0
law 3184
subst 3178 1319 168 3183 3185
refl 1313
law 3187
subst 3177 1313 168 3186 3188
subst 3171 1313 3144 3175 3189
refl 3135
law 3191
subst 3170 168 3144 3190 3192
subst 3143 3145 3140 3169 3193
subst 3142 3135 3140 3194 3192
+ 3139 51
+ 112 247
+ 3197 51
= 3198 1
+ 51 127
+ 17 3200
+ 112 222
+ 51 113
= 3202 3203
+ 127 8
+ 5 128
= 3205 3206
all 3207
spec 34 17 1271
spec 3208 51 3209
spec 3204 127 3210
+ 127 51
+ 17 3212
+ 247 51
+ 112 3214
= 3215 113
spec 3153 51 3154
refl 3213
law 3218
subst 3216 3212 3200 3217 3219
+ 3197 1
+ 112 1975
= 3221 3222
+ 127 5
+ 3224 1
= 3225 3205
all 3226
spec 23 17 1271
spec 3227 127 3228
spec 3223 51 3229
subst 3199 3213 3201 3220 3230
subst 3199 3201 3140 3211 3231
s 3139
= 1 3198
+ 3139 0
s 3235
+ 3197 0
s 3237
= 3238 193
add0 3139
law 3240
refl 3236
law 3242
subst 3239 3235 3139 3241 3243
addS 3139 0
law 3245
subst 3199 3236 3233 3244 3246
refl 3196
law 3248
subst 3234 3196 3233 3247 3249
= 3137 193
refl 3134
law 3252
subst 3251 133 3139 3155 3253
subst 3138 3233 3196 3250 3254
subst 3138 3196 3140 3232 3255
subst 3138 3140 3135 3195 3256
+ 986 470
= 169 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 1455
all 3263
all 3264
+ 470 247
s 3266
* 3267 5
s 3268
= 2180 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 1354
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3265 3283
imp 3284 89
imp 3285 89
imp 379 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
+ 1439 522
= 169 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 1504
all 3300
all 3301
s 1117
* 3303 5
s 3304
= 408 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 112
= 17 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
imp 3318 89
imp 3302 3319
imp 3320 89
imp 3321 89
imp 379 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
s 3295
= 169 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 1504
all 3336
all 3337
s 3303
* 3339 5
s 3340
= 1923 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 1921
= 17 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
imp 3354 89
imp 3338 3355
imp 3356 89
imp 3357 89
imp 379 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3330 3366
imp 469 1775
all 3368
all 3369
* 112 1439
s 3371
+ 3372 1
= 3373 492
imp 3374 89
all 3375
imp 3376 89
+ 497 3371
= 17 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
imp 3385 89
imp 3370 3386
imp 3387 89
imp 3388 89
imp 379 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 2153 3397
all 3398
spec 1050 247 1271
spec 3399 133 3400
spec 3367 678 3401
= 2393 3305
imp 3403 89
all 3404
imp 3405 89
+ 3310 2391
= 17 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 3414 89
imp 3302 3415
imp 3416 89
imp 3417 89
imp 379 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 2943 3426
spec 3427 1 1271
mp 2888 3428 1271
mp 3294 3402 3429
subst 3133 3134 3135 3257 3430
subst 3053 3054 148 3103 3431
intro 3432
mp 2889 1271 1271
intro 3434
intro 3435
mp 2891 1271 3436
intro 3437
dne 3438
mp 2889 3433 3439
intro 3440
mp 2888 1271 1271
intro 3442
intro 3443
mp 2891 1271 3444
intro 3445
dne 3446
mp 2888 3441 3447
intro 3448
mp 2892 3449 1271
mp 3017 1271 3450
intro 3451
gen 3452
mp 2894 2977 3453
intro 3454
dne 3455
intro 3456
gen 3457
intro 3458
gen 3459
mp 2715 2874 3460
intro 3461
gen 3462
gen 3463
gen 3464
mp 1163 2660 3465
intro 3466
imp 2898 538
all 3468
all 3469
= 217 2904
imp 3471 89
all 3472
imp 3473 89
+ 2909 127
= 17 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3474 3480
imp 3481 89
imp 3482 89
imp 3470 3483
imp 3484 89
imp 3485 89
imp 379 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3470 2918
imp 3495 89
imp 3496 89
imp 379 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 104
imp 3494 3506
all 3507
all 3508
imp 1084 3509
all 3510
imp 383 486
all 3512
all 3513
= 217 366
imp 3515 89
all 3516
imp 3517 89
+ 371 127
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
imp 379 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3514 421
imp 3539 89
imp 3540 89
imp 379 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 104
imp 3538 3550
all 3551
all 3552
ind 1084
= 17 1
imp 2729 433
spec 435 17 1271
spec 3556 1 3557
mp 3549 3558 1271
subst 2120 1 51 3559 2122
spec 3556 5 3557
mp 3538 3561 1271
subst 3555 51 1 3560 3562
intro 3563
intro 3564
gen 3565
gen 3566
mp 3553 3554 3567
imp 1170 1665
imp 3569 89
imp 3570 89
imp 379 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
= 17 3078
imp 3580 89
imp 3579 3581
imp 3582 89
imp 3583 89
all 3584
= 408 1576
imp 3586 89
all 3587
imp 3588 89
+ 1581 112
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 3597 89
imp 1570 3598
imp 3599 89
imp 3600 89
imp 379 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 1486 2890
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3609 3614
imp 469 1455
all 3616
all 3617
imp 3618 506
imp 3619 89
imp 3620 89
imp 379 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 521 1504
all 3630
all 3631
imp 3632 557
imp 3633 89
imp 3634 89
imp 379 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 2946
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3629 3648
all 3649
spec 579 112 1271
spec 3650 17 3651
spec 3615 5 3652
mp 3494 3653 1271
= 17 1555
imp 3655 89
imp 1486 3656
imp 3657 89
imp 3658 89
all 3659
= 217 1576
imp 3661 89
all 3662
imp 3663 89
+ 1581 127
= 17 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3671 89
imp 3672 89
imp 1570 3673
imp 3674 89
imp 3675 89
imp 379 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
= 408 1624
imp 3685 89
all 3686
imp 3687 89
+ 1629 112
= 17 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 3696 89
imp 1618 3697
imp 3698 89
imp 3699 89
imp 379 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 2018 2247
imp 3709 89
imp 3710 89
imp 379 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 2946
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3708 3724
spec 2973 112 2974
spec 3725 5 3726
mp 3684 3727 1271
= 112 17
= 127 1
* 17 384
= 3731 1
= 1 112
mp 3655 1271 1271
intro 3734
intro 3735
mp 3657 1271 3736
intro 3737
dne 3738
refl 17
law 3740
subst 3733 17 1555 3739 3741
= 3731 2944
= 217 1461
imp 3744 89
all 3745
imp 3746 89
+ 1466 127
= 17 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3747 3753
imp 3754 89
imp 3755 89
imp 1458 3756
imp 3757 89
imp 3758 89
imp 379 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
= 1606 2020
imp 3768 89
all 3769
imp 3770 89
+ 2025 247
= 17 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3771 3777
imp 3778 89
imp 3779 89
imp 2018 3780
imp 3781 89
imp 3782 89
imp 379 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3719 3555
imp 3791 3792
imp 2514 104
imp 2088 3794
all 3795
spec 3796 5 1271
spec 3793 1 3797
= 112 646
imp 3799 89
imp 3767 3800
mp 3767 1271 1271
intro 3802
intro 3803
mp 3801 1271 3804
intro 3805
dne 3806
mp 3767 3798 3807
mp 1486 1271 1271
intro 3809
intro 3810
mp 3657 1271 3811
intro 3812
dne 3813
mp 1486 3808 3814
refl 646
law 3816
subst 3743 5 1 3815 3817
subst 3732 1555 17 3742 3818
mp 3799 1271 1271
intro 3820
intro 3821
mp 3801 1271 3822
intro 3823
dne 3824
subst 3730 646 17 3819 3825
mp 3729 1271 3826
intro 3827
gen 3828
mp 3660 3728 3829
intro 3830
dne 3831
mp 37 1271 3832
intro 3833
gen 3834
mp 3585 3654 3835
intro 3836
dne 3837
intro 3838
intro 3839
gen 3840
gen 3841
intro 3842
gen 3843
mp 3511 3568 3844
gen 3845
mp 1086 3467 3846
intro 3847
imp 517 89
all 3849
imp 3850 89
imp 1054 3851
all 3852
imp 432 89
all 3854
imp 3855 89
ind 1054
spec 3854 51 1271
spec 676 1 1271
mp 676 3858 3859
intro 3860
mp 3856 3857 3861
imp 3505 89
all 3863
imp 3864 89
* 1 17
spec 3863 3866 1271
s 1243
+ 3868 1
= 3869 2904
imp 3870 89
all 3871
imp 3872 89
+ 2909 1243
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3873 3879
imp 3880 89
imp 3881 89
imp 3470 3882
imp 3883 89
imp 3884 89
imp 379 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 568 3893
* 112 470
s 3895
+ 3896 1
= 3897 492
imp 3898 89
all 3899
imp 3900 89
+ 497 3895
= 17 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3901 3907
imp 3908 89
imp 3909 89
imp 2663 3910
imp 3911 89
imp 3912 89
imp 379 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 1116 3921
all 3922
spec 1050 17 1271
spec 3923 5 3924
spec 3894 1 3925
mp 625 3926 1271
mp 1047 3867 3927
intro 3928
mp 3865 1271 3929
intro 3930
gen 3931
mp 1053 1271 3932
intro 3933
dne 3934
intro 3935
gen 3936
mp 3853 3862 3937
gen 3938
mp 1056 3848 3939
intro 3940
* 127 384
s 3942
+ 3943 1
= 3944 2904
imp 3945 89
all 3946
imp 3947 89
+ 2909 3942
= 17 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3948 3954
imp 3955 89
imp 3956 89
imp 3470 3957
imp 3958 89
imp 3959 89
imp 379 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
* 247 470
s 3969
+ 3970 1
= 3971 1576
imp 3972 89
all 3973
imp 3974 89
+ 1581 3969
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3975 3981
imp 3982 89
imp 3983 89
imp 1570 3984
imp 3985 89
imp 3986 89
imp 379 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
= 7 755
imp 3996 89
all 3997
imp 3998 89
* 1 755
+ 4000 5
= 384 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 3999 4006
imp 4007 89
imp 4008 314
imp 1567 4009
all 4010
all 4011
imp 4012 89
imp 3983 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 885 314
imp 1615 4021
all 4022
all 4023
imp 4024 89
imp 3696 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
* 17 127
= 986 955
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 953 4039
imp 4040 89
imp 4041 314
imp 596 4042
all 4043
all 4044
imp 4045 89
imp 613 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
all 4054
all 4055
spec 978 5 1271
spec 4056 1 4057
spec 976 268 4058
spec 4033 4034 4059
* 384 522
s 4061
+ 4062 1
= 4063 1624
imp 4064 89
all 4065
imp 4066 89
+ 1629 4061
= 17 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4067 4073
imp 4074 89
imp 4075 89
imp 1618 4076
imp 4077 89
imp 4078 89
imp 379 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
* 470 986
s 4088
+ 4089 1
= 4090 1700
imp 4091 89
all 4092
imp 4093 89
+ 1705 4088
= 17 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4094 4100
imp 4101 89
imp 4102 89
imp 1697 4103
imp 4104 89
imp 4105 89
imp 379 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
= 112 372
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 370 4119
imp 4120 89
= 247 307
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 305 4126
imp 4127 89
= 247 1447
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 1446 4133
imp 4134 89
imp 4128 4135
imp 1615 4136
all 4137
all 4138
= 112 4068
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4067 4144
imp 4145 89
imp 4146 89
imp 4139 4147
imp 4148 89
imp 4149 89
imp 4121 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
spec 4112 5 1271
spec 4153 1 1271
= 364 1287
imp 4158 89
all 4159
imp 4160 89
* 1 1287
+ 4162 51
= 127 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
= 222 465
imp 4171 89
all 4172
imp 4173 89
= 222 1459
imp 4175 89
all 4176
imp 4177 89
= 7 1367
imp 4179 89
all 4180
imp 4181 89
* 1 1367
+ 4183 5
= 247 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4182 4189
imp 4190 89
= 7 1276
imp 4192 89
all 4193
imp 4194 89
* 1 1276
+ 4196 5
= 112 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4195 4202
imp 4203 89
imp 4191 4204
imp 4178 4205
spec 4011 0 1271
spec 4206 51 4207
spec 440 247 1271
mp 4174 4208 4209
mp 4170 4210 1271
mp 379 1271 4211
= 5 470
imp 4213 89
* 388 247
s 4215
= 1089 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 1087
= 384 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
+ 388 1
= 4230 1563
imp 4231 89
all 4232
imp 4233 89
s 268
+ 4235 1
= 4236 1611
imp 4237 89
all 4238
imp 4239 89
* 4235 384
s 4241
= 7 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 5
= 470 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
* 4235 127
s 4256
= 7 4257
imp 4258 89
all 4259
imp 4260 89
* 1 4257
+ 4262 5
= 247 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4261 4268
imp 4269 89
imp 4255 4270
imp 4240 4271
* 1 522
imp 962 4008
imp 1694 4274
all 4275
spec 4276 6 1271
spec 4272 4273 4277
= 4236 6
imp 4279 89
all 4280
imp 4281 89
imp 1256 4282
spec 175 6 1271
spec 4283 470 4284
mp 1167 4285 1271
mp 4234 4278 4286
= 408 986
imp 4288 89
all 4289
imp 4290 89
* 268 384
s 4292
= 7 4293
imp 4294 89
all 4295
imp 4296 89
* 1 4293
+ 4298 5
= 470 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 4297 4304
imp 4305 89
= 1442 4242
imp 4307 89
all 4308
imp 4309 89
+ 4247 1440
= 470 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4310 4316
imp 4317 89
imp 4306 4318
imp 4291 4319
* 388 470
s 4321
= 1491 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 1489
= 522 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
imp 962 4335
imp 2015 4336
all 4337
spec 4338 5 1271
spec 4320 1 4339
mp 1167 4340 1271
all 4276
imp 1758 996
all 4343
all 4344
= 408 1611
imp 4346 89
all 4347
imp 4348 89
imp 355 4306
imp 4349 4350
imp 4345 4351
s 1759
= 169 4353
imp 4354 89
all 4355
imp 4356 89
* 168 986
s 4358
= 7 4359
imp 4360 89
all 4361
imp 4362 89
* 1 4359
+ 4364 5
= 1439 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4363 4370
imp 4371 89
imp 4372 962
imp 4357 4373
all 4374
all 4375
imp 4008 962
imp 1694 4377
imp 4376 4378
all 4379
* 168 1439
s 4381
= 7 4382
imp 4383 89
all 4384
imp 4385 89
* 1 4382
+ 4387 5
= 1488 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4386 4393
imp 4394 89
imp 4395 995
imp 870 4396
all 4397
all 4398
imp 885 995
imp 1003 4400
imp 4399 4401
all 4402
all 4403
* 168 1488
s 4405
= 7 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 5
= 1759 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
= 1439 878
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 876 4424
imp 4425 89
imp 4419 4426
imp 870 4427
all 4428
all 4429
= 522 926
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 924 4435
imp 4436 89
imp 4437 4372
imp 1003 4438
imp 4430 4439
all 4440
all 4441
all 4442
* 168 1759
s 4444
= 7 4445
imp 4446 89
all 4447
imp 4448 89
* 1 4445
+ 4450 5
= 1831 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4449 4456
imp 4457 89
imp 4458 885
imp 870 4459
all 4460
all 4461
imp 1010 4395
imp 1003 4463
imp 4462 4464
all 4465
all 4466
all 4467
all 4468
= 2303 988
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 985 4474
imp 4475 89
imp 4476 885
imp 870 4477
all 4478
all 4479
= 1759 878
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 876 4485
imp 4486 89
imp 1010 4487
imp 1003 4488
imp 4480 4489
all 4490
all 4491
all 4492
all 4493
all 4494
spec 1019 247 1271
spec 4495 127 4496
spec 4469 112 4497
spec 4443 17 4498
spec 4404 1459 4499
spec 4380 5 4500
spec 4352 1 4501
mp 4342 4502 1271
mp 1567 4503 1271
mp 314 4504 1271
mp 4008 4341 4505
mp 4229 4287 4506
intro 4507
= 25 522
imp 4509 89
all 4510
imp 4511 89
imp 3555 89
imp 4513 1256
imp 121 4514
spec 210 5 1271
spec 4515 470 4516
= 408 6
imp 4518 89
all 4519
imp 4520 89
imp 4521 121
spec 692 5 1271
spec 4522 470 4523
mp 1567 4524 1271
mp 4512 4517 4525
mp 4214 4526 1271
mp 1167 4508 4527
mp 1101 1271 4528
intro 4529
* 17 1439
s 4531
+ 4532 1
s 6
* 4534 127
s 4535
= 4533 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 4531
= 247 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
subst 3060 5 470 1271 3062
* 1779 127
s 4551
= 1442 4552
imp 4553 89
all 4554
imp 4555 89
* 1 4552
+ 4557 1440
= 247 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4556 4563
imp 4564 89
* 1563 112
s 4566
= 7 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 5
= 127 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
= 1749 4567
imp 4581 89
all 4582
imp 4583 89
+ 4572 470
= 127 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
+ 1563 1
* 1611 127
s 4594
= 4593 4595
imp 4596 89
all 4597
imp 4598 89
* 1 4595
+ 4600 522
= 247 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4599 4606
imp 4607 89
= 7 4595
imp 4609 89
all 4610
imp 4611 89
+ 4600 5
= 247 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4612 4618
imp 4619 89
= 470 1
imp 4620 4621
imp 4608 4622
* 1690 247
s 4624
= 169 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 17
= 384 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
= 7 4625
imp 4639 89
all 4640
imp 4641 89
+ 4630 5
= 384 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4650 104
imp 4638 4651
all 4652
= 169 4293
imp 4654 89
all 4655
imp 4656 89
+ 4298 17
= 470 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4657 4663
imp 4664 89
imp 4306 104
imp 4665 4666
all 4667
all 4668
= 522 336
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 334 4674
imp 4675 89
= 522 348
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 347 4681
imp 4682 89
imp 4683 104
imp 4676 4684
all 4685
all 4686
all 4687
spec 361 112 1271
spec 4688 17 4689
spec 4669 470 4690
spec 4653 384 4691
spec 4623 1 4692
* 1563 247
s 4694
= 1749 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 470
= 384 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
= 4593 1563
imp 4709 89
all 4710
imp 4711 89
+ 1611 1
= 4713 1611
imp 4714 89
all 4715
imp 4716 89
* 1611 384
s 4718
= 7 4719
imp 4720 89
all 4721
imp 4722 89
* 1 4719
+ 4724 5
= 470 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4723 4730
imp 4731 89
imp 4732 4620
imp 4717 4733
spec 4276 470 1271
spec 4734 384 4735
spec 92 1459 1271
mp 4712 4736 4737
mp 4708 4738 1271
mp 4592 4693 4739
= 169 799
imp 4741 89
all 4742
imp 4743 89
* 1 799
+ 4745 17
= 247 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4744 4751
imp 4752 89
subst 4753 5 470 1271 1271
mp 4580 4740 4754
subst 4565 384 1 4755 1271
subst 4549 470 5 4550 4756
mp 1101 1271 4757
intro 4758
mp 4214 4530 4759
intro 4760
dne 4761
intro 4762
intro 4763
gen 4764
gen 4765
mp 1570 1271 4766
mp 3983 4767 1271
intro 4768
mp 3986 4212 4769
intro 4770
mp 3989 4157 4771
intro 4772
mp 4155 4156 4773
intro 4774
intro 4775
mp 4012 1271 1271
intro 4777
intro 4778
mp 4014 1271 4779
intro 4780
dne 4781
mp 4012 4776 4782
intro 4783
mp 3983 1271 1271
intro 4785
intro 4786
mp 4014 1271 4787
intro 4788
dne 4789
mp 3983 4784 4790
intro 4791
mp 4015 4792 1271
mp 4114 1271 4793
intro 4794
gen 4795
mp 4017 1271 4796
intro 4797
dne 4798
mp 4087 1271 4799
intro 4800
gen 4801
mp 4020 4060 4802
intro 4803
dne 4804
intro 4805
mp 613 1271 1271
intro 4807
intro 4808
mp 615 1271 4809
intro 4810
dne 4811
mp 613 4806 4812
intro 4813
mp 599 1271 1271
intro 4815
intro 4816
mp 615 1271 4817
intro 4818
dne 4819
mp 599 4814 4820
intro 4821
mp 616 1271 1271
intro 4823
intro 4824
mp 618 1271 4825
intro 4826
dne 4827
mp 616 4822 4828
intro 4829
mp 379 1271 1271
intro 4831
intro 4832
mp 618 1271 4833
intro 4834
dne 4835
mp 379 4830 4836
intro 4837
mp 619 4838 1271
mp 3995 1271 4839
intro 4840
gen 4841
mp 621 1271 4842
intro 4843
dne 4844
mp 3968 1271 4845
intro 4846
gen 4847
mp 624 1271 4848
intro 4849
dne 4850
intro 4851
gen 4852
gen 4853
gen 4854
mp 1051 3941 4855
intro 4856
* 268 470
s 4858
= 7 4859
imp 4860 89
all 4861
imp 4862 89
* 1 4859
+ 4864 5
= 522 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4863 4870
imp 4871 89
imp 4872 89
all 4873
imp 995 89
all 4875
imp 4876 89
= 1439 307
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 305 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
all 4887
spec 463 384 1271
spec 4888 247 4889
spec 4877 5 4890
= 169 4859
imp 4892 89
all 4893
imp 4894 89
+ 4864 17
= 522 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
* 216 522
s 4904
= 7 4905
imp 4906 89
all 4907
imp 4908 89
* 1 4905
+ 4910 5
= 986 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4909 4916
imp 4917 89
= 169 758
imp 4919 89
all 4920
imp 4921 89
* 1 758
+ 4923 17
= 384 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
= 7 758
imp 4932 89
all 4933
imp 4934 89
+ 4923 5
= 384 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
* 216 384
s 4944
= 169 4945
imp 4946 89
all 4947
imp 4948 89
* 1 4945
+ 4950 17
= 470 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4949 4956
imp 4957 89
= 7 4945
imp 4959 89
all 4960
imp 4961 89
+ 4950 5
= 470 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4962 4968
imp 4969 89
imp 4970 104
imp 4958 4971
* 248 470
s 4973
= 169 4974
imp 4975 89
all 4976
imp 4977 89
* 1 4974
+ 4979 17
= 522 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4978 4985
imp 4986 89
= 7 4974
imp 4988 89
all 4989
imp 4990 89
+ 4979 5
= 522 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4991 4997
imp 4998 89
imp 4999 104
imp 4987 5000
all 5001
* 268 522
s 5003
= 169 5004
imp 5005 89
all 5006
imp 5007 89
* 1 5004
+ 5009 17
= 986 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5008 5015
imp 5016 89
= 7 5004
imp 5018 89
all 5019
imp 5020 89
+ 5009 5
= 986 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 104
imp 5017 5030
all 5031
all 5032
= 1439 336
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 334 5038
imp 5039 89
= 1439 348
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 347 5045
imp 5046 89
imp 5047 104
imp 5040 5048
all 5049
all 5050
all 5051
spec 361 247 1271
spec 5052 127 5053
spec 5033 17 5054
spec 5002 1 5055
spec 4972 5 5056
= 408 127
imp 5058 89
all 5059
imp 5060 89
= 217 247
imp 5062 89
all 5063
imp 5064 89
imp 4918 4970
imp 5065 5066
imp 596 4373
all 5068
spec 5069 17 1271
spec 5067 1 5070
mp 5061 5071 1271
mp 4872 5072 1271
mp 4943 5057 5073
mp 4931 5074 1271
subst 4918 1 5 5075 1271
mp 4903 1271 5076
intro 5077
gen 5078
mp 4874 4891 5079
intro 5080
dne 5081
intro 5082
intro 5083
intro 5084
gen 5085
gen 5086
gen 5087
gen 5088
gen 5089
gen 5090
gen 5091
mp 1020 4857 5092
intro 5093
imp 742 701
imp 584 5095
all 5096
+ 247 17
+ 5098 1
= 5099 5
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
imp 5106 89
imp 584 5107
imp 5108 89
imp 5109 89
all 5110
+ 384 112
+ 5112 1
= 5113 5
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 704 5118
imp 5119 89
imp 5120 89
imp 584 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
spec 714 113 1271
spec 5126 5 5127
imp 995 314
imp 521 5129
all 5130
all 5131
imp 5132 89
imp 1068 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 962 933
imp 596 5142
all 5143
all 5144
imp 5145 89
all 5146
= 1975 5
imp 5148 89
all 5149
imp 5150 89
= 8 247
imp 5152 89
all 5153
imp 5154 89
imp 5155 701
imp 584 5156
all 5157
= 2007 5
imp 5159 89
all 5160
imp 5161 89
imp 995 933
imp 521 5163
all 5164
all 5165
imp 5166 89
all 5167
imp 5168 89
imp 5162 5169
imp 5158 5170
imp 584 5171
= 2050 5
imp 5173 89
all 5174
imp 5175 89
imp 4372 933
imp 870 5177
all 5178
all 5179
imp 5180 89
all 5181
imp 5182 89
imp 5176 5183
imp 704 5184
imp 584 5185
all 5186
+ 522 1
= 5188 5
imp 5189 89
all 5190
imp 5191 89
= 1488 878
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 876 5197
imp 5198 89
imp 5199 933
imp 870 5200
all 5201
all 5202
imp 5203 89
all 5204
imp 5205 89
imp 5192 5206
imp 704 5207
imp 584 5208
all 5209
all 5210
spec 946 127 1271
spec 5211 112 5212
spec 5187 17 5213
spec 5172 1 5214
mp 584 5215 1271
mp 5097 5216 1271
= 1975 5098
imp 5218 89
all 5219
imp 5220 89
= 2007 5112
imp 5222 89
all 5223
imp 5224 89
imp 5117 5162
imp 5225 5226
= 2050 17
imp 5228 89
all 5229
imp 5230 89
imp 108 5176
imp 5231 5232
all 5233
spec 125 127 1271
spec 5234 3224 5235
spec 5227 1 5236
= 3224 3224
spec 5219 5 1271
refl 3224
law 5240
mp 5238 5239 5241
intro 5242
mp 5221 5237 5243
mp 5103 5244 1271
mp 5151 5217 5245
= 1606 1172
imp 5247 89
all 5248
imp 5249 89
+ 1177 247
= 17 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5250 5256
imp 5257 89
imp 4372 314
imp 1167 5259
all 5260
all 5261
imp 5262 89
imp 5258 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
* 248 112
s 5272
= 217 5273
imp 5274 89
all 5275
imp 5276 89
* 1 5273
+ 5278 127
= 5 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
= 127 4001
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 3999 5291
imp 5292 89
= 112 4001
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 3999 5298
imp 5299 89
imp 5293 5300
imp 521 5301
all 5302
all 5303
imp 5304 89
imp 5286 5305
imp 5306 89
imp 5307 89
all 5308
imp 5155 790
imp 584 5310
all 5311
= 8 384
imp 5313 89
all 5314
imp 5315 89
imp 5316 856
imp 584 5317
all 5318
* 465 127
s 5320
= 169 5321
imp 5322 89
all 5323
imp 5324 89
* 1 5321
+ 5326 17
= 5 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5325 5332
imp 5333 89
= 247 878
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 876 5339
imp 5340 89
imp 5341 892
imp 1167 5342
all 5343
all 5344
imp 5345 89
imp 5334 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 697 5351
imp 5319 5352
imp 852 5353
imp 697 746
imp 584 5355
all 5356
= 5 4924
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 4922 5362
imp 5363 89
= 384 955
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 953 5369
imp 5370 89
= 112 955
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 953 5376
imp 5377 89
imp 5371 5378
imp 870 5379
all 5380
all 5381
imp 5382 89
imp 5364 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 742 5388
imp 5357 5389
imp 738 5390
all 5391
spec 908 1 1271
spec 907 5 5393
spec 5392 112 5394
spec 5354 17 5395
mp 226 5396 1271
mp 5312 5397 1271
= 5113 17
imp 5399 89
all 5400
imp 5401 89
= 113 5112
imp 5403 89
all 5404
imp 5405 89
+ 470 127
= 128 5407
imp 5408 89
all 5409
imp 5410 89
+ 5407 1
= 5412 5
imp 5413 89
all 5414
imp 5415 89
imp 5416 918
imp 5411 5417
= 1975 17
imp 5419 89
all 5420
imp 5421 89
imp 108 5151
imp 5422 5423
all 5424
spec 125 17 1271
spec 5425 5098 5426
spec 5418 5 5427
+ 17 247
= 5429 5098
spec 5404 247 1271
spec 3173 247 3174
mp 5430 5431 5432
intro 5433
mp 5406 5428 5434
mp 5402 5435 1271
mp 117 5398 5436
= 1685 1461
imp 5438 89
all 5439
imp 5440 89
+ 1466 384
= 17 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5441 5447
imp 5448 89
imp 4395 314
imp 1438 5450
all 5451
all 5452
imp 5453 89
imp 5449 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
spec 5460 1 1271
imp 995 5300
imp 521 5464
all 5465
all 5466
imp 5467 89
imp 5286 5468
imp 5469 89
spec 5266 17 1271
mp 5286 1271 1271
= 408 522
imp 5473 89
all 5474
imp 5475 89
= 247 4299
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 4297 5481
imp 5482 89
= 127 4299
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 4297 5488
imp 5489 89
imp 5483 5490
imp 5476 5491
= 247 955
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 953 5497
imp 5498 89
imp 5371 5499
imp 1438 5500
all 5501
spec 5502 5 1271
spec 5492 1 5503
mp 521 5504 1271
* 268 986
s 5506
= 7 5507
imp 5508 89
all 5509
imp 5510 89
* 1 5507
+ 5512 5
= 1439 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5511 5518
imp 5519 89
imp 5520 5483
imp 5476 5521
imp 4395 5371
imp 1438 5523
all 5524
spec 5525 5 1271
spec 5522 1 5526
mp 521 5527 1271
mp 995 5528 1271
mp 5293 5505 5529
intro 5530
intro 5531
gen 5532
gen 5533
mp 5467 5472 5534
intro 5535
mp 5470 5471 5536
intro 5537
mp 5268 5463 5538
intro 5539
intro 5540
mp 5304 1271 1271
intro 5542
intro 5543
mp 5306 1271 5544
intro 5545
dne 5546
mp 5304 5541 5547
intro 5548
intro 5472
intro 5550
mp 5306 1271 5551
intro 5552
dne 5553
mp 5286 5549 5554
intro 5555
mp 5307 5556 1271
mp 5462 1271 5557
intro 5558
gen 5559
mp 5309 5437 5560
intro 5561
dne 5562
mp 5271 1271 5563
intro 5564
gen 5565
mp 5147 5246 5566
intro 5567
dne 5568
intro 5569
mp 5103 1271 1271
intro 5571
intro 5572
mp 5105 1271 5573
intro 5574
dne 5575
mp 5103 5570 5576
intro 5577
mp 5097 1271 1271
intro 5579
intro 5580
mp 5105 1271 5581
intro 5582
dne 5583
mp 5097 5578 5584
intro 5585
mp 5106 1271 1271
intro 5587
intro 5588
mp 5108 1271 5589
intro 5590
dne 5591
mp 5106 5586 5592
intro 5593
mp 584 1271 1271
intro 5595
intro 5596
mp 5108 1271 5597
intro 5598
dne 5599
mp 584 5594 5600
intro 5601
mp 5109 5602 1271
mp 5141 1271 5603
intro 5604
gen 5605
mp 5111 5128 5606
intro 5607
dne 5608
gen 5609
gen 5610
gen 5611
gen 5612
mp 979 5094 5613
intro 5614
= 169 127
imp 5616 89
all 5617
imp 5618 89
imp 962 5300
imp 5619 5620
all 5621
all 5622
imp 5623 89
all 5624
imp 5625 89
imp 697 5626
all 5627
spec 5627 5 1271
mp 1387 5629 1546
intro 5630
= 169 216
imp 5632 89
all 5633
imp 5634 89
imp 5635 5620
all 5636
all 5637
imp 5638 89
all 5639
imp 5640 89
imp 797 5641
imp 5627 5642
all 5643
= 2 17
imp 5645 89
all 5646
imp 5647 89
imp 383 934
all 5649
all 5650
imp 5651 89
all 5652
imp 5653 89
imp 5648 5654
ind 5627
= 0 307
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 305 5661
imp 5662 89
imp 4008 5663
imp 383 5664
all 5665
all 5666
spec 5652 0 1271
= 169 17
imp 5669 89
all 5670
imp 5671 89
spec 181 5 1271
= 408 0
imp 5674 89
all 5675
imp 5676 89
imp 97 1256
imp 5677 5678
spec 1269 0 1272
spec 5679 5 5680
mp 383 5681 1271
spec 97 5 1271
mp 5648 5682 5683
mp 5672 5673 5684
intro 5685
dne 5686
intro 5687
intro 5688
gen 5689
gen 5690
mp 5667 5668 5691
intro 5692
intro 5693
mp 5655 5656 5694
mp 697 1271 1271
= 169 248
imp 5697 89
all 5698
imp 5699 89
imp 995 892
imp 5700 5701
all 5702
all 5703
imp 5704 89
all 5705
imp 5706 89
imp 4306 89
all 5708
imp 962 89
all 5710
imp 5711 89
= 986 307
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 305 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
all 5722
spec 463 247 1271
spec 5723 127 5724
spec 5712 5 5725
imp 4372 5378
imp 469 5727
all 5728
all 5729
imp 5730 89
all 5731
imp 5732 89
* 216 247
s 5734
= 169 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 17
= 5 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
imp 5499 5378
imp 596 5749
all 5750
all 5751
imp 5752 89
imp 5748 5753
imp 5754 89
imp 5755 89
all 5756
= 59 384
imp 5758 89
all 5759
imp 5760 89
imp 5155 5761
imp 584 5762
all 5763
* 248 384
s 5765
= 169 5766
imp 5767 89
all 5768
imp 5769 89
* 1 5766
+ 5771 17
= 5 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5770 5777
imp 5778 89
= 384 988
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 985 5784
imp 5785 89
= 112 988
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 985 5791
imp 5792 89
imp 5786 5793
imp 521 5794
all 5795
all 5796
imp 5797 89
imp 5779 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5155 5803
imp 5764 5804
imp 1223 5805
= 59 470
imp 5807 89
all 5808
imp 5809 89
imp 697 5810
imp 584 5811
all 5812
= 5 4896
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 4895 5818
imp 5819 89
= 470 4365
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 4363 5825
imp 5826 89
= 112 4365
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 4363 5832
imp 5833 89
imp 5827 5834
imp 870 5835
all 5836
all 5837
imp 5838 89
imp 5820 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5316 5844
imp 5813 5845
imp 1605 5846
all 5847
= 522 878
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 876 5853
imp 5854 89
imp 5855 892
imp 870 5856
all 5857
all 5858
imp 5859 89
imp 866 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 697 5865
imp 859 5866
imp 852 5867
all 5868
all 5869
spec 908 5 1271
spec 5870 112 5871
spec 5848 17 5872
spec 5806 1 5873
mp 738 5874 1271
= 8 470
imp 5876 89
all 5877
imp 5878 89
imp 5879 5761
imp 584 5880
spec 5881 1 1271
mp 584 5882 1271
= 128 384
imp 5884 89
all 5885
imp 5886 89
= 25 247
imp 5888 89
all 5889
imp 5890 89
imp 5151 108
imp 5891 5892
spec 125 1 1271
spec 124 112 5894
spec 5893 247 5895
mp 742 5896 1271
mp 5887 5897 1271
mp 5316 5883 5898
intro 5899
intro 5900
gen 5901
mp 749 5875 5902
= 2050 127
imp 5904 89
all 5905
imp 5906 89
imp 5192 108
imp 4512 5908
spec 124 384 5894
spec 5909 112 5910
* 216 470
s 5912
= 7 5913
imp 5914 89
all 5915
imp 5916 89
* 1 5913
+ 5918 5
= 522 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5917 5924
imp 5925 89
= 8 522
imp 5927 89
all 5928
imp 5929 89
imp 5926 5930
= 8 986
imp 5932 89
all 5933
imp 5934 89
imp 995 5935
all 5936
= 8 1439
imp 5938 89
all 5939
imp 5940 89
imp 4884 5941
all 5942
all 5943
spec 913 384 1271
spec 5944 247 5945
spec 5937 17 5946
spec 5931 1 5947
mp 4306 5948 1271
mp 5879 5911 5949
mp 5907 5950 1271
mp 742 5903 5951
imp 4395 5793
imp 2898 5953
all 5954
all 5955
imp 5956 89
all 5957
imp 5958 89
spec 5957 1 1271
= 5 247
imp 5961 89
= 408 470
imp 5963 89
all 5964
imp 5965 89
= 384 5022
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5021 5971
imp 5972 89
= 127 5022
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5021 5978
imp 5979 89
imp 5973 5980
imp 5966 5981
= 247 4365
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 4363 5987
imp 5988 89
imp 5827 5989
imp 1167 5990
all 5991
spec 5992 5 1271
spec 5982 1 5993
mp 596 5994 1271
* 268 1439
s 5996
= 7 5997
imp 5998 89
all 5999
imp 6000 89
* 1 5997
+ 6002 5
= 1488 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6001 6008
imp 6009 89
imp 6010 5973
imp 5966 6011
imp 4419 5827
imp 1167 6013
all 6014
spec 6015 5 1271
spec 6012 1 6016
mp 596 6017 1271
mp 4372 6018 1271
mp 5499 5995 6019
intro 6020
= 25 384
imp 6022 89
all 6023
imp 6024 89
spec 4515 247 4516
spec 4522 247 4523
mp 469 6027 1271
mp 6025 6026 6028
mp 5962 6029 1271
mp 596 6021 6030
mp 5378 1271 6031
intro 6032
* 6 522
s 6034
= 169 6035
imp 6036 89
all 6037
imp 6038 89
* 1 6035
+ 6040 17
= 127 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6039 6046
imp 6047 89
subst 3060 5 247 1271 3062
* 465 986
s 6050
= 7 6051
imp 6052 89
all 6053
imp 6054 89
* 1 6051
+ 6056 5
= 1439 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6055 6062
imp 6063 89
* 1459 522
s 6065
= 7 6066
imp 6067 89
all 6068
imp 6069 89
* 1 6066
+ 6071 5
= 127 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6070 6077
imp 6078 89
= 217 6051
imp 6080 89
all 6081
imp 6082 89
+ 6056 127
= 1439 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6083 6089
imp 6090 89
* 1459 1439
s 6092
= 1606 6093
imp 6094 89
all 6095
imp 6096 89
* 1 6093
+ 6098 247
= 1488 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
= 7 6093
imp 6107 89
all 6108
imp 6109 89
+ 6098 5
= 1488 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6110 6116
imp 6117 89
imp 6118 3730
imp 6106 6119
* 1563 1488
s 6121
= 169 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 17
= 1759 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
= 7 6122
imp 6136 89
all 6137
imp 6138 89
+ 6127 5
= 1759 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
imp 6147 104
imp 6135 6148
all 6149
* 268 1759
s 6151
= 169 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 17
= 1831 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
= 7 6152
imp 6166 89
all 6167
imp 6168 89
+ 6157 5
= 1831 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6169 6175
imp 6176 89
imp 6177 104
imp 6165 6178
all 6179
all 6180
= 2303 336
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 334 6186
imp 6187 89
= 2303 348
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 347 6193
imp 6194 89
imp 6195 104
imp 6188 6196
all 6197
all 6198
all 6199
spec 361 986 1271
spec 6200 522 6201
spec 6181 247 6202
spec 6150 112 6203
spec 6120 1 6204
mp 6091 6205 1271
mp 6064 6206 1271
subst 6079 112 1 6207 1271
intro 6208
* 6 1439
s 6210
= 169 6211
imp 6212 89
all 6213
imp 6214 89
* 1 6211
+ 6216 17
= 1488 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6215 6222
imp 6223 89
= 1 384
refl 247
law 6226
subst 6225 247 5 6049 6227
subst 6224 5 247 6228 1271
mp 6064 6209 6229
subst 6048 247 5 6049 6230
mp 5378 1271 6231
intro 6232
mp 5962 6033 6233
intro 6234
dne 6235
intro 6236
intro 6237
gen 6238
gen 6239
mp 5730 5960 6240
intro 6241
intro 6242
mp 5752 1271 1271
intro 6244
intro 6245
mp 5754 1271 6246
intro 6247
dne 6248
mp 5752 6243 6249
intro 6250
mp 5748 1271 1271
intro 6252
intro 6253
mp 5754 1271 6254
intro 6255
dne 6256
mp 5748 6251 6257
intro 6258
mp 5755 6259 1271
mp 5959 1271 6260
intro 6261
gen 6262
mp 5757 5952 6263
intro 6264
dne 6265
mp 5733 1271 6266
intro 6267
gen 6268
mp 5709 5726 6269
intro 6270
dne 6271
mp 5707 1271 6272
intro 6273
gen 6274
mp 5625 5696 6275
intro 6276
dne 6277
intro 6278
= 25 168
imp 6280 89
all 6281
imp 6282 89
imp 186 108
imp 6283 6284
spec 124 193 5894
spec 6285 17 6286
spec 102 1 1271
mp 102 6287 6288
mp 797 6289 1271
mp 697 6279 6290
intro 6291
intro 6292
gen 6293
mp 5644 5695 6294
mp 5628 5631 6295
intro 6296
intro 6297
intro 6298
gen 6299
gen 6300
gen 6301
gen 6302
mp 947 5615 6303
intro 6304
mp 311 1271 1271
intro 6306
intro 6307
mp 313 1271 6308
intro 6309
dne 6310
+ 5 306
= 6312 127
spec 5889 306 1271
* 5 330
+ 17 6315
= 6316 1
= 1 247
refl 127
law 6319
subst 6318 127 307 1271 6320
spec 1310 306 1311
subst 6317 307 127 6321 6322
mp 6313 6314 6323
intro 6324
mp 5891 1271 6325
intro 6326
gen 6327
mp 310 6311 6328
intro 6329
dne 6330
intro 6331
gen 6332
gen 6333
gen 6334
gen 6335
mp 914 6305 6336
intro 6337
= 7 127
imp 6339 89
all 6340
imp 6341 89
* 6 247
s 6343
* 6344 1
* 5735 17
s 6346
= 6345 6347
imp 6348 89
all 6349
imp 6350 89
imp 6342 6351
all 6352
imp 6353 89
all 6354
imp 204 746
imp 584 6356
all 6357
* 6 384
s 6359
* 6360 1
* 4293 17
s 6362
= 6361 6363
imp 6364 89
all 6365
imp 6366 89
imp 797 6367
all 6368
imp 6369 89
all 6370
imp 6371 89
imp 6358 6372
imp 738 6373
spec 814 17 1271
spec 6374 5 6375
mp 852 6376 1271
mp 859 6377 1271
= 408 5735
imp 6379 89
all 6380
imp 6381 89
+ 5740 112
= 5 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
imp 962 5378
imp 596 6391
all 6392
all 6393
imp 6394 89
imp 6390 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
* 330 5
s 6401
* 329 247
+ 6403 17
* 6402 6404
+ 247 6405
= 6406 336
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 334 6411
imp 6412 89
* 5766 112
s 6414
* 5765 470
+ 6416 127
* 6415 6417
+ 470 6418
= 6419 878
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 876 6424
imp 6425 89
imp 885 6426
imp 870 6427
all 6428
all 6429
imp 6430 89
imp 6413 6431
imp 6432 89
s 315
* 300 127
+ 6435 5
* 6434 6436
+ 127 6437
spec 6398 6438 1271
= 25 329
imp 6440 89
all 6441
imp 6442 89
imp 121 4521
spec 175 5 1271
spec 6444 300 6445
= 128 329
imp 6447 89
all 6448
imp 6449 89
= 25 127
imp 6451 89
all 6452
imp 6453 89
= 113 247
imp 6455 89
all 6456
imp 6457 89
imp 5151 121
imp 6458 6459
= 128 17
imp 6461 89
all 6462
imp 6463 89
imp 108 918
imp 6464 6465
all 6466
spec 125 5 1271
spec 6467 112 6468
spec 6460 300 6469
mp 6454 6470 1271
+ 1366 1
= 6472 329
imp 6473 89
all 6474
imp 6475 89
= 128 1366
imp 6477 89
all 6478
imp 6479 89
* 51 247
= 1975 6481
imp 6482 89
all 6483
imp 6484 89
+ 6481 1
= 6486 5
imp 6487 89
all 6488
imp 6489 89
imp 6490 5151
imp 6485 6491
= 2007 17
imp 6493 89
all 6494
imp 6495 89
imp 108 5162
imp 6496 6497
all 6498
spec 125 112 1271
spec 6499 1286 6500
spec 6492 300 6501
= 112 1286
imp 3730 5151
spec 110 112 1271
spec 6504 1286 6505
= 1 1366
spec 56 112 1271
refl 1286
law 6509
subst 6507 1286 112 6508 6510
mp 6503 6506 6511
mp 6480 6502 6512
= 128 127
imp 6514 89
all 6515
imp 6516 89
= 222 268
imp 6518 89
all 6519
imp 6520 89
= 222 216
imp 6522 89
all 6523
imp 6524 89
= 6486 253
imp 6526 89
all 6527
imp 6528 89
imp 5151 6529
imp 6525 6530
= 222 248
imp 6532 89
all 6533
imp 6534 89
+ 1275 1
= 6536 542
imp 6537 89
all 6538
imp 6539 89
imp 108 6540
imp 6535 6541
all 6542
= 6536 148
imp 6544 89
all 6545
imp 6546 89
imp 108 6547
imp 852 6548
all 6549
all 6550
spec 157 51 1271
spec 6551 168 6552
spec 6543 112 6553
spec 6531 112 6554
spec 440 17 1271
mp 6521 6555 6556
spec 92 112 1271
mp 6517 6557 6558
mp 6476 6513 6559
mp 6450 6471 6560
mp 6443 6446 6561
mp 334 1271 6562
* 1 6436
+ 6564 127
* 6565 301
+ 6566 5
= 6438 6567
spec 6408 6565 1271
s 829
* 6570 6404
+ 247 6571
* 1 6404
+ 6573 247
* 6574 330
+ 6575 17
= 6572 6576
* 5735 1
s 6578
* 5734 384
+ 6580 5
* 6579 6581
+ 384 6582
* 1 6581
+ 6584 384
* 6585 5735
+ 6586 5
= 6583 6587
all 6588
* 5766 1
s 6590
* 5765 17
+ 6592 5
* 6591 6593
+ 17 6594
* 1 6593
+ 6596 17
* 6597 5766
+ 6598 5
= 6595 6599
all 6600
all 6601
spec 827 300 1271
spec 6602 127 6603
spec 6589 5 6604
spec 6577 1 6605
mp 6568 6569 6606
intro 6607
mp 6410 6563 6608
intro 6609
mp 6413 1271 6610
* 872 1
= 6612 6418
imp 6613 89
all 6614
imp 6615 89
* 4859 1
= 6617 5
imp 6618 89
all 6619
imp 6620 89
+ 522 5
= 6622 4896
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 4895 6627
imp 6628 89
imp 6621 6629
imp 4903 6630
+ 6580 112
* 6347 6632
= 169 4905
imp 6634 89
all 6635
imp 6636 89
+ 4910 17
= 986 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
* 4905 1
= 6646 5
imp 6647 89
all 6648
imp 6649 89
+ 986 5
= 6651 6638
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6637 6656
imp 6657 89
imp 6650 6658
imp 6645 6659
all 6660
= 169 5507
imp 6662 89
all 6663
imp 6664 89
+ 5512 17
= 1439 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6665 6671
imp 6672 89
* 5507 1
= 6674 5
imp 6675 89
all 6676
imp 6677 89
+ 1439 5
= 6679 6666
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6665 6684
imp 6685 89
imp 6678 6686
imp 6673 6687
all 6688
all 6689
= 1488 336
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 334 6695
imp 6696 89
+ 1488 5
= 6698 336
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 334 6703
imp 6704 89
imp 833 6705
imp 6697 6706
all 6707
all 6708
all 6709
spec 847 384 1271
spec 6710 247 6711
spec 6690 5 6712
spec 6661 1 6713
spec 6631 6633 6714
mp 885 6715 1271
= 6612 6415
imp 6717 89
all 6718
imp 6719 89
* 465 470
s 6721
* 6722 127
s 6723
= 6617 6724
imp 6725 89
all 6726
imp 6727 89
* 6724 5
= 6617 6729
imp 6730 89
all 6731
imp 6732 89
imp 6728 6733
= 6646 17
imp 6735 89
all 6736
imp 6737 89
= 6646 69
imp 6739 89
all 6740
imp 6741 89
imp 6738 6742
all 6743
spec 689 6344 1271
spec 6744 6347 6745
spec 6734 6632 6746
= 7 384
imp 6748 89
all 6749
imp 6750 89
* 6 470
s 6752
* 6753 1
= 6754 6724
imp 6755 89
all 6756
imp 6757 89
imp 6751 6758
spec 6759 5 1271
mp 870 6760 1271
mp 6720 6747 6761
mp 6616 6716 6762
intro 6763
intro 6764
gen 6765
gen 6766
mp 6430 6611 6767
intro 6768
mp 6433 6439 6769
intro 6770
mp 6400 1271 6771
intro 6772
gen 6773
mp 6355 6378 6774
intro 6775
dne 6776
intro 6777
intro 6778
intro 6779
gen 6780
gen 6781
gen 6782
gen 6783
mp 909 6338 6784
intro 6785
mp 334 1271 1271
intro 6787
intro 6788
mp 342 1271 6789
intro 6790
dne 6791
mp 334 1271 6792
mp 340 1271 1271
intro 6794
intro 6795
mp 342 1271 6796
intro 6797
dne 6798
+ 384 17
= 6800 6383
imp 6801 89
all 6802
imp 6803 89
= 6578 17
imp 6805 89
all 6806
+ 470 112
+ 5771 127
= 6808 6809
imp 6810 89
all 6811
imp 6812 89
* 8 5735
+ 6814 112
= 6800 6815
spec 6811 8 1271
* 18 5766
+ 6818 127
= 3172 6819
* 5 5735
+ 6821 112
= 1 470
refl 384
law 6824
subst 6823 384 6822 1271 6825
* 17 5766
+ 6827 127
+ 6828 1
= 6829 6819
* 5766 5
= 1 6831
refl 6578
law 6833
subst 6832 6578 17 1271 6834
subst 3733 17 6578 6835 3741
+ 6828 6831
= 6837 1
* 127 247
* 1 6839
* 5 6839
+ 646 112
+ 6841 6842
+ 5 6843
+ 1555 6844
+ 6840 6845
+ 1 6846
= 1 6819
= 6819 1
+ 6841 646
+ 5 6850
+ 1555 6851
+ 6840 6852
+ 1 6853
+ 6854 112
* 247 384
* 5 6856
* 17 6856
+ 6858 3731
+ 17 6859
+ 385 6860
+ 6857 6861
+ 5 6862
+ 6863 127
= 6864 1
+ 6853 112
+ 1 6866
+ 6862 127
+ 5 6868
= 6869 8
= 6868 1
+ 6852 112
+ 6840 6872
+ 6861 127
+ 6857 6874
+ 6857 1
= 6875 6876
= 6874 1
+ 6851 112
+ 1555 6879
+ 6860 127
+ 385 6881
+ 385 1
= 6882 6883
= 6881 1
+ 6850 112
+ 5 6886
+ 6859 127
+ 17 6888
= 6889 25
+ 6859 1
+ 3731 1
+ 6858 6892
= 6891 6893
* 384 470
* 112 6895
+ 6896 5
+ 6897 1
+ 6896 8
= 6898 6899
all 6900
spec 23 6841 1271
spec 6901 646 6902
spec 6894 112 6903
refl 6887
law 6905
subst 6890 6886 6843 6904 6906
+ 6860 1
+ 17 6891
= 6908 6909
+ 112 8
= 159 6911
all 6912
spec 23 5 1271
spec 6913 6850 6914
spec 6910 112 6915
subst 6885 6887 6844 6907 6916
refl 6880
law 6918
subst 6884 6879 6844 6917 6919
+ 6861 1
+ 385 6908
= 6921 6922
* 17 470
+ 6924 5
+ 6925 1
+ 6924 8
= 6926 6927
all 6928
spec 23 1555 1271
spec 6929 6851 6930
spec 6923 112 6931
subst 6878 6880 6845 6920 6932
refl 6873
law 6934
subst 6877 6872 6845 6933 6935
+ 6862 1
+ 6857 6921
= 6937 6938
* 17 6895
+ 6940 5
+ 6941 1
+ 6940 8
= 6942 6943
all 6944
spec 23 6840 1271
spec 6945 6852 6946
spec 6939 112 6947
subst 6871 6873 6846 6936 6948
refl 6867
law 6950
subst 6870 6866 6846 6949 6951
+ 6863 1
+ 5 6937
= 6953 6954
spec 23 1 1271
spec 22 6853 6956
spec 6955 112 6957
subst 6865 6867 6847 6952 6958
+ 1 127
= 6819 6960
= 6818 1
+ 6839 247
+ 51 6963
* 13 6964
+ 5 17
+ 6856 384
+ 51 6967
* 6966 6968
= 6969 1
+ 6840 1555
+ 1 6971
+ 6972 6851
+ 6857 385
+ 5 6974
+ 6975 6860
= 6976 1
+ 6971 6851
+ 1 6978
+ 6974 6860
+ 5 6980
= 6981 8
+ 6974 1
+ 6857 6883
= 6983 6984
spec 6945 1555 6946
spec 6985 6851 6986
refl 6979
law 6988
subst 6982 6978 6853 6987 6989
+ 6975 1
+ 5 6983
= 6991 6992
spec 22 6971 6956
spec 6993 6851 6994
subst 6977 6979 6854 6990 6995
* 1 6964
* 5 6964
+ 6997 6998
* 5 6968
* 17 6968
+ 7000 7001
= 7002 1
+ 6972 6998
+ 6975 7001
= 7005 6991
= 7001 1
* 5 51
* 5 6963
+ 7008 7009
* 17 51
* 17 6967
+ 7011 7012
= 7013 1
+ 5 7009
+ 17 7012
= 7016 25
+ 6856 1
* 17 7018
+ 6858 70
= 7019 7020
* 112 8
+ 148 678
= 7022 7023
all 7024
spec 74 5 1271
spec 7025 6839 7026
spec 7021 247 7027
refl 7015
law 7029
subst 7017 7009 6850 7028 7030
+ 1 7012
= 7013 7032
refl 7010
law 7034
subst 7033 7008 5 2831 7035
subst 7014 7015 6851 7031 7036
* 17 222
+ 7011 70
= 7038 7039
spec 7025 51 7026
spec 7040 6963 7041
subst 7007 7010 6851 7037 7042
refl 7004
law 7044
subst 7006 6998 6851 7043 7045
+ 1 7001
= 7002 7047
= 7000 1
* 1 6963
+ 52 7050
* 5 6967
+ 7008 7052
= 7053 1
+ 1 7050
+ 5 7052
= 7056 8
* 5 7018
+ 6857 59
= 7058 7059
spec 74 1 1271
spec 73 6839 7061
spec 7060 247 7062
refl 7055
law 7064
subst 7057 7050 6971 7063 7065
+ 1 7052
= 7053 7067
spec 53 1 1271
refl 7051
law 7070
subst 7068 52 1 7069 7071
subst 7054 7055 6972 7066 7072
* 5 222
+ 7008 59
= 7074 7075
spec 73 51 7061
spec 7076 6963 7077
subst 7049 7051 6972 7073 7078
refl 6999
law 7080
subst 7048 6997 6972 7079 7081
subst 7003 7004 6973 7046 7082
* 6966 1
+ 59 70
= 7084 7085
spec 80 1 1271
spec 79 5 7087
spec 7086 6964 7088
subst 6970 6999 6973 7083 7089
subst 6970 6973 6854 6996 7090
* 13 5735
* 6966 5766
= 7093 7084
= 5766 1
+ 6963 51
+ 6967 51
= 7097 1
+ 51 247
+ 6839 7099
+ 6856 222
+ 51 7018
= 7101 7102
+ 6895 8
+ 6895 1
+ 5 7105
= 7104 7106
all 7107
spec 34 6839 1271
spec 7108 51 7109
spec 7103 247 7110
+ 6839 3214
+ 384 51
+ 6856 7113
= 7114 7018
+ 1 384
= 2007 7116
spec 15 247 1271
spec 7117 51 7118
refl 7112
law 7120
subst 7115 3214 7099 7119 7121
+ 6967 1
+ 6856 2007
= 7123 7124
+ 6895 5
+ 7126 1
= 7127 7104
all 7128
spec 23 6839 1271
spec 7129 247 7130
spec 7125 51 7131
subst 7098 7112 7100 7122 7132
subst 7098 7100 6964 7111 7133
s 6963
= 1 7097
+ 6963 0
s 7137
+ 6967 0
s 7139
= 7140 193
add0 6963
law 7142
refl 7138
law 7144
subst 7141 7137 6963 7143 7145
addS 6963 0
law 7147
subst 7098 7138 7135 7146 7148
refl 7096
law 7150
subst 7136 7096 7135 7149 7151
= 5766 193
= 5765 1
* 3200 247
* 7099 384
= 7156 1
+ 247 6839
spec 7117 6839 7118
+ 6481 6839
* 51 384
+ 7161 6856
+ 1 6856
= 7162 7163
spec 56 247 1271
refl 7160
law 7166
subst 7164 6481 247 7165 7167
* 7099 1
+ 55 1554
= 7169 7170
* 1306 1
+ 55 59
= 7172 7173
all 7174
spec 80 51 1271
spec 7175 127 7176
spec 7171 247 7177
subst 7157 7160 7158 7168 7178
subst 7157 7158 6963 7159 7179
= 5765 2944
= 248 1
= 1 3214
= 3214 1
+ 127 0
s 7185
= 2742 193
add0 127
law 7188
refl 7186
law 7190
subst 7187 7185 127 7189 7191
addS 127 0
law 7193
subst 7184 7186 216 7192 7194
refl 3212
law 7196
subst 7183 3212 216 7195 7197
subst 7182 3212 3200 3217 7198
refl 5734
law 7200
subst 7181 216 3200 7199 7201
subst 7154 7155 6963 7180 7202
refl 5735
law 7204
subst 7153 5734 6963 7203 7205
subst 7095 7135 7096 7152 7206
subst 7095 7096 6964 7134 7207
refl 7092
law 7209
subst 7094 5735 6964 7208 7210
= 6818 5771
spec 1310 1 1311
refl 6814
law 7214
subst 7212 8 13 7213 7215
subst 6962 7092 6965 7211 7216
subst 6962 6965 6854 7091 7217
refl 6815
law 7219
subst 6961 6814 6854 7218 7220
subst 6849 6855 6847 6959 7221
subst 6848 6815 6847 7222 7220
+ 6844 6972
+ 3731 127
+ 6858 7225
+ 17 7226
+ 7227 6975
= 7228 1
+ 1555 6843
+ 6840 7230
+ 1 7231
+ 5 7232
+ 385 7226
+ 6857 7234
+ 5 7235
+ 17 7236
= 7237 1
+ 5 7231
+ 1 7239
+ 17 7235
+ 5 7241
= 7242 8
= 7241 1
+ 5 7230
+ 6840 7245
+ 17 7234
+ 6857 7247
= 7248 6876
+ 17 6883
+ 385 25
= 7250 7251
+ 5 113
= 6911 7253
all 7254
spec 34 5 1271
spec 7255 1555 7256
spec 7252 6843 7257
refl 7246
law 7259
subst 7249 7245 6845 7258 7260
+ 17 6876
+ 6857 25
= 7262 7263
spec 7255 6840 7256
spec 7264 7230 7265
subst 7244 7246 6846 7261 7266
refl 7240
law 7268
subst 7243 7239 6846 7267 7269
spec 7255 1 7256
spec 32 7231 7271
subst 7238 7240 6847 7270 7272
+ 6843 6972
+ 5 7274
+ 7226 6975
+ 17 7276
= 7277 25
= 7276 1
+ 1555 6842
+ 6840 7280
+ 1 7281
+ 6841 7282
+ 385 7225
+ 6857 7284
+ 5 7285
+ 6858 7286
= 7287 1
+ 6841 7281
+ 1 7289
+ 6858 7285
+ 5 7291
= 7292 8
= 7291 1
+ 6841 7280
+ 6840 7295
+ 6858 7284
+ 6857 7297
= 7298 6876
+ 6858 6883
+ 6858 1
+ 385 7301
= 7300 7302
+ 6896 1
+ 5 7304
= 6899 7305
all 7306
spec 34 6841 1271
spec 7307 1555 7308
spec 7303 6842 7309
refl 7296
law 7311
subst 7299 7295 7230 7310 7312
+ 6858 6876
+ 6857 7301
= 7314 7315
spec 7307 6840 7308
spec 7316 7280 7317
subst 7294 7296 7231 7313 7318
refl 7290
law 7320
subst 7293 7289 7231 7319 7321
+ 6858 8
+ 5 7301
= 7323 7324
spec 7307 1 7308
spec 7325 7281 7326
subst 7288 7290 7232 7322 7327
+ 6842 6972
+ 6841 7329
+ 7225 6975
+ 6858 7331
= 7332 7301
= 7331 1
+ 1555 112
+ 6840 7335
+ 1 7336
+ 646 7337
+ 385 127
+ 6857 7339
+ 5 7340
+ 3731 7341
= 7342 1
+ 646 7336
+ 1 7344
+ 3731 7340
+ 5 7346
= 7347 8
= 7346 1
+ 646 7335
+ 6840 7350
+ 3731 7339
+ 6857 7352
= 7353 6876
+ 3731 6883
+ 385 6892
= 7355 7356
+ 3895 8
+ 3895 1
+ 5 7359
= 7358 7360
all 7361
spec 34 646 1271
spec 7362 1555 7363
spec 7357 112 7364
refl 7351
law 7366
subst 7354 7350 7280 7365 7367
+ 3731 6876
+ 6857 6892
= 7369 7370
spec 7362 6840 7363
spec 7371 7335 7372
subst 7349 7351 7281 7368 7373
refl 7345
law 7375
subst 7348 7344 7281 7374 7376
+ 3731 8
+ 5 6892
= 7378 7379
spec 7362 1 7363
spec 7380 7336 7381
subst 7343 7345 7282 7377 7382
+ 112 6972
+ 646 7384
+ 127 6975
+ 3731 7386
= 7387 6892
= 7386 1
+ 112 6971
+ 1 7390
+ 127 6974
+ 5 7392
= 7393 8
= 7392 1
+ 112 1555
+ 6840 7396
+ 127 385
+ 6857 7398
= 7399 6876
= 128 6960
spec 15 112 1271
spec 7401 1555 7402
refl 7397
law 7404
subst 7400 7396 7335 7403 7405
+ 127 6876
+ 6857 128
= 7407 7408
+ 247 8
+ 5 1975
= 7410 7411
all 7412
spec 34 112 1271
spec 7413 6840 7414
spec 7409 1555 7415
subst 7395 7397 7336 7406 7416
refl 7391
law 7418
subst 7394 7390 7336 7417 7419
spec 7413 1 7414
spec 3207 6971 7421
subst 7389 7391 7337 7420 7422
refl 7385
law 7424
subst 7388 7384 7337 7423 7425
+ 7225 1
+ 3731 128
= 7427 7428
+ 3895 5
+ 7430 1
= 7431 7358
all 7432
spec 23 646 1271
spec 7433 112 7434
spec 7429 6972 7435
subst 7334 7385 7338 7426 7436
subst 7334 7338 7282 7383 7437
refl 7330
law 7439
subst 7333 7329 7282 7438 7440
+ 7226 1
+ 6858 7427
= 7442 7443
spec 6901 6842 6902
spec 7444 6972 7445
subst 7279 7330 7283 7441 7446
subst 7279 7283 7232 7328 7447
refl 7275
law 7449
subst 7278 7274 7232 7448 7450
+ 7227 1
+ 17 7442
= 7452 7453
spec 6913 6843 6914
spec 7454 6972 7455
subst 7229 7275 7233 7451 7456
subst 7229 7233 6847 7273 7457
+ 6844 6578
+ 7227 6831
= 7460 7452
= 6831 1
* 6964 1
* 6968 5
= 7464 1
* 6963 1
+ 55 7466
* 6967 5
+ 365 7468
= 7469 1
+ 1 7466
+ 5 7468
= 7472 8
= 7468 1
* 6839 1
+ 7475 1554
* 6856 5
+ 7477 1396
= 7478 1
+ 6840 1554
+ 6857 1396
= 7481 6876
* 384 1
= 7483 2944
spec 66 247 1271
spec 7484 1 7485
refl 7480
law 7487
subst 7482 1554 1555 7486 7488
+ 1 1396
= 7478 7490
= 7477 1
* 127 1555
* 247 385
= 7494 1
* 3078 247
* 646 1
* 5 1554
= 7497 7498
spec 85 127 3074
spec 7499 247 7500
* 2159 247
* 3089 384
= 7503 2944
spec 1556 1 1557
refl 7502
law 7506
subst 7504 2159 3078 7505 7507
= 1 7503
* 1396 1
* 384 59
= 7510 7511
all 7512
spec 86 127 1271
spec 7513 1 7514
spec 3092 247 7515
subst 7509 7502 7493 7516 7507
subst 7495 7502 7496 7508 7517
subst 7495 7496 6840 7501 7518
* 127 1554
* 247 1396
= 7521 1554
refl 7520
law 7523
subst 7522 1554 1555 7486 7524
* 6856 1
* 247 7483
= 7526 7527
spec 7513 247 7514
spec 7528 1 7529
subst 7492 7520 7493 7525 7530
subst 7492 7493 6840 7519 7531
refl 7476
law 7533
subst 7491 7475 6840 7532 7534
subst 7479 7480 6971 7489 7535
* 6967 1
+ 7526 7483
= 7537 7538
* 7126 1
* 6895 1
+ 7541 59
= 7540 7542
all 7543
spec 80 6839 1271
spec 7544 247 7545
spec 7539 1 7546
subst 7474 7476 6971 7536 7547
refl 7471
law 7549
subst 7473 7466 6971 7548 7550
+ 1 7468
= 7469 7552
spec 56 1 1271
refl 7467
law 7555
subst 7553 55 1 7554 7556
subst 7470 7471 6972 7551 7557
* 6968 1
+ 55 7537
= 7559 7560
spec 7175 6963 7176
spec 7561 1 7562
subst 7465 7467 6972 7558 7563
= 6831 64
subst 7565 5735 6964 7208 6834
subst 7462 7463 6972 7564 7566
refl 7459
law 7568
subst 7461 6578 6972 7567 7569
+ 1 6831
= 6837 7571
= 6828 1
= 6828 6960
= 6827 1
= 6827 70
refl 6821
law 7577
subst 7576 5735 6964 7208 7578
subst 7575 6998 6851 7043 7579
refl 6822
law 7581
subst 7574 6821 6851 7580 7582
subst 7573 6879 6844 6917 7583
+ 6822 6578
refl 7585
law 7586
subst 7572 6822 6844 7584 7587
subst 6838 7459 7224 7570 7588
subst 6838 7224 6847 7458 7589
subst 6838 6847 6815 7223 7590
subst 6830 6578 17 6836 7591
subst 6820 6822 384 6826 7592
mp 6816 6817 7593
intro 7594
mp 6813 1271 7595
intro 7596
gen 7597
mp 6807 1271 7598
intro 7599
dne 7600
mp 6804 1271 7601
intro 7602
gen 7603
mp 339 6799 7604
intro 7605
dne 7606
mp 838 6793 7607
intro 7608
intro 7609
intro 7610
gen 7611
gen 7612
gen 7613
gen 7614
gen 7615
mp 848 6786 7616
intro 7617
+ 2738 17
* 600 7619
+ 112 7620
= 7621 1
* 5 112
* 1 7623
* 17 112
* 1 7625
* 112 112
* 17 7627
* 1 7628
+ 17 7625
+ 5 7630
+ 7629 7631
+ 7626 7632
+ 7624 7633
+ 64 7634
* 5 7619
+ 7636 112
* 7637 216
+ 7638 17
= 1 7639
= 7639 1
+ 7629 7630
+ 7626 7642
+ 7624 7643
+ 64 7644
+ 7645 5
* 5 17
* 5 4034
* 112 127
* 5 7649
* 127 127
* 112 7651
* 5 7652
+ 112 7649
+ 7653 7654
+ 7650 7655
+ 7648 7656
+ 7647 7657
+ 7658 17
= 7659 1
+ 7644 5
+ 64 7661
+ 7657 17
+ 7647 7663
+ 7647 1
= 7664 7665
= 7663 1
+ 7643 5
+ 7624 7668
+ 7656 17
+ 7648 7670
+ 7648 1
= 7671 7672
= 7670 1
+ 7642 5
+ 7626 7675
+ 7655 17
+ 7650 7677
+ 7650 1
= 7678 7679
= 7677 1
+ 7630 5
+ 7629 7682
+ 7654 17
+ 7653 7684
+ 7653 1
= 7685 7686
= 7684 1
+ 5 7625
+ 17 7689
+ 112 25
+ 17 113
= 7691 7692
spec 3208 5 3209
spec 7693 7625 7694
+ 7625 5
+ 17 7696
+ 7649 17
+ 112 7698
= 7699 113
+ 7649 1
+ 1 7649
= 7701 7702
spec 15 7625 1271
spec 7703 5 7704
refl 7697
law 7706
subst 7700 7696 7689 7705 7707
+ 7654 1
+ 112 7701
= 7709 7710
spec 3227 7625 3228
spec 7711 5 7712
subst 7688 7697 7690 7708 7713
subst 7688 7690 7631 7695 7714
refl 7683
law 7716
subst 7687 7682 7631 7715 7717
+ 7655 1
+ 7653 7709
= 7719 7720
* 247 247
* 127 7722
* 17 7723
+ 7724 5
+ 7725 1
+ 7724 8
= 7726 7727
all 7728
spec 23 7629 1271
spec 7729 7630 7730
spec 7721 5 7731
subst 7681 7683 7632 7718 7732
refl 7676
law 7734
subst 7680 7675 7632 7733 7735
+ 7656 1
+ 7650 7719
= 7737 7738
* 17 6839
+ 7740 5
+ 7741 1
+ 7740 8
= 7742 7743
all 7744
spec 23 7626 1271
spec 7745 7642 7746
spec 7739 5 7747
subst 7674 7676 7633 7736 7748
refl 7669
law 7750
subst 7673 7668 7633 7749 7751
+ 7657 1
+ 7648 7737
= 7753 7754
* 17 1021
+ 7756 5
+ 7757 1
+ 7756 8
= 7758 7759
all 7760
spec 23 7624 1271
spec 7761 7643 7762
spec 7755 5 7763
subst 7667 7669 7634 7752 7764
refl 7662
law 7766
subst 7666 7661 7634 7765 7767
+ 7658 1
+ 7647 7753
= 7769 7770
+ 7696 1
+ 7625 8
= 7772 7773
all 7774
spec 23 64 1271
spec 7775 7644 7776
spec 7771 5 7777
subst 7660 7662 7635 7768 7778
= 7639 42
= 7638 1
+ 7626 17
+ 64 7782
* 7783 3146
+ 7650 112
+ 7647 7785
* 7786 3200
= 7787 1
+ 64 7624
+ 7789 7643
+ 7647 7648
+ 7791 1
+ 7647 7672
= 7792 7793
spec 7775 7624 7776
spec 7794 7643 7795
* 64 3146
* 7782 3146
+ 7797 7798
* 7647 3200
* 7785 3200
+ 7800 7801
= 7802 1
+ 7789 7798
+ 7791 7801
= 7805 7792
= 7801 1
+ 7626 7629
+ 7808 7630
+ 7650 7653
+ 7810 1
+ 7650 7686
= 7811 7812
spec 7745 7629 7746
spec 7813 7630 7814
* 7626 3146
* 17 3146
+ 7816 7817
* 7650 3200
* 112 3200
+ 7819 7820
= 7821 1
+ 7808 7817
+ 7810 7820
= 7824 7811
= 7820 1
+ 7011 7625
* 112 51
+ 7828 7649
= 7829 7702
spec 53 17 1271
refl 7827
law 7832
subst 7830 7011 17 7831 7833
* 112 222
+ 7828 678
= 7835 7836
* 127 8
+ 1380 2159
= 7838 7839
all 7840
spec 74 17 1271
spec 7841 51 7842
spec 7837 112 7843
subst 7826 7827 7630 7834 7844
refl 7823
law 7846
subst 7825 7817 7630 7845 7847
+ 1 7820
= 7821 7849
= 7819 1
* 7626 51
* 7626 112
+ 7852 7853
* 7650 51
* 7650 127
+ 7855 7856
= 7857 1
+ 7626 7853
+ 7650 7856
= 7860 7679
= 7856 1
* 7625 112
* 1 7863
* 7649 127
* 5 7865
= 7866 59
* 7649 1
* 112 2159
= 7868 7869
all 3088
spec 86 17 1271
spec 7871 112 7872
spec 7870 112 7873
refl 7864
law 7875
subst 7867 7863 7628 7874 7876
* 7650 1
* 5 7868
= 7878 7879
spec 85 7625 3074
spec 7880 112 7881
subst 7862 7864 7629 7877 7882
refl 7859
law 7884
subst 7861 7853 7629 7883 7885
+ 1 7856
= 7857 7887
spec 53 7626 1271
refl 7854
law 7890
subst 7888 7852 7626 7889 7891
subst 7858 7859 7808 7886 7892
* 7650 222
+ 7855 7878
= 7894 7895
* 7740 8
* 7740 5
* 7740 1
+ 7898 7899
= 7897 7900
all 7901
spec 74 7626 1271
spec 7902 51 7903
spec 7896 112 7904
subst 7851 7854 7808 7893 7905
refl 7818
law 7907
subst 7850 7816 7808 7906 7908
subst 7822 7823 7809 7848 7909
* 7785 1
+ 7878 678
= 7911 7912
* 7741 1
+ 7899 59
= 7914 7915
all 7916
spec 80 7626 1271
spec 7917 17 7918
spec 7913 3146 7919
subst 7807 7818 7809 7910 7920
subst 7807 7809 7643 7815 7921
refl 7804
law 7923
subst 7806 7798 7643 7922 7924
+ 1 7801
= 7802 7926
= 7800 1
* 64 51
* 64 112
+ 7929 7930
* 7647 51
* 7647 127
+ 7932 7933
= 7934 1
+ 64 7930
+ 7647 7933
= 7937 7665
* 7647 1
* 5 70
= 7939 7940
spec 85 5 3074
spec 7941 112 7942
refl 7936
law 7944
subst 7938 7930 7624 7943 7945
+ 1 7933
= 7934 7947
spec 53 64 1271
refl 7931
law 7950
subst 7948 7929 64 7949 7951
subst 7935 7936 7789 7946 7952
* 7647 222
+ 7932 7939
= 7954 7955
* 7625 8
* 7625 5
* 7625 1
+ 7958 7959
= 7957 7960
all 7961
spec 74 64 1271
spec 7962 51 7963
spec 7956 112 7964
subst 7928 7931 7789 7953 7965
refl 7799
law 7967
subst 7927 7797 7789 7966 7968
subst 7803 7804 7790 7925 7969
* 7786 1
+ 7939 7911
= 7971 7972
* 7696 1
+ 7959 59
= 7974 7975
all 7976
spec 80 64 1271
spec 7977 7782 7978
spec 7973 3146 7979
subst 7788 7799 7790 7970 7980
subst 7788 7790 7645 7796 7981
* 7783 268
* 7786 216
= 7984 7971
= 216 1
spec 7401 51 7402
= 1 3212
= 3212 1
= 7186 193
add0 112
law 7991
refl 3179
law 7993
subst 7990 2863 112 7992 7994
addS 112 0
law 7996
subst 7989 3179 268 7995 7997
refl 3176
law 7999
subst 7988 3176 268 7998 8000
subst 7986 3176 3146 7987 8001
refl 7983
law 8003
subst 7985 268 3146 8002 8004
* 1 216
= 7638 8006
= 7637 1
+ 64 7626
+ 8009 17
+ 7647 7650
+ 8011 1
+ 7647 7679
= 8012 8013
spec 7775 7626 7776
spec 8014 17 8015
= 7637 3172
= 7636 1
* 1 7689
* 5 25
+ 7647 59
= 8020 8021
spec 73 5 7061
spec 8022 7625 8023
= 7636 59
= 7619 1
= 7619 42
spec 3079 17 3080
refl 817
law 8029
subst 8027 727 7625 8028 8030
subst 8026 7696 7689 7705 8031
refl 820
law 8033
subst 8025 817 7689 8032 8034
subst 8018 8019 8009 8024 8035
refl 821
law 8037
subst 8017 820 8009 8036 8038
subst 8008 8010 7783 8016 8039
refl 822
law 8041
subst 8007 821 7783 8040 8042
subst 7781 7983 7784 8005 8043
subst 7781 7784 7645 7982 8044
refl 823
law 8046
subst 7780 822 7645 8045 8047
subst 7641 7646 7635 7779 8048
subst 7640 823 7635 8049 8047
+ 7629 7689
+ 7626 8051
+ 7624 8052
+ 64 8053
+ 17 8054
+ 17 7649
+ 7653 8056
+ 7650 8057
+ 7648 8058
+ 7647 8059
+ 112 8060
= 8061 1
+ 17 8053
+ 64 8063
+ 112 8059
+ 7647 8065
= 8066 7665
= 8065 1
+ 17 8052
+ 7624 8069
+ 112 8058
+ 7648 8071
= 8072 7672
= 8071 1
+ 17 8051
+ 7626 8075
+ 112 8057
+ 7650 8077
= 8078 7679
= 8077 1
+ 7629 7690
+ 112 8056
+ 7653 8082
= 8083 7686
refl 8081
law 8085
subst 8084 7690 7631 7695 8086
+ 112 7686
+ 7653 113
= 8088 8089
spec 3208 7629 3209
spec 8090 7689 8091
subst 8080 8081 7632 8087 8092
refl 8076
law 8094
subst 8079 8075 7632 8093 8095
+ 112 7679
+ 7650 113
= 8097 8098
spec 3208 7626 3209
spec 8099 8051 8100
subst 8074 8076 7633 8096 8101
refl 8070
law 8103
subst 8073 8069 7633 8102 8104
+ 112 7672
+ 7648 113
= 8106 8107
spec 3208 7624 3209
spec 8108 8052 8109
subst 8068 8070 7634 8105 8110
refl 8064
law 8112
subst 8067 8063 7634 8111 8113
+ 112 7665
+ 7647 113
= 8115 8116
spec 3208 64 3209
spec 8117 8053 8118
subst 8062 8064 7635 8114 8119
= 7621 113
= 7620 1
+ 1 569
+ 51 8123
* 8124 7689
+ 5 1270
+ 51 8126
* 8127 8056
= 8128 1
+ 7624 7808
+ 64 8130
+ 7689 8131
+ 7648 7810
+ 7647 8133
+ 8056 8134
= 8135 1
+ 7629 7625
+ 7626 8137
+ 7624 8138
+ 64 8139
+ 5 8140
+ 7653 7649
+ 7650 8142
+ 7648 8143
+ 7647 8144
+ 17 8145
= 8146 1
+ 5 8139
+ 64 8148
+ 17 8144
+ 7647 8150
= 8151 7665
= 8150 1
+ 5 8138
+ 7624 8154
+ 17 8143
+ 7648 8156
= 8157 7672
= 8156 1
+ 5 8137
+ 7626 8160
+ 17 8142
+ 7650 8162
= 8163 7679
+ 17 7686
+ 7653 25
= 8165 8166
spec 7255 7629 7256
spec 8167 7625 8168
refl 8161
law 8170
subst 8164 8160 8051 8169 8171
+ 17 7679
+ 7650 25
= 8173 8174
spec 7255 7626 7256
spec 8175 8137 8176
subst 8159 8161 8052 8172 8177
refl 8155
law 8179
subst 8158 8154 8052 8178 8180
+ 17 7672
+ 7648 25
= 8182 8183
spec 7255 7624 7256
spec 8184 8138 8185
subst 8153 8155 8053 8181 8186
refl 8149
law 8188
subst 8152 8148 8053 8187 8189
+ 17 7665
+ 7647 25
= 8191 8192
spec 7255 64 7256
spec 8193 8139 8194
subst 8147 8149 8054 8190 8195
+ 7625 8131
+ 5 8197
+ 7649 8134
+ 17 8199
= 8200 25
= 8199 1
+ 7625 8130
+ 64 8203
+ 7649 8133
+ 7647 8205
= 8206 7665
= 8205 1
+ 7625 7808
+ 7624 8209
+ 7649 7810
+ 7648 8211
= 8212 7672
= 8211 1
+ 7625 7629
+ 7626 8215
+ 7649 7653
+ 7650 8217
= 8218 7679
spec 7703 7629 7704
refl 8216
law 8221
subst 8219 8215 8137 8220 8222
+ 7649 7679
+ 7650 7701
= 8224 8225
+ 6839 8
+ 6839 1
+ 5 8228
= 8227 8229
all 8230
spec 34 7625 1271
spec 8231 7626 8232
spec 8226 7629 8233
subst 8214 8216 8138 8223 8234
refl 8210
law 8236
subst 8213 8209 8138 8235 8237
+ 7649 7672
+ 7648 7701
= 8239 8240
spec 8231 7624 8232
spec 8241 7808 8242
subst 8208 8210 8139 8238 8243
refl 8204
law 8245
subst 8207 8203 8139 8244 8246
+ 7649 7665
+ 7647 7701
= 8248 8249
spec 8231 64 8232
spec 8250 8130 8251
subst 8202 8204 8140 8247 8252
refl 8198
law 8254
subst 8201 8197 8140 8253 8255
+ 8056 1
+ 17 7701
= 8257 8258
spec 6913 7625 6914
spec 8259 8131 8260
subst 8136 8198 8141 8256 8261
subst 8136 8141 8054 8196 8262
* 51 7689
* 8123 7689
+ 8264 8265
* 51 8056
* 8126 8056
+ 8267 8268
= 8269 1
+ 7689 8265
+ 8056 8268
= 8272 8257
= 8268 1
+ 7624 7629
+ 8009 8275
+ 7648 7653
+ 8011 8277
= 8278 1
+ 7626 8275
+ 64 8280
+ 7650 8277
+ 7647 8282
= 8283 7665
+ 7650 7672
+ 7648 7679
= 8285 8286
+ 7740 1
+ 5 8288
= 7743 8289
all 8290
spec 34 7626 1271
spec 8291 7624 8292
spec 8287 7629 8293
refl 8281
law 8295
subst 8284 8280 8130 8294 8296
spec 8014 8275 8015
subst 8279 8281 8131 8297 8298
* 569 7689
+ 8019 8300
* 5 8056
* 1270 8056
+ 8302 8303
= 8304 1
+ 8009 8300
+ 8011 8303
= 8307 8012
= 8303 1
* 569 5
* 569 7625
+ 8310 8311
* 1270 17
* 1270 7649
+ 8313 8314
= 8315 1
+ 7624 8311
+ 7648 8314
= 8318 7672
= 8314 1
* 112 7625
* 1 8321
* 127 7649
* 5 8323
= 8324 59
= 8323 1
* 727 112
* 2738 127
= 8328 3078
refl 8327
law 8330
subst 8329 727 7625 8028 8331
= 1 8328
* 2738 1
* 127 678
= 8334 8335
spec 3093 17 3094
spec 8336 112 8337
subst 8333 8327 8321 8338 8331
subst 8326 8327 7863 8332 8339
subst 8326 7863 7628 7874 8340
refl 8322
law 8342
subst 8325 8321 7628 8341 8343
spec 3073 7625 3075
subst 8320 8322 7629 8344 8345
refl 8317
law 8347
subst 8319 8311 7629 8346 8348
+ 1 8314
= 8315 8350
= 8313 1
* 1 148
* 5 146
= 8354 59
spec 3079 5 3080
refl 8353
law 8357
subst 8355 148 7623 8356 8358
spec 3073 5 3075
subst 8352 8353 7624 8359 8360
refl 8312
law 8362
subst 8351 8310 7624 8361 8363
subst 8316 8317 8275 8349 8364
* 1270 25
+ 8313 3071
= 8366 8367
* 1233 8
* 1233 5
* 1233 1
+ 8370 8371
= 8369 8372
all 8373
spec 74 569 1271
spec 8374 5 8375
spec 8368 7625 8376
subst 8309 8312 8275 8365 8377
refl 8306
law 8379
subst 8308 8300 8275 8378 8380
+ 1 8303
= 8304 8382
refl 8301
law 8384
subst 8383 8019 8009 8024 8385
subst 8305 8306 8276 8381 8386
* 8126 1
+ 59 3071
= 8388 8389
spec 79 569 7087
spec 8390 7689 8391
subst 8274 8301 8276 8387 8392
subst 8274 8276 8131 8299 8393
refl 8271
law 8395
subst 8273 8265 8131 8394 8396
+ 1 8268
= 8269 8398
= 8267 1
* 51 7625
+ 365 8401
* 51 7649
+ 1275 8403
= 8404 1
+ 5 8401
+ 17 8403
= 8407 25
spec 56 7625 1271
refl 8406
law 8410
subst 8408 8401 7625 8409 8411
+ 1 8403
= 8404 8413
refl 8402
law 8415
subst 8414 365 5 1333 8416
subst 8405 8406 7689 8412 8417
* 51 25
+ 1275 55
= 8419 8420
* 51 8
+ 365 55
= 8422 8423
all 8424
spec 74 51 1271
spec 8425 5 8426
spec 8421 7625 8427
subst 8400 8402 7689 8418 8428
refl 8266
law 8430
subst 8399 8264 7689 8429 8431
subst 8270 8271 8132 8397 8432
* 8127 1
+ 55 8388
= 8434 8435
spec 7175 8123 7176
spec 8436 7689 8437
subst 8129 8266 8132 8433 8438
subst 8129 8132 8054 8263 8439
* 8124 817
* 8127 7619
= 8442 8434
refl 8441
law 8444
subst 8443 817 7689 8032 8445
* 1 7619
= 7620 8447
= 600 1
+ 8123 51
+ 8126 51
= 8451 1
+ 51 569
+ 1 8453
+ 5 222
+ 51 8
= 8455 8456
spec 34 1 1271
spec 33 51 8458
spec 8457 569 8459
+ 569 51
+ 1 8461
+ 1270 51
+ 5 8463
= 8464 8
+ 1270 1
+ 1 1270
= 8466 8467
spec 15 569 1271
spec 8468 51 8469
refl 8462
law 8471
subst 8465 8461 8453 8470 8472
+ 8126 1
+ 5 8466
= 8474 8475
spec 22 569 6956
spec 8476 51 8477
subst 8452 8462 8454 8473 8478
subst 8452 8454 8124 8460 8479
s 8123
= 1 8451
+ 8123 0
s 8483
+ 8126 0
s 8485
= 8486 193
add0 8123
law 8488
refl 8484
law 8490
subst 8487 8483 8123 8489 8491
addS 8123 0
law 8493
subst 8452 8484 8481 8492 8494
refl 8450
law 8496
subst 8482 8450 8481 8495 8497
= 600 193
= 253 1
* 3146 1
* 3200 5
= 8502 1
+ 55 678
+ 365 1380
= 8505 1
+ 1 678
+ 5 1380
= 8508 8
refl 8507
law 8510
subst 8509 678 569 3081 8511
+ 1 1380
= 8505 8513
refl 8504
law 8515
subst 8514 55 1 7554 8516
subst 8506 8507 8123 8512 8517
* 3200 1
+ 55 2159
= 8519 8520
spec 7175 112 7176
spec 8521 1 8522
subst 8503 8504 8123 8518 8523
= 253 64
refl 273
law 8526
subst 8525 268 3146 8002 8527
subst 8500 8501 8123 8524 8528
refl 816
law 8530
subst 8499 273 8123 8529 8531
subst 8449 8481 8450 8498 8532
subst 8449 8450 8124 8480 8533
refl 818
law 8535
subst 8448 816 8124 8534 8536
subst 8122 8441 8125 8446 8537
subst 8122 8125 8054 8440 8538
refl 819
law 8540
subst 8121 818 8054 8539 8541
subst 7622 8055 7635 8120 8542
subst 7622 7635 823 8050 8543
gen 8544
gen 8545
gen 8546
gen 8547
mp 828 7618 8548
intro 8549
imp 797 6351
all 8551
imp 8552 89
all 8553
imp 8554 89
imp 204 8555
all 8556
spec 8556 1 1271
spec 92 1 1271
mp 92 8558 8559
intro 8560
imp 285 6351
all 8562
imp 8563 89
all 8564
imp 8565 89
imp 243 8566
imp 8556 8567
all 8568
= 7 0
imp 8570 89
all 8571
imp 8572 89
imp 8573 806
all 8574
imp 8575 89
all 8576
imp 8577 89
imp 97 8578
ind 8556
* 6 112
s 8581
* 8582 1
* 301 0
s 8584
= 8583 8585
imp 8586 89
all 8587
imp 8588 89
imp 8573 8589
all 8590
spec 8576 0 1271
spec 181 1 1271
imp 97 186
imp 383 8594
= 408 17
imp 8596 89
all 8597
imp 8598 89
imp 108 1256
imp 8599 8600
all 8601
spec 125 193 1271
spec 8602 0 8603
spec 8595 1 8604
mp 8573 8605 1271
spec 97 1 1271
mp 97 8606 8607
mp 180 8593 8608
intro 8609
dne 8610
intro 8611
gen 8612
mp 8591 8592 8613
intro 8614
intro 8615
mp 8579 8580 8616
spec 6285 5 6286
mp 102 8618 6288
mp 243 8619 1271
mp 204 1271 8620
= 7 216
imp 8622 89
all 8623
imp 8624 89
* 5766 17
s 8626
= 6361 8627
imp 8628 89
all 8629
imp 8630 89
imp 8625 8631
all 8632
imp 8633 89
all 8634
imp 8635 89
* 758 5
= 8637 6579
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
= 113 112
imp 8644 89
all 8645
imp 8646 89
* 872 5
= 8648 6591
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 6342 8655
imp 6517 8656
imp 5764 8657
imp 1223 8658
imp 5316 5810
imp 584 8660
all 8661
* 949 5
s 6617
= 8663 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 243 8671
imp 5891 8672
imp 8662 8673
imp 1605 8674
all 8675
= 59 522
imp 8677 89
all 8678
imp 8679 89
imp 742 8680
imp 584 8681
all 8682
* 981 5
* 5004 1
s 8685
= 8684 8686
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 243 8693
imp 753 8694
imp 8683 8695
imp 1684 8696
all 8697
all 8698
spec 774 112 1271
spec 8699 17 8700
spec 8676 17 8701
spec 8659 5 8702
mp 738 8703 1271
mp 749 8704 1271
spec 92 17 1271
mp 8647 8705 8706
mp 1003 8707 1271
= 7 248
imp 8709 89
all 8710
imp 8711 89
* 6722 17
s 8713
= 6754 8714
imp 8715 89
all 8716
imp 8717 89
imp 8712 8718
all 8719
imp 8720 89
all 8721
imp 8722 89
= 7 465
imp 8724 89
all 8725
imp 8726 89
* 6035 1
* 6066 17
s 8729
= 8728 8730
imp 8731 89
all 8732
imp 8733 89
imp 8727 8734
all 8735
imp 8736 89
all 8737
imp 8738 89
* 127 8714
+ 8740 17
* 6722 8741
s 8742
= 6754 8743
imp 8744 89
all 8745
imp 8746 89
imp 8712 8747
all 8748
* 17 6579
+ 8750 1
spec 8737 8751 1271
* 981 1
= 8753 5
imp 8754 89
all 8755
imp 8756 89
s 6831
* 6415 8758
* 112 8758
+ 8760 5
* 5766 8761
s 8762
= 1 8743
* 6722 1
s 8765
* 127 8766
+ 8767 1
* 6722 8768
s 8769
* 6724 8766
= 8770 8771
* 6066 1
s 8773
* 5 8774
+ 8775 1
* 6066 8776
s 8777
* 6066 5
s 8779
* 8780 8774
= 8778 8781
all 8782
spec 785 5766 1271
spec 8783 112 8784
spec 8772 5 8785
refl 8763
law 8787
subst 8764 8763 8759 8786 8788
= 1 127
imp 8790 89
* 6724 8714
= 6754 8792
imp 8793 89
all 8794
imp 8795 89
* 6066 247
s 8797
= 8753 8798
imp 8799 89
all 8800
imp 8801 89
* 8798 5
= 8753 8803
imp 8804 89
all 8805
imp 8806 89
imp 8802 8807
= 6674 17
imp 8809 89
all 8810
imp 8811 89
= 6674 69
imp 8813 89
all 8814
imp 8815 89
imp 8812 8816
all 8817
* 193 384
s 8819
spec 689 8820 1271
spec 8818 6415 8821
spec 8808 8758 8822
= 7 247
imp 8824 89
all 8825
imp 8826 89
= 8728 8798
imp 8828 89
all 8829
imp 8830 89
imp 6751 8831
spec 8832 1 1271
spec 210 1 1271
spec 209 127 8834
spec 692 1 1271
spec 691 127 8836
mp 8712 8837 1271
mp 5155 8835 8838
mp 8791 8839 1271
mp 8827 8833 8840
mp 6758 8823 8841
mp 8796 1271 8842
intro 8843
* 6066 112
s 8845
* 8798 8846
= 8728 8847
imp 8848 89
all 8849
imp 8850 89
subst 2120 1 127 1271 2122
* 465 522
s 8853
* 8854 1
= 8855 5
imp 8856 89
all 8857
imp 8858 89
* 8758 6415
= 1 8792
* 6724 1
* 1 6724
= 8862 8863
spec 66 6415 1271
spec 8864 8758 8865
refl 8759
law 8867
subst 8861 8759 8860 8866 8868
* 4974 1
= 8870 8714
imp 8871 89
all 8872
imp 8873 89
= 8855 8846
imp 8875 89
all 8876
imp 8877 89
* 8846 5
= 8855 8879
imp 8880 89
all 8881
imp 8882 89
imp 8878 8883
* 1459 986
s 8885
* 8886 1
= 8887 17
imp 8888 89
all 8889
imp 8890 89
= 8887 69
imp 8892 89
all 8893
imp 8894 89
imp 8891 8895
all 8896
spec 689 4945 1271
spec 8897 8758 8898
spec 8884 6415 8899
* 4945 17
= 8901 8758
spec 8872 17 1271
mp 8902 8903 1271
intro 8904
mp 8874 8900 8905
subst 8859 8860 8759 8869 8906
subst 8851 127 1 8852 8907
mp 8796 1271 8908
intro 8909
mp 8791 8844 8910
intro 8911
dne 8912
subst 8757 8759 8763 8789 8913
intro 8914
gen 8915
mp 8749 8752 8916
intro 8917
mp 8739 1271 8918
intro 8919
gen 8920
mp 8640 1271 8921
intro 8922
dne 8923
mp 8723 1271 8924
intro 8925
gen 8926
mp 8643 8708 8927
intro 8928
dne 8929
mp 8636 1271 8930
intro 8931
gen 8932
mp 8554 8621 8933
intro 8934
dne 8935
intro 8936
intro 8937
gen 8938
mp 8569 8617 8939
mp 8557 8561 8940
intro 8941
intro 8942
gen 8943
gen 8944
mp 815 8550 8945
intro 8946
s 148
* 17 8948
+ 8949 5
* 112 8950
s 8951
= 8952 1
* 17 17
* 5 8954
* 1 8955
+ 3866 7647
+ 8956 8957
+ 51 8958
s 727
* 8960 8948
= 1 8961
= 8961 1
+ 51 7647
+ 51 3866
* 8964 8965
+ 51 7625
+ 51 7623
* 8967 8968
= 8969 1
+ 8956 7647
+ 8965 8971
* 5 7628
+ 8973 7625
+ 8968 8974
= 8975 1
+ 3866 8971
+ 51 8977
+ 7623 8974
+ 51 8979
= 8980 222
+ 8973 1
+ 7623 8982
+ 7623 1
+ 8973 8984
= 8983 8985
+ 4034 8
+ 4034 1
+ 5 8988
= 8987 8989
all 8990
spec 34 3866 1271
spec 8991 8956 8992
spec 8986 7647 8993
refl 8978
law 8995
subst 8981 8977 8958 8994 8996
+ 8968 1
+ 51 8984
= 8998 8999
+ 1306 1
= 9001 8456
all 9002
spec 23 51 1271
spec 9003 3866 9004
spec 9000 8971 9005
subst 8976 8978 8959 8997 9006
* 51 8965
* 7647 8965
+ 9008 9009
* 51 8968
* 7625 8968
+ 9011 9012
= 9013 1
+ 8965 9009
+ 8968 9012
= 9016 8998
= 9012 1
+ 7647 8956
+ 7625 1
+ 1 7625
= 9020 9021
spec 15 7647 1271
spec 9022 8956 9023
* 7647 3866
+ 7932 9025
* 7625 51
* 7625 7623
+ 9027 9028
= 9029 1
+ 7647 9025
+ 7625 9028
= 9032 9020
= 9028 1
* 1 8954
* 5 9035
* 5 7627
* 17 9037
= 9038 1
* 64 8954
spec 7941 8954 7942
* 59 8954
* 69 7627
* 1 7627
= 9043 9044
= 70 3866
spec 66 5 1271
spec 9046 1 9047
refl 9042
law 9049
subst 9045 59 64 9048 9050
= 1 9043
* 148 1
* 112 59
= 9053 9054
all 9055
spec 86 5 1271
spec 9056 1 9057
spec 84 8954 9058
subst 9052 9042 9036 9059 9050
subst 9039 9042 9040 9051 9060
subst 9039 9040 8956 9041 9061
* 17 3866
* 5 9063
* 112 7623
* 17 9065
= 9066 70
= 9065 1
* 3866 17
* 7623 1
* 5 678
= 9070 9071
spec 85 17 3074
spec 9072 17 9073
* 70 17
* 148 112
= 9076 569
= 678 569
spec 66 17 1271
spec 9078 1 9079
refl 9075
law 9081
subst 9077 70 3866 9080 9082
= 1 9076
spec 7871 1 7872
spec 9055 17 9085
subst 9084 9075 9063 9086 9082
subst 9068 9075 9069 9083 9087
subst 9068 9069 9035 9074 9088
refl 9064
law 9090
subst 9067 9063 9035 9089 9091
* 17 678
= 7959 9093
spec 9056 17 9057
spec 9094 3866 9095
subst 9034 9064 9036 9092 9096
subst 9034 9036 8956 9062 9097
refl 9031
law 9099
subst 9033 9025 8956 9098 9100
+ 1 9028
= 9029 9102
spec 53 7647 1271
refl 9026
law 9105
subst 9103 7932 7647 9104 9106
subst 9030 9031 9019 9101 9107
* 7625 222
+ 9027 7959
= 9109 9110
* 7649 8
* 7649 5
+ 9113 7868
= 9112 9114
all 9115
spec 74 7647 1271
spec 9116 51 9117
spec 9111 3866 9118
subst 9018 9026 9019 9108 9119
subst 9018 9019 8971 9024 9120
refl 9015
law 9122
subst 9017 9009 8971 9121 9123
+ 1 9012
= 9013 9125
= 9011 1
* 51 51
* 51 3866
+ 9128 9129
* 51 7623
+ 9128 9131
= 9132 1
+ 51 9129
+ 51 9131
= 9135 222
spec 56 3866 1271
refl 9134
law 9138
subst 9136 9129 3866 9137 9139
+ 1 9131
= 9132 9141
spec 56 51 1271
refl 9130
law 9144
subst 9142 9128 51 9143 9145
subst 9133 9134 8965 9140 9146
* 51 222
+ 9128 55
= 9148 9149
spec 8425 51 8426
spec 9150 3866 9151
subst 9127 9130 8965 9147 9152
refl 9010
law 9154
subst 9126 9008 8965 9153 9155
subst 9014 9015 8972 9124 9156
* 8967 1
+ 55 7959
= 9158 9159
spec 7175 7647 7176
spec 9160 8965 9161
subst 8970 9010 8972 9157 9162
subst 8970 8972 8959 9007 9163
* 8964 776
* 8967 8948
= 9166 9158
= 8948 1
+ 3866 51
+ 1 7623
= 8984 9170
spec 15 3866 1271
spec 9171 51 9172
s 3866
+ 7623 51
= 1 9175
= 9175 1
+ 3866 0
s 9178
+ 7623 0
s 9180
= 9181 193
add0 3866
law 9183
refl 9179
law 9185
subst 9182 9178 3866 9184 9186
addS 3866 0
law 9188
subst 9177 9179 9174 9187 9189
refl 9169
law 9191
subst 9176 9169 9174 9190 9192
= 8948 193
refl 776
law 9195
subst 9194 70 3866 9080 9196
subst 9168 9174 9169 9193 9197
subst 9168 9169 8965 9173 9198
refl 9165
law 9200
subst 9167 776 8965 9199 9201
* 1 8948
= 8961 9203
= 8960 1
+ 7647 51
spec 9022 51 9023
s 7647
+ 7625 51
= 1 9209
= 9209 1
+ 7647 0
s 9212
+ 7625 0
s 9214
= 9215 193
add0 7647
law 9217
refl 9213
law 9219
subst 9216 9212 7647 9218 9220
addS 7647 0
law 9222
subst 9211 9213 9208 9221 9223
refl 9206
law 9225
subst 9210 9206 9208 9224 9226
= 8960 193
spec 9078 5 9079
refl 781
law 9230
subst 9228 69 7647 9229 9231
subst 9205 9208 9206 9227 9232
subst 9205 9206 8964 9207 9233
refl 782
law 9235
subst 9204 781 8964 9234 9236
subst 8963 9165 8966 9202 9237
subst 8963 8966 8959 9164 9238
subst 8962 782 8959 9239 9236
+ 8958 51
+ 7623 7625
+ 8973 9242
+ 9243 51
= 9244 1
+ 51 8957
+ 8956 9246
+ 8973 222
+ 51 8982
= 9248 9249
* 17 7652
+ 9251 8
+ 9251 1
+ 5 9253
= 9252 9254
all 9255
spec 34 8956 1271
spec 9256 51 9257
spec 9250 8957 9258
+ 8957 51
+ 8956 9260
+ 9242 51
+ 8973 9262
= 9263 8982
= 9262 1
+ 3866 8964
+ 7623 222
= 9267 8999
spec 8991 51 8992
spec 9268 7647 9269
+ 3866 9206
+ 7623 9209
= 9272 8984
refl 9271
law 9274
subst 9273 9206 8964 9207 9275
+ 9242 1
+ 7623 9020
= 9277 9278
+ 4034 5
+ 9280 1
= 9281 8987
all 9282
spec 23 3866 1271
spec 9283 7647 9284
spec 9279 51 9285
subst 9265 9271 9266 9276 9286
subst 9265 9266 9246 9270 9287
refl 9261
law 9289
subst 9264 9260 9246 9288 9290
+ 9243 1
+ 8973 9277
= 9292 9293
+ 9251 5
+ 9295 1
= 9296 9252
all 9297
spec 23 8956 1271
spec 9298 8957 9299
spec 9294 51 9300
subst 9245 9261 9247 9291 9301
subst 9245 9247 8959 9259 9302
s 8958
= 1 9244
+ 8958 0
s 9306
+ 9243 0
s 9308
= 9309 193
add0 8958
law 9311
refl 9307
law 9313
subst 9310 9306 8958 9312 9314
addS 8958 0
law 9316
subst 9245 9307 9304 9315 9317
refl 9241
law 9319
subst 9305 9241 9304 9318 9320
= 8952 193
= 8951 1
* 1 7647
+ 9324 5
+ 1 9325
* 17 9326
* 5 7625
+ 9328 17
+ 5 9329
* 112 9330
= 9331 1
* 17 9325
+ 70 9333
* 112 9329
+ 148 9335
= 9336 1
+ 3866 9333
+ 7623 9335
= 9339 8984
= 9335 1
* 17 9324
+ 9342 69
* 112 9328
+ 9344 727
= 9345 1
+ 8956 69
+ 8973 727
= 9348 8982
refl 9347
law 9350
subst 9349 69 7647 9229 9351
+ 1 727
= 9345 9353
= 9344 1
* 17 7647
* 1 9356
* 5 8321
= 9358 59
= 8321 1
* 7647 17
spec 9094 17 9095
* 69 17
= 8327 569
refl 9363
law 9365
subst 9364 69 7647 9229 9366
= 1 8327
* 727 1
* 112 70
= 9369 9370
spec 7871 5 7872
spec 9371 17 9372
subst 9368 9363 9356 9373 9366
subst 9360 9363 9361 9367 9374
subst 9360 9361 8955 9362 9375
refl 9357
law 9377
subst 9359 9356 8955 9376 9378
* 3866 7647
spec 9072 7647 9073
* 70 7647
* 148 7625
= 9383 7626
refl 9382
law 9385
subst 9384 70 3866 9080 9386
= 1 9383
spec 9055 7647 9085
subst 9388 9382 9342 9389 9386
subst 9355 9382 9380 9387 9390
subst 9355 9380 9357 9381 9391
subst 9355 9357 8956 9379 9392
refl 9343
law 9394
subst 9354 9342 8956 9393 9395
subst 9346 9347 8971 9352 9396
+ 9328 1
* 112 9398
+ 9344 678
= 9399 9400
spec 7841 9324 7842
spec 9401 5 9402
subst 9341 9343 8971 9397 9403
refl 9338
law 9405
subst 9340 9333 8971 9404 9406
+ 1 9335
= 9336 9408
refl 9334
law 9410
subst 9409 70 3866 9080 9411
subst 9337 9338 8977 9407 9412
spec 7841 1 7842
spec 7024 9325 9414
subst 9332 9334 8977 9413 9415
subst 9332 8977 8958 8994 9416
= 8951 678
= 8950 1
+ 9325 1
+ 9329 5
= 9421 1
+ 9324 13
+ 9328 8
+ 5 9398
= 9424 9425
* 17 7649
+ 9427 8
+ 9427 1
+ 5 9429
= 9428 9430
all 9431
spec 34 9324 1271
spec 9432 1 9433
spec 9426 5 9434
+ 9324 8
+ 9328 18
= 9437 9398
refl 9436
law 9439
subst 9438 8 13 7213 9440
+ 9329 1
+ 9328 25
= 9442 9443
+ 9427 5
+ 9445 1
= 9446 9428
all 9447
spec 23 9324 1271
spec 9448 5 9449
spec 9444 1 9450
subst 9422 9436 9423 9441 9451
subst 9422 9423 9326 9435 9452
= 8950 13
= 8949 1
* 5 8965
* 17 8968
= 9457 1
+ 5 9324
spec 1310 9324 1311
* 5 3866
+ 7008 9461
* 17 7623
+ 7011 9463
= 9464 1
+ 5 9461
+ 17 9463
= 9467 25
= 9463 1
* 64 17
spec 7941 17 7942
* 59 17
* 69 112
= 9473 569
refl 9472
law 9475
subst 9474 59 64 9048 9476
= 1 9473
spec 84 17 9058
subst 9478 9472 9461 9479 9476
subst 9469 9472 9470 9477 9480
subst 9469 9470 9324 9471 9481
refl 9466
law 9483
subst 9468 9461 9324 9482 9484
+ 1 9463
= 9464 9486
refl 9462
law 9488
subst 9487 7008 5 2831 9489
subst 9465 9466 9459 9485 9490
spec 7040 3866 7041
subst 9458 9462 9459 9491 9492
subst 9458 9459 9325 9460 9493
= 8949 70
refl 777
law 9496
subst 9495 776 8965 9199 9497
subst 9455 9456 9325 9494 9498
refl 778
law 9500
subst 9454 777 9325 9499 9501
subst 9419 9420 9326 9453 9502
refl 779
law 9504
subst 9418 778 9326 9503 9505
subst 9323 9327 8958 9417 9506
refl 780
law 9508
subst 9322 779 8958 9507 9509
subst 8953 9304 9241 9321 9510
subst 8953 9241 8959 9303 9511
subst 8953 8959 782 9240 9512
gen 9513
gen 9514
gen 9515
mp 786 8947 9516
intro 9517
* 4293 5
* 4945 1
s 9520
= 9519 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
= 58 247
imp 9529 89
all 9530
spec 5763 193 1271
spec 440 1 1271
mp 440 9532 9533
= 113 127
imp 9535 89
all 9536
imp 9537 89
imp 918 186
imp 5619 9539
spec 8602 17 8603
spec 9540 112 9541
+ 193 5
= 9543 17
spec 795 5 1271
+ 6 17
= 9546 1
+ 51 13
+ 168 5
= 1 9549
= 9549 1
+ 3144 5
= 9552 1
+ 51 18
= 9554 222
refl 8456
law 9556
subst 9555 8 13 7213 9557
+ 3144 1
+ 51 25
= 9559 9560
spec 9003 5 9004
spec 9561 1 9562
subst 9553 8456 9548 9558 9563
= 9549 13
refl 7
law 9566
subst 9565 6 1306 1340 9567
subst 9551 9001 9548 9564 9568
subst 9550 7 9548 9569 9567
+ 222 5
spec 9003 1 9004
spec 9002 5 9572
= 9546 42
= 6 1
+ 1 51
spec 15 1 1271
spec 14 51 9577
= 1 1309
= 1309 1
+ 1 0
s 9581
= 1317 193
add0 1
law 9584
refl 9582
law 9586
subst 9583 9581 1 9585 9587
addS 1 0
law 9589
subst 9580 9582 193 9588 9590
refl 9576
law 9592
subst 9579 9576 193 9591 9593
subst 9575 9576 222 9578 9594
refl 9543
law 9596
subst 9574 193 222 9595 9597
subst 9547 9571 9548 9573 9598
subst 9547 9548 7 9570 9599
subst 9547 7 17 1271 9600
mp 9544 9545 9601
intro 9602
mp 797 9542 9603
mp 9538 9604 1271
mp 6342 9534 9605
* 5913 5
s 8870
= 9607 9608
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
* 4293 1
* 4292 4292
* 4292 9617
s 9618
= 9616 9619
imp 9620 89
all 9621
= 222 4292
imp 9623 89
all 9624
imp 9625 89
spec 725 754 1271
= 222 253
imp 9628 89
all 9629
imp 9630 89
imp 584 9631
imp 6525 9632
spec 591 168 1271
spec 9633 247 9634
mp 6521 9635 6556
mp 1605 9636 1271
mp 9626 9627 9637
* 248 522
s 9639
* 9640 5
s 8855
= 9641 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
* 216 17
* 216 5912
* 9650 9651
+ 9652 5
* 5913 9653
= 9654 9608
imp 9655 89
all 9656
imp 9657 89
* 268 4292
* 2356 9659
+ 9660 1
spec 9647 9661 1271
* 4293 9661
* 4945 9660
s 9664
= 9663 9665
spec 9656 9660 1271
= 9654 1
* 4293 9660
+ 9669 9616
* 5913 9652
+ 9671 9607
= 9672 1
+ 9669 9619
* 5912 5912
* 5912 9675
s 9676
+ 9671 9677
= 9678 1
* 871 9660
s 9680
+ 9669 9681
* 4858 9652
s 9683
+ 9671 9684
= 9685 1
+ 4293 871
* 9687 9660
s 9688
+ 5913 4858
* 9690 9652
s 9691
* 1 9652
s 9693
= 9692 9694
= 1 4974
= 4974 1
+ 268 168
* 9698 384
s 9699
+ 216 268
* 9701 470
s 9702
= 9703 1
+ 4292 871
s 9705
= 1 9690
+ 5913 1
+ 5912 1
s 9709
= 9708 9710
spec 11 4292 1271
spec 9711 871 9712
refl 9687
law 9714
subst 9707 9687 9706 9713 9715
= 9703 193
* 9701 1
+ 256 273
= 9718 9719
+ 248 5
* 9721 1
* 248 1
+ 9723 59
= 9722 9724
all 9725
spec 80 268 1271
spec 9726 168 9727
spec 9720 384 9728
refl 9700
law 9730
subst 9717 9699 9705 9729 9731
subst 9704 9706 9687 9716 9732
s 2964
= 4974 9734
+ 268 17
s 9736
= 1 9701
addS 268 17
law 9739
refl 9698
law 9741
subst 9738 9698 9737 9740 9742
= 248 193
+ 216 112
= 1 9745
refl 9736
law 9747
subst 9746 9736 127 1271 9748
refl 216
law 9750
subst 9744 127 9736 9749 9751
subst 7182 9737 9698 9743 9752
refl 4945
law 9754
subst 9735 216 9698 9753 9755
subst 9697 9700 9687 9733 9756
subst 9696 4945 9687 9757 9755
refl 9689
law 9759
subst 9695 9687 4945 9758 9760
+ 9669 9680
s 9762
+ 9671 9683
s 9764
= 9765 193
= 1 9691
* 9690 1
* 5913 1
* 4858 1
+ 9769 9770
= 9768 9771
+ 9640 5
* 9773 1
* 9640 1
+ 9775 59
= 9774 9776
all 9777
spec 80 4293 1271
spec 9778 871 9779
spec 9772 9660 9780
refl 9688
law 9782
subst 9767 9688 9762 9781 9783
refl 9763
law 9785
subst 9766 9762 9688 9784 9786
addS 9669 9680
law 9788
subst 9686 9763 9689 9787 9789
subst 9686 9689 9665 9761 9790
+ 9671 193
= 9678 9792
= 1 9683
= 9683 1
* 168 2356
* 384 9659
* 9796 9797
* 470 9651
* 1 9799
= 9800 9676
* 268 9650
= 1 9802
= 9802 1
* 168 5
* 268 9805
* 268 17
* 216 9807
= 9808 256
refl 9806
law 9810
subst 9809 9805 384 1271 9811
+ 9328 7623
+ 7647 9813
+ 5 9814
= 1 9808
= 9808 1
+ 5 7647
* 3146 9818
* 3200 7630
= 9820 1
+ 9818 9813
+ 7630 1
+ 17 9020
= 9823 9824
spec 6913 7647 6914
spec 9825 9813 9826
* 51 9818
* 112 9818
+ 9828 9829
* 51 7630
* 127 7630
+ 9831 9832
= 9833 1
+ 9818 9829
+ 7630 9832
= 9836 9823
= 9832 1
+ 7623 9328
+ 1 4034
= 8988 9840
spec 15 7623 1271
spec 9841 9328 9842
* 112 7647
+ 148 9844
* 127 7625
+ 146 9846
= 9847 1
+ 7623 9844
+ 4034 9846
= 9850 8988
= 9846 1
* 5 727
* 17 2738
= 9854 70
refl 9853
law 9856
subst 9855 727 7625 8028 9857
* 7623 17
* 4034 1
* 17 2159
= 9860 9861
spec 9056 112 9057
spec 9862 17 9863
* 148 17
* 146 112
= 9866 569
refl 9865
law 9868
subst 9867 148 7623 8356 9869
= 1 9866
* 146 1
* 127 70
= 9872 9873
spec 3093 5 3094
spec 9874 17 9875
subst 9871 9865 9844 9876 9869
subst 9852 9865 9859 9870 9877
subst 9852 9859 9853 9864 9878
subst 9852 9853 9328 9858 9879
refl 9849
law 9881
subst 9851 9844 9328 9880 9882
+ 1 9846
= 9847 9884
refl 9845
law 9886
subst 9885 148 7623 8356 9887
subst 9848 9849 9839 9883 9888
* 127 25
+ 146 2159
= 9890 9891
* 247 8
+ 3089 1554
= 9893 9894
all 9895
spec 74 112 1271
spec 9896 5 9897
spec 9892 7647 9898
subst 9838 9845 9839 9889 9899
subst 9838 9839 9813 9843 9900
refl 9835
law 9902
subst 9837 9829 9813 9901 9903
+ 1 9832
= 9833 9905
= 9831 1
* 51 7647
+ 365 9908
+ 1275 8401
= 9910 1
+ 5 9908
+ 17 8401
= 9913 25
spec 56 7647 1271
refl 9912
law 9916
subst 9914 9908 7647 9915 9917
+ 1 8401
= 9910 9919
refl 9909
law 9921
subst 9920 365 5 1333 9922
subst 9911 9912 9818 9918 9923
spec 8421 7647 8427
subst 9907 9909 9818 9924 9925
refl 9830
law 9927
subst 9906 9828 9818 9926 9928
subst 9834 9835 9822 9904 9929
spec 8521 9818 8522
subst 9821 9830 9822 9930 9931
subst 9821 9822 9815 9827 9932
* 3146 9805
* 3200 9807
= 9935 8519
= 9807 1
* 3144 5
* 3146 17
= 9939 1
+ 365 69
+ 1275 727
= 9942 1
+ 5 69
+ 17 727
= 9945 25
refl 9944
law 9947
subst 9946 69 7647 9229 9948
= 9942 9353
refl 9941
law 9951
subst 9950 365 5 1333 9952
subst 9943 9944 9818 9949 9953
= 8501 8504
spec 7175 17 7176
spec 9955 5 9956
subst 9940 9941 9818 9954 9957
= 9807 3866
refl 9805
law 9960
subst 9959 168 3144 3190 9961
subst 9937 9938 9818 9958 9962
refl 9934
law 9964
subst 9936 9805 9818 9963 9965
* 1 9807
= 9808 9967
subst 9968 268 3146 8002 9811
subst 9817 9934 9819 9966 9969
subst 9817 9819 9815 9933 9970
subst 9816 9806 9815 9971 9811
+ 5 7623
* 3144 9973
+ 17 4034
* 3146 9975
= 9976 1
+ 7647 9328
+ 9973 9978
+ 7625 9427
+ 9975 9980
= 9981 1
+ 7623 9978
+ 5 9983
+ 4034 9980
+ 17 9985
= 9986 25
= 9985 1
+ 7647 9839
+ 4034 9427
+ 7625 9990
= 9991 9020
refl 9989
law 9993
subst 9992 9839 9813 9843 9994
+ 4034 9020
+ 7625 8988
= 9996 9997
+ 1021 8
+ 1021 1
+ 5 10000
= 9999 10001
all 10002
spec 34 7623 1271
spec 10003 7647 10004
spec 9998 9328 10005
subst 9988 9989 9814 9995 10006
refl 9984
law 10008
subst 9987 9983 9814 10007 10009
+ 9975 1
+ 17 8988
= 10011 10012
spec 6913 7623 6914
spec 10013 9978 10014
subst 9982 9984 9815 10010 10015
* 51 9973
* 17 9973
+ 10017 10018
* 51 9975
* 112 9975
+ 10020 10021
= 10022 1
+ 9973 10018
+ 9975 10021
= 10025 10011
= 10021 1
+ 69 9463
* 112 4034
+ 727 10029
= 10030 1
+ 7647 9463
+ 7625 10029
= 10033 9020
= 10029 1
* 7647 112
spec 9094 112 9095
* 727 127
= 10038 3078
refl 9473
law 10040
subst 10039 69 7647 9229 10041
= 1 10038
spec 9371 112 9372
subst 10043 9473 9463 10044 10041
subst 10035 9473 10036 10042 10045
subst 10035 10036 9328 10037 10046
refl 10032
law 10048
subst 10034 9463 9328 10047 10049
+ 1 10029
= 10030 10051
refl 10028
law 10053
subst 10052 69 7647 9229 10054
subst 10031 10032 9978 10050 10055
* 112 25
+ 727 678
= 10057 10058
spec 7841 5 7842
spec 10059 7623 10060
subst 10027 10028 9978 10056 10061
refl 10024
law 10063
subst 10026 10018 9978 10062 10064
+ 1 10021
= 10022 10066
= 10020 1
+ 365 9131
* 51 4034
+ 1275 10070
= 10071 1
+ 5 9131
+ 17 10070
= 10074 25
spec 56 7623 1271
refl 10073
law 10077
subst 10075 9131 7623 10076 10078
+ 1 10070
= 10071 10080
refl 10069
law 10082
subst 10081 365 5 1333 10083
subst 10072 10073 9973 10079 10084
spec 8421 7623 8427
subst 10068 10069 9973 10085 10086
refl 10019
law 10088
subst 10067 10017 9973 10087 10089
subst 10023 10024 9979 10065 10090
spec 9955 9973 9956
subst 9977 10019 9979 10091 10092
subst 9977 9979 9815 10016 10093
* 3144 2356
* 3146 9650
= 10096 8501
= 9650 1
* 3146 5
* 3200 17
= 10100 1
+ 365 148
+ 1275 146
= 10103 1
+ 5 148
+ 17 146
= 10106 25
refl 10105
law 10108
subst 10107 148 7623 8356 10109
+ 1 146
= 10103 10111
refl 10102
law 10113
subst 10112 365 5 1333 10114
subst 10104 10105 9973 10110 10115
spec 8521 5 8522
subst 10101 10102 9973 10116 10117
= 9650 3866
refl 2356
law 10120
subst 10119 268 3146 8002 10121
subst 10098 10099 9973 10118 10122
refl 10095
law 10124
subst 10097 2356 9973 10123 10125
* 1 9650
= 9802 10127
refl 9796
law 10129
subst 10128 168 3144 3190 10130
subst 9804 10095 9974 10126 10131
subst 9804 9974 9815 10094 10132
subst 9804 9815 9806 9972 10133
subst 9804 9806 4292 9812 10134
subst 9803 9796 4292 10135 10130
* 5912 1
= 10137 9676
= 1 9799
= 9799 1
* 384 268
* 10141 4292
* 470 216
* 10143 5912
* 1 5912
= 10144 10145
* 470 1
= 10147 2964
spec 66 384 1271
spec 10148 268 10149
refl 10142
law 10151
subst 10146 10141 4292 10150 10152
= 1 10144
* 10143 1
* 470 256
= 10155 10156
* 522 5
* 10158 1
* 522 59
= 10159 10160
all 10161
spec 86 384 1271
spec 10162 268 10163
spec 10157 4292 10164
subst 10154 10142 9797 10165 10152
subst 10140 10142 9617 10153 10166
refl 9797
law 10168
subst 10139 9797 9617 10167 10169
refl 9618
law 10171
subst 10138 9617 9797 10170 10172
subst 9801 4292 9796 10136 10173
* 9650 1
* 4858 10175
* 9802 10147
= 10176 10177
* 4904 59
* 522 1
* 253 10180
= 10179 10181
all 10182
* 248 17
* 10184 59
* 542 70
= 10185 10186
all 10187
all 10188
spec 733 168 1271
spec 10189 384 10190
spec 10183 2356 10191
spec 10178 9659 10192
subst 9795 9798 9618 10174 10193
refl 9680
law 10195
subst 9794 9680 9618 10194 10196
refl 9674
law 10198
subst 9793 9618 9680 10197 10199
subst 9679 9682 9665 9791 10200
+ 9671 1
= 9672 10202
refl 9670
law 10204
subst 10203 9616 9619 1271 10205
subst 9673 9674 9665 10201 10206
+ 9652 1
* 5913 10208
+ 9671 9769
= 10209 10210
* 9640 8
+ 9641 9775
= 10212 10213
all 10214
spec 74 4293 1271
spec 10215 9660 10216
spec 10211 1 10217
subst 9668 9670 9665 10207 10218
mp 9666 9667 10219
intro 10220
mp 9658 9662 10221
intro 10222
mp 9649 1271 10223
intro 10224
gen 10225
mp 9622 9638 10226
intro 10227
dne 10228
mp 9615 1271 10229
intro 10230
gen 10231
mp 9531 9606 10232
intro 10233
dne 10234
mp 9528 1271 10235
intro 10236
gen 10237
mp 242 1271 10238
intro 10239
dne 10240
intro 10241
intro 10242
intro 10243
intro 10244
gen 10245
gen 10246
gen 10247
gen 10248
mp 775 9518 10249
intro 10250
* 2738 69
= 10252 1
* 112 83
* 112 69
* 127 10255
= 10256 1
* 112 7940
* 146 148
= 1 10259
spec 9874 70 9875
refl 729
law 10262
subst 10260 729 10258 10261 10263
= 10256 2159
= 10255 1
* 17 148
= 1 10267
= 10267 1
= 10267 70
refl 7940
law 10271
subst 10270 70 3866 9080 10272
subst 10269 9461 9324 9482 10273
subst 10268 7940 9324 10274 10272
* 17 64
= 9844 1
* 1 69
= 9853 59
refl 10278
law 10280
subst 10279 69 7647 9229 10281
* 3866 5
spec 9072 5 9073
* 70 5
= 9865 3866
refl 10285
law 10287
subst 10286 70 3866 9080 10288
= 1 9865
spec 9055 5 9085
subst 10290 10285 10276 10291 10288
subst 10277 10285 10283 10289 10292
subst 10277 10283 10278 10284 10293
subst 10277 10278 9324 10282 10294
= 10255 678
refl 83
law 10297
subst 10296 59 64 9048 10298
subst 10266 10276 9324 10295 10299
subst 10266 9324 7940 10275 10300
refl 10254
law 10302
subst 10265 83 7940 10301 10303
subst 10257 10258 729 10264 10304
spec 8336 59 8337
subst 10253 10254 729 10305 10306
gen 10307
gen 10308
gen 10309
gen 10310
mp 734 10251 10311
intro 10312
spec 716 1 1271
mp 584 10314 1271
* 168 1
* 17 8954
s 10317
= 10316 10318
imp 10319 89
all 10320
imp 10321 89
s 59
* 6 10323
= 10324 720
spec 10320 10323 1271
s 64
* 193 10327
* 1 1
* 1 10329
s 10330
= 10328 10331
subst 3060 5 193 1271 3062
* 6 5
s 10334
* 4534 10335
= 10336 1
+ 10329 10330
+ 10329 10338
+ 10329 10339
+ 1 10340
+ 1 10341
+ 1 10342
+ 51 10343
+ 51 10344
* 193 193
* 193 10346
s 10347
* 6 6
* 6 10349
s 10350
= 1 10351
= 10351 1
+ 10344 51
+ 718 719
+ 718 10355
+ 718 10356
+ 5 10357
+ 5 10358
+ 5 10359
+ 51 10360
+ 10361 51
= 10362 1
+ 10343 51
+ 51 10364
+ 10360 51
+ 51 10366
= 10367 222
= 10366 1
+ 51 10342
+ 1 10370
spec 8457 10342 8459
+ 10342 51
+ 1 10373
+ 10359 51
+ 5 10375
= 10376 8
= 10375 1
+ 51 10341
+ 1 10379
spec 8457 10341 8459
+ 10341 51
+ 1 10382
+ 10358 51
+ 5 10384
= 10385 8
= 10384 1
+ 51 10340
+ 1 10388
spec 8457 10340 8459
+ 10340 51
+ 1 10391
+ 10357 51
+ 5 10393
= 10394 8
= 10393 1
+ 51 10339
+ 10329 10397
+ 718 222
+ 718 1
+ 51 10400
= 10399 10401
+ 8954 8
+ 8954 1
+ 5 10404
= 10403 10405
all 10406
spec 34 10329 1271
spec 10407 51 10408
spec 10402 10339 10409
+ 10339 51
+ 10329 10411
+ 10356 51
+ 718 10413
= 10414 10400
= 10413 1
+ 51 10338
+ 10329 10417
spec 10402 10338 10409
+ 10338 51
+ 10329 10420
+ 10355 51
+ 718 10422
= 10423 10400
= 10422 1
+ 51 10330
+ 10329 10426
spec 10402 10330 10409
+ 10330 51
+ 10329 10429
+ 719 51
+ 718 10431
= 10432 10400
+ 719 1
+ 1 719
= 10434 10435
spec 15 10330 1271
spec 10436 51 10437
refl 10430
law 10439
subst 10433 10429 10426 10438 10440
+ 10355 1
+ 718 10434
= 10442 10443
+ 8954 5
+ 10445 1
= 10446 10403
all 10447
spec 23 10329 1271
spec 10448 10330 10449
spec 10444 51 10450
subst 10425 10430 10427 10441 10451
subst 10425 10427 10417 10428 10452
refl 10421
law 10454
subst 10424 10420 10417 10453 10455
+ 10356 1
+ 718 10442
= 10457 10458
spec 10448 10338 10449
spec 10459 51 10460
subst 10416 10421 10418 10456 10461
subst 10416 10418 10397 10419 10462
refl 10412
law 10464
subst 10415 10411 10397 10463 10465
+ 10357 1
+ 718 10457
= 10467 10468
spec 10448 10339 10449
spec 10469 51 10470
subst 10396 10412 10398 10466 10471
subst 10396 10398 10388 10410 10472
refl 10392
law 10474
subst 10395 10391 10388 10473 10475
+ 10358 1
+ 5 10467
= 10477 10478
spec 22 10340 6956
spec 10479 51 10480
subst 10387 10392 10389 10476 10481
subst 10387 10389 10379 10390 10482
refl 10383
law 10484
subst 10386 10382 10379 10483 10485
+ 10359 1
+ 5 10477
= 10487 10488
spec 22 10341 6956
spec 10489 51 10490
subst 10378 10383 10380 10486 10491
subst 10378 10380 10370 10381 10492
refl 10374
law 10494
subst 10377 10373 10370 10493 10495
+ 10360 1
+ 5 10487
= 10497 10498
spec 22 10342 6956
spec 10499 51 10500
subst 10369 10374 10371 10496 10501
subst 10369 10371 10344 10372 10502
refl 10365
law 10504
subst 10368 10364 10344 10503 10505
+ 10361 1
+ 51 10497
= 10507 10508
spec 9003 10343 9004
spec 10509 51 10510
subst 10363 10365 10345 10506 10511
s 10344
= 1 10362
+ 10344 0
s 10515
+ 10361 0
s 10517
= 10518 193
add0 10344
law 10520
refl 10516
law 10522
subst 10519 10515 10344 10521 10523
addS 10344 0
law 10525
subst 10363 10516 10513 10524 10526
refl 10354
law 10528
subst 10514 10354 10513 10527 10529
= 10351 193
= 10350 1
+ 1 10329
+ 1 10533
+ 51 10534
* 222 10535
+ 5 718
+ 5 10537
+ 51 10538
* 1306 10539
= 10540 1
+ 1 10339
+ 10535 10542
+ 5 10356
+ 10539 10544
= 10545 1
+ 10534 10542
+ 51 10547
+ 10538 10544
+ 51 10549
= 10550 222
= 10549 1
+ 10533 10542
+ 1 10553
+ 10537 10544
+ 5 10555
= 10556 8
= 10555 1
+ 10329 10542
+ 1 10559
+ 718 10544
+ 5 10561
= 10562 8
+ 718 8
+ 5 10400
= 10564 10565
spec 10407 1 10408
spec 10566 10339 10567
refl 10560
law 10569
subst 10563 10559 10341 10568 10570
+ 10537 1
= 10572 10565
spec 22 10329 6956
spec 10573 10542 10574
subst 10558 10560 10342 10571 10575
refl 10554
law 10577
subst 10557 10553 10342 10576 10578
+ 10538 1
+ 5 10572
= 10580 10581
spec 22 10533 6956
spec 10582 10542 10583
subst 10552 10554 10343 10579 10584
refl 10548
law 10586
subst 10551 10547 10343 10585 10587
+ 10539 1
+ 51 10580
= 10589 10590
spec 9003 10534 9004
spec 10591 10542 10592
subst 10546 10548 10344 10588 10593
* 51 10535
* 1 10535
+ 10595 10596
* 51 10539
* 5 10539
+ 10598 10599
= 10600 1
+ 10535 10596
+ 10539 10599
= 10603 10589
= 10599 1
* 1 10534
+ 52 10606
* 5 10538
+ 7008 10608
= 10609 1
+ 1 10606
+ 5 10608
= 10612 8
= 10608 1
* 1 10533
+ 10329 10615
* 5 10537
+ 718 10617
= 10618 10400
* 5 8
+ 718 59
= 10620 10621
spec 73 1 7061
spec 10622 10329 10623
refl 10616
law 10625
subst 10619 10615 10338 10624 10626
spec 10622 10533 10623
subst 10614 10616 10339 10627 10628
refl 10611
law 10630
subst 10613 10606 10339 10629 10631
+ 1 10608
= 10609 10633
refl 10607
law 10635
subst 10634 52 1 7069 10636
subst 10610 10611 10542 10632 10637
spec 7076 10534 7077
subst 10605 10607 10542 10638 10639
refl 10602
law 10641
subst 10604 10596 10542 10640 10642
+ 1 10599
= 10600 10644
= 10598 1
* 51 10534
+ 9128 10647
* 51 10538
+ 9128 10649
= 10650 1
+ 51 10647
+ 51 10649
= 10653 222
= 10649 1
* 51 10533
+ 55 10656
* 51 10537
+ 365 10658
= 10659 1
+ 1 10656
+ 5 10658
= 10662 8
= 10658 1
* 51 10329
+ 55 10665
* 51 718
+ 365 10667
= 10668 1
+ 1 10665
+ 5 10667
= 10671 8
spec 56 10329 1271
refl 10670
law 10674
subst 10672 10665 10329 10673 10675
+ 1 10667
= 10668 10677
refl 10666
law 10679
subst 10678 55 1 7554 10680
subst 10669 10670 10533 10676 10681
spec 8425 1 8426
spec 8424 10329 10683
subst 10664 10666 10533 10682 10684
refl 10661
law 10686
subst 10663 10656 10533 10685 10687
+ 1 10658
= 10659 10689
refl 10657
law 10691
subst 10690 55 1 7554 10692
subst 10660 10661 10534 10688 10693
spec 8424 10533 10683
subst 10655 10657 10534 10694 10695
refl 10652
law 10697
subst 10654 10647 10534 10696 10698
+ 1 10649
= 10650 10700
refl 10648
law 10702
subst 10701 9128 51 9143 10703
subst 10651 10652 10535 10699 10704
spec 9150 10534 9151
subst 10646 10648 10535 10705 10706
refl 10597
law 10708
subst 10645 10595 10535 10707 10709
subst 10601 10602 10543 10643 10710
spec 7175 1 7176
spec 7174 10535 10712
subst 10541 10597 10543 10711 10713
subst 10541 10543 10344 10594 10714
* 222 10346
* 1306 10349
= 10717 7172
= 10349 1
* 222 222
* 1306 1306
= 10721 1
+ 222 10533
spec 9002 10533 9572
* 1 222
+ 9148 10725
* 51 1306
* 5 1306
+ 10727 10728
= 10729 1
+ 222 10725
+ 1306 10728
= 10732 9001
= 10728 1
+ 52 10329
+ 7008 718
+ 1 718
= 10736 10737
refl 10735
law 10739
subst 10738 52 1 7069 10740
spec 7076 1 7077
subst 10734 10735 10533 10741 10742
refl 10731
law 10744
subst 10733 10725 10533 10743 10745
+ 1 10728
= 10729 10747
= 10727 1
+ 9128 365
= 10750 1
+ 51 55
+ 51 365
= 10753 222
refl 10752
law 10755
subst 10754 55 1 7554 10756
+ 1 365
= 10750 10758
refl 9149
law 10760
subst 10759 9128 51 9143 10761
subst 10751 10752 222 10757 10762
spec 9150 1 9151
subst 10749 9149 222 10763 10764
refl 10726
law 10766
subst 10748 9148 222 10765 10767
subst 10730 10731 10723 10746 10768
spec 7174 222 10712
subst 10722 10726 10723 10769 10770
subst 10722 10723 10535 10724 10771
* 222 193
* 1306 6
= 10774 7172
refl 10773
law 10776
subst 10775 193 222 9595 10777
* 1 6
= 10349 10779
refl 10346
law 10781
subst 10780 193 222 9595 10782
subst 10719 10773 10720 10778 10783
subst 10719 10720 10535 10772 10784
refl 10716
law 10786
subst 10718 10346 10535 10785 10787
* 1 10349
= 10350 10789
refl 10347
law 10791
subst 10790 193 222 9595 10792
subst 10532 10716 10536 10788 10793
subst 10532 10536 10344 10715 10794
refl 10348
law 10796
subst 10531 10347 10344 10795 10797
subst 10353 10513 10354 10530 10798
subst 10353 10354 10345 10512 10799
subst 10352 10348 10345 10800 10797
+ 51 222
+ 51 10533
* 10802 10803
+ 51 1306
+ 51 10537
* 10805 10806
= 10807 1
+ 1 10542
+ 51 10809
+ 10803 10810
+ 5 10544
+ 51 10812
+ 10806 10813
= 10814 1
+ 10533 10810
+ 51 10816
+ 10537 10813
+ 51 10818
= 10819 222
= 10818 1
+ 10329 10810
+ 1 10822
+ 718 10813
+ 5 10824
= 10825 8
= 10824 1
+ 10329 10809
+ 51 10828
+ 718 10812
+ 51 10830
= 10831 222
= 10830 1
spec 10566 10542 10567
subst 10833 10560 10342 10571 10834
refl 10829
law 10836
subst 10832 10828 10342 10835 10837
spec 10402 10809 10409
subst 10827 10829 10370 10838 10839
refl 10823
law 10841
subst 10826 10822 10370 10840 10842
spec 10573 10810 10574
subst 10821 10823 10371 10843 10844
subst 10821 10371 10344 10372 10845
refl 10817
law 10847
subst 10820 10816 10344 10846 10848
+ 10806 1
+ 51 10572
= 10850 10851
spec 9003 10533 9004
spec 10852 10810 10853
subst 10815 10817 10345 10849 10854
* 51 10803
* 222 10803
+ 10856 10857
* 51 10806
* 1306 10806
+ 10859 10860
= 10861 1
+ 10803 10857
+ 10806 10860
= 10864 10850
= 10860 1
+ 1 10338
+ 10803 10867
+ 5 10355
+ 10806 10869
= 10870 1
+ 10533 10867
+ 51 10872
+ 10537 10869
+ 51 10874
= 10875 222
= 10874 1
+ 10329 10867
+ 1 10878
+ 718 10869
+ 5 10880
= 10881 8
spec 10566 10338 10567
refl 10879
law 10884
subst 10882 10878 10542 10883 10885
spec 10573 10867 10574
subst 10877 10879 10809 10886 10887
refl 10873
law 10889
subst 10876 10872 10809 10888 10890
spec 10852 10867 10853
subst 10871 10873 10810 10891 10892
* 1 10803
+ 10856 10894
* 5 10806
+ 10859 10896
= 10897 1
+ 10803 10894
+ 10806 10896
= 10900 10850
= 10896 1
+ 52 10615
+ 7008 10617
= 10904 1
+ 1 10615
+ 5 10617
= 10907 8
refl 10906
law 10909
subst 10908 10615 10338 10624 10910
+ 1 10617
= 10904 10912
refl 10903
law 10914
subst 10913 52 1 7069 10915
subst 10905 10906 10867 10911 10916
spec 7076 10533 7077
subst 10902 10903 10867 10917 10918
refl 10899
law 10920
subst 10901 10894 10867 10919 10921
+ 1 10896
= 10897 10923
= 10859 1
+ 9128 10656
+ 9128 10658
= 10927 1
+ 51 10656
+ 51 10658
= 10930 222
refl 10929
law 10932
subst 10931 10656 10533 10685 10933
= 10927 10689
refl 10926
law 10936
subst 10935 9128 51 9143 10937
subst 10928 10929 10803 10934 10938
spec 9150 10533 9151
subst 10925 10926 10803 10939 10940
refl 10895
law 10942
subst 10924 10856 10803 10941 10943
subst 10898 10899 10868 10922 10944
spec 7174 10803 10712
subst 10866 10895 10868 10945 10946
subst 10866 10868 10810 10893 10947
refl 10863
law 10949
subst 10865 10857 10810 10948 10950
+ 1 10860
= 10861 10952
refl 10858
law 10954
subst 10953 10856 10803 10941 10955
subst 10862 10863 10811 10951 10956
* 10805 1
+ 55 7172
= 10958 10959
spec 7175 222 7176
spec 10960 10803 10961
subst 10808 10858 10811 10957 10962
subst 10808 10811 10345 10855 10963
* 193 1
s 10965
* 10802 10966
* 10805 10335
= 10968 10958
= 10335 1
+ 10533 51
+ 10537 51
= 10972 1
+ 51 10329
+ 1 10974
spec 8457 10329 8459
+ 10329 51
+ 1 10977
+ 718 51
+ 5 10979
= 10980 8
= 10400 10737
spec 15 10329 1271
spec 10982 51 10983
refl 10978
law 10985
subst 10981 10977 10974 10984 10986
spec 10573 51 10574
subst 10973 10978 10975 10987 10988
subst 10973 10975 10803 10976 10989
s 10533
= 1 10972
+ 10533 0
s 10993
+ 10537 0
s 10995
= 10996 193
add0 10533
law 10998
refl 10994
law 11000
subst 10997 10993 10533 10999 11001
addS 10533 0
law 11003
subst 10973 10994 10991 11002 11004
refl 10971
law 11006
subst 10992 10971 10991 11005 11007
= 10335 193
= 10334 1
* 222 1
* 1306 5
= 11012 1
+ 55 10329
+ 365 718
= 11015 10737
refl 11014
law 11017
subst 11016 55 1 7554 11018
spec 7174 1 10712
subst 11013 11014 10533 11019 11020
= 10334 64
refl 10965
law 11023
subst 11022 193 222 9595 11024
subst 11010 11011 10533 11021 11025
refl 10966
law 11027
subst 11009 10965 10533 11026 11028
subst 10970 10991 10971 11008 11029
subst 10970 10971 10803 10990 11030
refl 10967
law 11032
subst 10969 10966 10803 11031 11033
* 1 10335
= 10336 11035
s 193
= 4534 1
+ 222 51
+ 1306 51
= 11040 1
+ 51 9576
+ 51 1309
= 11043 222
refl 11042
law 11045
subst 11044 9576 222 9578 11046
spec 9002 51 9572
subst 11041 11042 10802 11047 11048
s 222
= 1 11040
+ 222 0
s 11052
+ 1306 0
s 11054
= 11055 193
add0 222
law 11057
refl 11053
law 11059
subst 11056 11052 222 11058 11060
addS 222 0
law 11062
subst 11041 11053 11050 11061 11063
refl 11039
law 11065
subst 11051 11039 11050 11064 11066
= 4534 193
refl 11037
law 11069
subst 11068 193 222 9595 11070
subst 11038 11050 11039 11067 11071
subst 11038 11039 10802 11049 11072
* 11037 10966
refl 11074
law 11075
subst 11036 11037 10802 11073 11076
subst 10337 10967 10804 11034 11077
subst 10337 10804 10345 10964 11078
subst 10337 10345 10348 10801 11079
subst 10332 193 5 10333 11080
mp 10325 10326 11081
intro 11082
mp 10322 1271 11083
intro 11084
gen 11085
mp 196 10315 11086
intro 11087
dne 11088
intro 11089
gen 11090
mp 726 10313 11091
intro 11092
spec 198 1 1271
mp 584 2113 1271
mp 2109 11095 2123
intro 11096
mp 192 11094 11097
intro 11098
gen 11099
mp 717 11093 11100
intro 11101
= 8 268
imp 11103 89
all 11104
imp 11105 89
imp 11106 701
imp 584 11107
all 11108
imp 11109 705
imp 11110 89
imp 11111 89
imp 584 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 713 11117
all 11118
= 8 0
imp 11120 89
all 11121
imp 11122 89
imp 11123 701
imp 584 11124
all 11125
imp 11126 200
imp 11127 89
imp 11128 89
imp 584 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
ind 713
= 59 168
imp 11136 89
all 11137
imp 11138 89
imp 11123 11139
imp 584 11140
all 11141
imp 102 89
imp 11142 11143
imp 11144 89
imp 11145 89
imp 440 11146
imp 11147 89
spec 11132 193 1271
mp 440 1271 9533
= 222 0
imp 11151 89
all 11152
imp 11153 89
spec 181 0 1271
spec 1534 1 1535
spec 1533 0 11156
mp 584 11157 1271
mp 11123 11158 1271
mp 11154 11155 11159
intro 11160
dne 11161
intro 11162
intro 11163
gen 11164
mp 11142 1271 11165
mp 102 11166 6288
intro 11167
mp 11145 11150 11168
intro 11169
mp 11148 11149 11170
intro 11171
mp 11134 11135 11172
= 8 216
imp 11174 89
all 11175
imp 11176 89
imp 11177 701
imp 584 11178
all 11179
imp 918 89
imp 11180 11181
imp 11182 89
imp 11183 89
imp 584 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
* 5 168
= 222 11190
imp 11191 89
all 11192
imp 11193 89
* 17 268
= 59 11195
imp 11196 89
all 11197
imp 11198 89
imp 11106 11199
imp 584 11200
all 11201
= 113 11190
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11202 11207
imp 11208 89
imp 11209 89
imp 11194 11210
imp 11211 89
spec 11187 10779 1271
= 222 168
imp 11214 89
all 11215
imp 11216 89
spec 591 1 1271
spec 590 6 11218
mp 584 11219 1271
spec 440 5 1271
mp 11217 11220 11221
mp 11194 1271 11222
= 1 168
imp 11224 89
= 70 112
imp 11226 89
all 11227
imp 11228 89
= 70 148
imp 11230 89
all 11231
imp 11232 89
imp 11229 11233
spec 689 1 1271
spec 688 5 11235
spec 11234 168 11236
imp 742 790
imp 584 11238
spec 11239 1 1271
mp 584 11240 1271
spec 691 17 8836
spec 209 168 8834
mp 11106 11243 1271
mp 11225 11244 1271
mp 285 11242 11245
mp 697 11241 11246
mp 701 11237 11247
mp 11199 1271 11248
intro 11249
= 64 11190
spec 11197 5 1271
= 3866 11195
subst 2120 1 168 1271 2122
* 1 268
= 273 11255
spec 66 168 1271
spec 11256 5 11257
subst 11253 168 1 11254 11258
mp 11251 11252 11259
intro 11260
mp 11199 1271 11261
intro 11262
mp 11225 11250 11263
intro 11264
dne 11265
intro 11266
intro 11267
gen 11268
mp 11202 1271 11269
= 8 11190
imp 11271 89
all 11272
imp 11273 89
spec 5425 1 5426
spec 6466 10779 11275
mp 121 11276 1271
spec 636 1 1271
spec 635 6 11278
mp 11217 11279 11221
mp 11274 11277 11280
mp 11206 11270 11281
intro 11282
mp 11209 11223 11283
intro 11284
mp 11212 11213 11285
intro 11286
intro 11287
mp 121 1271 1271
intro 11289
intro 11290
mp 706 1271 11291
intro 11292
dne 11293
mp 121 11288 11294
intro 11295
mp 704 1271 1271
intro 11297
intro 11298
mp 706 1271 11299
intro 11300
dne 11301
mp 704 11296 11302
intro 11303
mp 707 1271 1271
intro 11305
intro 11306
mp 709 1271 11307
intro 11308
dne 11309
mp 707 11304 11310
intro 11311
mp 709 1271 5597
intro 11313
dne 11314
mp 584 11312 11315
intro 11316
mp 710 11317 1271
mp 11189 1271 11318
intro 11319
gen 11320
mp 712 1271 11321
intro 11322
dne 11323
intro 11324
gen 11325
mp 11119 11173 11326
gen 11327
mp 715 11102 11328
intro 11329
+ 1313 1
= 11331 1309
imp 11332 89
all 11333
imp 11334 89
= 3225 18
imp 11336 89
all 11337
imp 11338 89
imp 11339 6464
all 11340
spec 166 5 1271
spec 11341 1 11342
spec 164 51 11343
= 169 1309
imp 11345 89
all 11346
imp 11347 89
= 11331 168
imp 11349 89
all 11350
imp 11351 89
+ 3176 1
= 11353 268
imp 11354 89
all 11355
imp 11356 89
= 11353 5
imp 11358 89
all 11359
imp 11360 89
imp 1256 11361
imp 11357 11362
+ 3212 1
= 11364 17
imp 11365 89
all 11366
imp 11367 89
= 11364 5
imp 11369 89
all 11370
imp 11371 89
imp 108 11372
imp 11368 11373
all 11374
spec 125 1309 1271
spec 11375 6 11376
spec 11363 9576 11377
= 1309 6
imp 1315 11361
spec 110 1309 1271
spec 11380 6 11381
refl 6
law 11383
subst 11224 6 1306 1340 11384
subst 1315 1306 6 11385 1312
mp 11379 11382 11386
mp 11352 11378 11387
= 7 1309
imp 11389 89
all 11390
imp 11391 89
= 408 168
imp 11393 89
all 11394
imp 11395 89
imp 186 1256
imp 11396 11397
spec 1269 193 1272
spec 11398 9576 11399
mp 173 11400 1271
= 193 9576
imp 9575 186
spec 110 193 1271
spec 11403 9576 11404
subst 9579 9576 222 9578 9593
subst 9575 222 9576 11406 9595
mp 11402 11405 11407
mp 11392 11401 11408
mp 11348 11388 11409
mp 11335 11344 11410
intro 11411
gen 11412
gen 11413
mp 693 11330 11414
intro 11415
= 2159 727
imp 11417 89
all 11418
imp 11419 89
* 112 64
= 11421 69
spec 11418 64 1271
* 127 7647
= 11424 1
* 678 5
* 1380 17
= 11427 3866
refl 11426
law 11429
subst 11428 678 17 1271 11430
= 1 11427
spec 3088 5 3095
subst 11432 11426 11421 11433 11430
subst 11425 11426 69 11431 11434
mp 11422 11423 11435
intro 11436
mp 11420 1271 11437
intro 11438
gen 11439
mp 681 1271 11440
intro 11441
dne 11442
intro 11443
gen 11444
gen 11445
gen 11446
mp 690 11416 11447
intro 11448
= 51 372
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 370 11454
imp 11455 89
= 51 307
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 305 11461
imp 11462 89
s 1270
+ 11464 1
= 11465 390
imp 11466 89
all 11467
imp 11468 89
+ 395 1270
= 51 11470
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
imp 11469 11475
imp 11476 89
imp 11463 11477
imp 383 11478
all 11479
all 11480
imp 11456 89
imp 11481 11482
imp 11483 89
imp 11484 89
imp 11456 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
spec 674 51 1271
s 9128
= 364 11492
imp 11493 89
all 11494
imp 11495 89
* 1 11492
+ 11497 51
= 51 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 11496 11503
imp 11504 89
* 168 51
s 11506
= 7 11507
imp 11508 89
all 11509
imp 11510 89
* 1 11507
+ 11512 5
= 51 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 11511 11518
imp 11519 89
s 7623
+ 11521 1
* 388 51
s 11523
= 11522 11524
imp 11525 89
all 11526
imp 11527 89
* 1 11524
+ 11529 7623
= 51 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11528 11535
imp 11536 89
imp 11520 11537
imp 383 11538
all 11539
all 11540
imp 11505 89
imp 11541 11542
imp 11543 89
imp 11544 89
imp 11505 11545
imp 11546 89
spec 11488 51 1271
+ 363 0
= 11549 11492
spec 11494 0 1271
= 11549 1
+ 51 51
= 1 11492
= 11492 1
= 1 11553
= 11553 1
+ 51 0
s 11558
= 11559 193
add0 51
law 11561
refl 11559
law 11563
subst 11560 11558 51 11562 11564
addS 51 0
law 11566
subst 11557 11559 363 11565 11567
refl 11553
law 11569
subst 11556 11553 363 11568 11570
= 11492 193
refl 11492
law 11573
subst 11572 9128 51 9143 11574
subst 11555 363 11553 11571 11575
subst 11554 11492 11553 11576 11574
+ 11553 0
add0 11553
law 11579
= 11549 9581
refl 11549
law 11582
subst 11581 363 11553 11571 11583
subst 11552 11578 11553 11580 11584
subst 11552 11553 11492 11577 11585
mp 11550 11551 11586
intro 11587
mp 11496 1271 11588
* 0 11492
+ 11590 51
= 51 11591
spec 11500 0 1271
= 1 11591
= 11591 1
+ 0 51
spec 3 51 1271
= 11591 9576
= 11590 1
* 0 11553
spec 49 11553 1271
= 11590 48
refl 11590
law 11603
subst 11602 11492 11553 11576 11604
subst 11599 11600 0 11601 11605
refl 11591
law 11607
subst 11598 11590 0 11606 11608
subst 11595 11596 51 11597 11609
subst 11594 11591 51 11610 11608
mp 11592 11593 11611
intro 11612
mp 11502 11589 11613
intro 11614
mp 11505 1271 11615
mp 11541 1271 5691
mp 11505 11617 11615
intro 11618
mp 11544 11616 11619
intro 11620
mp 11547 11548 11621
intro 11622
mp 11490 11491 11623
intro 11624
gen 11625
mp 677 11449 11626
intro 11627
+ 148 1
= 11629 17
imp 11630 89
all 11631
imp 11632 89
= 113 148
imp 11634 89
all 11635
imp 11636 89
= 128 146
imp 11638 89
all 11639
imp 11640 89
= 147 5
imp 11642 89
all 11643
imp 11644 89
imp 11645 918
imp 11641 11646
spec 5425 70 5426
spec 11647 5 11648
= 128 1380
imp 11650 89
all 11651
imp 11652 89
imp 584 11653
spec 636 17 1271
spec 11654 1 11655
imp 2110 584
imp 97 11657
spec 210 0 1271
spec 11658 1 11659
mp 97 11660 8607
refl 0
law 11662
subst 191 0 1 1271 11663
mp 191 1271 11664
intro 11665
mp 2110 11661 11666
mp 584 11656 11667
mp 11637 11649 11668
= 148 1
imp 11670 11645
spec 110 70 1271
spec 11671 5 11672
mp 638 11673 1271
mp 11633 11669 11674
intro 11675
= 5 0
* 17 0
mul0 17
law 11679
= 148 678
refl 70
law 11682
subst 11681 1 0 1271 11683
subst 11670 11678 0 11680 11684
= 1 148
subst 11686 70 5 1271 11683
subst 3555 70 0 11685 11687
mp 11677 1271 11688
intro 11689
mp 192 11676 11690
mp 117 1271 11691
intro 11692
gen 11693
mp 640 1271 11694
intro 11695
dne 11696
intro 11697
intro 11698
gen 11699
gen 11700
mp 645 11628 11701
intro 11702
+ 7011 1
= 11704 69
imp 11705 89
all 11706
imp 11707 89
= 25 7011
imp 11709 89
all 11710
imp 11711 89
= 113 7828
imp 11713 89
all 11714
imp 11715 89
+ 7828 1
= 11717 5
imp 11718 89
all 11719
imp 11720 89
imp 11721 121
imp 11716 11722
spec 6467 7008 6468
spec 11723 59 11724
= 5 7008
imp 3555 121
spec 110 5 1271
spec 11727 7008 11728
= 1 7011
refl 7008
law 11731
subst 11730 7008 5 2831 11732
mp 11726 11729 11733
mp 11712 11725 11734
= 11717 148
imp 11736 89
all 11737
imp 11738 89
imp 584 11739
imp 8647 11740
= 147 1380
imp 11742 89
all 11743
imp 11744 89
imp 108 11745
imp 6517 11746
all 11747
= 1975 112
imp 11749 89
all 11750
imp 11751 89
= 1345 148
imp 11753 89
all 11754
imp 11755 89
imp 108 11756
imp 11752 11757
all 11758
all 11759
spec 157 5 1271
spec 11760 5 11761
spec 11748 51 11762
spec 11741 1 11763
mp 1387 11764 1546
mp 584 11765 1271
mp 11708 11735 11766
intro 11767
gen 11768
gen 11769
mp 637 11703 11770
intro 11771
imp 517 584
all 11773
imp 627 11774
all 11775
imp 432 584
all 11777
ind 627
imp 3549 433
spec 435 5 1271
spec 11780 1 11781
mp 432 11782 1271
subst 2120 1 51 11783 2122
spec 92 51 1271
subst 584 51 1 11784 11785
intro 11786
gen 11787
mp 11778 11779 11788
= 5 3078
imp 11790 89
imp 3579 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 3505 11796
imp 2894 89
imp 2674 11798
all 11799
spec 579 17 1271
spec 11800 5 11801
spec 11797 1 11802
mp 517 11803 1271
mp 570 1271 1271
intro 11805
intro 11806
mp 572 1271 11807
intro 11808
dne 11809
subst 3060 5 569 11810 3062
spec 590 112 11218
imp 3579 584
spec 11813 1 1271
mp 568 1271 1271
intro 11815
intro 11816
mp 572 1271 11817
intro 11818
dne 11819
mp 568 11814 11820
mp 584 11812 11821
mp 738 11822 1271
subst 584 569 5 11811 11823
mp 226 1271 11824
intro 11825
gen 11826
mp 575 11804 11827
intro 11828
dne 11829
intro 11830
gen 11831
intro 11832
gen 11833
mp 11776 11789 11834
intro 11835
gen 11836
mp 630 11772 11837
intro 11838
+ 9128 1
= 11840 69
imp 11841 89
all 11842
imp 11843 89
= 222 9128
imp 11845 89
all 11846
imp 11847 89
= 11840 5
imp 11849 89
all 11850
imp 11851 89
imp 11852 584
imp 11848 11853
spec 1534 9128 1535
spec 11854 59 11855
= 51 9128
= 51 1
imp 11858 584
spec 110 51 1271
spec 11859 9128 11860
= 1 9128
refl 9128
law 11863
subst 11862 9128 51 9143 11864
mp 11857 11861 11865
mp 11848 11856 11866
= 11840 148
imp 11868 89
all 11869
imp 11870 89
imp 584 11871
imp 852 11872
= 6536 1380
imp 11874 89
all 11875
imp 11876 89
imp 108 11877
imp 738 11878
all 11879
spec 6551 5 6552
spec 11880 51 11881
spec 11873 1 11882
mp 226 11883 1271
mp 584 11884 1271
mp 11844 11867 11885
intro 11886
intro 11887
gen 11888
gen 11889
mp 592 11839 11890
intro 11891
imp 3585 89
= 112 1555
imp 11894 89
imp 1486 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
s 10184
= 7 11901
imp 11902 89
all 11903
imp 11904 89
* 1 11901
+ 11906 5
= 112 11907
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
imp 11905 11912
imp 11913 89
imp 11914 89
all 11915
imp 4128 89
all 11917
imp 11918 89
all 11919
spec 463 5 1271
spec 11920 1 11921
spec 461 112 11922
= 127 2944
imp 11924 89
imp 3719 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
spec 11928 1 1271
= 127 372
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 370 11936
imp 11937 89
= 384 307
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 305 11943
imp 11944 89
= 384 1094
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 1093 11950
imp 11951 89
imp 11945 11952
imp 1167 11953
all 11954
all 11955
= 169 1172
imp 11957 89
all 11958
imp 11959 89
+ 1177 17
= 127 11961
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 11960 11966
imp 11967 89
imp 11968 89
imp 11956 11969
imp 11970 89
imp 11971 89
imp 11938 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
spec 1484 17 1271
= 364 1276
imp 11979 89
all 11980
imp 11981 89
+ 4196 51
= 112 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11982 11988
imp 11989 89
* 388 127
s 11991
= 525 11992
imp 11993 89
all 11994
imp 11995 89
* 1 11992
+ 11997 523
= 247 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11996 12003
imp 12004 89
imp 1010 12005
imp 521 12006
all 12007
all 12008
imp 12009 11915
imp 12010 89
imp 12011 89
imp 11990 12012
imp 12013 89
spec 11975 5 1271
mp 11990 1271 1271
= 408 1563
imp 12017 89
all 12018
imp 12019 89
* 4235 247
s 12021
= 1089 12022
imp 12023 89
all 12024
imp 12025 89
* 1 12022
+ 12027 1087
= 384 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 12026 12033
imp 12034 89
imp 4943 12035
imp 12020 12036
* 388 384
s 12038
= 1442 12039
imp 12040 89
all 12041
imp 12042 89
* 1 12039
+ 12044 1440
= 470 12045
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 12043 12050
imp 12051 89
imp 885 12052
imp 1615 12053
all 12054
spec 12055 5 1271
spec 12037 1 12056
= 2050 1459
imp 12058 89
all 12059
imp 12060 89
imp 5192 1256
imp 5476 12062
spec 1269 384 1272
spec 12063 465 12064
mp 521 12065 1271
spec 102 384 1271
mp 12061 12066 12067
mp 2898 12057 12068
mp 1010 12069 1271
intro 12070
intro 12071
gen 12072
gen 12073
mp 12009 1271 12074
mp 11914 12075 1271
intro 12076
mp 12011 12016 12077
intro 12078
mp 12014 12015 12079
intro 12080
mp 11977 11978 12081
intro 12082
mp 1486 1271 12083
* 2902 17
s 12085
= 387 12086
imp 12087 89
all 12088
imp 12089 89
* 1 12086
+ 12091 385
= 112 12092
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
imp 12090 12097
imp 12098 89
= 217 12086
imp 12100 89
all 12101
imp 12102 89
+ 12091 127
= 112 12104
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
imp 12103 12109
imp 12110 89
* 1574 112
s 12112
= 1606 12113
imp 12114 89
all 12115
imp 12116 89
* 1 12113
+ 12118 247
= 127 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12117 12124
imp 12125 89
= 7 12113
imp 12127 89
all 12128
imp 12129 89
+ 12118 5
= 127 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12130 12136
imp 12137 89
imp 12138 3730
imp 12126 12139
* 1622 127
s 12141
= 169 12142
imp 12143 89
all 12144
imp 12145 89
* 1 12142
+ 12147 17
= 247 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12146 12153
imp 12154 89
= 7 12142
imp 12156 89
all 12157
imp 12158 89
+ 12147 5
= 247 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 12159 12165
imp 12166 89
imp 12167 104
imp 12155 12168
all 12169
imp 4943 104
imp 4931 12171
all 12172
all 12173
= 470 336
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 334 12179
imp 12180 89
= 470 348
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 347 12186
imp 12187 89
imp 12188 104
imp 12181 12189
all 12190
all 12191
all 12192
spec 361 17 1271
spec 12193 5 12194
spec 12174 216 12195
spec 12170 112 12196
spec 12140 1555 12197
mp 12111 12198 1271
= 1606 248
imp 12200 89
all 12201
imp 12202 89
= 1685 465
imp 12204 89
all 12205
imp 12206 89
* 465 112
s 12208
= 7 12209
imp 12210 89
all 12211
imp 12212 89
* 1 12209
+ 12214 5
= 127 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12213 12220
imp 12221 89
= 473 12113
imp 12223 89
all 12224
imp 12225 89
+ 12118 471
= 127 12227
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 12226 12232
imp 12233 89
imp 12222 12234
imp 12207 12235
imp 2898 12006
all 12237
spec 12238 127 1271
spec 12236 1 12239
spec 92 216 1271
mp 12203 12240 12241
mp 11914 12242 1271
mp 12099 12199 12243
mp 11894 12084 12244
intro 12245
mp 11897 11931 12246
intro 12247
mp 11930 1271 12248
intro 12249
gen 12250
mp 11916 11923 12251
intro 12252
dne 12253
intro 12254
mp 505 1271 1271
intro 12256
intro 12257
mp 507 1271 12258
intro 12259
dne 12260
mp 505 12255 12261
intro 12262
mp 489 1271 1271
intro 12264
intro 12265
mp 507 1271 12266
intro 12267
dne 12268
mp 489 12263 12269
intro 12270
mp 508 1271 1271
intro 12272
intro 12273
mp 510 1271 12274
intro 12275
dne 12276
mp 508 12271 12277
intro 12278
mp 510 1271 4833
intro 12280
dne 12281
mp 379 12279 12282
intro 12283
mp 511 12284 1271
mp 11900 1271 12285
intro 12286
gen 12287
mp 513 1271 12288
intro 12289
dne 12290
mp 11893 1271 12291
intro 12292
gen 12293
mp 516 1271 12294
intro 12295
dne 12296
intro 12297
gen 12298
gen 12299
gen 12300
mp 580 11892 12301
intro 12302
imp 323 89
all 12304
+ 829 5
= 12306 17
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 347 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
* 193 5
spec 452 12317 1271
spec 12316 17 12318
imp 355 89
all 12320
imp 12321 89
spec 12320 1 1271
= 12306 247
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
imp 347 12328
imp 12329 89
imp 12330 355
* 755 1
+ 12332 5
= 12333 384
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 3999 12338
imp 12339 89
imp 12340 4008
all 12341
= 316 470
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 305 12347
imp 12348 89
= 470 307
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 305 12354
imp 12355 89
imp 12349 12356
all 12357
all 12358
spec 457 112 1271
spec 12359 17 12360
spec 12342 5 12361
spec 12331 1 12362
mp 323 12363 1271
mp 314 12323 12364
intro 12365
mp 12322 1271 12366
intro 12367
gen 12368
mp 12305 12319 12369
intro 12370
dne 12371
gen 12372
gen 12373
gen 12374
mp 464 12303 12375
intro 12376
mp 305 1271 1271
intro 12378
intro 12379
mp 322 1271 12380
intro 12381
dne 12382
mp 305 1271 12383
mp 320 1271 1271
intro 12385
intro 12386
mp 322 1271 12387
intro 12388
dne 12389
spec 338 1 1271
= 247 1
+ 6401 17
= 12393 42
= 829 335
spec 66 301 1271
spec 12395 1 12396
refl 316
law 12398
subst 12394 315 306 12397 12399
= 1 12393
subst 12401 316 127 1271 12399
subst 12392 316 307 12400 12402
mp 308 12391 12403
intro 12404
mp 340 1271 12405
intro 12406
gen 12407
mp 319 12390 12408
intro 12409
dne 12410
mp 311 12384 12411
intro 12412
intro 12413
gen 12414
gen 12415
gen 12416
gen 12417
mp 458 12377 12418
intro 12419
= 286 168
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 285 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 451 12430
all 12431
= 7 168
imp 12433 89
all 12434
imp 12435 89
+ 10316 5
= 12437 0
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 12436 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
ind 451
+ 58 0
= 12449 0
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 440 12454
imp 12455 89
spec 12445 0 1271
* 193 0
+ 12458 0
= 12459 0
spec 12451 0 1271
* 6 0
+ 12462 0
= 12463 1
mul0 193
law 12465
add0 12458
law 12467
subst 12464 12458 0 12466 12468
mp 12460 12461 12469
intro 12470
mp 12453 11150 12471
intro 12472
mp 12456 12457 12473
intro 12474
mp 12447 12448 12475
+ 256 5
= 12477 268
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 8625 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
mp 445 1271 1271
intro 12488
intro 12489
mp 447 1271 12490
intro 12491
dne 12492
+ 9723 5
= 12494 216
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 8712 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
= 6 268
imp 12505 89
= 4230 216
imp 12507 89
all 12508
imp 12509 89
+ 256 168
= 12511 268
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12510 12516
imp 12517 89
spec 12502 6 1271
imp 1302 89
= 4236 5
imp 12521 89
all 12522
imp 12523 89
imp 12520 12524
imp 1256 12525
spec 210 6 1271
spec 12526 268 12527
mp 5635 12528 1271
mp 12506 12529 1271
mp 12510 1271 12530
+ 273 6
= 12532 168
spec 12513 1 1271
+ 253 168
= 12535 1
s 286
+ 253 17
s 12538
= 12539 193
refl 12537
law 12541
subst 12540 286 17 1271 12542
addS 273 5
law 12544
subst 12536 12537 168 12543 12545
mp 12533 12534 12546
intro 12547
mp 12515 12531 12548
intro 12549
mp 12518 12519 12550
intro 12551
mp 12504 1271 12552
intro 12553
+ 256 0
= 12555 268
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 6525 12560
imp 12561 89
spec 12502 0 1271
spec 440 112 1271
mp 6525 1271 12564
* 268 193
+ 12566 0
= 12567 168
spec 12557 193 1271
* 216 6
+ 12570 0
= 12571 1
+ 273 268
+ 253 216
= 12574 1
+ 64 1
+ 64 168
= 12576 12577
= 1 216
subst 11224 6 268 1271 11384
refl 268
law 12581
subst 12579 268 6 12580 12582
+ 58 6
refl 12584
law 12585
subst 12578 6 268 12583 12586
subst 12575 12532 168 12546 12587
mulS 268 1
law 12589
add0 12566
law 12591
subst 12572 12566 12573 12590 12592
subst 12572 12573 168 12588 12593
mp 12568 12569 12594
intro 12595
mp 12559 12565 12596
intro 12597
mp 12562 12563 12598
intro 12599
mp 12504 1271 12600
intro 12601
mp 12506 12554 12602
intro 12603
dne 12604
mp 12504 1271 12605
intro 12606
gen 12607
mp 444 12493 12608
intro 12609
dne 12610
intro 12611
mp 285 1271 1271
intro 12613
intro 12614
mp 447 1271 12615
intro 12616
dne 12617
mp 285 12612 12618
mp 12487 1271 12619
intro 12620
gen 12621
mp 450 1271 12622
intro 12623
dne 12624
intro 12625
gen 12626
mp 12432 12476 12627
gen 12628
mp 453 12420 12629
intro 12630
imp 97 440
spec 175 0 1271
spec 12632 1 12633
mp 97 12634 8607
gen 12635
mp 441 12631 12636
intro 12637
= 5 51
= 17 51
= 217 1276
imp 12641 89
all 12642
imp 12643 89
+ 4196 127
= 112 12645
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 12644 12650
imp 12651 89
= 112 1
imp 4204 12653
imp 12652 12654
= 169 1287
imp 12656 89
all 12657
imp 12658 89
+ 4162 17
= 127 12660
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 12659 12665
imp 12666 89
= 7 1287
imp 12668 89
all 12669
imp 12670 89
+ 4162 5
= 127 12672
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 12671 12677
imp 12678 89
imp 12679 104
imp 12667 12680
all 12681
= 384 336
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 334 12687
imp 12688 89
= 384 348
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 347 12694
imp 12695 89
imp 12696 104
imp 12689 12697
all 12698
all 12699
all 12700
spec 361 5 1271
spec 12701 1 12702
spec 359 0 12703
spec 12682 17 12704
spec 12655 51 12705
mp 420 12706 1271
mp 379 12707 1271
intro 12708
mp 420 1271 1271
intro 12710
intro 12711
mp 422 1271 12712
intro 12713
dne 12714
mp 420 12709 12715
intro 12716
mp 407 1271 1271
intro 12718
intro 12719
mp 422 1271 12720
intro 12721
dne 12722
mp 407 12717 12723
intro 12724
mp 423 1271 1271
intro 12726
intro 12727
mp 425 1271 12728
intro 12729
dne 12730
mp 423 12725 12731
intro 12732
mp 425 1271 4833
intro 12734
dne 12735
mp 379 12733 12736
intro 12737
mp 426 12738 1271
mp 12640 1271 12739
intro 12740
gen 12741
mp 428 1271 12742
intro 12743
dne 12744
mp 12639 1271 12745
intro 12746
gen 12747
mp 431 1271 12748
intro 12749
dne 12750
intro 12751
gen 12752
gen 12753
mp 436 12638 12754
intro 12755
+ 829 17
= 12757 247
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 334 12762
imp 12763 89
+ 6578 112
= 12765 384
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
imp 6382 12770
imp 12771 89
= 7 5735
imp 12773 89
all 12774
imp 12775 89
+ 6578 5
= 12777 384
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
imp 12776 12782
imp 12783 89
imp 12784 3555
imp 12772 12785
+ 6590 17
= 12787 470
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 5770 12792
imp 12793 89
= 7 5766
imp 12795 89
all 12796
imp 12797 89
+ 6590 5
= 12799 470
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12798 12804
imp 12805 89
imp 12806 104
imp 12794 12807
all 12808
= 274 522
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
imp 272 12814
imp 12815 89
= 286 522
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
imp 285 12821
imp 12822 89
imp 12823 104
imp 12816 12824
all 12825
all 12826
spec 298 127 1271
spec 12827 300 12828
spec 12809 5 12829
spec 12786 1 12830
+ 5740 5
= 384 12832
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 12776 12837
imp 12838 89
imp 12839 12784
+ 6612 5
= 12841 470
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
imp 876 12846
imp 12847 89
imp 885 12848
all 12849
= 522 307
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
imp 305 12855
imp 12856 89
= 316 522
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
imp 305 12862
imp 12863 89
imp 12857 12864
all 12865
all 12866
spec 327 127 1271
spec 12867 112 12868
spec 12850 17 12869
spec 12840 5 12870
mp 343 12871 1271
mp 12764 12831 12872
spec 12840 1 12870
mp 355 12874 1271
mp 12330 12873 12875
intro 12876
intro 12877
gen 12878
gen 12879
gen 12880
gen 12881
gen 12882
mp 362 12756 12883
intro 12884
mp 313 1271 12380
intro 12886
dne 12887
mp 305 1271 12888
spec 12759 1 1271
= 12393 1
subst 12891 307 127 6321 12400
mp 317 12890 12892
intro 12893
mp 12761 1271 12894
intro 12895
gen 12896
mp 310 6311 12897
intro 12898
dne 12899
mp 320 12889 12900
intro 12901
intro 12902
gen 12903
gen 12904
gen 12905
gen 12906
mp 328 12885 12907
intro 12908
imp 258 89
all 12910
= 254 12538
= 6960 3172
= 127 112
imp 12913 12914
= 3152 13
= 247 5
imp 12916 12917
all 12918
spec 46 112 1271
spec 12919 17 12920
spec 12915 253 12921
+ 10184 127
= 12923 1
= 384 1
+ 9723 112
+ 10184 112
= 12926 12927
imp 697 3555
imp 121 12929
spec 214 5 1271
spec 12930 1 12931
= 408 248
imp 12933 89
all 12934
imp 12935 89
= 217 465
imp 12937 89
all 12938
imp 12939 89
+ 542 112
= 12941 384
+ 9723 127
= 12943 384
imp 12944 204
imp 12942 12945
imp 12940 12946
= 1606 1459
imp 12948 89
all 12949
imp 12950 89
+ 1171 127
= 12952 470
* 465 1
+ 12954 247
= 12955 470
imp 12956 204
imp 12953 12957
imp 12951 12958
all 12959
= 1685 1563
imp 12961 89
all 12962
imp 12963 89
+ 1460 247
= 12965 522
* 1459 1
+ 12967 17
= 12968 522
imp 12969 204
imp 12966 12970
imp 12964 12971
all 12972
all 12973
= 217 1611
imp 12975 89
all 12976
imp 12977 89
+ 2019 112
= 12979 986
* 1563 1
+ 12981 17
= 12982 986
imp 12983 204
imp 12980 12984
imp 12978 12985
all 12986
all 12987
all 12988
= 254 1439
= 257 1439
imp 12991 204
imp 12990 12992
imp 252 12993
all 12994
all 12995
all 12996
all 12997
spec 266 247 1271
spec 12998 127 12999
spec 12989 17 13000
spec 12974 112 13001
spec 12960 1 13002
spec 12947 5 13003
mp 12936 13004 1271
mp 258 13005 1271
mp 255 13006 1271
mp 108 12932 13007
= 1606 465
imp 13009 89
all 13010
imp 13011 89
= 12923 384
= 12926 384
imp 13014 697
imp 13013 13015
imp 13012 13016
= 1685 1459
imp 13018 89
all 13019
imp 13020 89
+ 1171 247
= 13022 470
+ 12954 127
= 13024 470
imp 13025 204
imp 13023 13026
imp 13021 13027
all 13028
= 1749 1563
imp 13030 89
all 13031
imp 13032 89
+ 1460 384
= 13034 522
imp 13035 12970
imp 13033 13036
all 13037
all 13038
spec 12989 112 13000
spec 13039 17 13040
spec 13029 5 13041
spec 13017 1 13042
mp 252 13043 1271
mp 255 13044 1271
mp 258 13045 1271
mp 204 13008 13046
subst 3060 5 1 13047 3062
subst 2120 1 5 13048 2122
refl 12538
law 13050
subst 12928 5 1 13049 13051
= 1 12941
refl 257
law 13054
subst 13053 257 247 1271 13055
subst 12925 257 12538 13052 13056
subst 12924 247 12538 13057 1271
mp 12912 12922 13058
mp 3729 1271 13059
intro 13060
gen 13061
mp 12911 1271 13062
intro 13063
dne 13064
mp 37 1271 13065
intro 13066
gen 13067
mp 277 1271 13068
intro 13069
dne 13070
intro 13071
mp 290 1271 1271
intro 13073
intro 13074
mp 292 1271 13075
intro 13076
dne 13077
mp 290 13072 13078
intro 13079
mp 292 1271 12615
intro 13081
dne 13082
mp 285 13080 13083
intro 13084
mp 293 13085 1271
intro 13086
mp 278 1271 1271
intro 13088
intro 13089
mp 280 1271 13090
intro 13091
dne 13092
mp 278 13087 13093
intro 13094
mp 272 1271 1271
intro 13096
intro 13097
mp 280 1271 13098
intro 13099
dne 13100
mp 272 13095 13101
intro 13102
mp 281 13103 1271
intro 13104
intro 13105
gen 13106
gen 13107
gen 13108
gen 13109
mp 299 12909 13110
intro 13111
s 12923
+ 13113 1
= 13114 12923
imp 13115 89
all 13116
imp 13117 89
spec 181 254 1271
+ 12941 1
= 13120 12923
imp 13121 89
all 13122
imp 13123 89
= 13114 12941
imp 13125 89
all 13126
imp 13127 89
+ 12208 247
s 13129
+ 13130 1
* 465 17
+ 13132 127
= 13131 13133
imp 13134 89
all 13135
imp 13136 89
+ 13133 1
= 13138 5
imp 13139 89
all 13140
imp 13141 89
= 13131 5
imp 13143 89
all 13144
imp 13145 89
imp 13142 13146
imp 13137 13147
* 1459 127
+ 13149 384
s 13150
+ 13151 1
= 13152 17
imp 13153 89
all 13154
imp 13155 89
= 13152 5
imp 13157 89
all 13158
imp 13159 89
imp 108 13160
imp 13156 13161
all 13162
s 254
spec 125 13164 1271
spec 13163 257 13165
spec 13148 254 13166
+ 10184 248
+ 13168 1
= 13169 12941
imp 13170 89
all 13171
imp 13172 89
= 13114 13168
imp 13174 89
all 13175
imp 13176 89
+ 12208 465
= 13131 13178
imp 13179 89
all 13180
imp 13181 89
+ 13178 1
= 13183 5
imp 13184 89
all 13185
imp 13186 89
imp 13187 13146
imp 13182 13188
spec 13163 12574 13165
spec 13189 257 13190
+ 10184 216
+ 13192 1
= 13193 13168
imp 13194 89
all 13195
imp 13196 89
= 13114 13192
imp 13198 89
all 13199
imp 13200 89
+ 12208 248
= 13131 13202
imp 13203 89
all 13204
imp 13205 89
+ 13202 1
= 13207 5
imp 13208 89
all 13209
imp 13210 89
imp 13211 13146
imp 13206 13212
+ 253 268
spec 13163 13214 13165
spec 13213 12574 13215
= 13164 13214
= 13113 1
imp 13218 13146
spec 110 13164 1271
spec 13219 13214 13220
= 1 13192
addS 253 112
law 13223
refl 13214
law 13225
subst 13222 13214 13164 13224 13226
mp 13217 13221 13227
mp 13201 13216 13228
+ 10184 1
= 13230 10184
imp 13231 89
all 13232
imp 13233 89
+ 12208 1
= 13235 12208
imp 13236 89
all 13237
imp 13238 89
= 1606 5
imp 13240 89
all 13241
imp 13242 89
+ 12208 5
= 13207 13244
imp 13245 89
all 13246
imp 13247 89
imp 13243 13248
imp 13239 13249
+ 13149 1
= 13251 13149
imp 13252 89
all 13253
imp 13254 89
+ 13149 17
+ 13256 1
+ 13149 5
= 13257 13258
imp 13259 89
all 13260
imp 13261 89
imp 108 13262
imp 13255 13263
all 13264
+ 4694 1
= 13266 112
imp 13267 89
all 13268
imp 13269 89
+ 4694 17
+ 13271 1
= 13272 135
imp 13273 89
all 13274
imp 13275 89
imp 108 13276
imp 13270 13277
all 13278
all 13279
spec 144 253 1271
spec 13280 253 13281
spec 13265 268 13282
spec 13250 216 13283
spec 92 253 1271
mp 13234 13284 13285
mp 252 13286 1271
mp 13197 13229 13287
mp 13177 13191 13288
+ 542 1
= 13290 12941
imp 13291 89
all 13292
imp 13293 89
= 13169 542
imp 13295 89
all 13296
imp 13297 89
= 13183 13132
imp 13299 89
all 13300
imp 13301 89
+ 13132 1
= 13303 5
imp 13304 89
all 13305
imp 13306 89
imp 13307 13187
imp 13302 13308
+ 13149 1459
+ 13310 1
= 13311 17
imp 13312 89
all 13313
imp 13314 89
= 13311 5
imp 13316 89
all 13317
imp 13318 89
imp 108 13319
imp 13315 13320
all 13321
spec 125 12574 1271
spec 13322 256 13323
spec 13309 257 13324
* 248 168
+ 13326 1
= 13327 542
imp 13328 89
all 13329
imp 13330 89
= 13169 13326
imp 13332 89
all 13333
imp 13334 89
* 465 268
= 13183 13336
imp 13337 89
all 13338
imp 13339 89
+ 13336 1
= 13341 5
imp 13342 89
all 13343
imp 13344 89
imp 13345 13187
imp 13340 13346
spec 13322 12570 13323
spec 13347 256 13348
= 12574 12570
= 13168 1
imp 13351 13187
spec 110 12574 1271
spec 13352 12570 13353
= 1 13326
mulS 216 5
law 13356
refl 12570
law 13358
subst 13355 12570 12574 13357 13359
mp 13350 13354 13360
mp 13335 13349 13361
= 13341 1171
imp 13363 89
all 13364
imp 13365 89
imp 1256 13366
imp 12207 13367
= 1749 1459
imp 13369 89
all 13370
imp 13371 89
* 1459 17
+ 13373 1
= 13374 1460
imp 13375 89
all 13376
imp 13377 89
imp 108 13378
imp 13372 13379
all 13380
= 4593 112
imp 13382 89
all 13383
imp 13384 89
* 1563 17
+ 13386 1
= 13387 148
imp 13388 89
all 13389
imp 13390 89
imp 108 13391
imp 13385 13392
all 13393
all 13394
spec 157 216 1271
spec 13395 216 13396
spec 13381 6 13397
spec 13368 1 13398
mp 12203 13399 12241
mp 186 13400 1271
mp 13331 13362 13401
mp 13298 13325 13402
= 257 257
spec 13292 17 1271
mp 13404 13405 13055
intro 13406
mp 13294 13403 13407
mp 13173 13289 13408
mp 13128 13167 13409
= 257 254
= 12941 1
imp 13412 13142
spec 110 257 1271
spec 13413 254 13414
= 1 12923
refl 254
law 13417
subst 13416 254 247 1271 13418
subst 13412 247 254 13419 1271
mp 13411 13415 13420
mp 13124 13410 13421
mp 13118 13119 13422
intro 13423
imp 204 89
spec 245 1 1271
spec 244 5 13426
mp 13425 13427 1271
mp 186 13424 13428
intro 13429
dne 13430
intro 13431
intro 13432
intro 13433
gen 13434
gen 13435
gen 13436
gen 13437
gen 13438
gen 13439
mp 267 13112 13440
intro 13441
imp 2120 89
spec 209 5 8834
imp 705 697
spec 206 5 1271
spec 13445 1 13446
mp 200 13447 1271
mp 204 13444 13448
spec 11727 1 11728
subst 2120 1 5 1271 2122
mp 104 13450 13451
mp 108 1271 13452
intro 13453
mp 13443 13449 13454
intro 13455
gen 13456
gen 13457
mp 246 13442 13458
intro 13459
+ 9650 1
= 13461 148
imp 13462 89
all 13463
imp 13464 89
= 228 9650
imp 13466 89
all 13467
imp 13468 89
= 1127 5272
imp 13470 89
all 13471
imp 13472 89
+ 5272 1
= 13474 5
imp 13475 89
all 13476
imp 13477 89
= 1127 5
imp 13479 89
all 13480
imp 13481 89
imp 13478 13482
imp 13473 13483
= 2988 17
imp 13485 89
all 13486
imp 13487 89
= 2988 5
imp 13489 89
all 13490
imp 13491 89
imp 108 13492
imp 13488 13493
all 13494
spec 125 8948 1271
spec 13495 2356 13496
spec 13484 70 13497
+ 146 51
+ 13499 1
= 13500 9650
imp 13501 89
all 13502
imp 13503 89
= 228 13499
imp 13505 89
all 13506
imp 13507 89
+ 1125 51
= 1127 13509
imp 13510 89
all 13511
imp 13512 89
+ 13509 1
= 13514 5
imp 13515 89
all 13516
imp 13517 89
imp 13518 13482
imp 13513 13519
+ 148 51
spec 13495 13521 13496
spec 13520 2356 13522
= 8948 13521
= 227 1
imp 13525 13482
spec 110 8948 1271
spec 13526 13521 13527
= 1 13499
= 13499 1
spec 9841 51 9842
= 13499 9576
refl 13521
law 13533
subst 13532 148 7623 8356 13534
subst 13530 9175 8968 13531 13535
subst 13529 13521 8968 13536 13534
+ 4034 51
= 1 13538
= 13538 1
+ 4034 0
s 13541
= 13542 193
add0 7623
law 13544
refl 9181
law 13546
subst 13543 9180 7623 13545 13547
addS 7623 0
law 13549
subst 13540 9181 11521 13548 13550
refl 9175
law 13552
subst 13539 9175 11521 13551 13553
= 227 193
refl 8948
law 13556
subst 13555 148 7623 8356 13557
subst 13525 11521 9175 13554 13558
subst 13525 9175 8968 13531 13559
subst 13525 8968 13521 13537 13560
mp 13524 13528 13561
mp 13508 13523 13562
+ 146 17
+ 13564 1
= 13565 9650
imp 13566 89
all 13567
imp 13568 89
= 13500 13564
imp 13570 89
all 13571
imp 13572 89
+ 1125 112
= 13514 13574
imp 13575 89
all 13576
imp 13577 89
+ 13574 1
= 13579 5
imp 13580 89
all 13581
imp 13582 89
imp 13583 13518
imp 13578 13584
+ 2986 51
+ 13586 1
= 13587 17
imp 13588 89
all 13589
imp 13590 89
= 13587 5
imp 13592 89
all 13593
imp 13594 89
imp 108 13595
imp 13591 13596
all 13597
+ 148 5
spec 125 13521 1271
spec 13598 13599 13600
spec 13585 2356 13601
= 147 146
imp 13603 89
all 13604
imp 13605 89
+ 1125 1
= 13607 1125
imp 13608 89
all 13609
imp 13610 89
+ 1125 5
= 13514 13612
imp 13613 89
all 13614
imp 13615 89
imp 584 13616
imp 13611 13617
+ 2986 1
= 13619 2986
imp 13620 89
all 13621
imp 13622 89
+ 2986 17
+ 13624 1
+ 2986 5
= 13625 13626
imp 13627 89
all 13628
imp 13629 89
imp 108 13630
imp 13623 13631
all 13632
* 470 247
+ 13634 1
= 13635 112
imp 13636 89
all 13637
imp 13638 89
+ 13634 17
+ 13640 1
= 13641 135
imp 13642 89
all 13643
imp 13644 89
imp 108 13645
imp 13639 13646
all 13647
all 13648
spec 144 148 1271
spec 13649 148 13650
spec 13633 51 13651
spec 13618 5 13652
spec 92 148 1271
mp 13606 13653 13654
mp 226 13655 1271
mp 13573 13602 13656
= 13599 2356
= 13564 1
imp 13659 13583
spec 110 13599 1271
spec 13660 2356 13661
= 1 9650
subst 13663 2356 9973 10123 10121
+ 7623 5
spec 9841 5 9842
= 13564 42
refl 13599
law 13668
subst 13667 148 7623 8356 13669
subst 13659 13665 9973 13666 13670
subst 13659 9973 2356 13664 13671
mp 13658 13662 13672
mp 13569 13657 13673
mp 13504 13563 13674
mp 13469 13498 13675
= 13474 1380
imp 13677 89
all 13678
imp 13679 89
imp 121 13680
imp 1610 13681
= 13303 3089
imp 13683 89
all 13684
imp 13685 89
imp 108 13686
imp 1689 13687
all 13688
= 13374 148
imp 13690 89
all 13691
imp 13692 89
imp 108 13693
imp 1753 13694
all 13695
all 13696
spec 157 268 1271
spec 13697 17 13698
spec 13689 5 13699
spec 13682 1 13700
mp 221 13701 1271
mp 108 13702 1271
mp 13465 13676 13703
intro 13704
intro 13705
intro 13706
gen 13707
gen 13708
gen 13709
gen 13710
mp 239 13460 13711
intro 13712
spec 1269 1 1272
spec 8601 5 13714
spec 4515 1 4516
mp 108 13716 1271
mp 187 13717 1271
mp 186 13715 13718
mp 204 13719 1271
mp 5672 5673 13720
intro 13721
dne 13722
intro 13723
intro 13724
gen 13725
gen 13726
mp 215 13713 13727
intro 13728
mp 192 11094 1271
spec 219 1 1271
+ 216 5
= 13732 1
= 1 133
refl 135
law 13735
subst 13734 135 17 1271 13736
subst 3733 17 135 13737 3741
= 13732 128
+ 51 3172
+ 112 193
+ 127 6
= 1 13742
= 13742 1
+ 127 1306
= 13745 1
+ 51 3224
= 13747 222
spec 7401 1 7402
refl 3203
law 13750
subst 13748 113 3172 13749 13751
+ 127 222
+ 51 128
= 13753 13754
spec 7413 51 7414
spec 13755 1 13756
subst 13746 3203 13740 13752 13757
= 13742 128
refl 13741
law 13760
subst 13759 193 222 9595 13761
subst 13744 3202 13740 13758 13762
subst 13743 13741 13740 13763 13761
+ 3146 1
+ 3200 5
= 13766 1
+ 3200 1
= 13768 13754
spec 9003 112 9004
spec 13769 1 13770
subst 13767 3203 13740 13752 13771
= 13732 13
refl 408
law 13774
subst 13773 268 3146 8002 13775
subst 13733 13765 13740 13772 13776
subst 13733 13740 13741 13764 13777
subst 13739 193 5 10333 13778
subst 13733 135 17 13738 13779
mp 8596 13731 13780
intro 13781
mp 221 1271 13782
intro 13783
gen 13784
mp 196 13730 13785
intro 13786
dne 13787
mp 8599 1271 13788
intro 13789
= 112 113
subst 13791 0 1 2123 2869
subst 12653 25 5 1271 13792
mp 37 1271 13793
intro 13794
dne 13795
mp 8599 1271 13796
intro 13797
mp 192 13790 13798
intro 13799
dne 13800
mp 8599 1271 13801
intro 13802
gen 13803
mp 107 1271 13804
intro 13805
dne 13806
intro 13807
intro 13808
gen 13809
gen 13810
mp 211 13729 13811
intro 13812
imp 186 89
= 8 168
imp 13815 89
all 13816
imp 13817 89
imp 13814 13818
all 13819
imp 206 13820
all 13821
imp 97 89
imp 13823 11123
all 13824
ind 206
mp 97 1271 8607
intro 13827
dne 13828
intro 13829
gen 13830
mp 13825 13826 13831
= 25 268
imp 13833 89
all 13834
imp 13835 89
spec 175 1 1271
spec 174 17 13837
imp 11181 742
spec 13839 1 1271
= 217 6
imp 13841 89
all 13842
imp 13843 89
imp 918 13844
spec 175 17 1271
spec 13845 1 13846
mp 121 13847 1271
subst 1266 193 5 10333 13848
mp 8599 1271 13849
intro 13850
mp 705 13840 13851
mp 697 13838 13852
subst 11177 193 5 10333 13853
mp 13836 1271 13854
intro 13855
gen 13856
mp 196 13730 13857
intro 13858
dne 13859
mp 13818 1271 13860
intro 13861
spec 97 6 1271
subst 11106 0 1 2123 13863
mp 13818 1271 13864
intro 13865
mp 192 13862 13866
intro 13867
dne 13868
intro 13869
gen 13870
intro 13871
gen 13872
mp 13822 13832 13873
mp 207 13813 13874
intro 13875
= 193 0
imp 13877 89
= 6 193
imp 13879 89
all 13880
imp 13881 89
imp 13878 13882
imp 198 13883
all 13884
= 0 0
imp 13886 89
= 0 193
imp 13888 89
all 13889
imp 13890 89
imp 13887 13891
ind 198
mp 13886 1271 11663
intro 13894
dne 13895
intro 13896
mp 13892 13893 13897
= 193 193
spec 13880 1 1271
refl 193
law 13901
mp 13899 13900 13902
intro 13903
intro 13904
intro 13905
gen 13906
mp 13885 13898 13907
mp 199 13876 13908
intro 13909
mp 186 13715 1271
spec 110 1 1271
spec 109 5 13912
subst 3060 5 1 1271 3062
mp 2120 13913 13914
mp 204 13911 13915
mp 5672 5673 13916
intro 13917
intro 13918
gen 13919
gen 13920
mp 190 13910 13921
intro 13922
nz 1
law 13924
+ 5 193
= 13926 1316
+ 1 6
= 13928 9581
= 6 0
imp 13929 13930
+ 1 168
= 13932 13
= 168 5
imp 13933 13934
all 13935
spec 46 193 1271
spec 13936 0 13937
spec 13931 5 13938
+ 17 6
= 13940 1
= 1 1318
refl 1316
law 13943
subst 13942 1316 5 1322 13944
subst 9551 5 1316 13945 1271
+ 17 1306
= 13947 1
+ 17 222
= 13949 9560
spec 7255 51 7256
spec 13950 1 13951
subst 13948 8456 9548 9558 13952
= 13940 25
refl 13926
law 13955
subst 13954 193 222 9595 13956
subst 13941 8455 9548 13953 13957
subst 13941 9548 7 9570 13958
subst 13941 7 1316 13946 13959
mp 13927 13939 13960
mp 13877 13925 13961
mp 89 1271 13962
intro 13963
gen 13964
mp 179 1271 13965
intro 13966
dne 13967
intro 13968
gen 13969
mp 182 13923 13970
intro 13971
spec 11394 1 1271
+ 268 5
= 13974 193
= 1 135
refl 25
law 13977
subst 13976 25 5 1271 13978
subst 3060 5 25 13979 3062
= 13974 1
+ 51 42
s 25
s 135
= 1 13984
= 13984 1
+ 42 51
+ 5 112
+ 13988 51
= 13989 1
+ 1 3144
spec 8457 17 8459
+ 1 1313
+ 5 3176
= 13994 8
refl 13993
law 13996
subst 13995 1313 3144 3175 13997
+ 13988 1
= 13999 7253
spec 22 17 6956
spec 14000 51 14001
subst 13990 13993 13991 13998 14002
subst 13990 13991 13982 13992 14003
s 42
= 1 13989
+ 42 0
s 14007
+ 13988 0
s 14009
= 14010 193
add0 42
law 14012
refl 14008
law 14014
subst 14011 14007 42 14013 14015
addS 42 0
law 14017
subst 13990 14008 14005 14016 14018
refl 13987
law 14020
subst 14006 13987 14005 14019 14021
= 13984 193
spec 3173 1 3174
refl 13983
law 14025
subst 14023 25 42 14024 14026
subst 13986 14005 13987 14022 14027
subst 13986 13987 13982 14004 14028
subst 13985 13983 13982 14029 14026
+ 3146 5
= 14031 1
+ 51 135
= 14033 222
refl 9560
law 14035
subst 14034 25 42 14024 14036
= 13765 3203
spec 9003 17 9004
spec 14038 1 14039
subst 14032 9560 13982 14037 14040
= 13974 13
refl 169
law 14043
subst 14042 168 3144 3190 14044
subst 13981 9559 13982 14041 14045
subst 13981 13982 13983 14030 14046
subst 13975 25 5 13980 14047
mp 170 13973 14048
intro 14049
mp 11396 1271 14050
intro 14051
gen 14052
mp 107 1271 14053
intro 14054
dne 14055
intro 14056
gen 14057
gen 14058
mp 176 13972 14059
intro 14060
spec 130 1 1271
+ 113 5
= 14063 18
= 3225 113
= 3224 112
imp 14065 14066
= 5099 8
= 5098 5
imp 14068 14069
all 14070
spec 40 113 1271
spec 14071 17 14072
spec 14067 5 14073
+ 3224 17
= 14075 1
+ 1 13988
+ 133 5
= 1 14078
= 14078 1
+ 3139 5
= 14081 1
+ 5 3172
spec 32 112 7271
+ 17 3224
= 14085 25
refl 7253
law 14087
subst 14086 113 3172 13749 14088
+ 3139 1
+ 17 128
= 14090 14091
spec 6913 112 6914
spec 14092 1 14093
subst 14082 7253 14083 14089 14094
subst 14082 14083 14077 14084 14095
= 14078 13
spec 7401 5 7402
refl 159
law 14099
subst 14097 135 13988 14098 14100
subst 14080 13999 14077 14096 14101
subst 14079 159 14077 14102 14100
+ 3172 5
+ 5 127
+ 14105 17
= 14106 1
+ 1 135
+ 5 133
= 14109 8
refl 14108
law 14111
subst 14110 135 13988 14098 14112
+ 14105 1
= 14114 3206
spec 22 112 6956
spec 14115 5 14116
subst 14107 14108 14077 14113 14117
= 14075 42
refl 14063
law 14120
subst 14119 113 3172 13749 14121
subst 14076 14104 14077 14118 14122
subst 14076 14077 159 14103 14123
subst 14076 159 18 1271 14124
mp 14064 14074 14125
mp 114 14062 14126
intro 14127
mp 132 1271 14128
intro 14129
gen 14130
mp 162 1271 14131
intro 14132
dne 14133
intro 14134
gen 14135
gen 14136
gen 14137
mp 167 14061 14138
intro 14139
= 13607 146
imp 14141 89
all 14142
imp 14143 89
= 13619 1125
imp 14145 89
all 14146
imp 14147 89
+ 7623 2159
+ 1125 14149
= 14150 146
spec 14146 14149 1271
+ 4034 64
+ 2986 14153
= 14154 569
= 1 6800
refl 834
law 14157
subst 14156 834 127 1271 14158
subst 6318 127 834 14159 6320
* 6800 5
+ 4034 14161
+ 2986 14162
* 6800 1
= 14163 14164
= 1 3224
refl 113
law 14167
subst 14166 113 17 1271 14168
subst 3733 17 113 14169 3741
= 14163 1
+ 7623 1021
+ 1555 14172
+ 64 14173
* 834 113
* 6800 3224
= 1 14176
= 14176 1
+ 5 247
* 14179 3172
+ 17 384
* 14181 14105
= 14182 1
+ 64 7623
+ 1555 1021
+ 14184 14185
+ 7647 4034
+ 385 3942
+ 14187 14188
= 14189 1
+ 7623 14185
+ 64 14191
+ 4034 14188
+ 7647 14193
= 14194 7665
+ 4034 6883
+ 385 8988
= 14196 14197
spec 10003 1555 10004
spec 14198 1021 14199
refl 14192
law 14201
subst 14195 14191 14173 14200 14202
+ 14187 1
+ 7647 8988
= 14204 14205
spec 7775 7623 7776
spec 14206 14185 14207
subst 14190 14192 14174 14203 14208
* 5 3172
* 247 3172
+ 14210 14211
* 17 14105
* 384 14105
+ 14213 14214
= 14215 1
+ 14184 14211
+ 14187 14214
= 14218 14204
= 14214 1
+ 1554 1125
+ 1396 2986
= 14222 1
+ 1555 1125
+ 385 2986
= 14225 6883
spec 7484 112 7485
refl 14224
law 14228
subst 14226 1125 1021 14227 14229
+ 1 2986
= 14222 14231
refl 14221
law 14233
subst 14232 1554 1555 7486 14234
subst 14223 14224 14185 14230 14235
* 384 8
+ 1396 7483
= 14237 14238
* 470 8
+ 1408 10147
= 14240 14241
all 14242
spec 74 247 1271
spec 14243 1 14244
spec 14239 112 14245
subst 14220 14221 14185 14236 14246
refl 14217
law 14248
subst 14219 14211 14185 14247 14249
+ 1 14214
= 14215 14251
= 14213 1
+ 59 7623
+ 69 4034
= 14255 9840
refl 14254
law 14257
subst 14256 59 64 9048 14258
spec 7025 1 7026
spec 72 112 14260
subst 14253 14254 14184 14259 14261
refl 14212
law 14263
subst 14252 14210 14184 14262 14264
subst 14216 14217 14186 14250 14265
* 14181 1
+ 70 7483
= 14267 14268
* 135 1
+ 678 59
= 14270 14271
all 14272
spec 80 5 1271
spec 14273 247 14274
spec 14269 3172 14275
subst 14183 14212 14186 14266 14276
subst 14183 14186 14174 14209 14277
* 14179 113
* 14181 3224
= 14280 14267
refl 14279
law 14282
subst 14281 113 3172 13749 14283
* 1 3224
= 14176 14285
spec 7117 5 7118
refl 14175
law 14288
subst 14286 834 14179 14287 14289
subst 14178 14279 14180 14284 14290
subst 14178 14180 14174 14278 14291
subst 14177 14175 14174 14292 14289
+ 1555 7623
+ 64 14294
+ 1021 14295
+ 385 4034
+ 7647 14297
+ 3942 14298
= 14299 1
+ 1021 14294
+ 64 14301
+ 3942 14297
+ 7647 14303
= 14304 7665
= 14303 1
+ 1021 7623
+ 1555 14307
+ 3942 4034
+ 385 14309
= 14310 6883
+ 3942 1
+ 1 3942
= 14312 14313
spec 15 1021 1271
spec 14314 7623 14315
refl 14308
law 14317
subst 14311 14307 14172 14316 14318
+ 3942 6883
+ 385 14312
= 14320 14321
+ 3969 8
+ 3969 1
+ 5 14324
= 14323 14325
all 14326
spec 34 1021 1271
spec 14327 1555 14328
spec 14322 7623 14329
subst 14306 14308 14173 14319 14330
refl 14302
law 14332
subst 14305 14301 14173 14331 14333
+ 3942 7665
+ 7647 14312
= 14335 14336
spec 14327 64 14328
spec 14337 14294 14338
subst 14300 14302 14174 14334 14339
* 834 1
+ 7623 14341
+ 1021 14342
+ 3942 14162
= 14344 14312
= 14162 1
+ 64 1555
+ 7623 14347
+ 7647 385
+ 4034 14349
= 14350 1
+ 7623 1555
+ 64 14352
+ 4034 385
+ 7647 14354
= 14355 7665
spec 9841 1555 9842
refl 14353
law 14358
subst 14356 14352 14294 14357 14359
+ 4034 7665
= 14361 14205
spec 10003 64 10004
spec 14362 1555 14363
subst 14351 14353 14295 14360 14364
= 14162 8988
= 14161 1
* 14179 1
* 14181 5
= 14369 1
+ 59 1554
+ 69 1396
= 14372 1
+ 64 1554
+ 7647 1396
= 14375 7665
refl 14374
law 14377
subst 14376 1554 1555 7486 14378
= 14372 7490
refl 14371
law 14381
subst 14380 59 64 9048 14382
subst 14373 14374 14347 14379 14383
spec 14269 1 14275
subst 14370 14371 14347 14384 14385
= 14161 64
refl 14341
law 14388
subst 14387 834 14179 14287 14389
subst 14367 14368 14347 14386 14390
refl 14342
law 14392
subst 14366 14341 14347 14391 14393
subst 14346 14348 14295 14365 14394
refl 14343
law 14396
subst 14345 14342 14295 14395 14397
+ 1 14162
= 14163 14399
+ 1125 14342
refl 14401
law 14402
subst 14400 1125 1021 14227 14403
subst 14171 14343 14296 14398 14404
subst 14171 14296 14174 14340 14405
subst 14171 14174 14175 14293 14406
subst 14165 113 17 14170 14407
subst 14155 834 127 14160 14408
mp 14151 14152 14409
intro 14410
mp 14148 1271 14411
intro 14412
gen 14413
mp 116 1271 14414
intro 14415
dne 14416
mp 14144 1271 14417
intro 14418
gen 14419
mp 131 1271 14420
intro 14421
dne 14422
intro 14423
intro 14424
gen 14425
gen 14426
gen 14427
gen 14428
mp 158 14140 14429
intro 14430
+ 3136 1
= 14432 133
imp 14433 89
all 14434
imp 14435 89
+ 1128 1
= 14437 3136
imp 14438 89
all 14439
imp 14440 89
+ 3136 8
= 14442 133
spec 14439 8 1271
+ 1128 18
= 14445 3172
+ 6800 1
= 14445 14447
= 14445 1
+ 5 3197
+ 1 14450
+ 834 113
+ 6800 3224
= 1 14453
= 14453 1
+ 14179 3172
+ 14181 14105
= 14457 1
+ 1 3197
+ 5 14459
spec 32 3197 7271
+ 247 3172
+ 5 14462
+ 384 14105
+ 17 14464
= 14465 25
= 14464 1
+ 1 3136
+ 5 1128
= 14469 8
spec 7117 112 7118
refl 14468
law 14472
subst 14470 3136 3197 14471 14473
+ 470 8
+ 5 2050
= 14475 14476
all 14477
spec 34 247 1271
spec 14478 1 14479
spec 3164 112 14480
subst 14467 14468 14459 14474 14481
refl 14463
law 14483
subst 14466 14462 14459 14482 14484
+ 14181 1
+ 17 2007
= 14486 14487
spec 6913 247 6914
spec 14488 3172 14489
subst 14458 14463 14460 14485 14490
subst 14458 14460 14451 14461 14491
+ 14179 113
+ 14181 3224
= 14494 14486
refl 14493
law 14496
subst 14495 113 3172 13749 14497
+ 1 3224
= 14453 14499
refl 14452
law 14501
subst 14500 834 14179 14287 14502
subst 14455 14493 14456 14498 14503
subst 14455 14456 14451 14492 14504
subst 14454 14452 14451 14505 14502
+ 3197 13
+ 127 384
+ 14508 6966
= 14509 1
+ 1 14179
+ 112 14511
+ 5 14181
+ 127 14513
= 14514 1
+ 112 14179
+ 1 14516
+ 127 14181
+ 5 14518
= 14519 8
+ 127 25
= 14521 14091
spec 7413 5 7414
spec 14522 247 14523
refl 14517
law 14525
subst 14520 14516 14450 14524 14526
spec 3207 14179 7421
subst 14515 14517 14451 14527 14528
+ 247 13
+ 112 14530
+ 384 6966
+ 127 14532
= 14533 128
= 14532 1
+ 1 834
+ 5 6800
= 14537 8
refl 14536
law 14539
subst 14538 834 14179 14287 14540
spec 3164 5 14480
subst 14535 14536 14511 14541 14542
refl 14531
law 14544
subst 14534 14530 14511 14543 14545
+ 14508 1
+ 127 2007
= 14547 14548
+ 834 1
= 14550 7410
all 14551
spec 23 112 1271
spec 14552 247 14553
spec 14549 13 14554
subst 14510 14531 14512 14546 14555
subst 14510 14512 14451 14529 14556
+ 3197 8
+ 14508 18
= 14559 14547
refl 14558
law 14561
subst 14560 8 13 7213 14562
+ 1 18
= 14445 14564
refl 14442
law 14566
subst 14565 3136 3197 14471 14567
subst 14449 14558 14507 14563 14568
subst 14449 14507 14451 14557 14569
subst 14449 14451 14452 14506 14570
subst 14448 113 17 14170 14571
subst 14446 834 127 14160 14572
mp 14443 14444 14573
intro 14574
mp 14441 1271 14575
intro 14576
gen 14577
mp 116 1271 14578
intro 14579
dne 14580
mp 14436 1271 14581
intro 14582
gen 14583
mp 131 1271 14584
intro 14585
dne 14586
intro 14587
intro 14588
gen 14589
gen 14590
gen 14591
gen 14592
mp 145 14431 14593
intro 14594
= 3205 17
spec 11750 8 1271
+ 247 18
= 14598 1
= 14598 13
= 1 5098
subst 14601 3224 112 1271 5241
refl 112
law 14603
subst 8790 112 3224 14602 14604
+ 1 14105
+ 5098 5
= 1 14607
= 14607 1
+ 5429 5
= 14610 1
+ 5 6960
spec 32 127 7271
+ 17 834
= 14614 25
spec 3153 1 3154
refl 3206
law 14617
subst 14615 128 6960 14616 14618
+ 5429 1
+ 17 1975
= 14620 14621
spec 6913 127 6914
spec 14622 1 14623
subst 14611 3206 14612 14619 14624
subst 14611 14612 14606 14613 14625
= 14607 13
spec 3153 5 3154
refl 3225
law 14629
subst 14627 3224 14105 14628 14630
subst 14609 14114 14606 14626 14631
subst 14608 3225 14606 14632 14630
+ 127 13
+ 247 6966
= 14635 1
+ 5 5098
= 14637 8
refl 14499
law 14639
subst 14638 3224 14105 14628 14640
spec 3165 1 3166
spec 7412 5 14642
subst 14636 14499 14606 14641 14643
= 14598 1975
refl 3205
law 14646
subst 14645 8 13 7213 14647
subst 14599 14634 14606 14644 14648
subst 14599 14606 3225 14633 14649
subst 14600 3224 112 14605 14650
subst 14599 113 17 14170 14651
mp 14596 14597 14652
intro 14653
mp 11752 1271 14654
intro 14655
gen 14656
mp 116 1271 14657
intro 14658
dne 14659
mp 6464 1271 14660
intro 14661
gen 14662
mp 116 1271 14663
intro 14664
dne 14665
intro 14666
intro 14667
gen 14668
gen 14669
gen 14670
mp 126 14595 14671
intro 14672
= 1316 1
spec 106 0 1271
= 1318 1
subst 14676 5 1 1271 1322
mp 14674 14675 14677
intro 14678
intro 14679
gen 14680
gen 14681
mp 111 14673 14682
intro 14683
= 9576 193
spec 100 51 1271
= 1 6
subst 14687 193 222 9595 13902
subst 9580 222 193 14688 9578
mp 14685 14686 14689
intro 14690
gen 14691
mp 103 14684 14692
intro 14693
spec 95 1 1271
spec 3 1 1271
mp 3 14695 14696
intro 14697
gen 14698
mp 98 14694 14699
intro 14700
= 9581 1
spec 90 0 1271
mp 14702 14703 9585
intro 14704
gen 14705
mp 93 14701 14706
intro 14707
* 69 193
* 5 193
* 17 14710
= 14709 14711
imp 84 14712
all 14713
* 59 0
* 1 0
* 5 14716
= 14715 14717
ind 84
* 69 0
= 14720 1
* 5 0
= 11678 70
= 1 14722
mul0 1
law 14725
refl 14716
law 14727
subst 14724 14716 0 14726 14728
refl 14722
law 14730
subst 14723 0 14716 14729 14731
= 1 11678
mul0 5
law 14734
subst 14733 14722 0 14735 14731
subst 2109 14722 14717 14732 14736
mul0 59
law 14738
subst 14721 0 14717 14737 14739
mp 14718 14719 14740
* 727 6
= 14742 1
+ 82 69
* 727 5
+ 14745 727
= 14746 1
+ 83 69
+ 10255 727
= 14749 1
+ 59 5
* 17 14751
+ 69 17
* 112 14753
= 14754 678
* 17 6
= 1 14756
mulS 5 1
law 14758
refl 14710
law 14760
subst 14757 14710 14751 14759 14761
refl 14752
law 14763
subst 14755 14751 14710 14762 14764
= 1 14754
+ 69 1
* 112 14767
+ 10255 678
= 14768 14769
spec 7841 59 7842
spec 14770 5 14771
subst 14766 14752 14748 14772 14764
subst 14750 14752 14711 14765 14773
= 14746 9353
refl 14744
law 14776
subst 14775 82 83 1271 14777
subst 14747 14748 14711 14774 14778
mulS 69 1
law 14780
subst 14743 14744 14711 14779 14781
intro 14782
gen 14783
mp 14714 14741 14784
gen 14785
gen 14786
mp 87 14708 14787
intro 14788
+ 112 17
* 14790 5
= 14791 1
* 1 18
* 5 14790
= 14794 1
+ 3866 64
+ 7623 7647
= 14797 1
+ 70 64
+ 148 7647
= 14800 11629
spec 66 1 1271
spec 65 5 14802
refl 14799
law 14804
subst 14801 64 59 14803 14805
+ 1 7647
= 14797 14807
spec 65 17 14802
refl 14796
law 14810
subst 14808 3866 70 14809 14811
subst 14798 14799 77 14806 14812
* 5 113
+ 7623 59
= 14814 14815
spec 73 17 7061
spec 14816 5 14817
subst 14795 14796 77 14813 14818
* 14790 1
* 1 14790
= 14820 14821
spec 66 18 1271
spec 14822 1 14823
subst 14792 14793 77 14819 14824
gen 14825
gen 14826
gen 14827
mp 81 14789 14828
intro 14829
* 17 13926
* 17 193
+ 69 14832
= 14831 14833
imp 72 14834
all 14835
* 5 9581
+ 59 14722
= 14837 14838
ind 72
* 17 1316
= 14841 1
= 69 1
+ 59 0
+ 69 0
= 14845 14767
refl 14844
law 14847
subst 14846 0 14722 14736 14848
= 1 14845
add0 59
law 14851
subst 14850 14844 59 14852 14848
subst 14843 14844 14838 14849 14853
= 14841 70
refl 14837
law 14856
subst 14855 9581 1 9585 14857
subst 14842 59 14838 14854 14858
mp 14839 14840 14859
* 112 13940
= 14861 1
* 17 9
s 18
* 112 14864
= 14865 1
+ 68 17
* 112 18
+ 14868 112
= 14869 1
+ 71 17
+ 727 148
+ 14872 112
= 14873 1
+ 70 17
+ 69 14875
+ 148 112
+ 727 14877
+ 727 1
= 14878 14879
* 112 6
= 1 14881
mulS 17 1
law 14883
refl 14832
law 14885
subst 14882 14832 14875 14884 14886
refl 14876
law 14888
subst 14880 14875 14832 14887 14889
+ 14872 1
+ 727 11629
= 14891 14892
+ 2738 5
+ 14894 1
+ 2738 8
= 14895 14896
all 14897
spec 23 69 1271
spec 14898 70 14899
spec 14893 17 14900
subst 14874 14876 14833 14890 14901
= 14869 3172
refl 14867
law 14904
subst 14903 68 71 1271 14905
subst 14870 14871 14833 14902 14906
mulS 17 8
law 14908
subst 14866 14867 14833 14907 14909
= 14861 678
addS 5 1
law 14912
refl 14831
law 14914
subst 14911 13926 9 14913 14915
subst 14862 14863 14833 14910 14916
intro 14917
gen 14918
mp 14836 14860 14919
gen 14920
gen 14921
mp 75 14830 14922
intro 14923
= 14710 12317
imp 65 14925
all 14926
= 14716 48
ind 65
= 14722 1
* 0 5
= 1 14931
spec 49 1 1271
refl 48
law 14934
subst 14932 48 0 14933 14935
subst 14930 0 48 14936 14726
mp 14928 14929 14937
= 14756 1
= 14753 1
+ 64 5
* 6 17
= 1 14942
spec 62 1 1271
spec 61 5 14944
refl 12317
law 14946
subst 14943 12317 14941 14945 14947
= 14753 42
refl 14751
law 14950
subst 14949 59 64 1271 14951
subst 14940 14941 12317 14948 14952
subst 14939 14751 12317 14953 14759
intro 14954
gen 14955
mp 14927 14938 14956
gen 14957
mp 67 14924 14958
intro 14959
* 6 193
+ 14710 193
= 14961 14962
imp 61 14963
all 14964
+ 14716 0
= 12458 14966
ind 61
= 12462 1
+ 14722 0
= 1 14970
add0 14716
law 14972
refl 14966
law 14974
subst 14971 14966 14716 14973 14975
subst 2109 14716 14966 14976 14729
subst 14969 0 14966 14977 12466
mp 14967 14968 14978
* 168 6
= 14980 1
+ 9805 168
= 14982 1
+ 60 6
+ 69 5
+ 14985 168
= 14986 1
+ 60 5
s 14988
+ 14985 17
s 14990
= 14991 1
+ 14751 1
s 14993
+ 14753 5
s 14995
= 14996 1
+ 14751 193
+ 14753 6
= 14999 13928
refl 14998
law 15001
subst 15000 14751 14710 14762 15002
= 1 14999
addS 14751 1
law 15005
subst 15004 14998 14994 15006 15002
subst 14997 14998 14962 15003 15007
= 14991 193
+ 14985 1
+ 14767 5
= 15010 15011
+ 817 1
+ 14879 5
= 15013 15014
all 15015
spec 29 59 1271
spec 15016 1 15017
spec 15012 5 15018
refl 14989
law 15020
subst 15009 14988 14993 15019 15021
subst 14992 14994 14962 15008 15022
addS 60 5
law 15024
subst 14987 14989 14962 15023 15025
= 14982 13932
subst 15027 58 60 1271 12586
subst 14983 14984 14962 15026 15028
mulS 6 1
law 15030
subst 14981 12584 14962 15029 15031
intro 15032
gen 15033
mp 14965 14979 15034
gen 15035
mp 63 14960 15036
intro 15037
* 51 193
= 15039 193
imp 56 15040
all 15041
* 51 0
= 15043 0
ind 56
mul0 51
law 15046
mp 15044 15045 15047
* 51 6
= 15049 1
+ 55 51
+ 365 51
= 15052 1
+ 55 0
s 15054
+ 365 0
s 15056
= 15057 1
s 55
= 366 193
refl 15059
law 15061
subst 15060 55 1 1271 15062
= 15057 193
add0 55
law 15065
refl 15055
law 15067
subst 15064 15054 55 15066 15068
subst 15058 15059 193 15063 15069
addS 55 0
law 15071
subst 15053 15055 193 15070 15072
mulS 51 1
law 15074
subst 15050 15051 193 15073 15075
intro 15076
gen 15077
mp 15042 15048 15078
mp 57 15038 15079
intro 15080
= 7008 1
+ 14716 1
+ 14722 5
= 15084 1
= 15084 13
refl 15083
law 15087
subst 15086 14716 0 14726 15088
subst 15085 2 1 14696 15089
mulS 1 0
law 15091
subst 15082 15083 1 15090 15092
gen 15093
mp 54 15081 15094
intro 15095
* 0 193
= 15097 0
imp 49 15098
all 15099
* 0 0
= 15101 0
ind 49
mul0 0
law 15104
mp 15102 15103 15105
* 0 6
= 15107 1
+ 48 0
+ 14931 0
= 15110 1
add0 48
law 15112
subst 15111 48 0 1271 15113
mulS 0 1
law 15115
subst 15108 15109 0 15114 15116
intro 15117
gen 15118
mp 15100 15106 15119
mp 50 15096 15120
intro 15121
= 113 25
imp 15123 3729
= 128 8
= 127 5
imp 15125 15126
all 15127
spec 40 17 1271
spec 15128 5 15129
spec 15124 1 15130
= 135 1
= 13988 1
spec 14 5 9577
subst 15133 13 8 15134 1271
subst 15132 42 8 15135 14024
mp 36 15131 15136
intro 15137
gen 15138
gen 15139
gen 15140
mp 47 15122 15141
intro 15142
+ 17 193
= 15144 13926
imp 15145 37
imp 38 15146
all 15147
= 1316 9581
imp 15149 104
ind 38
subst 14676 9581 1 9585 1271
subst 3555 1316 1 15152 13945
intro 15153
mp 15150 15151 15154
= 13983 9
inj 25 8
law 15157
+ 112 6
= 15159 1
subst 15160 13926 9 14913 1271
= 1 15159
addS 17 1
law 15163
refl 15144
law 15165
subst 15162 15144 13983 15164 15166
subst 13986 15144 9 15161 15167
mp 15156 15158 15168
mp 36 1271 15169
intro 15170
intro 15171
gen 15172
mp 15148 15155 15173
gen 15174
gen 15175
mp 41 15143 15176
intro 15177
+ 112 18
= 15179 1
+ 14790 5
= 15181 1
+ 6966 1
+ 17 112
+ 15184 1
= 15185 7692
spec 6913 17 6914
spec 15186 1 15187
= 15181 13
spec 3173 5 3174
refl 19
law 15191
subst 15189 18 6966 15190 15192
subst 15182 15183 31 15188 15193
= 1 15181
+ 14790 1
= 15196 7691
spec 3227 5 3228
spec 15197 1 15198
subst 15195 19 20 15199 15192
subst 15180 19 31 15194 15200
gen 15201
gen 15202
gen 15203
mp 35 15178 15204
intro 15205
+ 17 13
+ 135 17
= 1 15208
spec 3227 1 3228
spec 6912 5 15210
refl 26
law 15212
subst 15209 26 15207 15211 15213
= 15179 113
refl 20
law 15216
subst 15215 8 13 7213 15217
subst 15180 15207 26 15214 15218
subst 15182 20 26 15219 15199
gen 15220
gen 15221
gen 15222
mp 30 15206 15223
intro 15224
+ 18 193
+ 17 13926
= 15226 15227
imp 21 15228
all 15229
+ 8 0
+ 5 9581
= 15231 15232
ind 21
+ 18 0
= 15235 1
= 18 25
= 1 1316
refl 9581
law 15239
subst 15238 9581 1 9585 15240
refl 8
law 15242
subst 15237 1 9581 15241 15243
add0 8
law 15245
subst 15236 8 15232 15244 15246
mp 15233 15234 15247
+ 14790 6
= 15249 1
s 19
s 15181
= 15252 1
s 20
s 15179
= 15255 1
+ 17 9
+ 112 14864
= 15258 113
= 1 13940
subst 15260 13926 9 14913 13956
refl 15257
law 15262
subst 15259 9 13926 15261 15263
= 1 15258
addS 17 8
law 15266
subst 15265 15257 15254 15267 15263
subst 15256 15257 15227 15264 15268
= 15252 193
refl 15251
law 15271
subst 15270 19 20 1271 15272
subst 15253 15254 15227 15269 15273
addS 18 1
law 15275
subst 15250 15251 15227 15274 15276
intro 15277
gen 15278
mp 15230 15248 15279
gen 15280
gen 15281
mp 24 15225 15282
intro 15283
= 13926 9543
imp 14 15285
all 15286
= 9581 2
ind 14
+ 0 5
= 1 15290
refl 2
law 15292
subst 15291 2 1 14696 15293
subst 14674 1 2 15294 9585
mp 15288 15289 15295
= 14864 1
s 13
= 1 9546
spec 11 1 1271
spec 10 5 15300
subst 15299 9543 15298 15301 9597
= 14864 193
refl 9
law 15304
subst 15303 8 13 1271 15305
subst 15297 15298 9543 15302 15306
subst 13941 9 9543 15307 14913
intro 15308
gen 15309
mp 15287 15296 15310
gen 15311
mp 16 15284 15312
intro 15313
+ 6 193
s 13926
= 15315 15316
imp 10 15317
all 15318
+ 193 0
= 15320 9582
ind 10
+ 6 0
= 15323 1
subst 13879 1 9581 15241 13902
add0 193
law 15326
subst 15324 193 9582 15325 15327
mp 15321 15322 15328
+ 168 6
= 15330 1
s 7
s 9549
= 15333 1
s 9
s 14864
= 15336 193
refl 15335
law 15338
subst 15337 9 13926 15261 15339
= 15333 193
refl 15332
law 15342
subst 15341 7 9 1271 15343
subst 15334 15335 15316 15340 15344
addS 6 1
law 15346
subst 15331 15332 15316 15345 15347
intro 15348
gen 15349
mp 15319 15329 15350
gen 15351
mp 12 15314 15352
intro 15353
+ 0 193
= 15355 193
imp 3 15356
all 15357
+ 0 0
= 15359 0
ind 3
add0 0
law 15362
mp 15360 15361 15363
+ 0 6
= 15365 1
s 2
s 15290
= 15368 193
refl 15367
law 15370
subst 15369 2 1 1271 15371
addS 0 1
law 15373
subst 15366 15367 193 15372 15374
intro 15375
gen 15376
mp 15358 15364 15377
mp 4 15354 15378"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) :=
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
