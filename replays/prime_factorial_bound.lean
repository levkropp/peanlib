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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
* 1 5
s 26
= 4 27
imp 28 7
all 29
imp 30 7
* 3 27
+ 32 1
= 12 33
imp 34 7
all 35
imp 36 7
imp 37 7
imp 31 38
imp 39 7
s 12
+ 41 3
v n6
= 42 43
imp 44 7
all 45
imp 46 7
s 5
+ 48 3
v n3
* 41 50
s 51
= 49 52
imp 53 7
all 54
imp 55 7
v n4
* 3 52
+ 58 5
= 57 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 56 64
imp 65 7
* 41 5
s 67
+ 68 3
s 41
* 70 50
s 71
= 69 72
imp 73 7
all 74
imp 75 7
* 3 72
+ 77 67
= 57 78
imp 79 7
all 80
imp 81 7
imp 82 7
imp 76 83
imp 84 7
imp 66 85
imp 47 86
all 87
all 88
s 50
+ 90 3
s 57
* 92 5
s 93
= 91 94
imp 95 7
all 96
imp 97 7
* 3 94
+ 99 50
= 12 100
imp 101 7
all 102
imp 103 7
imp 104 7
imp 98 105
imp 106 7
imp 107 7
imp 89 108
imp 109 7
imp 110 7
imp 40 111
imp 112 7
imp 113 7
all 114
imp 115 7
imp 116 7
all 117
imp 118 7
* 50 3
= 120 5
imp 121 7
all 122
imp 123 7
+ 50 3
= 125 12
imp 126 7
all 127
imp 128 7
imp 124 129
imp 119 130
all 131
all 132
imp 25 133
all 134"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
= 25 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
= 70 5
imp 258 89
all 259
imp 260 89
imp 207 123
imp 261 262
all 263
all 264
= 48 5
imp 266 89
all 267
imp 268 89
imp 269 206
all 270
= 59 17
imp 272 89
all 273
imp 274 89
imp 275 119
imp 261 276
all 277
all 278
= 59 51
imp 280 89
all 281
imp 282 89
= 1 51
imp 283 284
all 285
s 51
+ 287 1
= 288 5
imp 289 89
all 290
imp 291 89
imp 284 89
= 1 5
imp 293 294
imp 275 295
all 296
imp 297 89
imp 292 298
imp 299 89
imp 283 89
imp 300 301
all 302
= 7 17
imp 304 89
all 305
imp 306 89
imp 215 307
all 308
all 309
s 142
+ 311 1
v n5
s 313
= 312 314
imp 315 89
all 316
imp 317 89
* 311 5
+ 319 127
= 320 313
* 311 1
+ 322 17
= 323 313
imp 324 219
imp 321 325
imp 318 326
all 327
all 328
all 329
all 330
all 331
all 332
s 127
= 184 334
imp 335 89
all 336
imp 337 89
* 334 1
+ 339 17
= 340 142
imp 341 89
all 342
imp 343 89
imp 344 89
imp 338 345
imp 346 89
= 7 334
imp 348 89
all 349
imp 350 89
+ 339 5
= 352 142
imp 353 89
all 354
imp 355 89
imp 356 89
imp 351 357
imp 358 89
imp 359 119
imp 347 360
all 361
all 362
all 363
all 364
* 183 127
s 366
= 7 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 5
= 142 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
* 367 1
+ 381 5
= 382 142
imp 383 89
all 384
imp 385 89
imp 386 89
imp 371 387
imp 388 89
imp 380 389
all 390
all 391
all 392
all 393
* 334 142
s 395
= 184 396
imp 397 89
all 398
imp 399 89
* 1 396
+ 401 17
= 313 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 400 407
imp 408 89
= 7 396
imp 410 89
all 411
imp 412 89
+ 401 5
= 313 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 413 419
imp 420 89
imp 421 119
imp 409 422
all 423
all 424
all 425
all 426
all 427
* 51 5
s 429
= 288 430
imp 431 89
all 432
imp 433 89
* 1 430
+ 435 51
= 17 436
imp 437 89
all 438
imp 439 89
imp 440 89
imp 434 441
imp 442 89
= 184 0
imp 444 89
all 445
imp 446 89
* 183 5
s 448
+ 449 1
s 183
* 451 127
s 452
= 450 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 448
= 142 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
imp 380 466
imp 447 467
all 468
all 469
+ 334 1
= 471 430
imp 472 89
all 473
imp 474 89
+ 435 127
= 17 476
imp 477 89
all 478
imp 479 89
imp 480 89
imp 475 481
imp 482 89
imp 483 89
imp 470 484
imp 485 89
imp 486 89
imp 443 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 284
all 496
= 246 6
imp 498 89
all 499
imp 500 89
all 501
= 352 17
imp 503 89
all 504
imp 505 89
imp 506 89
imp 351 507
imp 508 89
imp 509 89
all 510
imp 511 89
all 512
all 513
imp 389 380
all 515
all 516
all 517
all 518
imp 380 89
all 520
imp 521 89
all 522
all 523
all 524
v n6
s 526
= 184 527
imp 528 89
all 529
imp 530 89
imp 531 467
all 532
all 533
s 311
* 535 5
s 536
= 471 537
imp 538 89
all 539
imp 540 89
* 1 537
+ 542 127
= 17 543
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
imp 550 89
imp 534 551
imp 552 89
imp 553 89
imp 443 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
v n7
= 184 563
imp 564 89
all 565
imp 566 89
imp 567 467
all 568
all 569
* 314 5
s 571
= 471 572
imp 573 89
all 574
imp 575 89
* 1 572
+ 577 127
= 17 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 576 583
imp 584 89
imp 585 89
imp 570 586
imp 587 89
imp 588 89
imp 443 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
* 183 1
= 5 598
imp 599 89
imp 597 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 562 605
all 606
all 607
imp 231 89
all 609
imp 610 89
imp 611 206
all 612
imp 275 275
imp 102 614
all 615
imp 616 89
imp 92 617
imp 618 89
imp 619 89
imp 102 620
imp 621 89
all 622
imp 250 212
all 624
= 7 127
imp 626 89
all 627
imp 628 89
+ 69 1
= 630 127
imp 631 89
imp 629 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 250 640
all 641
all 642
= 17 0
= 1 127
imp 644 645
= 246 127
imp 647 89
all 648
imp 649 89
* 127 1
+ 651 5
= 652 142
imp 653 89
all 654
imp 655 89
imp 656 89
imp 629 657
imp 658 89
imp 650 659
imp 660 89
imp 646 661
imp 662 89
imp 634 663
all 664
all 665
all 666
all 667
= 5 0
= 1 17
imp 669 670
= 246 17
imp 672 89
all 673
imp 674 89
+ 70 5
= 676 127
imp 677 89
all 678
imp 679 89
imp 680 89
imp 307 681
imp 682 89
imp 675 683
imp 684 89
imp 671 685
imp 686 89
imp 687 89
all 688
imp 689 89
all 690
all 691
imp 188 123
all 693
all 694
= 59 127
imp 696 89
all 697
imp 698 89
= 59 142
imp 700 89
all 701
imp 702 89
imp 699 275
imp 703 704
all 705
imp 706 89
imp 275 707
imp 708 89
imp 709 89
imp 699 710
imp 711 89
imp 703 275
imp 699 713
all 714
imp 715 89
imp 699 716
imp 717 89
imp 718 89
imp 275 719
imp 720 89
imp 712 721
all 722
all 723
all 724
= 651 17
imp 726 89
all 727
imp 728 89
= 651 18
imp 730 89
all 731
imp 732 89
= 651 5
imp 734 89
all 735
imp 736 89
imp 733 737
imp 729 738
all 739
all 740
all 741
imp 733 729
imp 737 743
all 744
all 745
all 746
+ 17 163
+ 0 651
= 748 749
imp 750 89
all 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 756 261
all 757
all 758
* 313 5
+ 142 760
* 313 1
+ 127 762
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
+ 127 760
+ 17 762
= 771 772
imp 773 89
all 774
imp 775 89
imp 776 89
all 777
imp 778 89
= 761 772
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 779 786
imp 770 787
all 788
all 789
all 790
all 791
* 142 5
+ 127 793
* 142 1
+ 17 795
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
+ 17 793
+ 127 795
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 803 812
all 813
all 814
all 815
= 795 127
imp 817 89
all 818
imp 819 89
imp 803 779
imp 820 821
all 822
all 823
all 824
all 825
imp 261 756
all 827
all 828
= 59 313
imp 830 89
all 831
imp 832 89
imp 833 275
imp 703 834
all 835
imp 836 89
imp 703 837
imp 838 89
imp 839 89
imp 699 840
imp 841 89
imp 699 834
all 843
imp 844 89
imp 703 845
imp 846 89
imp 847 89
imp 275 848
imp 849 89
imp 842 850
imp 770 851
all 852
all 853
all 854
all 855
imp 644 669
= 7 142
imp 858 89
all 859
imp 860 89
* 127 17
+ 862 1
= 863 142
imp 864 89
imp 861 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 650 870
imp 871 89
imp 857 872
imp 873 89
imp 634 874
all 875
all 876
all 877
all 878
imp 669 206
imp 675 637
imp 881 89
imp 880 882
imp 883 89
imp 884 89
all 885
imp 886 89
all 887
all 888
= 471 313
imp 890 89
all 891
imp 892 89
* 142 127
+ 894 17
= 895 313
imp 896 89
imp 893 897
imp 898 89
= 7 313
imp 900 89
all 901
imp 902 89
+ 793 1
= 904 313
imp 905 89
imp 903 906
imp 907 89
= 127 5
= 17 1
imp 910 89
imp 909 911
imp 912 89
imp 908 913
imp 899 914
all 915
all 916
all 917
all 918
all 919
all 920
imp 663 634
imp 874 922
imp 650 923
all 924
all 925
all 926
all 927
imp 663 631
imp 874 929
all 930
all 931
all 932
all 933
+ 142 651
= 748 935
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 687 942
all 943
all 944
all 945
= 127 0
= 5 17
imp 947 948
= 246 142
imp 950 89
all 951
imp 952 89
= 184 142
imp 954 89
all 955
imp 956 89
+ 795 17
= 958 127
imp 959 89
all 960
imp 961 89
imp 962 89
imp 957 963
imp 964 89
imp 953 965
imp 966 89
imp 949 967
imp 968 89
imp 833 713
all 970
imp 971 89
imp 699 972
imp 973 89
imp 974 89
imp 703 975
imp 976 89
imp 850 977
imp 969 978
all 979
all 980
all 981
all 982
= 25 127
imp 984 89
all 985
imp 986 89
imp 712 89
all 988
imp 989 89
imp 987 990
all 991
all 992
all 993
all 990
all 995
imp 261 737
imp 729 997
all 998
all 999
all 1000
* 862 1
= 1002 163
imp 1003 89
all 1004
imp 1005 89
imp 261 1006
all 1007
all 1008
all 1009
imp 644 89
imp 1006 261
imp 1011 1012
all 1013
all 1014
all 1015
= 651 313
imp 1017 89
all 1018
imp 1019 89
= 651 142
imp 1021 89
all 1022
imp 1023 89
= 59 526
imp 1025 89
all 1026
imp 1027 89
imp 833 703
imp 1028 1029
all 1030
imp 1031 89
imp 1024 1032
imp 1033 89
imp 1034 89
imp 1020 1035
imp 1036 89
* 17 313
= 59 1038
imp 1039 89
all 1040
imp 1041 89
* 17 142
= 59 1043
imp 1044 89
all 1045
imp 1046 89
* 17 127
= 59 1048
imp 1049 89
all 1050
imp 1051 89
imp 1047 1052
imp 1042 1053
imp 1037 1054
all 1055
all 1056
all 1057
all 1058
all 1059
imp 119 261
all 1061
all 1062
imp 275 284
imp 699 1064
all 1065
= 55 17
imp 1067 89
all 1068
imp 1069 89
imp 275 283
imp 699 1071
all 1072
imp 1073 89
imp 97 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1066 1079
all 1080
all 1081
= 651 69
imp 1083 89
all 1084
imp 1085 89
imp 729 1086
all 1087
all 1088
all 1089
imp 699 284
imp 275 1091
all 1092
= 59 862
imp 1094 89
all 1095
imp 1096 89
imp 1097 699
imp 699 1097
imp 1099 89
imp 1098 1100
imp 1101 89
imp 1093 1102
all 1103
all 1104
all 1105
imp 703 284
imp 275 1107
all 1108
imp 1097 275
imp 275 1097
imp 1111 89
imp 1110 1112
imp 1113 89
imp 1109 1114
all 1115
all 1116
all 1117
= 184 526
imp 1119 89
all 1120
imp 1121 89
imp 1122 467
all 1123
all 1124
s 319
= 471 1126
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
imp 1125 1140
imp 1141 89
imp 1142 89
imp 443 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 737 132
imp 1151 1152
all 1153
= 128 183
imp 1155 89
all 1156
imp 1157 89
imp 737 1158
imp 562 1159
all 1160
imp 1154 1161
all 1162
= 25 0
imp 1164 89
all 1165
imp 1166 89
imp 261 1167
imp 495 1168
all 1169
ind 1154
= 70 51
imp 1172 89
all 1173
imp 1174 89
= 288 17
imp 1176 89
all 1177
imp 1178 89
imp 293 670
imp 699 1180
all 1181
imp 1182 89
imp 1179 1183
imp 1184 89
hyp
spec 302 5 1186
mp 1185 1187 1186
spec 496 1 1186
mp 495 1189 1186
subst 737 1 51 1190 1186
mp 1175 1188 1191
intro 1192
dne 1193
intro 1194
intro 1195
gen 1196
mp 1170 1171 1197
s 563
= 184 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 467
all 1204
all 1205
s 314
* 1207 5
s 1208
= 471 1209
imp 1210 89
all 1211
imp 1212 89
* 1 1209
+ 1214 127
= 17 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1213 1220
imp 1221 89
imp 1222 89
imp 1206 1223
imp 1224 89
imp 1225 89
imp 443 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
v n8
= 184 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 467
all 1240
all 1241
* 527 5
s 1243
= 471 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 127
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
imp 1257 89
imp 1242 1258
imp 1259 89
imp 1260 89
imp 443 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 5 339
imp 1270 89
imp 1269 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1234 1276
spec 607 5 1186
spec 1277 1 1278
mp 562 1279 1186
= 143 334
imp 1281 89
all 1282
imp 1283 89
= 795 334
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
= 128 334
imp 1290 89
all 1291
imp 1292 89
+ 313 1
= 1294 142
imp 1295 89
all 1296
imp 1297 89
= 143 5
imp 1299 89
all 1300
imp 1301 89
= 1294 5
imp 1303 89
all 1304
imp 1305 89
imp 1302 1306
imp 1298 1307
+ 526 1
= 1309 17
imp 1310 89
all 1311
imp 1312 89
= 1309 5
imp 1314 89
all 1315
imp 1316 89
imp 123 1317
imp 1313 1318
all 1319
spec 140 127 1186
spec 1320 17 1321
spec 1308 183 1322
= 795 5
imp 1324 89
all 1325
imp 1326 89
= 762 5
imp 1328 89
all 1329
imp 1330 89
imp 1331 1298
imp 1269 1332
spec 1333 1 1186
mp 597 1334 1186
* 334 5
= 795 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 1327
imp 1327 1340
imp 1342 89
imp 1341 1343
= 59 311
imp 1345 89
all 1346
imp 1347 89
imp 1348 284
imp 833 1349
all 1350
= 59 314
imp 1352 89
all 1353
imp 1354 89
imp 1355 284
imp 275 1356
all 1357
* 311 17
= 59 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 275
imp 275 1363
imp 1365 89
imp 1364 1366
imp 1367 89
imp 1358 1368
= 59 527
imp 1370 89
all 1371
imp 1372 89
imp 1373 284
imp 275 1374
all 1375
* 314 17
= 59 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 275
imp 275 1381
imp 1383 89
imp 1382 1384
imp 1385 89
imp 1376 1386
all 1387
spec 1117 183 1186
spec 1388 1 1389
spec 1369 127 1390
= 762 311
imp 1392 89
all 1393
imp 1394 89
= 1 313
imp 293 1396
imp 1028 1397
= 288 313
imp 1399 89
all 1400
imp 1401 89
all 1398
imp 1403 89
imp 1402 1404
mp 1403 1186 1186
intro 1406
intro 1407
mp 1405 1186 1408
intro 1409
dne 1410
spec 1398 1 1411
mp 833 1412 1186
mp 293 1413 1186
subst 1355 1 142 1414 1186
mp 1395 1186 1415
intro 1416
dne 1417
intro 1418
intro 1419
gen 1420
mp 1351 1391 1421
mp 1341 1186 1186
intro 1423
intro 1424
mp 1344 1422 1425
intro 1426
dne 1427
subst 1331 5 598 1186 1186
mp 1340 1428 1429
mp 1327 1335 1430
mp 147 1323 1431
spec 117 17 1186
mp 1293 1432 1433
mp 1284 1186 1434
intro 1435
= 183 0
imp 1437 89
imp 207 1306
imp 1331 1439
spec 264 127 1186
spec 1440 183 1441
mp 1288 1442 1186
nz 17
law 1444
mp 1438 1443 1445
mp 1284 1186 1446
intro 1447
mp 1289 1436 1448
intro 1449
dne 1450
intro 1451
mp 599 1186 1186
intro 1453
intro 1454
mp 601 1186 1455
intro 1456
dne 1457
mp 599 1452 1458
intro 1459
mp 597 1186 1186
intro 1461
intro 1462
mp 601 1186 1463
intro 1464
dne 1465
mp 597 1460 1466
intro 1467
mp 602 1468 1186
mp 1284 1186 1469
intro 1470
gen 1471
mp 604 1280 1472
intro 1473
dne 1474
intro 1475
intro 1476
gen 1477
intro 1478
gen 1479
mp 1163 1198 1480
intro 1481
gen 1482
intro 1483
imp 1052 275
imp 275 1052
imp 1486 89
imp 1485 1487
imp 833 284
imp 275 1489
all 1490
* 127 142
= 59 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 699
imp 699 1496
imp 1498 89
imp 1497 1499
imp 1500 89
imp 1491 1501
= 59 161
imp 1503 89
all 1504
imp 1505 89
imp 1506 703
imp 703 1506
imp 1508 89
imp 1507 1509
imp 1510 89
imp 1093 1511
all 1512
spec 1105 5 1186
spec 1513 17 1514
spec 1502 1 1515
mp 1109 1516 1186
mp 1485 1186 1186
intro 1518
intro 1519
mp 1488 1517 1520
intro 1521
dne 1522
* 5 17
* 1 127
= 651 1525
spec 66 17 1186
spec 1526 5 1527
subst 261 69 1524 1528 1186
mp 1052 1523 1529
intro 1530
mp 1110 1186 1531
= 1 862
refl 69
law 1534
subst 1533 69 1524 1528 1535
= 70 127
imp 1537 89
all 1538
imp 1539 89
= 70 163
imp 1541 89
all 1542
imp 1543 89
imp 1540 1544
spec 1089 1 1186
spec 1088 5 1546
spec 1545 17 1547
mp 275 1548 1186
subst 261 1524 69 1536 1549
intro 1550
mp 1111 1532 1551
intro 1552
intro 1553
gen 1554
gen 1555
gen 1556
mp 1118 1484 1557
intro 1558
* 17 51
spec 53 17 1186
= 59 163
imp 1562 89
all 1563
imp 1564 89
imp 699 283
imp 275 1566
all 1567
imp 1568 89
imp 1070 1569
imp 1570 89
imp 1571 89
imp 97 1572
imp 1573 89
= 55 127
imp 1575 89
all 1576
imp 1577 89
imp 703 283
imp 699 1579
all 1580
imp 1581 89
imp 1578 1582
imp 1583 89
imp 1584 89
imp 1070 1585
imp 1586 89
= 59 894
imp 1588 89
all 1589
imp 1590 89
* 142 51
= 59 1592
imp 1593 89
all 1594
imp 1595 89
imp 1591 1596
imp 1506 1597
imp 1587 1598
= 55 142
imp 1600 89
all 1601
imp 1602 89
imp 833 283
imp 703 1604
all 1605
imp 1606 89
imp 1603 1607
imp 1608 89
imp 1609 89
imp 1578 1610
imp 1611 89
= 59 1560
imp 1613 89
all 1614
imp 1615 89
imp 1047 1616
imp 1052 1617
imp 1612 1618
all 1619
imp 1028 703
imp 833 1621
all 1622
imp 1623 89
imp 1020 1624
imp 1625 89
imp 1626 89
imp 1024 1627
imp 1628 89
imp 1042 1052
imp 1047 1630
imp 1629 1631
all 1632
all 1633
spec 1059 1 1186
spec 1058 5 1635
spec 1634 51 1636
spec 1620 17 1637
spec 1599 1 1638
spec 1081 1 1186
spec 1080 5 1640
mp 1093 1641 1186
mp 1574 1639 1642
* 1 17
= 1644 70
spec 1563 17 1186
= 1 163
spec 1526 1 1527
refl 70
law 1649
subst 1647 70 1644 1648 1650
mp 1645 1646 1651
intro 1652
mp 1565 1643 1653
mp 1097 1654 1186
subst 261 1560 17 1561 1655
intro 1656
mp 1098 1186 1657
= 70 142
imp 1659 89
all 1660
imp 1661 89
= 70 793
imp 1663 89
all 1664
imp 1665 89
imp 1662 1666
spec 1088 17 1546
spec 1667 5 1668
mp 699 1669 1186
intro 1670
mp 1099 1658 1671
intro 1672
intro 1673
gen 1674
gen 1675
gen 1676
mp 1106 1559 1677
intro 1678
= 795 862
imp 1680 89
all 1681
imp 1682 89
* 127 64
= 1684 69
spec 1681 64 1186
* 142 1524
= 1687 1
* 651 5
* 793 17
= 1690 1644
refl 1689
law 1692
subst 1691 651 17 1186 1693
= 1 1690
* 793 1
* 142 59
= 1696 1697
* 760 1
* 313 59
= 1699 1700
all 1701
spec 86 127 1186
spec 1702 1 1703
spec 1698 5 1704
subst 1695 1689 1684 1705 1693
subst 1688 1689 69 1694 1706
mp 1685 1686 1707
intro 1708
mp 1683 1186 1709
intro 1710
gen 1711
mp 728 1186 1712
intro 1713
dne 1714
intro 1715
gen 1716
gen 1717
gen 1718
mp 1090 1679 1719
intro 1720
spec 97 5 1186
mp 1070 1186 1722
spec 97 1 1186
mp 97 1186 1724
spec 1062 1 1186
spec 1061 51 1726
imp 703 1091
spec 1728 1 1186
mp 699 1729 1186
mp 275 1730 1186
mp 284 1727 1731
intro 1732
intro 1733
gen 1734
mp 1073 1725 1735
intro 1736
mp 1076 1723 1737
intro 1738
intro 1739
gen 1740
gen 1741
mp 1082 1721 1742
intro 1743
spec 92 5 1186
subst 737 5 1 1186 1745
intro 1746
gen 1747
gen 1748
mp 1063 1744 1749
intro 1750
imp 669 89
* 127 526
= 59 1753
imp 1754 89
all 1755
imp 1756 89
* 127 313
= 59 1758
imp 1759 89
all 1760
imp 1761 89
* 142 563
= 59 1763
imp 1764 89
all 1765
imp 1766 89
* 142 526
= 59 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 275
imp 1767 1773
all 1774
imp 1775 89
imp 1762 1776
imp 1777 89
imp 1778 89
imp 1757 1779
imp 1780 89
imp 1781 89
all 1782
* 313 1235
= 59 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 704
all 1789
imp 1790 89
imp 275 1791
imp 1792 89
imp 1793 89
imp 1767 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
* 5 127
* 5 142
spec 995 1801 1186
spec 1799 1800 1802
= 70 1492
imp 1804 89
all 1805
imp 1806 89
= 651 1758
imp 1808 89
all 1809
imp 1810 89
= 651 1753
imp 1812 89
all 1813
imp 1814 89
mp 1778 1186 1186
intro 1816
intro 1817
mp 1780 1186 1818
intro 1819
dne 1820
mp 1775 1186 1186
intro 1822
intro 1823
mp 1777 1821 1824
intro 1825
dne 1826
spec 1774 17 1827
= 1038 1038
spec 1813 313 1186
refl 1038
law 1831
mp 1829 1830 1832
intro 1833
mp 1815 1828 1834
= 1043 1043
spec 1809 142 1186
refl 1043
law 1838
mp 1836 1837 1839
intro 1840
mp 1811 1835 1841
* 142 313
= 651 1843
imp 1844 89
all 1845
imp 1846 89
= 70 1843
imp 1848 89
all 1849
imp 1850 89
imp 737 1327
imp 820 1852
= 762 17
imp 1854 89
all 1855
imp 1856 89
imp 261 1331
imp 1857 1858
all 1859
spec 1000 17 1186
spec 1860 5 1861
spec 1853 1492 1862
= 651 1768
imp 1864 89
all 1865
imp 1866 89
= 651 1763
imp 1868 89
all 1869
imp 1870 89
* 313 563
= 59 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 699
imp 1788 1877
= 70 1768
imp 1879 89
all 1880
imp 1881 89
all 1878
imp 1883 89
imp 1882 1884
= 70 1763
imp 1886 89
all 1887
imp 1888 89
imp 1885 89
imp 1890 89
imp 1889 1891
mp 1890 1186 1186
intro 1893
intro 1894
mp 1892 1186 1895
intro 1896
dne 1897
mp 1883 1186 1186
intro 1899
intro 1900
mp 1885 1898 1901
intro 1902
dne 1903
spec 1878 17 1904
mp 1871 1905 1186
mp 1867 1906 1186
mp 729 1863 1907
* 313 526
= 59 1909
imp 1910 89
all 1911
imp 1912 89
* 313 17
* 1914 1
= 1915 760
imp 1916 89
all 1917
imp 1918 89
imp 261 1919
* 526 17
* 1921 1
* 526 5
= 1922 1923
imp 1924 89
all 1925
imp 1926 89
imp 261 1927
all 1928
spec 1009 127 1186
spec 1929 1 1930
spec 1920 142 1931
= 59 563
imp 1933 89
all 1934
imp 1935 89
= 59 1235
imp 1937 89
all 1938
imp 1939 89
imp 1936 1028
imp 1940 1941
= 762 526
imp 1943 89
all 1944
imp 1945 89
all 1942
imp 1947 89
imp 1946 1948
= 762 563
imp 1950 89
all 1951
imp 1952 89
imp 1949 89
imp 1954 89
imp 1953 1955
mp 1954 1186 1186
intro 1957
intro 1958
mp 1956 1186 1959
intro 1960
dne 1961
mp 1947 1186 1186
intro 1963
intro 1964
mp 1949 1962 1965
intro 1966
dne 1967
spec 1942 1 1968
= 1696 1763
imp 1970 89
all 1971
imp 1972 89
imp 947 89
= 142 0
imp 1975 89
imp 1919 261
imp 1976 1977
= 313 0
imp 1979 89
imp 1927 261
imp 1980 1981
all 1982
spec 1015 127 1186
spec 1983 1 1984
spec 1978 526 1985
mp 1974 1986 1186
= 1 793
refl 651
law 1989
subst 1988 651 5 1186 1990
mp 1889 1186 1186
intro 1992
intro 1993
mp 1892 1186 1994
intro 1995
dne 1996
subst 1788 5 651 1991 1997
mp 1973 1987 1998
mp 1936 1969 1999
= 1696 1768
imp 2001 89
all 2002
imp 2003 89
spec 1978 313 1985
mp 1974 2005 1186
mp 1882 1186 1186
intro 2007
intro 2008
mp 1885 1898 2009
intro 2010
dne 2011
subst 1876 5 651 1991 2012
mp 2004 2006 2013
mp 1028 2000 2014
mp 833 1932 2015
subst 1913 651 5 1186 2016
mp 1851 1908 2017
mp 1847 1186 2018
intro 2019
gen 2020
mp 736 1842 2021
intro 2022
dne 2023
mp 1807 1186 2024
intro 2025
gen 2026
mp 1783 1803 2027
intro 2028
dne 2029
mp 1052 1186 2030
intro 2031
= 1 1048
= 1525 0
refl 5
law 2035
subst 670 5 0 1186 2036
spec 49 17 1186
subst 2034 0 5 2037 2038
refl 1524
law 2040
subst 2033 1524 0 2039 2041
spec 102 1 1186
subst 261 0 1524 2042 2043
mp 1052 1186 2044
intro 2045
mp 1752 2032 2046
intro 2047
dne 2048
intro 2049
intro 2050
intro 2051
gen 2052
gen 2053
gen 2054
gen 2055
gen 2056
mp 1060 1751 2057
intro 2058
spec 727 1 1186
= 142 208
imp 2061 89
all 2062
spec 213 127 1186
mp 1974 2064 1186
= 163 17
* 163 208
= 2067 235
* 161 208
* 127 208
= 2069 2070
= 161 127
imp 2071 2072
* 313 127
* 2074 208
= 2075 236
= 2074 5
imp 2076 2077
all 2078
spec 244 163 1186
spec 2079 17 2080
spec 2073 1 2081
* 161 1
= 2083 651
* 161 313
= 2085 1
* 894 5
* 313 142
* 2088 17
= 2089 1
* 1 313
= 762 2091
spec 66 142 1186
spec 2092 17 2093
subst 2090 161 1043 2094 1186
* 5 1492
= 1 2089
* 1492 5
* 1843 17
= 2099 1
* 127 1801
* 142 1038
= 2102 1
* 1800 142
* 1043 1
* 17 795
= 2105 2106
* 163 1
* 127 59
= 2108 2109
all 2110
spec 86 5 1186
spec 2111 127 2112
spec 2107 142 2113
* 163 142
= 2085 2091
* 1 142
= 795 2117
spec 66 127 1186
spec 2118 5 2119
refl 2115
law 2121
subst 2116 163 1800 2120 2122
= 1 2085
* 142 70
= 2083 2125
spec 1702 5 1703
spec 2126 142 2127
subst 2124 2115 2101 2128 2122
subst 2103 2115 2104 2123 2129
subst 2103 2104 2096 2114 2130
* 127 793
* 142 1914
= 2133 795
spec 2092 5 2093
refl 2132
law 2136
subst 2134 793 1801 2135 2137
* 1843 1
* 142 762
= 2139 2140
spec 1702 142 1703
spec 2141 5 2142
subst 2100 2132 2101 2138 2143
subst 2100 2101 2096 2131 2144
= 2089 1644
spec 2092 127 2093
refl 2087
law 2148
subst 2146 894 1492 2147 2149
subst 2090 2098 2096 2145 2150
subst 2097 2087 2096 2151 2149
subst 2086 2104 2096 2114 2123
subst 2086 2096 2087 2152 2153
subst 2086 2087 1043 2095 2154
subst 2084 142 208 1186 2155
mp 2068 2082 2156
mp 2066 1186 2157
intro 2158
gen 2159
mp 2063 2065 2160
intro 2161
dne 2162
mp 258 2060 2163
intro 2164
mp 729 1186 2165
intro 2166
gen 2167
mp 1005 1186 2168
intro 2169
dne 2170
intro 2171
intro 2172
gen 2173
gen 2174
gen 2175
mp 1016 2059 2176
intro 2177
* 894 1
= 2179 161
imp 2180 89
all 2181
imp 2182 89
spec 2181 1 1186
= 2087 1
* 127 70
* 142 163
= 2187 795
refl 2186
law 2189
subst 2188 70 5 1186 2190
* 1 1048
= 1 2187
= 2187 1
* 127 1644
* 142 1800
= 2196 1
* 1 862
* 5 894
= 2199 59
spec 2118 17 2119
refl 2198
law 2202
subst 2200 862 1048 2201 2203
* 1525 17
* 1801 1
* 5 795
= 2206 2207
spec 86 1 1186
spec 85 127 2209
spec 2208 17 2210
* 651 17
* 793 127
= 2213 1525
spec 2118 1 2119
refl 2212
law 2216
subst 2214 651 1525 2215 2217
= 1 2213
spec 1698 17 1704
subst 2219 2212 2195 2220 2217
subst 2197 2212 2205 2218 2221
subst 2197 2205 2198 2211 2222
subst 2197 2198 2192 2204 2223
subst 2188 70 1644 1648 2190
subst 2194 2195 2192 2224 2225
subst 2193 2186 2192 2226 2190
* 1048 1
= 2098 1
* 17 1525
= 2101 1
* 1644 127
* 1800 1
* 5 651
= 2233 2234
spec 85 17 2209
spec 2235 127 2236
* 70 127
= 2115 2117
refl 2238
law 2240
subst 2239 70 1644 1648 2241
= 1 2115
all 1698
spec 86 17 1186
spec 2244 1 2245
spec 2110 127 2246
subst 2243 2238 2230 2247 2241
subst 2231 2238 2232 2242 2248
subst 2231 2232 2192 2237 2249
* 17 651
= 2132 651
refl 2251
law 2253
subst 2252 651 1525 2215 2254
* 1492 1
* 127 795
= 2256 2257
spec 2244 127 2245
spec 2258 1 2259
subst 2229 2251 2230 2255 2260
subst 2229 2230 2192 2250 2261
= 2087 64
refl 1002
law 2264
subst 2263 862 1048 2201 2265
subst 2185 2228 2192 2262 2266
subst 2185 2192 2186 2227 2267
subst 2185 2186 163 2191 2268
mp 1003 2184 2269
intro 2270
mp 2183 1186 2271
intro 2272
gen 2273
mp 260 1186 2274
intro 2275
dne 2276
intro 2277
gen 2278
gen 2279
gen 2280
mp 1010 2178 2281
intro 2282
= 795 17
imp 2284 89
all 2285
imp 2286 89
= 762 127
imp 2288 89
all 2289
imp 2290 89
= 1697 17
spec 2289 59 1186
* 313 69
= 2294 1
* 1914 5
= 2296 1
= 2296 64
refl 1696
law 2299
subst 2298 793 127 1186 2300
subst 2297 651 17 1186 2301
= 1 2296
* 313 70
= 1915 2304
* 1923 1
* 526 59
= 2306 2307
all 2308
spec 86 142 1186
spec 2309 5 2310
spec 2305 1 2311
subst 2303 1696 1697 2312 2300
subst 2295 1696 17 2302 2313
mp 2292 2293 2314
intro 2315
mp 2291 1186 2316
intro 2317
gen 2318
mp 728 1186 2319
intro 2320
dne 2321
mp 2287 1186 2322
intro 2323
gen 2324
mp 728 1186 2325
intro 2326
dne 2327
intro 2328
intro 2329
gen 2330
gen 2331
gen 2332
mp 1001 2283 2333
intro 2334
= 25 17
imp 2336 89
all 2337
imp 2338 89
= 128 127
imp 2340 89
all 2341
imp 2342 89
imp 833 704
all 2344
imp 2345 89
imp 275 2346
imp 2347 89
imp 2348 89
imp 703 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2343 2354
= 25 142
imp 2356 89
all 2357
imp 2358 89
imp 2359 990
all 2360
spec 993 5 1186
spec 2361 5 2362
spec 2355 1 2363
spec 107 5 1186
mp 2339 2364 2365
gen 2366
gen 2367
mp 996 2335 2368
intro 2369
= 25 334
imp 2371 89
all 2372
imp 2373 89
imp 2374 990
all 2375
all 2376
imp 993 2377
all 2378
imp 1167 990
all 2380
all 2381
ind 993
imp 699 614
all 2384
imp 2385 89
imp 92 2386
imp 2387 89
imp 2388 89
imp 275 2389
imp 2390 89
spec 988 1 1186
= 70 17
imp 2393 89
all 2394
imp 2395 89
imp 699 699
imp 275 2397
all 2398
imp 2399 89
imp 2396 2400
imp 2401 89
imp 2402 89
imp 261 2403
imp 2404 89
spec 612 5 1186
mp 1167 2406 1186
subst 670 5 0 2407 2036
spec 622 1 1186
subst 2405 0 5 2408 2409
mp 2391 2392 2410
intro 2411
intro 2412
gen 2413
gen 2414
mp 2382 2383 2415
imp 644 294
= 652 17
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 629 2422
imp 2423 89
imp 650 2424
imp 2425 89
imp 2417 2426
imp 2427 89
imp 2428 89
all 2429
spec 691 1 1186
spec 690 5 2431
imp 977 89
all 2433
imp 2434 89
imp 850 89
all 2436
= 8 142
imp 2438 89
all 2439
imp 2440 89
= 25 313
imp 2442 89
all 2443
imp 2444 89
imp 2445 990
= 25 526
imp 2447 89
all 2448
imp 2449 89
imp 2450 990
all 2451
spec 2452 1 1186
spec 2446 17 2453
= 7 311
imp 2455 89
all 2456
imp 2457 89
spec 694 1 1186
spec 693 127 2459
= 128 311
imp 2461 89
all 2462
imp 2463 89
imp 1302 201
imp 957 2465
= 471 17
imp 2467 89
all 2468
imp 2469 89
= 471 5
imp 2471 89
all 2472
imp 2473 89
imp 123 2474
imp 2470 2475
all 2476
spec 140 208 1186
spec 2477 17 2478
spec 2466 334 2479
mp 2425 1186 1186
intro 2481
intro 2482
mp 2427 1186 2483
intro 2484
dne 2485
= 0 17
imp 2487 89
= 2 127
imp 2489 89
all 2490
imp 2491 89
= 0 1
imp 2493 89
imp 2494 250
imp 112 2495
spec 225 0 1186
spec 2496 17 2497
spec 112 17 1186
mp 2492 2498 2499
refl 0
law 2501
subst 206 0 17 1186 2502
mp 644 1186 2503
intro 2504
mp 2488 2500 2505
mp 650 2486 2506
mp 629 1186 1186
intro 2508
intro 2509
mp 2423 2507 2510
intro 2511
dne 2512
mp 629 2480 2513
mp 2464 2514 1186
mp 2458 2460 2515
mp 2441 2454 2516
imp 1028 834
all 2518
imp 2519 89
imp 703 2520
imp 2521 89
imp 2522 89
imp 833 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
spec 2526 1 1186
= 17 127
imp 1975 2530
= 246 313
imp 2532 89
all 2533
imp 2534 89
+ 762 127
= 2536 142
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 893 2541
imp 2542 89
imp 2535 2543
imp 2544 89
imp 2531 2545
imp 2546 89
imp 1028 275
imp 703 2548
all 2549
imp 2550 89
imp 833 2551
imp 2552 89
imp 2553 89
imp 699 2554
imp 2555 89
imp 2556 2525
imp 2547 2557
= 5 142
imp 1979 2559
= 246 526
imp 2561 89
all 2562
imp 2563 89
* 526 1
+ 2565 17
= 2566 313
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 1122 2571
imp 2572 89
imp 2564 2573
imp 2574 89
imp 2560 2575
imp 2576 89
imp 1936 275
imp 699 2578
all 2579
imp 2580 89
imp 1028 2581
imp 2582 89
imp 2583 89
imp 275 2584
imp 2585 89
imp 1936 2548
all 2587
imp 2588 89
imp 833 2589
imp 2590 89
imp 2591 89
imp 1028 2592
imp 2593 89
imp 2586 2594
imp 2577 2595
all 2596
= 526 0
imp 2598 948
= 246 563
imp 2600 89
all 2601
imp 2602 89
* 563 1
+ 2604 17
= 2605 127
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 567 2610
imp 2611 89
imp 2603 2612
imp 2613 89
imp 2599 2614
imp 2615 89
imp 1940 275
imp 699 2617
all 2618
imp 2619 89
imp 1936 2620
imp 2621 89
imp 2622 89
imp 275 2623
imp 2624 89
imp 1940 713
all 2626
imp 2627 89
imp 699 2628
imp 2629 89
imp 2630 89
imp 1936 2631
imp 2632 89
imp 2625 2633
imp 2616 2634
all 2635
all 2636
spec 982 127 1186
spec 2637 17 2638
spec 2597 5 2639
spec 2558 1 2640
mp 969 2641 1186
mp 850 2642 1186
mp 977 2529 2643
intro 2644
mp 2528 1186 2645
intro 2646
gen 2647
mp 2437 2517 2648
intro 2649
dne 2650
mp 2435 1186 2651
intro 2652
gen 2653
mp 2430 2432 2654
intro 2655
dne 2656
mp 990 1186 2657
intro 2658
subst 2405 0 5 2037 2409
mp 2391 2392 2660
intro 2661
mp 990 1186 2662
intro 2663
mp 1752 2659 2664
intro 2665
dne 2666
intro 2667
gen 2668
gen 2669
intro 2670
gen 2671
mp 2379 2416 2672
mp 994 2370 2673
intro 2674
imp 833 2548
all 2676
imp 2677 89
imp 833 2678
imp 2679 89
imp 2680 89
imp 703 2681
imp 2682 89
imp 2683 2525
imp 1028 704
all 2685
imp 2686 89
imp 275 2687
imp 2688 89
imp 2689 89
imp 833 2690
imp 2691 89
imp 699 2548
all 2693
imp 2694 89
imp 833 2695
imp 2696 89
imp 2697 89
imp 275 2698
imp 2699 89
imp 2692 2700
all 2701
spec 724 17 1186
spec 2702 127 2703
spec 2684 1 2704
+ 142 762
= 771 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
+ 142 1923
+ 313 2565
= 2714 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2556 2683
imp 2722 2723
* 563 5
+ 313 2725
+ 127 2604
= 2726 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 833 2578
all 2735
imp 2736 89
imp 1028 2737
imp 2738 89
imp 2739 89
imp 703 2740
imp 2741 89
imp 2742 2586
imp 2734 2743
all 2744
* 1235 5
+ 142 2746
* 1235 1
+ 127 2748
= 2747 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 703 2617
all 2757
imp 2758 89
imp 1936 2759
imp 2760 89
imp 2761 89
imp 699 2762
imp 2763 89
imp 2764 2625
imp 2756 2765
all 2766
all 2767
spec 855 127 1186
spec 2768 5 2769
spec 2745 17 2770
spec 2724 1 2771
imp 1975 645
+ 762 5
= 2774 142
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 903 2779
imp 2780 89
imp 2535 2781
imp 2782 89
imp 2773 2783
imp 2784 89
+ 17 1923
= 2786 2715
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2785 2793
= 1 142
imp 669 2795
= 676 313
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 307 2801
imp 2802 89
imp 675 2803
imp 2804 89
imp 2796 2805
imp 2806 89
+ 526 651
= 748 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2807 2815
all 2816
spec 945 17 1186
spec 2817 127 2818
spec 2794 5 2819
mp 969 2820 1186
mp 2713 2772 2821
mp 850 2822 1186
mp 842 2705 2823
intro 2824
intro 2825
gen 2826
gen 2827
gen 2828
gen 2829
mp 983 2675 2830
intro 2831
imp 644 206
+ 163 1
= 2834 142
imp 2835 89
imp 861 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 650 2841
imp 2842 89
imp 2833 2843
imp 2844 89
imp 2845 89
all 2846
= 630 313
imp 2848 89
imp 629 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 675 2854
imp 2855 89
imp 880 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
spec 888 17 1186
spec 2861 5 2862
+ 313 795
= 794 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
spec 2869 1 1186
+ 5 70
* 17 0
+ 127 2874
= 2873 2875
spec 937 0 1186
= 748 1
+ 163 17
= 2879 1
* 127 0
+ 142 2881
= 1 2882
= 2882 1
+ 127 0
add0 127
law 2886
= 2882 143
mul0 17
law 2889
refl 2875
law 2891
subst 2888 2874 0 2890 2892
subst 2884 2885 127 2887 2893
subst 2883 2875 127 2894 2892
= 5 127
imp 644 2896
= 184 127
imp 2898 89
all 2899
imp 2900 89
+ 651 17
= 2902 142
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 650 2909
imp 2910 89
imp 2897 2911
imp 2912 89
imp 947 669
= 162 313
imp 2915 89
imp 903 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 953 2921
imp 2922 89
imp 2914 2923
imp 2924 89
imp 947 2795
+ 795 5
= 2927 313
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 861 2932
imp 2933 89
imp 953 2934
imp 2935 89
imp 2926 2936
imp 2937 89
imp 2938 2835
imp 2925 2939
imp 1975 669
= 7 526
imp 2942 89
all 2943
imp 2944 89
+ 1914 1
= 2946 526
imp 2947 89
imp 2945 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2535 2953
imp 2954 89
imp 2941 2955
imp 2956 89
imp 1975 1396
= 2774 526
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 903 2963
imp 2964 89
imp 2535 2965
imp 2966 89
imp 2958 2967
imp 2968 89
imp 2969 905
imp 2957 2970
all 2971
= 863 563
imp 2973 89
imp 861 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 650 2979
imp 2980 89
imp 857 2981
imp 2982 89
= 1 526
imp 644 2984
= 652 563
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 629 2990
imp 2991 89
imp 650 2992
imp 2993 89
imp 2985 2994
imp 2995 89
= 630 526
imp 2996 2997
imp 2983 2998
all 2999
all 3000
spec 933 127 1186
spec 3001 17 3002
spec 2972 1 3003
spec 2940 5 3004
mp 2845 3005 1186
mp 2913 3006 1186
subst 2880 127 2875 2895 3007
+ 1644 5
= 1 2879
= 2879 42
refl 676
law 3012
subst 3011 70 1644 1648 3013
subst 3010 676 3009 3014 3013
+ 5 1644
= 25 42
spec 15 5 1186
spec 3017 1644 3018
= 748 25
refl 2873
law 3021
subst 3020 70 1644 1648 3022
subst 2878 3016 3009 3019 3023
subst 2878 3009 676 3015 3024
subst 2878 676 2875 3008 3025
mp 2876 2877 3026
intro 3027
mp 939 2872 3028
intro 3029
mp 2871 1186 3030
intro 3031
gen 3032
mp 2847 2863 3033
intro 3034
dne 3035
intro 3036
gen 3037
gen 3038
gen 3039
mp 946 2832 3040
intro 3041
imp 947 644
+ 894 1
= 3044 313
imp 3045 89
imp 903 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 953 3051
imp 3052 89
imp 3043 3053
imp 3054 89
imp 2938 867
imp 3055 3056
imp 953 3057
imp 2969 908
imp 2957 3059
imp 2535 3060
all 3061
imp 2997 89
imp 629 3063
imp 3064 89
imp 2996 3065
imp 2983 3066
imp 650 3067
all 3068
all 3069
spec 927 127 1186
spec 3070 17 3071
spec 3062 5 3072
spec 3058 1 3073
mp 650 3074 2506
mp 874 3075 1186
mp 663 3076 1186
mp 631 1186 1186
intro 3078
intro 3079
mp 633 3077 3080
intro 3081
dne 3082
mp 631 1186 3083
intro 3084
+ 862 5
= 3086 1
mp 646 1186 1186
intro 3088
intro 3089
mp 662 1186 3090
intro 3091
dne 3092
mp 644 3093 1186
spec 3 1 1186
= 3086 13
= 862 1
* 0 5
spec 49 5 1186
= 862 1644
subst 3100 17 0 1186 1535
subst 3097 3098 0 3099 3101
refl 630
law 3103
subst 3096 69 0 3102 3104
subst 3087 2 1 3095 3105
subst 3087 1 127 3094 3106
mp 631 1186 3107
intro 3108
mp 1011 3085 3109
intro 3110
dne 3111
intro 3112
intro 3113
gen 3114
gen 3115
gen 3116
gen 3117
mp 934 3042 3118
intro 3119
mp 871 1186 1186
intro 3121
intro 3122
mp 873 1186 3123
intro 3124
dne 3125
mp 650 3126 1186
= 3086 142
imp 3128 89
imp 957 3129
imp 3130 89
= 958 313
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 957 3136
imp 3137 89
imp 893 3133
imp 3139 89
+ 2088 1
= 3141 526
imp 3142 89
imp 2945 3143
imp 3144 89
= 127 1
imp 948 89
imp 3146 3147
= 184 313
imp 3149 89
all 3150
imp 3151 89
+ 894 5
= 3153 313
imp 3154 89
imp 3152 3155
imp 3156 89
= 471 526
imp 3158 89
all 3159
imp 3160 89
+ 2088 17
= 3162 526
imp 3163 89
imp 3161 3164
imp 3165 89
+ 760 1
= 3167 526
imp 3168 89
imp 2945 3169
imp 3170 89
= 142 5
imp 3172 911
imp 3173 89
imp 3171 3174
imp 3166 3175
= 312 563
imp 3177 89
all 3178
imp 3179 89
* 526 313
+ 3181 127
= 3182 563
imp 3183 89
imp 3180 3184
imp 3185 89
= 7 563
imp 3187 89
all 3188
imp 3189 89
+ 1923 1
= 3191 563
imp 3192 89
imp 3190 3193
imp 3194 89
= 313 5
imp 3146 89
imp 3196 3197
imp 3198 89
imp 3195 3199
imp 3186 3200
all 3201
= 471 1235
imp 3203 89
all 3204
imp 3205 89
* 563 526
+ 3207 17
= 3208 1235
imp 3209 89
imp 3206 3210
imp 3211 89
= 7 1235
imp 3213 89
all 3214
imp 3215 89
+ 2725 1
= 3217 1235
imp 3218 89
imp 3216 3219
imp 3220 89
= 526 5
imp 3222 911
imp 3223 89
imp 3221 3224
imp 3212 3225
all 3226
all 3227
v n9
= 471 3229
imp 3230 89
all 3231
imp 3232 89
* 1235 127
+ 3234 17
= 3235 3229
imp 3236 89
imp 3233 3237
imp 3238 89
= 7 3229
imp 3240 89
all 3241
imp 3242 89
+ 2746 1
= 3244 3229
imp 3245 89
imp 3243 3246
imp 3247 89
imp 3248 913
imp 3239 3249
all 3250
all 3251
all 3252
v n10
= 895 3254
imp 3255 89
imp 893 3256
imp 3257 89
= 904 3254
imp 3259 89
imp 903 3260
imp 3261 89
imp 3262 913
imp 3258 3263
all 3264
all 3265
all 3266
all 3267
spec 920 313 1186
spec 3268 142 3269
spec 3253 127 3270
spec 3228 5 3271
spec 3202 1 3272
spec 3176 17 3273
mp 3157 3274 1186
mp 3140 3275 1186
mp 948 1186 1186
intro 3277
intro 3278
mp 3148 3276 3279
intro 3280
dne 3281
subst 3145 5 17 3282 1186
intro 3283
mp 893 1186 1186
mp 3132 3285 1186
intro 3286
mp 3140 3284 3287
mp 899 1186 3288
intro 3289
gen 3290
mp 3134 1186 3291
intro 3292
dne 3293
intro 3294
mp 3135 1186 1186
intro 3296
intro 3297
mp 3137 1186 3298
intro 3299
dne 3300
mp 3135 3295 3301
intro 3302
mp 957 1186 1186
intro 3304
intro 3305
mp 3137 1186 3306
intro 3307
dne 3308
mp 957 3303 3309
intro 3310
imp 947 2559
imp 953 3138
imp 3313 89
imp 3312 3314
mp 3313 1186 1186
intro 3316
intro 3317
mp 3315 1186 3318
intro 3319
dne 3320
mp 953 3321 1186
mp 3138 3311 3322
intro 3323
mp 864 1186 1186
intro 3325
intro 3326
mp 866 1186 3327
intro 3328
dne 3329
mp 864 3324 3330
intro 3331
mp 861 1186 1186
intro 3333
intro 3334
mp 866 1186 3335
intro 3336
dne 3337
mp 861 3332 3338
intro 3339
mp 867 3340 1186
mp 3131 1186 3341
intro 3342
gen 3343
mp 869 3127 3344
intro 3345
dne 3346
intro 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 928 3120 3354
intro 3355
= 313 208
imp 3357 89
all 3358
spec 624 142 1186
= 246 334
imp 3361 89
all 3362
imp 3363 89
= 246 311
imp 3365 89
all 3366
imp 3367 89
= 312 5
imp 3369 89
all 3370
imp 3371 89
imp 3372 250
imp 3368 3373
imp 123 250
imp 675 3375
all 3376
spec 140 51 1186
spec 3377 183 3378
spec 3374 142 3379
imp 112 501
spec 190 0 1186
spec 3381 17 3382
mp 2492 3383 2499
mp 3364 3380 3384
intro 3285
intro 3386
mp 898 1186 3387
intro 3388
dne 3389
mp 893 3385 3390
mp 2535 3360 3391
= 142 17
imp 909 89
imp 3393 3394
imp 3395 89
= 312 6
imp 3397 89
all 3398
imp 3399 89
* 208 142
+ 3401 127
= 3402 526
imp 3403 89
imp 3400 3404
imp 3405 89
* 208 17
+ 3407 5
= 3408 526
imp 3409 89
imp 188 3410
imp 3411 89
= 128 313
imp 3413 89
all 3414
imp 3415 89
= 1294 127
imp 3417 89
all 3418
imp 3419 89
= 8 526
imp 3421 89
all 3422
imp 3423 89
= 313 1
imp 3424 3425
imp 1317 3426
spec 229 142 1186
spec 3427 17 3428
= 471 183
imp 3430 89
all 3431
imp 3432 89
* 6 127
+ 3434 17
= 3435 563
+ 58 142
= 3437 563
imp 3438 2441
imp 3436 3439
imp 3433 3440
= 312 334
imp 3442 89
all 3443
imp 3444 89
+ 448 127
= 3446 1235
+ 598 313
= 3448 1235
imp 3449 219
imp 3447 3450
imp 3445 3451
all 3452
+ 314 1
= 3454 311
imp 3455 89
all 3456
imp 3457 89
+ 1336 142
= 3459 3229
= 340 3229
imp 3461 219
imp 3460 3462
imp 3458 3463
all 3464
all 3465
= 320 3254
= 323 3254
imp 3468 219
imp 3467 3469
imp 318 3470
all 3471
all 3472
all 3473
v n11
= 320 3475
= 323 3475
imp 3477 219
imp 3476 3478
imp 318 3479
all 3480
all 3481
all 3482
all 3483
spec 332 526 1186
spec 3484 1 3485
spec 3474 5 3486
spec 3466 127 3487
spec 3453 17 3488
spec 3441 142 3489
mp 188 3490 1186
mp 3409 3491 1186
mp 3403 3492 1186
mp 3420 3429 3493
= 3454 183
imp 3495 89
all 3496
imp 3497 89
* 6 313
+ 3499 142
= 3500 563
+ 58 17
= 3502 563
imp 3503 3424
imp 3501 3504
imp 3498 3505
+ 527 1
= 3507 334
imp 3508 89
all 3509
imp 3510 89
+ 448 313
= 3512 1235
+ 598 127
= 3514 1235
imp 3515 219
imp 3513 3516
imp 3511 3517
all 3518
+ 1199 1
= 3520 311
imp 3521 89
all 3522
imp 3523 89
+ 1336 526
= 3525 3229
imp 3526 3462
imp 3524 3527
all 3528
all 3529
spec 3474 127 3486
spec 3530 5 3531
spec 3519 142 3532
spec 3506 17 3533
mp 3400 3534 1186
mp 3403 3535 1186
mp 3409 3536 1186
mp 3416 3494 3537
mp 3393 1186 3538
+ 3401 5
= 3402 3540
+ 1 142
= 3542 42
imp 3543 3393
+ 1 313
= 3545 13
imp 3546 3196
all 3547
spec 46 127 1186
spec 3548 5 3549
spec 3544 3401 3550
= 3500 1
= 563 1
= 3435 3502
refl 142
law 3555
subst 1396 142 17 3538 3556
refl 3408
law 3558
subst 3554 17 142 3557 3559
= 1 3435
subst 3561 3408 526 1186 3559
subst 3553 3408 3540 3560 3562
subst 3552 526 3540 3563 1186
mp 3541 3551 3564
mp 909 3539 3565
intro 3566
intro 3567
mp 3409 1186 1186
intro 3569
intro 3570
mp 3411 1186 3571
intro 3572
dne 3573
mp 3409 3568 3574
intro 3575
mp 188 1186 1186
intro 3577
intro 3578
mp 3411 1186 3579
intro 3580
dne 3581
mp 188 3576 3582
intro 3583
+ 1525 17
= 3585 563
imp 3586 89
imp 2474 3587
imp 3588 89
subst 3589 313 208 1186 1186
mp 3412 3584 3590
intro 3591
mp 3403 1186 1186
intro 3593
intro 3594
mp 3405 1186 3595
intro 3596
dne 3597
mp 3403 3592 3598
intro 3599
mp 3400 1186 1186
intro 3601
intro 3602
mp 3405 1186 3603
intro 3604
dne 3605
mp 3400 3600 3606
intro 3607
= 3454 5
imp 3609 89
all 3610
imp 3611 89
+ 2091 142
= 3613 563
imp 3614 89
imp 3612 3615
imp 3616 89
subst 3617 313 208 1186 1186
mp 3406 3608 3618
mp 3396 1186 3619
intro 3620
gen 3621
mp 3359 3392 3622
intro 3623
dne 3624
intro 3625
intro 3626
gen 3627
gen 3628
gen 3629
gen 3630
gen 3631
gen 3632
mp 921 3356 3633
intro 3634
= 630 142
imp 3636 89
imp 629 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 250 3645
spec 642 5 1186
spec 3646 1 3647
spec 2496 1 2497
spec 112 1 1186
mp 112 3649 3650
subst 206 0 1 1186 2502
mp 206 1186 3652
intro 3653
mp 2494 3651 3654
mp 250 3648 3655
imp 2847 89
imp 947 206
imp 908 89
all 3659
imp 3660 89
imp 953 3661
imp 3662 89
imp 3658 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
spec 3666 5 1186
imp 867 3055
imp 908 2957
all 3671
imp 3065 2983
all 3673
all 3674
spec 878 127 1186
spec 3675 17 3676
spec 3672 5 3677
spec 3670 1 3678
mp 634 3679 1186
mp 874 3669 3680
intro 3681
mp 3668 1186 3682
intro 3683
gen 3684
mp 636 1186 3685
intro 3686
dne 3687
mp 3657 1186 3688
intro 3689
gen 3690
mp 639 3656 3691
intro 3692
dne 3693
mp 887 1186 3694
intro 3695
= 0 0
imp 206 3697
* 5 0
+ 3699 1
= 3700 17
imp 3701 89
imp 307 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 250 3707
imp 3708 89
imp 3698 3709
imp 3710 89
spec 885 0 1186
intro 2502
mp 3698 1186 3713
imp 250 2494
spec 204 0 1186
spec 3715 1 3716
mp 250 3717 1186
refl 1
law 3719
subst 294 1 0 1186 3720
mp 2493 3718 3721
intro 3722
dne 3723
intro 3724
mp 3708 3714 3725
intro 3726
mp 3711 3712 3727
intro 3728
mp 887 1186 3729
intro 3730
mp 207 3696 3731
intro 3732
dne 3733
gen 3734
gen 3735
mp 889 3635 3736
intro 3737
spec 3715 17 3716
= 246 183
imp 3740 89
all 3741
imp 3742 89
imp 201 250
imp 3743 3744
spec 3377 208 3378
spec 3745 17 3746
spec 3381 1 3382
mp 112 3748 3650
mp 501 3747 3749
mp 633 1186 2510
intro 3751
dne 3752
mp 629 3750 3753
mp 650 3739 3754
refl 17
law 3756
subst 645 17 0 1186 3757
mp 2487 3755 3758
intro 3759
dne 3760
intro 3761
mp 857 1186 3762
spec 868 1 1186
mp 634 3764 1186
intro 3765
intro 3766
mp 871 3763 3767
intro 3768
intro 3769
gen 3770
gen 3771
gen 3772
gen 3773
mp 879 3738 3774
intro 3775
+ 127 69
+ 0 70
= 3777 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
spec 758 1 1186
spec 757 5 3786
+ 142 69
= 3788 3778
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
+ 142 70
= 3777 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
+ 142 163
+ 313 651
= 3804 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
+ 313 163
+ 17 651
= 3813 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
= 3804 3814
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3821 3828
imp 3812 3829
+ 313 793
= 3831 805
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
= 3831 796
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 803 3845
imp 3838 3846
all 3847
spec 791 1 1186
spec 790 5 3849
spec 3848 17 3850
spec 3830 0 3851
+ 127 70
= 3788 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 748 3805
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3821 3867
spec 815 1 1186
spec 814 17 3869
spec 3868 5 3870
= 70 313
imp 3872 89
all 3873
imp 3874 89
+ 313 1923
+ 17 2565
= 3876 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 3821
imp 3875 3885
= 651 526
imp 3887 89
all 3888
imp 3889 89
+ 127 2725
+ 17 2604
= 3891 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 803
imp 3890 3900
all 3901
spec 825 1 1186
spec 824 127 3903
spec 3902 17 3904
spec 3886 5 3905
mp 839 1186 1186
intro 3907
intro 3908
mp 841 1186 3909
intro 3910
dne 3911
mp 703 1186 1186
intro 3913
intro 3914
mp 838 3912 3915
intro 3916
dne 3917
mp 703 3906 3918
mp 770 3919 1186
mp 3860 3871 3920
mp 3803 3852 3921
spec 828 1 1186
spec 827 17 3923
mp 699 1186 1186
intro 3925
intro 3926
mp 841 1186 3927
intro 3928
dne 3929
mp 699 3924 3930
mp 3795 3922 3931
mp 3785 3787 3932
mp 275 1186 3933
mp 703 1186 3918
imp 1028 699
imp 833 3936
all 3937
imp 3938 89
imp 3875 3939
imp 3940 89
imp 3941 89
imp 1662 3942
mp 3941 1186 1186
intro 3944
intro 3945
mp 3943 1186 3946
intro 3947
dne 3948
mp 3938 1186 1186
intro 3950
intro 3951
mp 3940 3949 3952
intro 3953
dne 3954
spec 3937 1 3955
+ 313 69
= 3957 3778
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
spec 757 127 3786
= 3957 3796
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
+ 526 163
= 3973 3805
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
= 3973 3814
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3821 3987
imp 3980 3988
+ 563 793
= 3990 805
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
= 3990 796
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 803 4004
imp 3997 4005
all 4006
spec 790 127 3849
spec 4007 17 4008
spec 3989 0 4009
+ 313 70
= 3788 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
spec 3868 127 3870
= 70 526
imp 4020 89
all 4021
imp 4022 89
= 2726 3892
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 3821
imp 4023 4031
= 651 563
imp 4033 89
all 4034
imp 4035 89
+ 127 2746
+ 17 2748
= 4037 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 803
imp 4036 4046
all 4047
spec 824 142 3903
spec 4048 17 4049
spec 4032 127 4050
mp 833 4051 1186
+ 142 2565
= 3876 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
+ 526 2725
= 4061 3892
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
+ 17 2725
+ 526 2604
= 4069 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4068 4077
+ 17 2746
= 4079 2749
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4045 4086
all 4087
spec 815 142 1186
spec 4088 127 4089
spec 4078 17 4090
mp 4060 4091 1186
mp 2722 4052 4092
mp 4018 4019 4093
mp 3972 4010 4094
mp 699 3924 1186
mp 3795 4095 4096
mp 3964 3965 4097
mp 703 3956 4098
mp 833 4099 1186
intro 4100
intro 4101
gen 4102
mp 844 3935 4103
intro 4104
mp 847 3934 4105
intro 4106
intro 4107
intro 4108
gen 4109
gen 4110
gen 4111
gen 4112
mp 856 3776 4113
intro 4114
+ 0 795
= 794 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
+ 17 2881
= 4124 749
imp 4125 89
all 4126
imp 4127 89
spec 4121 0 1186
+ 5 2874
= 4130 3778
spec 4126 1 1186
= 4124 1
= 163 1
+ 0 163
= 1 4135
= 4135 1
+ 0 1644
spec 3 1644 1186
= 4135 2
refl 3778
law 4141
subst 4140 70 1644 1648 4142
subst 4137 4138 1644 4139 4143
subst 4136 3778 1644 4144 4142
subst 4134 1644 3778 4145 1648
subst 1647 70 5 1186 1650
subst 910 70 3778 4146 4147
+ 5 0
add0 5
law 4150
= 4124 25
refl 4130
law 4153
subst 4152 2874 0 2890 4154
subst 4133 4149 5 4151 4155
subst 4133 5 3778 4148 4156
mp 4131 4132 4157
intro 4158
mp 4128 4129 4159
intro 4160
mp 4123 1186 4161
intro 4162
gen 4163
mp 260 1186 4164
intro 4165
dne 4166
intro 4167
gen 4168
gen 4169
mp 829 4115 4170
intro 4171
+ 127 2565
= 2714 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
+ 142 2604
= 2726 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
+ 526 2746
+ 313 2748
= 4189 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
* 563 862
+ 313 4198
= 4199 4181
imp 4200 89
all 4201
imp 4202 89
spec 4195 69 1186
* 526 69
+ 142 4205
* 526 70
+ 127 4207
= 4206 4208
spec 4201 70 1186
= 4199 1
* 1921 5
+ 142 4212
* 563 127
* 4214 17
+ 313 4215
= 4216 1
+ 313 1921
= 4218 1
= 2714 1
+ 127 1922
* 4214 5
+ 142 4222
= 4223 1
* 17 526
* 1 4225
+ 4226 127
* 563 163
+ 142 4228
= 1 4229
= 4229 1
+ 127 4226
= 143 3542
spec 15 127 1186
spec 4233 4226 4234
= 4229 143
= 4228 1
* 526 1644
* 563 1800
= 4239 1
* 1 1921
* 5 4214
= 4242 59
* 1 563
= 2604 4244
spec 66 526 1186
spec 4245 17 4246
refl 4241
law 4248
subst 4243 1921 4225 4247 4249
* 1 526
* 4251 17
* 5 563
* 4253 1
* 5 2604
= 4254 4255
spec 85 526 2209
spec 4256 17 4257
* 2565 17
* 2725 127
= 4260 1525
spec 4245 1 4246
refl 4259
law 4263
subst 4261 2565 4251 4262 4264
= 1 4260
* 2725 1
* 563 59
= 4267 4268
* 2746 1
* 1235 59
= 4270 4271
all 4272
spec 86 526 1186
spec 4273 1 4274
spec 4269 17 4275
subst 4266 4259 4238 4276 4264
subst 4240 4259 4252 4265 4277
subst 4240 4252 4241 4258 4278
subst 4240 4241 4226 4250 4279
= 4228 2604
refl 4207
law 4282
subst 4281 70 1644 1648 4283
subst 4237 4238 4226 4280 4284
refl 4208
law 4286
subst 4236 4207 4226 4285 4287
subst 4231 4232 4227 4235 4288
subst 4230 4208 4227 4289 4287
= 4223 143
= 4222 1
* 4225 1
* 127 563
* 4294 5
= 4295 1
* 17 4251
* 127 4253
= 4298 1
* 1644 526
spec 2235 526 2236
* 70 526
* 163 563
= 4303 4244
refl 4302
law 4305
subst 4304 70 1644 1648 4306
= 1 4303
spec 2110 526 2246
subst 4308 4302 4297 4309 4306
subst 4299 4302 4300 4307 4310
subst 4299 4300 4226 4301 4311
* 17 2565
* 127 2725
= 4314 651
refl 4313
law 4316
subst 4315 2565 4251 4262 4317
* 4294 1
* 127 2604
= 4319 4320
spec 2244 526 2245
spec 4321 1 4322
subst 4296 4313 4297 4318 4323
subst 4296 4297 4226 4312 4324
= 4222 64
refl 1922
law 4327
subst 4326 1921 4225 4247 4328
subst 4292 4293 4226 4325 4329
refl 4221
law 4331
subst 4291 1922 4226 4330 4332
subst 4224 4232 4227 4235 4333
subst 4224 4227 4208 4290 4334
+ 142 64
= 2714 4336
= 1 4214
refl 1921
law 4339
subst 4338 1921 313 1186 4340
refl 763
law 4342
subst 4337 313 1921 4341 4343
subst 4220 4221 4208 4335 4344
subst 4219 763 4208 4345 1186
+ 313 1644
= 4216 4347
refl 4213
law 4349
subst 4348 1921 313 1186 4350
subst 4217 761 4208 4346 4351
* 5 4225
+ 4353 142
= 1 4216
+ 142 4353
= 1294 3545
spec 15 142 1186
spec 4357 4353 4358
= 4216 1294
= 4215 1
* 4225 5
* 4294 17
= 4363 1
* 5 526
* 17 4365
* 17 563
* 127 4367
= 4368 1
* 1524 526
= 2228 2251
spec 2111 17 2112
spec 4371 526 4372
* 69 526
* 862 563
= 4375 4244
refl 4374
law 4377
subst 4376 69 1524 1528 4378
= 1 4375
= 1002 2186
spec 2244 5 2245
spec 4381 526 4382
subst 4380 4374 4366 4383 4378
subst 4369 4374 4370 4379 4384
subst 4369 4370 4353 4373 4385
* 17 1923
* 563 17
* 127 4388
= 4389 651
spec 4245 5 4246
refl 4387
law 4392
subst 4390 1923 4365 4391 4393
spec 4321 5 4322
subst 4364 4387 4366 4394 4395
subst 4364 4366 4353 4386 4396
= 4215 1644
refl 4212
law 4399
subst 4398 1921 4225 4247 4400
subst 4361 4362 4353 4397 4401
subst 4360 4212 4353 4402 4350
subst 4217 4356 4354 4359 4403
subst 4355 4213 4354 4404 4350
= 4199 1294
= 4198 1
* 526 1524
* 563 1048
= 4409 1
* 5 1921
* 17 4214
= 4412 70
refl 4411
law 4414
subst 4413 1921 4225 4247 4415
* 4365 17
* 4367 1
* 17 2604
= 4418 4419
spec 2111 526 2112
spec 4420 17 4421
* 1923 17
* 4388 127
= 4424 1525
refl 4423
law 4426
subst 4425 1923 4365 4391 4427
= 1 4424
* 4388 1
* 563 70
= 4430 4431
spec 4273 5 4274
spec 4432 17 4433
subst 4429 4423 4408 4434 4427
subst 4410 4423 4417 4428 4435
subst 4410 4417 4411 4422 4436
subst 4410 4411 4353 4416 4437
= 4198 2604
refl 4205
law 4440
subst 4439 69 1524 1528 4441
subst 4407 4408 4353 4438 4442
refl 4206
law 4444
subst 4406 4205 4353 4443 4445
subst 4211 4356 4354 4359 4446
subst 4211 4354 4213 4405 4447
subst 4211 4213 4208 4352 4448
mp 4209 4210 4449
intro 4450
mp 4203 4204 4451
intro 4452
mp 4197 1186 4453
intro 4454
gen 4455
mp 766 1186 4456
intro 4457
dne 4458
mp 4188 1186 4459
intro 4460
gen 4461
mp 769 1186 4462
intro 4463
dne 4464
mp 4180 1186 4465
intro 4466
gen 4467
mp 819 1186 4468
intro 4469
dne 4470
intro 4471
intro 4472
gen 4473
gen 4474
gen 4475
gen 4476
mp 826 4172 4477
intro 4478
spec 2720 1 1186
= 796 794
spec 2708 5 1186
+ 142 1914
= 1 4483
refl 794
law 4485
subst 4484 794 796 1186 4486
mp 4481 4482 4487
intro 4488
mp 2710 4480 4489
intro 4490
mp 2722 1186 4491
intro 4492
gen 4493
mp 799 1186 4494
intro 4495
dne 4496
mp 2713 1186 4497
intro 4498
gen 4499
mp 802 1186 4500
intro 4501
dne 4502
intro 4503
gen 4504
gen 4505
gen 4506
mp 816 4479 4507
intro 4508
= 3876 4173
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
= 4061 4181
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
+ 563 2746
= 4524 4190
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
* 3229 5
+ 1235 4532
* 3229 1
+ 526 4534
= 4533 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
* 1235 148
+ 563 4543
= 4544 4190
imp 4545 89
all 4546
imp 4547 89
spec 4540 150 1186
* 563 150
+ 526 4550
* 563 25
+ 142 4552
= 4551 4553
spec 4546 25 1186
= 4544 1
+ 526 4214
+ 4557 2725
* 1235 142
+ 563 4559
* 1235 17
+ 4560 4561
= 4562 1
+ 313 4388
+ 4564 2725
+ 526 3234
+ 4566 4561
= 4567 1
+ 2726 4388
+ 526 4561
+ 4570 3234
= 4571 1
+ 4181 4388
+ 313 2746
+ 4574 3234
= 4575 1
+ 4367 142
+ 4244 4577
* 1235 150
+ 313 4579
= 1 4580
= 4580 1
+ 4244 4367
+ 142 4583
* 5 1235
* 127 1235
+ 4585 4586
+ 313 4587
= 4588 1
+ 142 4367
+ 4244 4590
+ 313 4586
+ 4585 4592
+ 4585 1
= 4593 4594
spec 4357 4367 4358
refl 4591
law 4597
subst 4595 4590 4577 4596 4598
+ 313 4594
+ 4585 1294
= 4600 4601
+ 526 8
+ 5 1309
= 4603 4604
all 4605
spec 34 142 1186
spec 4606 4244 4607
spec 4602 4367 4608
subst 4589 4591 4578 4599 4609
= 4580 1294
= 4579 1
* 563 42
+ 5 127
* 1235 4614
= 4615 1
+ 2604 4388
+ 2746 3234
= 4618 1
+ 4244 4388
+ 4585 3234
= 4621 4594
* 1 1235
= 2748 4623
spec 66 563 1186
spec 4624 17 4625
refl 4620
law 4627
subst 4622 4388 4367 4626 4628
+ 1 3234
= 4618 4630
spec 4624 1 4625
refl 4617
law 4633
subst 4631 2604 4244 4632 4634
subst 4619 4620 4583 4629 4635
* 1235 8
+ 2746 2748
= 4637 4638
* 3229 8
+ 4532 4534
= 4640 4641
all 4642
spec 74 563 1186
spec 4643 1 4644
spec 4639 17 4645
subst 4616 4617 4583 4636 4646
= 4579 2748
+ 1 127
= 128 4649
spec 15 17 1186
spec 4650 1 4651
refl 4552
law 4653
subst 4648 25 42 4652 4654
subst 4612 4613 4583 4647 4655
refl 4553
law 4657
subst 4611 4552 4583 4656 4658
subst 4582 4584 4578 4610 4659
subst 4581 4553 4578 4660 4658
+ 4244 142
+ 4662 4367
+ 4585 313
+ 4664 4586
= 4665 1
+ 4664 1
= 4667 4601
* 17 3229
+ 4669 5
+ 4670 1
+ 4669 8
= 4671 4672
all 4673
spec 23 4244 1186
spec 4674 142 4675
spec 4668 4367 4676
subst 4666 4591 4578 4599 4677
+ 4662 4388
+ 4664 3234
= 4680 4667
refl 4679
law 4682
subst 4681 4388 4367 4626 4683
= 4575 4630
= 4574 1
+ 142 4244
spec 4357 4244 4358
= 4574 1294
refl 4181
law 4690
subst 4689 2604 4244 4632 4691
subst 4686 4687 4662 4688 4692
refl 4573
law 4694
subst 4685 4181 4662 4693 4695
subst 4576 4679 4663 4684 4696
subst 4576 4663 4578 4678 4697
subst 4576 4578 4553 4661 4698
= 4571 4630
refl 4569
law 4701
subst 4700 2726 4181 1186 4702
subst 4572 4573 4553 4699 4703
+ 4367 313
+ 4253 4705
= 1 4571
+ 4253 313
+ 4708 4367
* 17 1235
+ 4710 526
+ 4711 4586
= 4712 1
+ 313 4367
+ 4253 4714
+ 526 4586
+ 4710 4716
+ 4710 1
= 4717 4718
+ 1 526
= 1309 4720
spec 15 313 1186
spec 4721 4367 4722
refl 4715
law 4724
subst 4719 4714 4705 4723 4725
+ 4711 1
+ 4710 1309
= 4727 4728
* 127 3229
+ 4730 5
+ 4731 1
+ 4730 8
= 4732 4733
all 4734
spec 23 4253 1186
spec 4735 313 4736
spec 4729 4367 4737
subst 4713 4715 4706 4726 4738
+ 4708 4388
+ 4711 3234
= 4741 4727
refl 4740
law 4743
subst 4742 4388 4367 4626 4744
= 4570 1
+ 313 4253
spec 4721 4253 4722
= 4570 1309
spec 4624 5 4625
refl 2726
law 4751
subst 4749 2725 4253 4750 4752
subst 4746 4747 4708 4748 4753
subst 4700 2726 4708 4754 4702
subst 4572 4740 4709 4745 4755
subst 4572 4709 4706 4739 4756
subst 4707 4569 4706 4757 4702
+ 4705 4253
+ 4586 526
+ 4760 4710
= 4761 1
+ 4367 4708
+ 4586 4718
+ 4586 1
+ 4710 4765
= 4764 4766
* 142 3229
+ 4768 8
+ 4768 1
+ 5 4770
= 4769 4771
all 4772
spec 34 4367 1186
spec 4773 4253 4774
spec 4767 313 4775
+ 4367 4747
+ 526 4710
+ 4586 4778
= 4779 4765
refl 4777
law 4781
subst 4780 4747 4708 4748 4782
+ 4760 1
+ 4586 1309
= 4784 4785
+ 4768 5
+ 4787 1
= 4788 4769
all 4789
spec 23 4367 1186
spec 4790 313 4791
spec 4786 4253 4792
subst 4762 4777 4763 4783 4793
subst 4762 4763 4706 4776 4794
+ 4705 2725
+ 4760 4561
= 4797 4784
refl 4796
law 4799
subst 4798 2725 4253 4750 4800
+ 1 4561
= 4567 4802
= 4566 1
= 4566 1309
refl 4564
law 4806
subst 4805 4388 4367 4626 4807
subst 4804 4714 4705 4723 4808
refl 4565
law 4810
subst 4803 4564 4705 4809 4811
subst 4568 4796 4759 4801 4812
subst 4568 4759 4706 4795 4813
subst 4568 4706 4569 4758 4814
subst 4568 4569 4553 4704 4815
= 4562 4802
refl 4558
law 4818
subst 4817 4557 4564 1186 4819
subst 4563 4565 4553 4816 4820
+ 4294 526
+ 4253 4822
= 1 4562
+ 4822 4253
* 142 1235
+ 4826 563
+ 4827 4710
= 4828 1
+ 4253 526
+ 4294 4830
+ 4826 4718
+ 4826 1
+ 4710 4833
= 4832 4834
* 313 3229
+ 4836 8
+ 4836 1
+ 5 4838
= 4837 4839
all 4840
spec 34 4294 1186
spec 4841 4253 4842
spec 4835 526 4843
+ 526 4253
+ 4294 4845
+ 563 4710
+ 4826 4847
= 4848 4833
+ 563 1
+ 1 563
= 4850 4851
spec 15 526 1186
spec 4852 4253 4853
refl 4846
law 4855
subst 4849 4845 4830 4854 4856
+ 4827 1
+ 4826 4850
= 4858 4859
+ 4836 5
+ 4861 1
= 4862 4837
all 4863
spec 23 4294 1186
spec 4864 526 4865
spec 4860 4253 4866
subst 4829 4846 4831 4857 4867
subst 4829 4831 4823 4844 4868
+ 4822 2725
+ 4827 4561
= 4871 4858
refl 4870
law 4873
subst 4872 2725 4253 4750 4874
= 4560 1
+ 526 4294
spec 4852 4294 4853
= 4560 4850
spec 4624 127 4625
refl 4557
law 4881
subst 4879 4214 4294 4880 4882
subst 4876 4877 4822 4878 4883
subst 4817 4557 4822 4884 4819
subst 4563 4870 4825 4875 4885
subst 4563 4825 4823 4869 4886
subst 4824 4558 4823 4887 4819
+ 4253 4294
+ 526 4889
+ 4710 4826
+ 563 4891
= 4892 1
+ 4253 4877
+ 563 4826
+ 4710 4895
= 4896 4718
refl 4894
law 4898
subst 4897 4877 4822 4878 4899
+ 563 4718
+ 4710 4850
= 4901 4902
+ 1235 8
+ 1235 1
+ 5 4905
= 4904 4906
all 4907
spec 34 526 1186
spec 4908 4253 4909
spec 4903 4294 4910
subst 4893 4894 4823 4900 4911
= 4544 4850
= 4543 1
* 563 4614
+ 17 142
* 1235 4916
= 4917 1
+ 2725 4214
+ 4561 4559
= 4920 1
+ 4253 4214
+ 4710 4559
= 4923 4718
refl 4922
law 4925
subst 4924 4214 4294 4880 4926
+ 1 4559
= 4920 4928
refl 4919
law 4930
subst 4929 2725 4253 4750 4931
subst 4921 4922 4889 4927 4932
* 1235 25
+ 4561 2748
= 4934 4935
spec 4643 5 4644
spec 4936 127 4937
subst 4918 4919 4889 4933 4938
= 4543 2748
spec 4233 5 4234
refl 4550
law 4942
subst 4940 150 4614 4941 4943
subst 4914 4915 4889 4939 4944
refl 4551
law 4946
subst 4913 4550 4889 4945 4947
subst 4556 4890 4823 4912 4948
subst 4556 4823 4558 4888 4949
subst 4556 4558 4553 4821 4950
mp 4554 4555 4951
intro 4952
mp 4548 4549 4953
intro 4954
mp 4542 1186 4955
intro 4956
gen 4957
mp 4184 1186 4958
intro 4959
dne 4960
mp 4531 1186 4961
intro 4962
gen 4963
mp 4187 1186 4964
intro 4965
dne 4966
mp 4523 1186 4967
intro 4968
gen 4969
mp 766 1186 4970
intro 4971
dne 4972
mp 4516 1186 4973
intro 4974
gen 4975
mp 769 1186 4976
intro 4977
dne 4978
intro 4979
intro 4980
gen 4981
gen 4982
gen 4983
gen 4984
mp 792 4509 4985
intro 4986
+ 127 161
= 795 4988
imp 4989 89
all 4990
imp 4991 89
= 795 161
imp 4993 89
all 4994
imp 4995 89
+ 142 5
= 762 4997
imp 4998 89
all 4999
imp 5000 89
= 762 142
imp 5002 89
all 5003
imp 5004 89
imp 5001 5005
imp 1331 5006
= 2565 5
imp 5008 89
all 5009
imp 5010 89
= 2565 18
imp 5012 89
all 5013
imp 5014 89
= 2565 17
imp 5016 89
all 5017
imp 5018 89
imp 5015 5019
imp 5011 5020
all 5021
spec 746 127 1186
spec 5022 17 5023
spec 5007 163 5024
= 163 163
spec 4994 5 1186
refl 163
law 5028
mp 5026 5027 5029
intro 5030
mp 4996 5025 5031
= 651 748
spec 4990 1 1186
= 793 1
= 1 4988
refl 748
law 5037
subst 5036 748 749 1186 5038
+ 0 793
= 1 5040
= 5040 1
+ 0 1525
spec 3 1525 1186
= 5040 2
refl 749
law 5046
subst 5045 651 1525 2215 5047
subst 5042 5043 1525 5044 5048
subst 5041 749 1525 5049 5047
subst 5035 1525 749 5050 2215
subst 5035 749 748 5039 5051
mp 5033 5034 5052
intro 5053
mp 4992 5032 5054
mp 820 1186 5055
intro 5056
gen 5057
mp 752 1186 5058
intro 5059
dne 5060
mp 729 1186 5061
intro 5062
gen 5063
mp 755 1186 5064
intro 5065
dne 5066
intro 5067
gen 5068
gen 5069
mp 759 4987 5070
intro 5071
+ 5 17
= 651 5073
imp 5074 89
all 5075
imp 5076 89
= 795 18
imp 5078 89
all 5079
imp 5080 89
imp 5081 1327
imp 2287 5082
= 762 18
imp 5084 89
all 5085
imp 5086 89
imp 5087 1331
imp 1857 5088
all 5089
spec 741 17 1186
spec 5090 1 5091
spec 5083 5 5092
mp 737 5093 1186
spec 3017 1 3018
subst 1327 8 13 5095 1186
mp 5077 5094 5096
intro 5097
intro 5098
gen 5099
gen 5100
gen 5101
mp 747 5072 5102
intro 5103
+ 127 17
= 795 5105
imp 5106 89
all 5107
+ 142 127
+ 5109 1
= 5110 142
imp 5111 89
all 5112
imp 5113 89
spec 102 142 1186
subst 5011 0 17 3758 5115
intro 5116
= 128 0
imp 5118 89
all 5119
imp 5120 89
spec 612 17 1186
+ 127 142
+ 5123 1
+ 0 142
= 5124 5125
imp 5126 89
all 5127
imp 5128 89
+ 4997 1
+ 0 5
= 5130 5131
imp 5132 89
all 5133
imp 5134 89
= 143 0
imp 5136 89
all 5137
imp 5138 89
imp 5135 5139
+ 313 5
+ 5141 1
= 5142 18
imp 5143 89
all 5144
imp 5145 89
= 1294 17
imp 5147 89
all 5148
imp 5149 89
imp 5146 5150
all 5151
spec 181 17 1186
spec 5152 0 5153
spec 5140 127 5154
= 5110 5125
imp 5156 89
all 5157
imp 5158 89
= 5124 5109
imp 5160 89
all 5161
imp 5162 89
+ 142 313
+ 5164 1
+ 313 142
= 5165 5166
imp 5167 89
all 5168
imp 5169 89
+ 5166 1
= 5171 5
imp 5172 89
all 5173
imp 5174 89
= 5165 5
imp 5176 89
all 5177
imp 5178 89
imp 5175 5179
imp 5170 5180
+ 0 127
+ 313 526
+ 5183 1
= 5184 17
imp 5185 89
all 5186
imp 5187 89
= 5184 5
imp 5189 89
all 5190
imp 5191 89
imp 123 5192
imp 5188 5193
all 5194
+ 17 127
spec 140 5196 1186
spec 5195 5105 5197
spec 5181 5182 5198
= 5196 5105
= 5123 1
imp 5201 5179
spec 125 5196 1186
spec 5202 5105 5203
= 1 5109
spec 4233 17 4234
refl 5105
law 5207
subst 5205 5105 5196 5206 5208
mp 5200 5204 5209
mp 5163 5199 5210
= 143 5125
imp 5212 89
all 5213
imp 5214 89
= 5171 313
imp 5216 89
all 5217
imp 5218 89
imp 1306 5175
imp 5219 5220
+ 526 313
+ 5222 1
= 5223 17
imp 5224 89
all 5225
imp 5226 89
= 5223 5
imp 5228 89
all 5229
imp 5230 89
imp 123 5231
imp 5227 5232
all 5233
spec 140 5105 1186
spec 5234 127 5235
spec 5221 5182 5236
mp 5114 5237 1186
= 127 5182
= 142 1
imp 5240 1306
spec 125 127 1186
spec 5241 5182 5242
= 1 5125
spec 3 127 1186
refl 5182
law 5246
subst 5244 5182 127 5245 5247
mp 5239 5243 5248
mp 5215 5238 5249
mp 5159 5211 5250
mp 5129 5155 5251
mp 5121 5122 5252
mp 644 5117 5253
intro 5254
= 3167 142
imp 5256 89
all 5257
imp 5258 89
= 5110 760
imp 5260 89
all 5261
imp 5262 89
= 5171 1921
imp 5264 89
all 5265
imp 5266 89
+ 1921 1
= 5268 5
imp 5269 89
all 5270
imp 5271 89
imp 5272 5175
imp 5267 5273
spec 5234 795 5235
spec 5274 127 5275
= 5105 795
= 5109 1
imp 5278 5175
spec 125 5105 1186
spec 5279 795 5280
= 1 760
refl 795
law 5283
subst 5282 795 5105 1186 5284
mp 5277 5281 5285
mp 5263 5276 5286
= 2946 142
imp 5288 89
all 5289
imp 5290 89
= 3167 1914
imp 5292 89
all 5293
imp 5294 89
* 526 127
= 5268 5296
imp 5297 89
all 5298
imp 5299 89
+ 5296 1
= 5301 5
imp 5302 89
all 5303
imp 5304 89
imp 5305 5272
imp 5300 5306
+ 4214 1
= 5308 17
imp 5309 89
all 5310
imp 5311 89
= 5308 5
imp 5313 89
all 5314
imp 5315 89
imp 123 5316
imp 5312 5317
all 5318
spec 140 795 1186
spec 5319 793 5320
spec 5307 127 5321
= 1294 313
imp 5323 89
all 5324
imp 5325 89
= 1309 526
imp 5327 89
all 5328
imp 5329 89
= 5268 1923
imp 5331 89
all 5332
imp 5333 89
imp 123 5334
imp 5330 5335
= 4850 563
imp 5337 89
all 5338
imp 5339 89
+ 4388 1
= 5341 2725
imp 5342 89
all 5343
imp 5344 89
imp 123 5345
imp 5340 5346
all 5347
= 4905 127
imp 5349 89
all 5350
imp 5351 89
+ 4561 1
= 5353 163
imp 5354 89
all 5355
imp 5356 89
imp 123 5357
imp 5352 5358
all 5359
all 5360
spec 172 142 1186
spec 5361 142 5362
spec 5348 1 5363
spec 5336 5 5364
spec 107 142 1186
mp 5326 5365 5366
imp 136 89
= 8 127
imp 5369 89
all 5370
imp 5371 89
imp 5368 5372
spec 221 5 1186
spec 5373 1 5374
mp 215 5375 1186
mp 219 5367 5376
mp 5295 5322 5377
= 793 127
= 1914 1
imp 5380 5305
spec 125 793 1186
spec 5381 127 5382
mp 5379 5383 1186
mp 5291 5378 5384
mp 5259 5287 5385
mp 5114 5255 5386
mp 2291 1186 5387
intro 5388
= 2565 142
imp 5390 89
all 5391
imp 5392 89
spec 5391 1 1186
= 2706 5109
+ 1 1923
= 5396 3542
= 1923 142
imp 5397 5398
+ 1 4388
= 5400 13
= 4388 5
imp 5401 5402
all 5403
spec 46 762 1186
spec 5404 127 5405
spec 5399 142 5406
= 3876 1
+ 1914 762
+ 5296 1923
= 5410 1
* 313 25
* 526 150
= 5413 1
= 5413 2565
refl 5412
law 5416
subst 5415 25 5 1186 5417
subst 5414 760 5109 1186 5418
= 1 5413
* 526 128
+ 5296 2565
= 5421 5422
* 563 8
+ 2725 2604
= 5424 5425
all 5426
spec 74 313 1186
spec 5427 17 5428
spec 5423 1 5429
subst 5420 5412 5409 5430 5417
subst 5411 5412 5109 5419 5431
= 3876 5396
= 1 5296
refl 1914
law 5435
subst 5434 1914 142 1186 5436
refl 2706
law 5438
subst 5433 142 1914 5437 5439
subst 5408 5409 5109 5432 5440
mp 5395 5407 5441
mp 2288 5394 5442
intro 5443
mp 5393 1186 5444
intro 5445
gen 5446
mp 122 1186 5447
intro 5448
dne 5449
mp 2291 1186 5450
intro 5451
mp 215 5389 5452
intro 5453
dne 5454
mp 2291 1186 5455
intro 5456
gen 5457
mp 5108 1186 5458
intro 5459
dne 5460
mp 2287 1186 5461
intro 5462
gen 5463
mp 728 1186 5464
intro 5465
dne 5466
intro 5467
intro 5468
gen 5469
gen 5470
gen 5471
mp 742 5104 5472
intro 5473
mp 709 1186 1186
intro 5475
intro 5476
mp 711 1186 5477
intro 5478
dne 5479
mp 275 1186 1186
intro 5481
intro 5482
mp 708 5480 5483
intro 5484
dne 5485
mp 275 1186 5486
mp 711 1186 3927
intro 5488
dne 5489
mp 699 1186 5490
imp 703 699
imp 833 5492
all 5493
imp 5494 89
imp 1540 5495
imp 5496 89
imp 5497 89
imp 1662 5498
mp 5497 1186 1186
intro 5500
intro 5501
mp 5499 1186 5502
intro 5503
dne 5504
mp 5494 1186 1186
intro 5506
intro 5507
mp 5496 5505 5508
intro 5509
dne 5510
spec 5493 1 5511
mp 703 5512 1186
mp 699 5513 1186
intro 5514
intro 5515
gen 5516
mp 715 5491 5517
intro 5518
mp 718 5487 5519
intro 5520
intro 5521
gen 5522
gen 5523
gen 5524
mp 725 5474 5525
intro 5526
+ 17 51
+ 5528 1
+ 5 51
= 5529 5530
imp 5531 89
all 5532
imp 5533 89
= 5130 18
imp 5535 89
all 5536
imp 5537 89
= 143 17
imp 5539 89
all 5540
imp 5541 89
imp 5538 5542
all 5543
spec 181 5 1186
spec 5544 1 5545
spec 179 51 5546
= 184 5530
imp 5548 89
all 5549
imp 5550 89
= 5529 183
imp 5552 89
all 5553
imp 5554 89
+ 127 51
+ 5556 1
= 5557 334
imp 5558 89
all 5559
imp 5560 89
= 5557 5
imp 5562 89
all 5563
imp 5564 89
imp 2474 5565
imp 5561 5566
+ 1 51
+ 142 51
+ 5569 1
= 5570 17
imp 5571 89
all 5572
imp 5573 89
= 5570 5
imp 5575 89
all 5576
imp 5577 89
imp 123 5578
imp 5574 5579
all 5580
spec 140 5530 1186
spec 5581 6 5582
spec 5567 5568 5583
= 5530 6
= 5528 1
imp 5586 5565
spec 125 5530 1186
spec 5587 6 5588
+ 51 5
= 1 183
= 183 1
spec 3017 51 3018
= 1 5528
s 4149
+ 17 0
s 5596
= 5597 208
refl 5595
law 5599
subst 5598 4149 5 4151 5600
addS 5 0
law 5602
subst 5586 5595 6 5601 5603
refl 5530
law 5605
subst 5594 5530 6 5604 5606
subst 5592 5530 5590 5593 5607
refl 6
law 5609
subst 5591 6 5590 5608 5610
subst 5586 5590 6 5611 5593
mp 5585 5589 5612
mp 5555 5584 5613
= 7 5530
imp 5615 89
all 5616
imp 5617 89
imp 201 2474
imp 3433 5619
= 312 17
imp 5621 89
all 5622
imp 5623 89
imp 123 3372
imp 5624 5625
all 5626
spec 140 6 1186
spec 5627 208 5628
spec 5620 5568 5629
mp 188 5630 1186
= 208 5568
= 6 1
imp 5633 201
spec 125 208 1186
spec 5634 5568 5635
= 1 5530
spec 15 1 1186
spec 14 51 5638
refl 5568
law 5640
subst 5637 5568 246 5639 5641
= 5530 1
+ 1 0
s 5644
= 5595 208
add0 1
law 5647
refl 5645
law 5649
subst 5646 5644 1 5648 5650
addS 1 0
law 5652
subst 5643 5645 208 5651 5653
subst 5637 5568 208 5654 5641
subst 5633 5568 246 5639 5655
subst 5633 246 5568 5642 5656
mp 5632 5636 5657
mp 5618 5631 5658
mp 5551 5614 5659
mp 5534 5547 5660
intro 5661
gen 5662
gen 5663
mp 695 5527 5664
intro 5665
imp 663 89
all 5667
imp 5668 89
imp 2938 89
all 5670
imp 5671 89
spec 5670 1 1186
imp 867 2938
imp 908 2969
all 5675
imp 3065 2996
all 5677
all 5678
spec 667 127 1186
spec 5679 17 5680
spec 5676 5 5681
spec 5674 1 5682
mp 634 5683 1186
mp 663 5673 5684
intro 5685
mp 5672 1186 5686
intro 5687
gen 5688
mp 636 1186 5689
intro 5690
dne 5691
mp 5669 1186 5692
intro 5693
gen 5694
mp 639 3656 5695
intro 5696
dne 5697
mp 690 1186 5698
intro 5699
= 5 5
imp 206 5701
+ 59 17
= 5703 17
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 201 5708
imp 5709 89
imp 250 5710
imp 5711 89
imp 5702 5712
imp 5713 89
spec 688 5 1186
intro 2036
mp 5702 1186 5716
mp 5711 5717 3725
intro 5718
mp 5714 5715 5719
intro 5720
mp 690 1186 5721
intro 5722
mp 207 5700 5723
intro 5724
dne 5725
gen 5726
gen 5727
mp 692 5666 5728
intro 5729
mp 646 1186 3762
mp 629 1186 3753
spec 654 5 1186
mp 633 1186 3080
intro 5734
dne 5735
mp 631 5733 5736
intro 5737
mp 656 5732 5738
intro 5739
intro 5740
mp 660 5731 5741
intro 5742
intro 5743
gen 5744
gen 5745
gen 5746
gen 5747
mp 668 5730 5748
intro 5749
spec 624 1 1186
mp 250 5751 1186
imp 2841 89
all 5753
imp 5754 89
imp 2854 89
all 5756
imp 5757 89
subst 670 5 208 1186 2036
= 7 183
imp 5760 89
all 5761
imp 5762 89
+ 598 5
= 5764 142
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5763 5769
imp 5770 89
imp 5771 89
all 5772
spec 513 1 1186
spec 512 17 5774
+ 1336 1
= 5776 313
imp 5777 89
imp 2458 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
= 7 314
imp 5787 89
all 5788
imp 5789 89
+ 319 1
= 5791 526
imp 5792 89
imp 5790 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
spec 5799 1 1186
imp 338 5766
imp 5803 89
spec 5781 5 1186
mp 338 1186 1186
mp 5765 5806 1186
intro 5807
mp 5804 5805 5808
intro 5809
mp 5783 5802 5810
intro 5811
mp 5801 1186 5812
intro 5813
gen 5814
mp 5767 1186 5815
intro 5816
dne 5817
intro 5818
mp 5768 1186 1186
intro 5820
intro 5821
mp 5770 1186 5822
intro 5823
dne 5824
mp 5768 5819 5825
intro 5826
mp 5763 1186 1186
intro 5828
intro 5829
mp 5770 1186 5830
intro 5831
dne 5832
mp 5763 5827 5833
intro 5834
mp 5771 5835 1186
mp 5786 1186 5836
intro 5837
gen 5838
mp 5773 5775 5839
intro 5840
dne 5841
subst 5758 208 5 5759 5842
mp 5755 1186 5843
intro 5844
gen 5845
mp 211 5752 5846
intro 5847
dne 5848
intro 5849
gen 5850
gen 5851
mp 643 5750 5852
intro 5853
spec 213 1 1186
mp 207 5855 3723
intro 5856
gen 5857
mp 625 5854 5858
intro 5859
mp 102 1186 2043
spec 92 1 1186
mp 92 1186 5862
intro 1186
intro 5864
gen 5865
mp 616 5863 5866
intro 5867
mp 619 5861 5868
intro 5869
gen 5870
mp 623 5860 5871
intro 5872
spec 229 1 1186
spec 228 0 5874
mp 611 5875 1186
mp 112 5876 3650
intro 5877
gen 5878
mp 613 5873 5879
intro 5880
= 17 339
imp 5882 89
imp 1269 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
= 184 3229
imp 5889 89
all 5890
imp 5891 89
imp 5892 467
all 5893
all 5894
* 1199 5
s 5896
= 471 5897
imp 5898 89
all 5899
imp 5900 89
* 1 5897
+ 5902 127
= 17 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5901 5908
imp 5909 89
imp 5910 89
imp 5895 5911
imp 5912 89
imp 5913 89
imp 443 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
= 127 322
imp 5923 89
imp 5922 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
s 1377
= 7 5930
imp 5931 89
all 5932
imp 5933 89
* 1 5930
+ 5935 5
= 127 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5934 5941
imp 5942 89
imp 5943 89
all 5944
= 313 373
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 371 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
all 5955
spec 524 5 1186
spec 5956 1 5957
spec 522 127 5958
= 184 3254
imp 5960 89
all 5961
imp 5962 89
imp 5963 467
all 5964
all 5965
s 1235
* 5967 5
s 5968
= 471 5969
imp 5970 89
all 5971
imp 5972 89
* 1 5969
+ 5974 127
= 17 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5973 5980
imp 5981 89
imp 5982 89
imp 5966 5983
imp 5984 89
imp 5985 89
imp 443 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
* 314 1
= 142 5995
imp 5996 89
imp 5994 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
spec 6000 1 1186
= 142 436
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 434 6008
imp 6009 89
= 526 373
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 371 6015
imp 6016 89
= 526 459
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 457 6022
imp 6023 89
imp 6017 6024
imp 1239 6025
all 6026
all 6027
= 184 1244
imp 6029 89
all 6030
imp 6031 89
+ 1249 17
= 142 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6032 6038
imp 6039 89
imp 6040 89
imp 6028 6041
imp 6042 89
imp 6043 89
imp 6010 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
spec 5920 17 1186
* 51 17
s 6051
= 288 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 51
= 127 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
* 183 142
s 6066
= 7 6067
imp 6068 89
all 6069
imp 6070 89
* 1 6067
+ 6072 5
= 313 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6071 6078
imp 6079 89
* 451 142
s 6081
= 450 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 448
= 313 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
imp 6080 6095
imp 567 6096
all 6097
all 6098
imp 6099 5944
imp 6100 89
imp 6101 89
imp 6065 6102
imp 6103 89
spec 6047 5 1186
mp 6065 1186 1186
= 471 5967
imp 6107 89
all 6108
imp 6109 89
* 334 313
s 6111
= 7 6112
imp 6113 89
all 6114
imp 6115 89
* 1 6112
+ 6117 5
= 526 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6116 6123
imp 6124 89
s 1336
+ 6126 1
s 334
* 6128 313
s 6129
= 6127 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 1336
= 526 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
imp 6125 6143
imp 6110 6144
s 3229
= 184 6146
imp 6147 89
all 6148
imp 6149 89
* 183 526
s 6151
= 7 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 5
= 563 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
* 451 526
s 6166
= 450 6167
imp 6168 89
all 6169
imp 6170 89
* 1 6167
+ 6172 448
= 563 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6171 6178
imp 6179 89
imp 6165 6180
imp 6150 6181
all 6182
spec 6183 5 1186
spec 6145 1 6184
= 4850 1199
imp 6186 89
all 6187
imp 6188 89
= 4905 5
imp 6190 89
all 6191
imp 6192 89
imp 6193 2474
imp 3206 6194
spec 5627 526 5628
spec 6195 527 6196
mp 567 6197 1186
spec 117 526 1186
mp 6189 6198 6199
mp 1203 6185 6200
mp 6080 6201 1186
intro 6202
intro 6203
gen 6204
gen 6205
mp 6099 1186 6206
mp 5943 6207 1186
intro 6208
mp 6101 6106 6209
intro 6210
mp 6104 6105 6211
intro 6212
mp 6049 6050 6213
intro 6214
mp 5922 1186 6215
+ 572 1
* 1207 17
s 6218
= 6217 6219
imp 6220 89
all 6221
imp 6222 89
* 1 6219
+ 6224 571
= 127 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6223 6230
imp 6231 89
= 312 6219
imp 6233 89
all 6234
imp 6235 89
+ 6224 142
= 127 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6236 6242
imp 6243 89
s 527
* 6245 127
s 6246
= 3454 6247
imp 6248 89
all 6249
imp 6250 89
* 1 6247
+ 6252 313
= 142 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6251 6258
imp 6259 89
= 7 6247
imp 6261 89
all 6262
imp 6263 89
+ 6252 5
= 142 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6264 6270
imp 6271 89
imp 6272 5240
imp 6260 6273
s 1199
* 6275 142
s 6276
= 184 6277
imp 6278 89
all 6279
imp 6280 89
* 1 6277
+ 6282 17
= 313 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6281 6288
imp 6289 89
= 7 6277
imp 6291 89
all 6292
imp 6293 89
+ 6282 5
= 313 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6294 6300
imp 6301 89
imp 6302 119
imp 6290 6303
all 6304
= 184 6112
imp 6306 89
all 6307
imp 6308 89
+ 6117 17
= 526 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6309 6315
imp 6316 89
imp 6125 119
imp 6317 6318
all 6319
all 6320
= 563 402
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 400 6326
imp 6327 89
= 563 414
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 413 6333
imp 6334 89
imp 6335 119
imp 6328 6336
all 6337
all 6338
all 6339
spec 427 17 1186
spec 6340 5 6341
spec 6321 311 6342
spec 6305 127 6343
spec 6274 322 6344
mp 6244 6345 1186
= 3454 314
imp 6347 89
all 6348
imp 6349 89
= 3507 527
imp 6351 89
all 6352
imp 6353 89
* 527 127
s 6355
= 7 6356
imp 6357 89
all 6358
imp 6359 89
* 1 6356
+ 6361 5
= 142 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6360 6367
imp 6368 89
+ 1244 1
= 6370 6247
imp 6371 89
all 6372
imp 6373 89
+ 6252 1243
= 142 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6374 6380
imp 6381 89
imp 6369 6382
imp 6354 6383
imp 1203 6096
all 6385
spec 6386 142 1186
spec 6384 1 6387
spec 107 311 1186
mp 6350 6388 6389
mp 5943 6390 1186
mp 6232 6346 6391
mp 5923 6216 6392
intro 6393
mp 5926 6003 6394
intro 6395
mp 6002 1186 6396
intro 6397
gen 6398
mp 5945 5959 6399
intro 6400
dne 6401
intro 6402
mp 550 1186 1186
intro 6404
intro 6405
mp 552 1186 6406
intro 6407
dne 6408
mp 550 6403 6409
intro 6410
mp 534 1186 1186
intro 6412
intro 6413
mp 552 1186 6414
intro 6415
dne 6416
mp 534 6411 6417
intro 6418
mp 553 1186 1186
intro 6420
intro 6421
mp 555 1186 6422
intro 6423
dne 6424
mp 553 6419 6425
intro 6426
mp 443 1186 1186
intro 6428
intro 6429
mp 555 1186 6430
intro 6431
dne 6432
mp 443 6427 6433
intro 6434
mp 556 6435 1186
mp 5929 1186 6436
intro 6437
gen 6438
mp 558 1186 6439
intro 6440
dne 6441
mp 5888 1186 6442
intro 6443
gen 6444
mp 561 1186 6445
intro 6446
dne 6447
intro 6448
gen 6449
gen 6450
mp 608 5881 6451
intro 6452
imp 389 89
all 6454
* 396 1
+ 6456 5
= 6457 17
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 413 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
* 208 5
spec 513 6468 1186
spec 6467 17 6469
imp 421 89
all 6471
imp 6472 89
spec 6471 1 1186
= 6457 313
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 413 6479
imp 6480 89
imp 6481 421
* 183 313
s 6483
= 7 6484
imp 6485 89
all 6486
imp 6487 89
* 6484 1
+ 6489 5
= 6490 526
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6488 6495
imp 6496 89
* 1 6484
+ 6498 5
= 526 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6488 6504
imp 6505 89
imp 6497 6506
all 6507
= 382 563
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 371 6513
imp 6514 89
= 563 373
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 371 6520
imp 6521 89
imp 6515 6522
all 6523
all 6524
spec 518 127 1186
spec 6525 17 6526
spec 6508 5 6527
spec 6482 1 6528
mp 389 6529 1186
mp 380 6474 6530
intro 6531
mp 6473 1186 6532
intro 6533
gen 6534
mp 6455 6470 6535
intro 6536
dne 6537
gen 6538
gen 6539
gen 6540
mp 525 6453 6541
intro 6542
mp 371 1186 1186
intro 6544
intro 6545
mp 388 1186 6546
intro 6547
dne 6548
mp 371 1186 6549
mp 386 1186 1186
intro 6551
intro 6552
mp 388 1186 6553
intro 6554
dne 6555
spec 404 1 1186
* 396 5
+ 6558 17
= 6559 42
= 6456 401
spec 66 367 1186
spec 6561 1 6562
refl 382
law 6564
subst 6560 381 372 6563 6565
= 1 6559
subst 6567 382 142 1186 6565
subst 3425 382 373 6566 6568
mp 374 6557 6569
intro 6570
mp 406 1186 6571
intro 6572
gen 6573
mp 385 6556 6574
intro 6575
dne 6576
mp 377 6550 6577
intro 6578
intro 6579
gen 6580
gen 6581
gen 6582
gen 6583
mp 519 6543 6584
intro 6585
= 352 183
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 351 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 512 6596
all 6597
= 5764 0
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 5763 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
ind 512
+ 58 0
= 6610 0
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 501 6615
imp 6616 89
spec 6606 0 1186
spec 501 1 1186
mp 501 1186 6619
* 208 0
+ 6621 0
= 6622 0
spec 6612 0 1186
* 6 0
+ 6625 0
= 6626 1
mul0 208
law 6628
add0 6621
law 6630
subst 6627 6621 0 6629 6631
mp 6623 6624 6632
intro 6633
mp 6614 6620 6634
intro 6635
mp 6617 6618 6636
intro 6637
mp 6608 6609 6638
+ 322 5
= 6640 334
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 2458 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
mp 506 1186 1186
intro 6651
intro 6652
mp 508 1186 6653
intro 6654
dne 6655
+ 5995 5
= 6657 311
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 5790 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
= 6 334
imp 6668 89
+ 451 1
= 6670 311
imp 6671 89
all 6672
imp 6673 89
+ 322 183
= 6675 334
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
spec 6665 6 1186
= 184 311
imp 6684 89
all 6685
imp 6686 89
imp 5592 89
+ 6128 1
= 6689 5
imp 6690 89
all 6691
imp 6692 89
imp 6688 6693
imp 2474 6694
spec 225 6 1186
spec 6695 334 6696
mp 6687 6697 1186
mp 6669 6698 1186
mp 6674 1186 6699
+ 339 6
= 6701 183
spec 6677 1 1186
+ 319 183
= 6704 1
s 352
+ 319 17
s 6707
= 6708 208
refl 6706
law 6710
subst 6709 352 17 1186 6711
addS 339 5
law 6713
subst 6705 6706 183 6712 6714
mp 6702 6703 6715
intro 6716
mp 6679 6700 6717
intro 6718
mp 6682 6683 6719
intro 6720
mp 6667 1186 6721
intro 6722
+ 322 0
= 6724 334
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 3368 6729
imp 6730 89
spec 6665 0 1186
spec 501 127 1186
mp 3368 1186 6733
* 334 208
+ 6735 0
= 6736 183
spec 6726 208 1186
* 311 6
+ 6739 0
= 6740 1
+ 339 334
+ 319 311
= 6743 1
+ 64 1
+ 64 183
= 6745 6746
= 1 311
subst 5591 6 334 1186 5610
refl 334
law 6750
subst 6748 334 6 6749 6751
+ 58 6
refl 6753
law 6754
subst 6747 6 334 6752 6755
subst 6744 6701 183 6715 6756
mulS 334 1
law 6758
add0 6735
law 6760
subst 6741 6735 6742 6759 6761
subst 6741 6742 183 6757 6762
mp 6737 6738 6763
intro 6764
mp 6728 6734 6765
intro 6766
mp 6731 6732 6767
intro 6768
mp 6667 1186 6769
intro 6770
mp 6669 6723 6771
intro 6772
dne 6773
mp 6667 1186 6774
intro 6775
gen 6776
mp 505 6656 6777
intro 6778
dne 6779
intro 6780
mp 351 1186 1186
intro 6782
intro 6783
mp 508 1186 6784
intro 6785
dne 6786
mp 351 6781 6787
mp 6650 1186 6788
intro 6789
gen 6790
mp 511 1186 6791
intro 6792
dne 6793
intro 6794
gen 6795
mp 6598 6639 6796
gen 6797
mp 514 6586 6798
intro 6799
gen 3749
mp 502 6800 6801
intro 6802
= 5 51
= 17 51
= 312 6052
imp 6806 89
all 6807
imp 6808 89
+ 6057 142
= 127 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6809 6815
imp 6816 89
= 7 6052
imp 6818 89
all 6819
imp 6820 89
+ 6057 5
= 127 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
imp 6829 3146
imp 6817 6830
* 51 127
s 6832
= 184 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 17
= 142 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
= 7 6833
imp 6847 89
all 6848
imp 6849 89
+ 6838 5
= 142 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
imp 6858 119
imp 6846 6859
all 6860
= 526 402
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 400 6866
imp 6867 89
= 526 414
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 413 6873
imp 6874 89
imp 6875 119
imp 6868 6876
all 6877
all 6878
all 6879
spec 427 5 1186
spec 6880 1 6881
spec 425 0 6882
spec 6861 17 6883
spec 6831 51 6884
mp 483 6885 1186
mp 443 6886 1186
intro 6887
mp 483 1186 1186
intro 6889
intro 6890
mp 485 1186 6891
intro 6892
dne 6893
mp 483 6888 6894
intro 6895
mp 470 1186 1186
intro 6897
intro 6898
mp 485 1186 6899
intro 6900
dne 6901
mp 470 6896 6902
intro 6903
mp 486 1186 1186
intro 6905
intro 6906
mp 488 1186 6907
intro 6908
dne 6909
mp 486 6904 6910
intro 6911
mp 488 1186 6430
intro 6913
dne 6914
mp 443 6912 6915
intro 6916
mp 489 6917 1186
mp 6805 1186 6918
intro 6919
gen 6920
mp 491 1186 6921
intro 6922
dne 6923
mp 6804 1186 6924
intro 6925
gen 6926
mp 494 1186 6927
intro 6928
dne 6929
intro 6930
gen 6931
mp 497 6803 6932
intro 6933
+ 6456 17
= 6935 313
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 400 6940
imp 6941 89
* 311 313
s 6943
= 471 6944
imp 6945 89
all 6946
imp 6947 89
* 6944 1
+ 6949 127
= 6950 526
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6948 6955
imp 6956 89
= 7 6944
imp 6958 89
all 6959
imp 6960 89
+ 6949 5
= 6962 526
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6961 6967
imp 6968 89
imp 6969 910
imp 6957 6970
* 314 526
s 6972
= 184 6973
imp 6974 89
all 6975
imp 6976 89
* 6973 1
+ 6978 17
= 6979 563
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6977 6984
imp 6985 89
= 7 6973
imp 6987 89
all 6988
imp 6989 89
+ 6978 5
= 6991 563
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6990 6996
imp 6997 89
imp 6998 119
imp 6986 6999
all 7000
= 340 1235
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 338 7006
imp 7007 89
= 352 1235
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 351 7013
imp 7014 89
imp 7015 119
imp 7008 7016
all 7017
all 7018
spec 364 142 1186
spec 7019 366 7020
spec 7001 5 7021
spec 6971 1 7022
* 1 6944
+ 7024 5
= 526 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 6961 7030
imp 7031 89
imp 7032 6969
* 6152 1
+ 7034 5
= 7035 563
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 6156 7040
imp 7041 89
imp 6165 7042
all 7043
= 1235 373
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 371 7049
imp 7050 89
= 382 1235
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 371 7056
imp 7057 89
imp 7051 7058
all 7059
all 7060
spec 393 142 1186
spec 7061 127 7062
spec 7044 17 7063
spec 7033 5 7064
mp 409 7065 1186
mp 6942 7023 7066
spec 7033 1 7064
mp 421 7068 1186
mp 6481 7067 7069
intro 7070
intro 7071
gen 7072
gen 7073
gen 7074
gen 7075
gen 7076
mp 428 6934 7077
intro 7078
mp 379 1186 6546
intro 7080
dne 7081
mp 371 1186 7082
mp 377 1186 1186
intro 7084
intro 7085
mp 379 1186 7086
intro 7087
dne 7088
spec 6937 1 1186
= 6559 1
subst 1396 142 373 1186 3556
subst 7091 373 142 7092 6566
mp 383 7090 7093
intro 7094
mp 6939 1186 7095
intro 7096
gen 7097
mp 376 7089 7098
intro 7099
dne 7100
mp 386 7083 7101
intro 7102
intro 7103
gen 7104
gen 7105
gen 7106
gen 7107
mp 394 7079 7108
intro 7109
imp 324 89
all 7111
= 127 17
= 320 6707
= 3542 4649
= 142 127
imp 7115 7116
spec 3548 17 3549
spec 7117 319 7118
+ 1377 142
= 7120 1
= 526 1
+ 5995 127
+ 1377 127
= 7123 7124
imp 5372 910
imp 136 7126
spec 229 5 1186
spec 7127 1 7128
= 471 314
imp 7130 89
all 7131
imp 7132 89
= 312 527
imp 7134 89
all 7135
imp 7136 89
+ 571 127
= 7138 526
+ 5995 142
= 7140 526
imp 7141 219
imp 7139 7142
imp 7137 7143
= 3454 1199
imp 7145 89
all 7146
imp 7147 89
+ 1243 142
= 7149 563
* 527 1
+ 7151 313
= 7152 563
imp 7153 219
imp 7150 7154
imp 7148 7155
all 7156
= 3507 5967
imp 7158 89
all 7159
imp 7160 89
+ 5896 313
= 7162 1235
* 1199 1
+ 7164 17
= 7165 1235
imp 7166 219
imp 7163 7167
imp 7161 7168
all 7169
all 7170
= 312 6146
imp 7172 89
all 7173
imp 7174 89
+ 5968 127
= 7176 3229
* 5967 1
+ 7178 17
= 7179 3229
imp 7180 219
imp 7177 7181
imp 7175 7182
all 7183
all 7184
all 7185
all 3474
spec 332 313 1186
spec 7187 142 7188
spec 7186 17 7189
spec 7171 127 7190
spec 7157 1 7191
spec 7144 5 7192
mp 7133 7193 1186
mp 324 7194 1186
mp 321 7195 1186
mp 123 7129 7196
= 3454 527
imp 7198 89
all 7199
imp 7200 89
= 7120 526
= 7123 526
imp 7203 5372
imp 7202 7204
imp 7201 7205
= 3507 1199
imp 7207 89
all 7208
imp 7209 89
+ 1243 313
= 7211 563
+ 7151 142
= 7213 563
imp 7214 219
imp 7212 7215
imp 7210 7216
all 7217
= 3520 5967
imp 7219 89
all 7220
imp 7221 89
+ 5896 526
= 7223 1235
imp 7224 7167
imp 7222 7225
all 7226
all 7227
spec 7186 127 7189
spec 7228 17 7229
spec 7218 5 7230
spec 7206 1 7231
mp 318 7232 1186
mp 321 7233 1186
mp 324 7234 1186
mp 219 7197 7235
subst 670 5 1 7236 2036
subst 294 1 5 7237 3720
refl 6707
law 7239
subst 7125 5 1 7238 7240
= 1 7138
refl 323
law 7243
subst 7242 323 313 1186 7244
subst 7122 323 6707 7241 7245
subst 7121 313 6707 7246 1186
mp 7114 7119 7247
mp 7113 1186 7248
intro 7249
gen 7250
mp 7112 1186 7251
intro 7252
dne 7253
mp 37 1186 7254
intro 7255
gen 7256
mp 343 1186 7257
intro 7258
dne 7259
intro 7260
mp 356 1186 1186
intro 7262
intro 7263
mp 358 1186 7264
intro 7265
dne 7266
mp 356 7261 7267
intro 7268
mp 358 1186 6784
intro 7270
dne 7271
mp 351 7269 7272
intro 7273
mp 359 7274 1186
intro 7275
mp 344 1186 1186
intro 7277
intro 7278
mp 346 1186 7279
intro 7280
dne 7281
mp 344 7276 7282
intro 7283
intro 5806
intro 7285
mp 346 1186 7286
intro 7287
dne 7288
mp 338 7284 7289
intro 7290
mp 347 7291 1186
intro 7292
intro 7293
gen 7294
gen 7295
gen 7296
gen 7297
mp 365 7110 7298
intro 7299
s 7120
+ 7301 1
= 7302 7120
imp 7303 89
all 7304
imp 7305 89
spec 196 320 1186
+ 7138 1
= 7308 7120
imp 7309 89
all 7310
imp 7311 89
= 7302 7138
imp 7313 89
all 7314
imp 7315 89
+ 6355 313
s 7317
+ 7318 1
* 527 17
+ 7320 142
= 7319 7321
imp 7322 89
all 7323
imp 7324 89
+ 7321 1
= 7326 5
imp 7327 89
all 7328
imp 7329 89
= 7319 5
imp 7331 89
all 7332
imp 7333 89
imp 7330 7334
imp 7325 7335
* 1199 142
+ 7337 526
s 7338
+ 7339 1
= 7340 17
imp 7341 89
all 7342
imp 7343 89
= 7340 5
imp 7345 89
all 7346
imp 7347 89
imp 123 7348
imp 7344 7349
all 7350
s 320
spec 140 7352 1186
spec 7351 323 7353
spec 7336 320 7354
+ 1377 314
+ 7356 1
= 7357 7138
imp 7358 89
all 7359
imp 7360 89
= 7302 7356
imp 7362 89
all 7363
imp 7364 89
+ 6355 527
= 7319 7366
imp 7367 89
all 7368
imp 7369 89
+ 7366 1
= 7371 5
imp 7372 89
all 7373
imp 7374 89
imp 7375 7334
imp 7370 7376
spec 7351 6743 7353
spec 7377 323 7378
+ 1377 311
+ 7380 1
= 7381 7356
imp 7382 89
all 7383
imp 7384 89
= 7302 7380
imp 7386 89
all 7387
imp 7388 89
+ 6355 314
= 7319 7390
imp 7391 89
all 7392
imp 7393 89
+ 7390 1
= 7395 5
imp 7396 89
all 7397
imp 7398 89
imp 7399 7334
imp 7394 7400
+ 319 334
spec 7351 7402 7353
spec 7401 6743 7403
= 7352 7402
= 7301 1
imp 7406 7334
spec 125 7352 1186
spec 7407 7402 7408
= 1 7380
addS 319 127
law 7411
refl 7402
law 7413
subst 7410 7402 7352 7412 7414
mp 7405 7409 7415
mp 7389 7404 7416
+ 1377 1
= 7418 1377
imp 7419 89
all 7420
imp 7421 89
+ 6355 1
= 7423 6355
imp 7424 89
all 7425
imp 7426 89
+ 6355 5
= 7395 7428
imp 7429 89
all 7430
imp 7431 89
imp 3612 7432
imp 7427 7433
+ 7337 1
= 7435 7337
imp 7436 89
all 7437
imp 7438 89
+ 7337 17
+ 7440 1
+ 7337 5
= 7441 7442
imp 7443 89
all 7444
imp 7445 89
imp 123 7446
imp 7439 7447
all 7448
* 5967 313
+ 7450 1
= 7451 127
imp 7452 89
all 7453
imp 7454 89
+ 7450 17
+ 7456 1
= 7457 150
imp 7458 89
all 7459
imp 7460 89
imp 123 7461
imp 7455 7462
all 7463
all 7464
spec 159 319 1186
spec 7465 319 7466
spec 7449 334 7467
spec 7434 311 7468
spec 107 319 1186
mp 7422 7469 7470
mp 318 7471 1186
mp 7385 7417 7472
mp 7365 7379 7473
+ 571 1
= 7475 7138
imp 7476 89
all 7477
imp 7478 89
= 7357 571
imp 7480 89
all 7481
imp 7482 89
= 7371 7320
imp 7484 89
all 7485
imp 7486 89
+ 7320 1
= 7488 5
imp 7489 89
all 7490
imp 7491 89
imp 7492 7375
imp 7487 7493
+ 7337 1199
+ 7495 1
= 7496 17
imp 7497 89
all 7498
imp 7499 89
= 7496 5
imp 7501 89
all 7502
imp 7503 89
imp 123 7504
imp 7500 7505
all 7506
spec 140 6743 1186
spec 7507 322 7508
spec 7494 323 7509
* 314 183
+ 7511 1
= 7512 571
imp 7513 89
all 7514
imp 7515 89
= 7357 7511
imp 7517 89
all 7518
imp 7519 89
* 527 334
= 7371 7521
imp 7522 89
all 7523
imp 7524 89
+ 7521 1
= 7526 5
imp 7527 89
all 7528
imp 7529 89
imp 7530 7375
imp 7525 7531
spec 7507 6739 7508
spec 7532 322 7533
= 6743 6739
= 7356 1
imp 7536 7375
spec 125 6743 1186
spec 7537 6739 7538
= 1 7511
mulS 311 5
law 7541
refl 6739
law 7543
subst 7540 6739 6743 7542 7544
mp 7535 7539 7545
mp 7520 7534 7546
= 7526 1243
imp 7548 89
all 7549
imp 7550 89
imp 2474 7551
imp 6354 7552
= 3520 1199
imp 7554 89
all 7555
imp 7556 89
* 1199 17
+ 7558 1
= 7559 5896
imp 7560 89
all 7561
imp 7562 89
imp 123 7563
imp 7557 7564
all 7565
+ 5967 1
= 7567 127
imp 7568 89
all 7569
imp 7570 89
* 5967 17
+ 7572 1
= 7573 163
imp 7574 89
all 7575
imp 7576 89
imp 123 7577
imp 7571 7578
all 7579
all 7580
spec 172 311 1186
spec 7581 311 7582
spec 7566 6 7583
spec 7553 1 7584
mp 6350 7585 6389
mp 201 7586 1186
mp 7516 7547 7587
mp 7483 7510 7588
= 323 323
spec 7477 17 1186
mp 7590 7591 7244
intro 7592
mp 7479 7589 7593
mp 7361 7474 7594
mp 7316 7355 7595
= 323 320
= 7138 1
imp 7598 7330
spec 125 323 1186
spec 7599 320 7600
= 1 7120
refl 320
law 7603
subst 7602 320 313 1186 7604
subst 7598 313 320 7605 1186
mp 7597 7601 7606
mp 7312 7596 7607
mp 7306 7307 7608
intro 7609
imp 219 89
spec 309 1 1186
spec 308 5 7612
mp 7611 7613 1186
mp 201 7610 7614
intro 7615
dne 7616
intro 7617
intro 7618
intro 7619
gen 7620
gen 7621
gen 7622
gen 7623
gen 7624
gen 7625
mp 333 7300 7626
intro 7627
imp 294 89
spec 225 1 1186
spec 224 5 7630
mp 219 7631 5376
imp 910 136
spec 125 5 1186
spec 7633 1 7634
subst 294 1 5 1186 3720
mp 119 7635 7636
mp 123 1186 7637
intro 7638
mp 7629 7632 7639
intro 7640
gen 7641
gen 7642
mp 310 7628 7643
intro 7644
= 51 1
imp 7646 89
imp 292 7647
spec 204 51 1186
spec 7648 1 7649
mp 292 1186 1186
intro 7651
intro 7652
mp 299 1186 7653
intro 7654
dne 7655
mp 292 7650 7656
subst 294 1 51 1186 3720
mp 7646 7657 7658
intro 7659
spec 285 1 1186
mp 283 7661 1186
mp 284 7660 7662
intro 7663
intro 7664
gen 7665
mp 303 7645 7666
intro 7667
spec 278 1 1186
spec 277 51 7669
mp 283 7670 1186
mp 97 7671 1724
intro 7672
gen 7673
mp 286 7668 7674
intro 7675
imp 207 136
imp 737 7677
spec 264 5 1186
spec 7678 1 7679
mp 261 7680 1186
mp 207 7681 1186
mp 123 7129 7682
spec 264 1 1186
spec 263 5 7684
mp 275 7685 1186
mp 1752 7686 1186
mp 219 7683 7687
mp 119 1186 7688
intro 7689
subst 119 0 5 2037 1186
intro 7691
= 48 17
imp 7693 89
all 7694
imp 7695 89
spec 270 5 1186
subst 699 1 0 1186 1186
mp 7696 7697 7698
mp 669 7692 7699
subst 294 1 5 7700 3720
mp 119 1186 7701
intro 7702
mp 207 7690 7703
intro 7704
dne 7705
mp 119 1186 7706
intro 7707
subst 910 0 1 3721 1186
intro 7709
spec 270 1 1186
subst 275 5 0 1186 1186
mp 269 7711 7712
mp 206 7710 7713
mp 119 1186 7714
intro 7715
mp 1752 7708 7716
intro 7717
dne 7718
intro 7719
intro 7720
gen 7721
gen 7722
mp 279 7676 7723
intro 7724
spec 49 1 1186
= 1 3098
refl 48
law 7728
subst 7727 48 5 1186 7729
subst 910 48 0 7726 7730
mp 669 1186 7731
intro 7732
gen 7733
mp 268 1186 7734
intro 7735
dne 7736
intro 7737
gen 7738
mp 271 7725 7739
intro 7740
= 2834 17
imp 7742 89
all 7743
imp 7744 89
= 128 163
imp 7746 89
all 7747
imp 7748 89
= 143 161
imp 7750 89
all 7751
imp 7752 89
= 162 5
imp 7754 89
all 7755
imp 7756 89
imp 7757 1302
imp 7753 7758
imp 123 1306
imp 5150 7760
all 7761
spec 140 17 1186
spec 7762 70 7763
spec 7759 5 7764
= 143 793
imp 7766 89
all 7767
imp 7768 89
imp 250 7769
spec 256 17 1186
spec 7770 1 7771
mp 250 7772 3655
mp 7749 7765 7773
imp 4134 7757
spec 125 70 1186
spec 7775 5 7776
mp 258 7777 1186
mp 7745 7774 7778
intro 7779
= 163 651
subst 7781 1 0 1186 1650
subst 4134 2874 0 2890 7782
subst 910 70 0 7783 4147
mp 669 1186 7784
intro 7785
mp 207 7780 7786
mp 132 1186 7787
intro 7788
gen 7789
mp 260 1186 7790
intro 7791
dne 7792
intro 7793
intro 7794
gen 7795
gen 7796
mp 265 7741 7797
intro 7798
+ 1560 1
= 7800 69
imp 7801 89
all 7802
imp 7803 89
= 25 1560
imp 7805 89
all 7806
imp 7807 89
* 127 51
= 128 7809
imp 7810 89
all 7811
imp 7812 89
+ 7809 1
= 7814 5
imp 7815 89
all 7816
imp 7817 89
imp 7818 136
imp 7813 7819
imp 123 1302
imp 5542 7821
all 7822
* 5 51
spec 140 5 1186
spec 7823 7824 7825
spec 7820 59 7826
= 5 7824
spec 7633 7824 7634
= 1 1560
spec 53 5 1186
refl 7824
law 7832
subst 7830 7824 5 7831 7833
mp 7828 7829 7834
mp 7808 7827 7835
= 7814 163
imp 7837 89
all 7838
imp 7839 89
imp 250 7840
imp 2343 7841
= 143 142
imp 7843 89
all 7844
imp 7845 89
= 162 793
imp 7847 89
all 7848
imp 7849 89
imp 123 7850
imp 7846 7851
all 7852
= 2946 163
imp 7854 89
all 7855
imp 7856 89
imp 123 7857
imp 3420 7858
all 7859
all 7860
spec 172 5 1186
spec 7861 5 7862
spec 7853 51 7863
spec 7842 1 7864
mp 2339 7865 2365
mp 250 7866 1186
mp 7804 7836 7867
intro 7868
gen 7869
gen 7870
mp 257 7799 7871
intro 7872
imp 132 89
= 236 235
= 128 142
imp 7876 89
all 7877
imp 7878 89
= 235 2070
imp 7880 2530
imp 7879 7881
= 2070 236
imp 7883 909
imp 5542 7884
all 7885
spec 241 5 1186
spec 7886 17 7887
spec 7882 1 7888
imp 1302 89
imp 7890 2441
spec 221 17 1186
spec 7891 5 7892
mp 7874 7893 1186
mp 987 7889 7894
* 127 6
= 1 7896
refl 235
law 7898
subst 7897 235 236 1186 7899
mp 7875 7895 7900
subst 670 5 17 7901 2036
mp 37 1186 7902
intro 7903
= 2070 235
imp 7905 7113
imp 147 7906
* 142 208
= 7908 236
imp 7909 3172
imp 5150 7910
all 7911
spec 241 17 1186
spec 7912 5 7913
spec 7907 1 7914
mp 132 7915 1186
mp 237 7916 1186
mp 37 1186 7917
intro 7918
mp 7874 7904 7919
intro 7920
dne 7921
intro 7922
gen 7923
gen 7924
gen 7925
mp 245 7873 7926
intro 7927
* 1 6
= 7929 0
= 142 143
+ 142 0
= 1 7932
refl 2885
law 7934
subst 7933 2885 127 2887 7935
subst 7931 0 1 3721 7936
subst 5240 128 17 1186 7937
intro 7938
= 6745 0
+ 1524 1
= 7941 0
imp 7942 206
spec 233 64 1186
spec 7943 1 7944
+ 1524 5
= 7946 1
* 5 183
= 1 7948
mulS 1 5
law 7950
refl 7929
law 7952
subst 7949 7929 6745 7951 7953
subst 7947 7929 0 1186 7954
mp 7940 7945 7955
mp 206 7939 7956
intro 7957
+ 7896 7929
+ 7896 0
= 7959 7960
+ 1 7948
= 7962 5644
= 7948 0
imp 7963 7964
* 17 334
+ 1 7966
= 7967 13
= 7966 5
imp 7968 7969
all 7970
spec 46 7929 1186
spec 7971 0 7972
spec 7965 7896 7973
* 142 183
+ 7975 7948
= 7976 1
* 128 6
* 4997 183
= 7979 1
* 17 6
* 127 183
= 7982 1
+ 7975 0
= 1 7984
add0 7896
law 7986
refl 7960
law 7988
subst 7985 7960 7896 7987 7989
= 1 7975
refl 7896
law 7992
subst 7991 7896 7981 1186 7993
subst 7983 7896 7960 7990 7994
* 1 183
= 7979 7996
refl 7978
law 7998
subst 7997 128 17 1186 7999
subst 7980 7981 7960 7995 8000
+ 1800 127
+ 64 8002
+ 1 8003
= 1 7979
* 4649 5590
+ 5 142
+ 51 17
* 8007 8008
= 8009 1
+ 1 64
+ 8011 8002
+ 5 1524
+ 8013 1
+ 5 7941
= 8014 8015
spec 23 1 1186
spec 22 64 8017
spec 8016 8002 8018
* 1 5590
* 127 5590
+ 8020 8021
* 5 8008
* 142 8008
+ 8023 8024
= 8025 1
+ 8011 8021
+ 8013 8024
= 8028 8014
= 8024 1
+ 127 1800
spec 4233 1800 4234
+ 7809 163
+ 1592 161
= 8034 1
+ 127 163
+ 142 161
= 8037 143
refl 8036
law 8039
subst 8038 163 1800 2120 8040
+ 1 161
= 8034 8042
spec 53 127 1186
refl 8033
law 8045
subst 8043 7809 127 8044 8046
subst 8035 8036 8031 8041 8047
* 142 246
+ 1592 795
= 8049 8050
* 313 8
+ 760 762
= 8052 8053
all 8054
spec 74 127 1186
spec 8055 51 8056
spec 8051 5 8057
subst 8030 8033 8031 8048 8058
subst 8030 8031 8002 8032 8059
refl 8027
law 8061
subst 8029 8021 8002 8060 8062
+ 1 8024
= 8025 8064
= 8023 1
+ 52 64
+ 7824 1524
+ 1 1524
= 8068 8069
spec 53 1 1186
refl 8067
law 8072
subst 8070 52 1 8071 8073
* 5 246
+ 7824 59
= 8075 8076
spec 74 1 1186
spec 73 51 8078
spec 8077 5 8079
subst 8066 8067 8011 8074 8080
refl 8022
law 8082
subst 8065 8020 8011 8081 8083
subst 8026 8027 8012 8063 8084
* 8007 1
+ 59 795
= 8086 8087
spec 80 1 1186
spec 79 127 8089
spec 8088 5590 8090
subst 8010 8022 8012 8085 8091
subst 8010 8012 8004 8019 8092
* 4649 6
* 8007 183
= 8095 8086
refl 8094
law 8097
subst 8096 6 5590 5608 8098
spec 4233 1 4234
subst 7997 128 4649 8100 7999
subst 7980 8094 8006 8099 8101
subst 7980 8006 8004 8093 8102
subst 8005 7978 8004 8103 7999
+ 8002 8011
+ 1043 142
+ 8106 8013
= 8107 1
+ 64 127
+ 1 8109
+ 1800 8110
+ 1524 142
+ 5 8112
+ 1043 8113
= 8114 1
+ 1800 8109
+ 1 8116
+ 1043 8112
+ 5 8118
= 8119 8
+ 1043 7941
+ 1043 1
+ 1524 8122
= 8121 8123
+ 1758 8
+ 1758 1
+ 5 8126
= 8125 8127
all 8128
spec 34 1800 1186
spec 8129 64 8130
spec 8124 127 8131
refl 8117
law 8133
subst 8120 8116 8003 8132 8134
+ 1043 8
+ 5 8122
= 8136 8137
spec 8129 1 8130
spec 8138 8109 8139
subst 8115 8117 8004 8135 8140
+ 127 8011
+ 1800 8142
+ 142 8013
+ 1043 8144
= 8145 8122
= 8144 1
+ 127 64
+ 1 8148
+ 142 1524
+ 5 8150
= 8151 8
spec 4233 64 4234
refl 8149
law 8154
subst 8152 8148 8109 8153 8155
+ 142 8
+ 5 143
= 8157 8158
+ 313 8
+ 5 1294
= 8160 8161
all 8162
spec 34 127 1186
spec 8163 1 8164
spec 8159 64 8165
subst 8147 8149 8110 8156 8166
refl 8143
law 8168
subst 8146 8142 8110 8167 8169
+ 8106 1
+ 1043 143
= 8171 8172
+ 1758 5
+ 8174 1
= 8175 8125
all 8176
spec 23 1800 1186
spec 8177 127 8178
spec 8173 8011 8179
subst 8108 8143 8111 8170 8180
subst 8108 8111 8004 8141 8181
+ 8002 7929
+ 8106 7948
= 8184 8171
= 7948 1
= 7948 59
subst 8187 6 5590 5608 7953
subst 8186 8020 8011 8081 8188
refl 8183
law 8190
subst 8185 7929 8011 8189 8191
= 7976 7962
= 7975 1
= 7975 795
subst 8195 6 5590 5608 7993
subst 8194 8021 8002 8060 8196
refl 7959
law 8198
subst 8193 7896 8002 8197 8199
subst 7977 8183 8105 8192 8200
subst 7977 8105 8004 8182 8201
subst 7977 8004 7978 8104 8202
subst 7977 7978 7960 8001 8203
mp 7961 7974 8204
mp 7930 7958 8205
mp 7113 1186 8206
intro 8207
gen 8208
mp 131 1186 8209
intro 8210
dne 8211
intro 8212
intro 8213
gen 8214
gen 8215
gen 8216
mp 242 7928 8217
intro 8218
+ 5 208
= 8220 0
= 208 0
imp 8221 8222
imp 232 8223
all 8224
= 5644 0
imp 8226 3697
ind 232
mp 8227 8228 3713
= 9 0
nz 8
law 8231
s 18
= 8233 1
+ 17 6
= 1 8235
addS 5 1
law 8237
refl 8220
law 8239
subst 8236 8220 9 8238 8240
subst 8234 8220 0 1186 8241
mp 8230 8232 8242
intro 8243
dne 8244
intro 8245
intro 8246
gen 8247
mp 8225 8229 8248
gen 8249
mp 234 8219 8250
intro 8251
= 184 17
imp 8253 89
all 8254
imp 8255 89
spec 196 5 1186
spec 5627 1 5628
spec 2476 5 8258
imp 911 2474
imp 136 8260
spec 225 5 1186
spec 8261 1 8262
mp 123 8263 1186
mp 202 8264 1186
mp 201 8259 8265
mp 219 8266 1186
mp 8256 8257 8267
intro 8268
dne 8269
intro 8270
intro 8271
gen 8272
gen 8273
mp 230 8252 8274
intro 8275
mp 207 5855 1186
= 312 127
imp 8278 89
all 8279
imp 8280 89
spec 8279 1 1186
+ 311 5
= 8283 1
= 1 148
refl 150
law 8286
subst 8285 150 17 1186 8287
subst 645 17 150 8288 3757
= 8283 143
+ 51 4649
+ 127 208
+ 142 6
= 1 8293
= 8293 1
+ 127 246
+ 142 5590
= 8297 1
+ 51 128
+ 51 4997
= 8300 246
refl 8299
law 8302
subst 8301 128 4649 8100 8303
+ 142 246
+ 51 143
= 8305 8306
spec 8163 51 8164
spec 8307 1 8308
subst 8298 8299 8291 8304 8309
= 8293 143
refl 8292
law 8312
subst 8311 208 246 5656 8313
subst 8295 8296 8291 8310 8314
subst 8294 8292 8291 8315 8313
+ 51 127
+ 8317 1
+ 51 142
+ 8319 5
= 8320 1
+ 8319 1
= 8322 8306
+ 5590 1
+ 51 8
= 8324 8325
all 8326
spec 23 51 1186
spec 8327 127 8328
spec 8323 1 8329
subst 8321 8299 8291 8304 8330
= 8283 13
= 311 1
spec 4233 51 4234
= 1 5569
= 5569 1
s 2885
s 7932
= 8338 208
refl 8337
law 8340
subst 8339 2885 127 2887 8341
addS 127 0
law 8343
subst 8336 8337 334 8342 8344
refl 5556
law 8346
subst 8335 5556 334 8345 8347
subst 8333 5556 8317 8334 8348
refl 471
law 8350
subst 8332 334 8317 8349 8351
subst 8284 8318 8291 8331 8352
subst 8284 8291 8292 8316 8353
subst 8290 208 5 5759 8354
subst 8284 150 17 8289 8355
mp 2467 8282 8356
intro 8357
mp 8281 1186 8358
intro 8359
gen 8360
mp 211 8277 8361
intro 8362
dne 8363
mp 2470 1186 8364
intro 8365
= 127 128
= 1 2885
add0 17
law 8369
refl 5596
law 8371
subst 8368 5596 17 8370 8372
subst 8367 0 1 3721 8373
subst 3146 25 5 1186 8374
mp 37 1186 8375
intro 8376
dne 8377
mp 2470 1186 8378
intro 8379
mp 207 8366 8380
intro 8381
dne 8382
mp 2470 1186 8383
intro 8384
gen 8385
mp 122 1186 8386
intro 8387
dne 8388
intro 8389
intro 8390
gen 8391
gen 8392
mp 226 8276 8393
intro 8394
imp 201 89
= 8 183
imp 8397 89
all 8398
imp 8399 89
imp 8396 8400
all 8401
imp 221 8402
all 8403
imp 112 89
imp 8405 611
all 8406
ind 221
mp 112 1186 3650
intro 8409
dne 8410
intro 8411
gen 8412
mp 8407 8408 8413
= 8 311
imp 8415 89
all 8416
imp 8417 89
spec 190 1 1186
spec 189 17 8419
spec 7891 1 1186
imp 1302 3400
spec 190 17 1186
spec 8422 1 8423
mp 136 8424 1186
subst 3372 208 5 5759 8425
mp 2470 1186 8426
intro 8427
mp 5368 8421 8428
mp 5372 8420 8429
subst 8418 208 5 5759 8430
mp 2374 1186 8431
intro 8432
gen 8433
mp 211 8277 8434
intro 8435
dne 8436
mp 8400 1186 8437
intro 8438
= 8 334
imp 8440 89
all 8441
imp 8442 89
spec 112 6 1186
subst 8443 0 1 3721 8444
mp 8400 1186 8445
intro 8446
mp 207 8439 8447
intro 8448
dne 8449
intro 8450
gen 8451
intro 8452
gen 8453
mp 8404 8414 8454
mp 222 8395 8455
intro 8456
imp 8222 89
= 6 208
imp 8459 89
all 8460
imp 8461 89
imp 8458 8462
imp 213 8463
all 8464
imp 3697 89
= 0 208
imp 8467 89
all 8468
imp 8469 89
imp 8466 8470
ind 213
mp 3697 1186 2502
intro 8473
dne 8474
intro 8475
mp 8471 8472 8476
= 208 208
spec 8460 1 1186
refl 208
law 8480
mp 8478 8479 8481
intro 8482
intro 8483
intro 8484
gen 8485
mp 8465 8477 8486
mp 214 8457 8487
intro 8488
mp 201 8259 1186
spec 125 1 1186
spec 124 5 8491
subst 670 5 1 1186 2036
mp 294 8492 8493
mp 219 8490 8494
mp 8256 8257 8495
intro 8496
intro 8497
gen 8498
gen 8499
mp 205 8489 8500
intro 8501
nz 1
law 8503
= 8220 4149
+ 1 6
= 8506 5644
= 6 0
imp 8507 8508
+ 1 183
= 8510 13
= 183 5
imp 8511 8512
all 8513
spec 46 208 1186
spec 8514 0 8515
spec 8509 5 8516
= 8235 1
+ 183 5
= 8519 1
= 1 5596
refl 4149
law 8522
subst 8521 4149 5 4151 8523
subst 8520 5 4149 8524 1186
+ 51 13
= 1 8519
+ 8008 5
= 8528 1
+ 51 18
= 8530 246
refl 8325
law 8532
subst 8531 8 13 5095 8533
+ 8008 1
+ 51 25
= 8535 8536
spec 8327 5 8328
spec 8537 1 8538
subst 8529 8325 8526 8534 8539
= 8519 13
refl 7
law 8542
subst 8541 6 5590 5608 8543
subst 8520 8324 8526 8540 8544
subst 8527 7 8526 8545 8543
+ 5 246
+ 17 5590
= 8548 1
+ 17 246
= 8550 8536
+ 127 8
+ 5 128
= 8552 8553
all 8554
spec 34 5 1186
spec 8555 51 8556
spec 8551 1 8557
subst 8549 8325 8526 8534 8558
= 8235 25
subst 8560 208 246 5656 8240
subst 8518 8547 8526 8559 8561
subst 8518 8526 7 8546 8562
subst 8518 7 4149 8525 8563
mp 8505 8517 8564
mp 8222 8504 8565
mp 89 1186 8566
intro 8567
gen 8568
mp 194 1186 8569
intro 8570
dne 8571
intro 8572
gen 8573
mp 197 8502 8574
intro 8575
spec 3431 1 1186
+ 334 5
= 8578 208
= 1 150
refl 25
law 8581
subst 8580 25 5 1186 8582
subst 670 5 25 8583 2036
= 8578 1
+ 51 42
s 25
s 150
= 1 8588
= 8588 1
+ 42 51
+ 4614 51
= 8592 1
+ 1 8008
= 8547 8325
spec 34 1 1186
spec 33 51 8596
spec 8595 17 8597
+ 1 5528
+ 5 5556
= 8600 8
spec 4650 51 4651
refl 8599
law 8603
subst 8601 5528 8008 8602 8604
+ 4614 1
= 8606 8553
spec 22 17 8017
spec 8607 51 8608
subst 8593 8599 8594 8605 8609
subst 8593 8594 8586 8598 8610
s 42
= 1 8592
+ 42 0
s 8614
+ 4614 0
s 8616
= 8617 208
add0 42
law 8619
refl 8615
law 8621
subst 8618 8614 42 8620 8622
addS 42 0
law 8624
subst 8593 8615 8612 8623 8625
refl 8591
law 8627
subst 8613 8591 8612 8626 8628
= 8588 208
refl 8587
law 8631
subst 8630 25 42 4652 8632
subst 8590 8612 8591 8629 8633
subst 8590 8591 8586 8611 8634
subst 8589 8587 8586 8635 8632
+ 8317 5
= 8637 1
+ 51 150
= 8639 246
refl 8536
law 8641
subst 8640 25 42 4652 8642
= 8318 8299
spec 8327 17 8328
spec 8644 1 8645
subst 8638 8536 8586 8643 8646
= 8578 13
= 334 1
= 1 5556
= 5556 1
= 8337 208
refl 5597
law 8653
subst 8652 5596 17 8370 8654
addS 17 0
law 8656
subst 8651 5597 183 8655 8657
refl 5528
law 8659
subst 8650 5528 183 8658 8660
subst 8649 5528 8008 8602 8661
refl 184
law 8663
subst 8648 183 8008 8662 8664
subst 8585 8535 8586 8647 8665
subst 8585 8586 8587 8636 8666
subst 8579 25 5 8584 8667
mp 185 8577 8668
intro 8669
mp 3433 1186 8670
intro 8671
gen 8672
mp 122 1186 8673
intro 8674
dne 8675
intro 8676
gen 8677
gen 8678
mp 191 8576 8679
intro 8680
spec 145 1 1186
+ 128 5
= 8683 18
= 5130 128
= 4997 127
imp 8685 8686
+ 313 17
+ 8688 1
= 8689 8
= 8688 5
imp 8690 8691
all 8692
spec 40 128 1186
spec 8693 17 8694
spec 8687 5 8695
+ 4997 17
= 8697 1
+ 1 4614
+ 148 5
= 1 8700
= 8700 1
+ 4916 5
= 8703 1
+ 5 4649
spec 8555 1 8556
spec 32 127 8706
+ 17 4997
= 8708 25
refl 8553
law 8710
subst 8709 128 4649 8100 8711
+ 4916 1
+ 17 143
= 8713 8714
= 174 8552
all 8716
spec 23 5 1186
spec 8717 127 8718
spec 8715 1 8719
subst 8704 8553 8705 8712 8720
subst 8704 8705 8699 8707 8721
= 8700 13
refl 174
law 8724
subst 8723 150 4614 4941 8725
subst 8702 8606 8699 8722 8726
subst 8701 174 8699 8727 8725
+ 4649 5
+ 8007 17
= 8730 1
+ 1 150
+ 5 148
= 8733 8
refl 8732
law 8735
subst 8734 150 4614 4941 8736
+ 8007 1
= 8738 8158
spec 22 127 8017
spec 8739 5 8740
subst 8731 8732 8699 8737 8741
= 8697 42
refl 8683
law 8744
subst 8743 128 4649 8100 8745
subst 8698 8729 8699 8742 8746
subst 8698 8699 174 8728 8747
subst 8698 174 18 1186 8748
mp 8684 8696 8749
mp 129 8682 8750
intro 8751
mp 147 1186 8752
intro 8753
gen 8754
mp 177 1186 8755
intro 8756
dne 8757
intro 8758
gen 8759
gen 8760
gen 8761
mp 182 8681 8762
intro 8763
+ 2074 1
= 8765 161
imp 8766 89
all 8767
imp 8768 89
* 526 142
+ 8770 1
= 8771 2074
imp 8772 89
all 8773
imp 8774 89
+ 1800 795
+ 2074 8776
= 8777 161
spec 8773 8776 1186
+ 1043 64
+ 8770 8780
= 8781 1525
+ 526 17
= 1 8783
refl 5141
law 8785
subst 8784 5141 142 1186 8786
subst 1396 142 5141 8787 3556
* 8783 5
+ 1043 8789
+ 8770 8790
* 8783 1
= 8791 8792
= 1 4997
refl 128
law 8795
subst 8794 128 17 1186 8796
subst 645 17 128 8797 3757
= 8791 1
+ 1800 1758
+ 2091 8800
+ 64 8801
* 5141 128
* 8783 4997
= 1 8804
= 8804 1
+ 5 313
* 8807 4649
+ 17 526
* 8809 8007
= 8810 1
+ 64 1800
+ 2091 1758
+ 8812 8813
+ 1524 1043
+ 4365 1768
+ 8815 8816
= 8817 1
+ 1800 8813
+ 64 8819
+ 1043 8816
+ 1524 8821
= 8822 7941
+ 4365 1
+ 1043 8824
+ 4365 8122
= 8825 8826
spec 8129 2091 8130
spec 8827 1758 8828
refl 8820
law 8830
subst 8823 8819 8801 8829 8831
+ 8815 1
= 8833 8123
+ 1048 5
+ 8835 1
+ 1048 8
= 8836 8837
all 8838
spec 23 64 1186
spec 8839 1800 8840
spec 8834 8813 8841
subst 8818 8820 8802 8832 8842
* 5 4649
* 313 4649
+ 8844 8845
* 17 8007
* 526 8007
+ 8847 8848
= 8849 1
+ 8812 8845
+ 8815 8848
= 8852 8833
= 8848 1
+ 762 2074
+ 1923 8770
= 8856 1
+ 2091 2074
+ 4365 8770
= 8859 8824
= 2565 4251
spec 66 313 1186
spec 8861 127 8862
refl 8858
law 8864
subst 8860 2074 1758 8863 8865
+ 1 8770
= 8856 8867
spec 8861 1 8862
refl 8855
law 8870
subst 8868 762 2091 8869 8871
subst 8857 8858 8813 8866 8872
* 526 8
+ 1923 2565
= 8874 8875
spec 5427 1 5428
spec 8876 127 8877
subst 8854 8855 8813 8873 8878
refl 8851
law 8880
subst 8853 8845 8813 8879 8881
+ 1 8848
= 8849 8883
= 8847 1
+ 59 1800
+ 69 1043
+ 1 1043
= 8887 8888
= 70 1644
spec 66 5 1186
spec 8890 1 8891
refl 8886
law 8893
subst 8889 59 64 8892 8894
* 127 8
+ 163 651
= 8896 8897
all 8898
spec 74 5 1186
spec 8899 1 8900
spec 72 127 8901
subst 8885 8886 8812 8895 8902
refl 8846
law 8904
subst 8884 8844 8812 8903 8905
subst 8850 8851 8814 8882 8906
* 8809 1
+ 70 2565
= 8908 8909
* 150 1
+ 651 59
= 8911 8912
all 8913
spec 80 5 1186
spec 8914 313 8915
spec 8910 4649 8916
subst 8811 8846 8814 8907 8917
subst 8811 8814 8802 8843 8918
* 8807 128
* 8809 4997
= 8921 8908
refl 8920
law 8923
subst 8922 128 4649 8100 8924
* 1 4997
= 8804 8926
spec 4721 5 4722
refl 8803
law 8929
subst 8927 5141 8807 8928 8930
subst 8806 8920 8808 8925 8931
subst 8806 8808 8802 8919 8932
subst 8805 8803 8802 8933 8930
+ 2091 1800
+ 64 8935
+ 1758 8936
+ 4365 1043
+ 1524 8938
+ 1768 8939
= 8940 1
+ 1758 8935
+ 64 8942
+ 1768 8938
+ 1524 8944
= 8945 7941
= 8944 1
+ 1758 1800
+ 2091 8948
+ 1768 1043
+ 4365 8950
= 8951 8824
+ 1768 1
+ 1 1768
= 8953 8954
spec 15 1758 1186
spec 8955 1800 8956
refl 8949
law 8958
subst 8952 8948 8800 8957 8959
+ 1768 8824
+ 4365 8953
= 8961 8962
+ 1872 8
+ 1872 1
+ 5 8965
= 8964 8966
all 8967
spec 34 1758 1186
spec 8968 2091 8969
spec 8963 1800 8970
subst 8947 8949 8801 8960 8971
refl 8943
law 8973
subst 8946 8942 8801 8972 8974
+ 1768 7941
+ 1524 8953
= 8976 8977
spec 8968 64 8969
spec 8978 8935 8979
subst 8941 8943 8802 8975 8980
* 5141 1
+ 1800 8982
+ 1758 8983
+ 1768 8790
= 8985 8953
= 8790 1
+ 64 2091
+ 1800 8988
+ 1524 4365
+ 1043 8990
= 8991 1
+ 1800 2091
+ 64 8993
+ 1043 4365
+ 1524 8995
= 8996 7941
= 8122 8888
spec 15 1800 1186
spec 8998 2091 8999
refl 8994
law 9001
subst 8997 8993 8935 9000 9002
spec 8124 2091 8131
subst 8992 8994 8936 9003 9004
= 8790 8122
= 8789 1
* 8807 1
* 8809 5
= 9009 1
+ 59 762
+ 69 1923
= 9012 1
+ 64 762
+ 1524 1923
= 9015 7941
refl 9014
law 9017
subst 9016 762 2091 8869 9018
= 9012 5396
refl 9011
law 9021
subst 9020 59 64 8892 9022
subst 9013 9014 8988 9019 9023
spec 8910 1 8916
subst 9010 9011 8988 9024 9025
= 8789 64
refl 8982
law 9028
subst 9027 5141 8807 8928 9029
subst 9007 9008 8988 9026 9030
refl 8983
law 9032
subst 9006 8982 8988 9031 9033
subst 8987 8989 8936 9005 9034
refl 8984
law 9036
subst 8986 8983 8936 9035 9037
+ 1 8790
= 8791 9039
+ 2074 8983
refl 9041
law 9042
subst 9040 2074 1758 8863 9043
subst 8799 8984 8937 9038 9044
subst 8799 8937 8802 8981 9045
subst 8799 8802 8803 8934 9046
subst 8793 128 17 8798 9047
subst 8782 5141 142 8788 9048
mp 8778 8779 9049
intro 9050
mp 8775 1186 9051
intro 9052
gen 9053
mp 131 1186 9054
intro 9055
dne 9056
mp 8769 1186 9057
intro 9058
gen 9059
mp 146 1186 9060
intro 9061
dne 9062
intro 9063
intro 9064
gen 9065
gen 9066
gen 9067
gen 9068
mp 173 8764 9069
intro 9070
+ 313 127
+ 9072 1
= 9073 148
imp 9074 89
all 9075
imp 9076 89
+ 526 142
+ 9078 1
= 9079 9072
imp 9080 89
all 9081
imp 9082 89
+ 9072 8
= 9084 148
spec 9081 8 1186
+ 9078 18
= 9087 4649
+ 8783 1
= 9087 9089
= 9087 1
+ 127 313
+ 5 9092
+ 1 9093
+ 5141 128
+ 8783 4997
= 1 9096
= 9096 1
+ 8807 4649
+ 8809 8007
= 9100 1
+ 1 9092
+ 5 9102
spec 32 9092 8706
+ 313 4649
+ 5 9105
+ 526 8007
+ 17 9107
= 9108 25
= 9107 1
+ 1 9072
+ 5 9078
= 9112 8
spec 4721 127 4722
refl 9111
law 9115
subst 9113 9072 9092 9114 9116
+ 563 8
+ 5 4850
= 9118 9119
all 9120
spec 34 313 1186
spec 9121 1 9122
spec 4605 127 9123
subst 9110 9111 9102 9117 9124
refl 9106
law 9126
subst 9109 9105 9102 9125 9127
+ 8809 1
+ 17 1309
= 9129 9130
spec 8717 313 8718
spec 9131 4649 9132
subst 9101 9106 9103 9128 9133
subst 9101 9103 9094 9104 9134
+ 8807 128
+ 8809 4997
= 9137 9129
refl 9136
law 9139
subst 9138 128 4649 8100 9140
+ 1 4997
= 9096 9142
refl 9095
law 9144
subst 9143 5141 8807 8928 9145
subst 9098 9136 9099 9141 9146
subst 9098 9099 9094 9135 9147
subst 9097 9095 9094 9148 9145
+ 9092 13
+ 142 526
+ 9151 5073
= 9152 1
+ 1 8807
+ 127 9154
+ 5 8809
+ 142 9156
= 9157 1
+ 127 8807
+ 1 9159
+ 142 8809
+ 5 9161
= 9162 8
+ 142 25
= 9164 8714
spec 8163 5 8164
spec 9165 313 9166
refl 9160
law 9168
subst 9163 9159 9093 9167 9169
spec 8159 8807 8165
subst 9158 9160 9094 9170 9171
+ 313 13
+ 127 9173
+ 526 5073
+ 142 9175
= 9176 143
= 9175 1
+ 1 5141
+ 5 8783
= 9180 8
refl 9179
law 9182
subst 9181 5141 8807 8928 9183
spec 4605 5 9123
subst 9178 9179 9154 9184 9185
refl 9174
law 9187
subst 9177 9173 9154 9186 9188
+ 9151 1
+ 142 1309
= 9190 9191
= 5142 8160
all 9193
spec 23 127 1186
spec 9194 313 9195
spec 9192 13 9196
subst 9153 9174 9155 9189 9197
subst 9153 9155 9094 9172 9198
+ 9092 8
+ 9151 18
= 9201 9190
refl 9200
law 9203
subst 9202 8 13 5095 9204
+ 1 18
= 9087 9206
refl 9084
law 9208
subst 9207 9072 9092 9114 9209
subst 9091 9200 9150 9205 9210
subst 9091 9150 9094 9199 9211
subst 9091 9094 9095 9149 9212
subst 9090 128 17 8798 9213
subst 9088 5141 142 8788 9214
mp 9085 9086 9215
intro 9216
mp 9083 1186 9217
intro 9218
gen 9219
mp 131 1186 9220
intro 9221
dne 9222
mp 9077 1186 9223
intro 9224
gen 9225
mp 146 1186 9226
intro 9227
dne 9228
intro 9229
intro 9230
gen 9231
gen 9232
gen 9233
gen 9234
mp 160 9071 9235
intro 9236
= 8157 17
spec 3418 8 1186
+ 313 18
= 9240 1
= 9240 13
= 1 8688
refl 4997
law 9244
subst 9243 4997 127 1186 9245
refl 127
law 9247
subst 2795 127 4997 9246 9248
+ 1 8007
+ 8688 5
= 1 9251
= 9251 1
+ 17 313
+ 9254 5
= 9255 1
+ 5 3542
spec 32 142 8706
+ 17 5141
= 9259 25
spec 4357 1 4358
refl 8158
law 9262
subst 9260 143 3542 9261 9263
+ 9254 1
+ 17 1294
= 9265 9266
spec 8717 142 8718
spec 9267 1 9268
subst 9256 8158 9257 9264 9269
subst 9256 9257 9250 9258 9270
= 9251 13
spec 4357 5 4358
refl 5130
law 9274
subst 9272 4997 8007 9273 9275
subst 9253 8738 9250 9271 9276
subst 9252 5130 9250 9277 9275
+ 142 13
+ 313 5073
= 9280 1
+ 5 8688
= 9282 8
refl 9142
law 9284
subst 9283 4997 8007 9273 9285
spec 4606 1 4607
spec 8162 5 9287
subst 9281 9142 9250 9286 9288
= 9240 1294
refl 8157
law 9291
subst 9290 8 13 5095 9292
subst 9241 9279 9250 9289 9293
subst 9241 9250 5130 9278 9294
subst 9242 4997 127 9249 9295
subst 9241 128 17 8798 9296
mp 9238 9239 9297
intro 9298
mp 3420 1186 9299
intro 9300
gen 9301
mp 131 1186 9302
intro 9303
dne 9304
mp 5542 1186 9305
intro 9306
gen 9307
mp 131 1186 9308
intro 9309
dne 9310
intro 9311
intro 9312
gen 9313
gen 9314
gen 9315
mp 141 9237 9316
intro 9317
= 4149 1
spec 121 0 1186
= 5596 1
subst 9321 5 1 1186 4151
mp 9319 9320 9322
intro 9323
intro 9324
gen 9325
gen 9326
mp 126 9318 9327
intro 9328
= 5568 208
spec 115 51 1186
= 1 6
subst 9332 208 246 5656 8481
subst 5643 246 208 9333 5639
mp 9330 9331 9334
intro 9335
gen 9336
mp 118 9329 9337
intro 9338
spec 110 1 1186
mp 3 9340 3095
intro 9341
gen 9342
mp 113 9339 9343
intro 9344
= 5644 1
spec 105 0 1186
mp 9346 9347 5648
intro 9348
gen 9349
mp 108 9345 9350
intro 9351
* 1 0
= 9353 0
spec 100 0 1186
mul0 1
law 9356
mp 9354 9355 9357
intro 9358
gen 9359
mp 103 9352 9360
intro 9361
spec 95 1 1186
spec 56 1 1186
mp 56 9363 9364
intro 9365
gen 9366
mp 98 9362 9367
intro 9368
spec 90 51 1186
mp 53 9370 8071
intro 9371
gen 9372
mp 93 9369 9373
intro 9374
* 69 208
* 17 236
= 9376 9377
imp 84 9378
all 9379
* 59 0
* 5 9353
= 9381 9382
ind 84
* 69 0
= 9385 1
= 2874 70
= 1 3699
refl 9353
law 9389
subst 9388 9353 0 9357 9390
refl 3699
law 9392
subst 9387 0 9353 9391 9393
= 1 2874
mul0 5
law 9396
subst 9395 3699 0 9397 9393
subst 2493 3699 9382 9394 9398
mul0 59
law 9400
subst 9386 0 9382 9399 9401
mp 9383 9384 9402
* 862 6
= 9404 1
+ 82 69
* 862 5
+ 9407 862
= 9408 1
+ 83 69
* 127 69
+ 9411 862
= 9412 1
+ 59 5
* 17 9414
+ 69 17
* 127 9416
= 9417 651
= 1 7981
mulS 5 1
law 9420
refl 236
law 9422
subst 9419 236 9414 9421 9423
refl 9415
law 9425
subst 9418 9414 236 9424 9426
= 1 9417
* 127 630
+ 9411 651
= 9429 9430
* 142 8
+ 793 795
= 9432 9433
all 9434
spec 74 17 1186
spec 9435 59 9436
spec 9431 5 9437
subst 9428 9415 9410 9438 9426
subst 9413 9415 9377 9427 9439
+ 1 862
= 9408 9441
refl 9406
law 9443
subst 9442 82 83 1186 9444
subst 9409 9410 9377 9440 9445
mulS 69 1
law 9447
subst 9405 9406 9377 9446 9448
intro 9449
gen 9450
mp 9380 9403 9451
gen 9452
gen 9453
mp 87 9375 9454
intro 9455
* 5105 5
= 9457 1
* 1 18
* 5 5105
= 9460 1
+ 1644 64
+ 1800 1524
= 9463 1
+ 70 64
+ 163 1524
= 9466 2834
spec 66 1 1186
spec 65 5 9468
refl 9465
law 9470
subst 9467 64 59 9469 9471
= 9463 8069
spec 65 17 9468
refl 9462
law 9475
subst 9473 1644 70 9474 9476
subst 9464 9465 77 9472 9477
* 5 128
+ 1800 59
= 9479 9480
spec 73 17 8078
spec 9481 5 9482
subst 9461 9462 77 9478 9483
* 5105 1
* 1 5105
= 9485 9486
spec 66 18 1186
spec 9487 1 9488
subst 9458 9459 77 9484 9489
gen 9490
gen 9491
gen 9492
mp 81 9456 9493
intro 9494
* 17 8220
+ 69 235
= 9496 9497
imp 72 9498
all 9499
* 5 5644
+ 59 3699
= 9501 9502
ind 72
* 17 4149
= 9505 1
= 69 1
+ 59 0
+ 69 0
= 9509 630
refl 9508
law 9511
subst 9510 0 3699 9398 9512
= 1 9509
add0 59
law 9515
subst 9514 9508 59 9516 9512
subst 9507 9508 9502 9513 9517
= 9505 70
refl 9501
law 9520
subst 9519 5644 1 5648 9521
subst 9506 59 9502 9518 9522
mp 9503 9504 9523
* 127 8235
= 9525 1
* 17 9
* 127 8233
= 9528 1
+ 68 17
* 127 18
+ 9531 127
= 9532 1
+ 71 17
+ 862 163
+ 9535 127
= 9536 1
+ 70 17
+ 69 9538
+ 163 127
+ 862 9540
= 9541 863
mulS 17 1
law 9543
subst 7897 235 9538 9544 7899
refl 9539
law 9546
subst 9542 9538 235 9545 9547
+ 9535 1
+ 862 2834
= 9549 9550
+ 3153 1
+ 894 8
= 9552 9553
all 9554
spec 23 69 1186
spec 9555 70 9556
spec 9551 17 9557
subst 9537 9539 9497 9548 9558
= 9532 4649
refl 9530
law 9561
subst 9560 68 71 1186 9562
subst 9533 9534 9497 9559 9563
mulS 17 8
law 9565
subst 9529 9530 9497 9564 9566
= 9525 651
refl 9496
law 9569
subst 9568 8220 9 8238 9570
subst 9526 9527 9497 9567 9571
intro 9572
gen 9573
mp 9500 9524 9574
gen 9575
gen 9576
mp 75 9495 9577
intro 9578
= 236 6468
imp 65 9580
all 9581
= 9353 48
ind 65
= 3699 1
subst 7727 48 0 7726 7729
subst 9585 0 48 9586 9357
mp 9583 9584 9587
= 7981 1
= 9416 1
+ 64 5
* 6 17
= 1 9592
spec 62 1 1186
spec 61 5 9594
refl 6468
law 9596
subst 9593 6468 9591 9595 9597
= 9416 42
refl 9414
law 9600
subst 9599 59 64 1186 9601
subst 9590 9591 6468 9598 9602
subst 9589 9414 6468 9603 9421
intro 9604
gen 9605
mp 9582 9588 9606
gen 9607
mp 67 9579 9608
intro 9609
* 6 208
+ 236 208
= 9611 9612
imp 61 9613
all 9614
+ 9353 0
= 6621 9616
ind 61
= 6625 1
+ 3699 0
= 1 9620
add0 9353
law 9622
refl 9616
law 9624
subst 9621 9616 9353 9623 9625
subst 2493 9353 9616 9626 9391
subst 9619 0 9616 9627 6629
mp 9617 9618 9628
* 183 6
= 9630 1
+ 448 183
= 9632 1
+ 60 6
+ 69 5
+ 9635 183
= 9636 1
+ 60 5
s 9638
+ 9635 17
s 9640
= 9641 1
+ 9414 1
s 9643
+ 9416 5
s 9645
= 9646 1
+ 9414 208
+ 9416 6
= 9649 8506
refl 9648
law 9651
subst 9650 9414 236 9424 9652
= 1 9649
addS 9414 1
law 9655
subst 9654 9648 9644 9656 9652
subst 9647 9648 9612 9653 9657
= 9641 208
+ 9635 1
+ 630 5
= 9660 9661
+ 3086 1
+ 863 5
= 9663 9664
all 9665
spec 29 59 1186
spec 9666 1 9667
spec 9662 5 9668
refl 9639
law 9670
subst 9659 9638 9643 9669 9671
subst 9642 9644 9612 9658 9672
addS 60 5
law 9674
subst 9637 9639 9612 9673 9675
= 9632 8510
subst 9677 58 60 1186 6755
subst 9633 9634 9612 9676 9678
mulS 6 1
law 9680
subst 9631 6753 9612 9679 9681
intro 9682
gen 9683
mp 9615 9629 9684
gen 9685
mp 63 9610 9686
intro 9687
* 51 208
= 9689 208
imp 56 9690
all 9691
* 51 0
= 9693 0
ind 56
mul0 51
law 9696
mp 9694 9695 9697
* 51 6
= 9699 1
+ 55 51
+ 429 51
= 9702 1
+ 55 0
s 9704
+ 429 0
s 9706
= 9707 1
s 55
= 430 208
refl 9709
law 9711
subst 9710 55 1 1186 9712
= 9707 208
add0 55
law 9715
refl 9705
law 9717
subst 9714 9704 55 9716 9718
subst 9708 9709 208 9713 9719
addS 55 0
law 9721
subst 9703 9705 208 9720 9722
mulS 51 1
law 9724
subst 9700 9701 208 9723 9725
intro 9726
gen 9727
mp 9692 9698 9728
mp 57 9688 9729
intro 9730
= 7824 1
+ 9353 1
+ 3699 5
= 9734 1
= 9734 13
refl 9733
law 9737
subst 9736 9353 0 9357 9738
subst 9735 2 1 3095 9739
mulS 1 0
law 9741
subst 9732 9733 1 9740 9742
gen 9743
mp 54 9731 9744
intro 9745
* 0 208
= 9747 0
imp 49 9748
all 9749
* 0 0
= 9751 0
ind 49
mul0 0
law 9754
mp 9752 9753 9755
* 0 6
= 9757 1
+ 48 0
+ 3098 0
= 9760 1
add0 48
law 9762
subst 9761 48 0 1186 9763
mulS 0 1
law 9765
subst 9758 9759 0 9764 9766
intro 9767
gen 9768
mp 9750 9756 9769
mp 50 9746 9770
intro 9771
= 128 25
imp 9773 7113
= 143 8
imp 9775 3172
all 9776
spec 40 17 1186
spec 9777 5 9778
spec 9774 1 9779
= 150 1
= 4614 1
spec 14 5 5638
subst 9782 13 8 9783 1186
subst 9781 42 8 9784 4652
mp 36 9780 9785
intro 9786
gen 9787
gen 9788
gen 9789
mp 47 9772 9790
intro 9791
+ 17 208
= 9793 8220
imp 9794 37
imp 38 9795
all 9796
= 4149 5644
imp 9798 119
ind 38
subst 9321 5644 1 5648 1186
subst 910 4149 1 9801 8524
intro 9802
mp 9799 9800 9803
= 8587 9
inj 25 8
law 9806
+ 127 6
= 9808 1
subst 9809 8220 9 8238 1186
= 1 9808
addS 17 1
law 9812
refl 9793
law 9814
subst 9811 9793 8587 9813 9815
subst 8590 9793 9 9810 9816
mp 9805 9807 9817
mp 36 1186 9818
intro 9819
intro 9820
gen 9821
mp 9797 9804 9822
gen 9823
gen 9824
mp 41 9792 9825
intro 9826
+ 127 18
= 9828 1
+ 5105 5
= 9830 1
+ 5073 1
+ 5196 1
+ 17 128
= 9833 9834
spec 8717 17 8718
spec 9835 1 9836
= 9830 13
spec 4650 5 4651
refl 19
law 9840
subst 9838 18 5073 9839 9841
subst 9831 9832 31 9837 9842
= 1 9830
+ 5105 1
+ 127 25
= 9845 9846
= 5130 8157
all 9848
spec 23 17 1186
spec 9849 5 9850
spec 9847 1 9851
subst 9844 19 20 9852 9841
subst 9829 19 31 9843 9853
gen 9854
gen 9855
gen 9856
mp 35 9827 9857
intro 9858
+ 17 13
+ 150 17
= 1 9861
spec 9849 1 9850
spec 8716 5 9863
refl 26
law 9865
subst 9862 26 9860 9864 9866
= 9828 128
refl 20
law 9869
subst 9868 8 13 5095 9870
subst 9829 9860 26 9867 9871
subst 9831 20 26 9872 9852
gen 9873
gen 9874
gen 9875
mp 30 9859 9876
intro 9877
+ 18 208
+ 17 8220
= 9879 9880
imp 21 9881
all 9882
+ 8 0
+ 5 5644
= 9884 9885
ind 21
+ 18 0
= 9888 1
= 18 25
= 1 4149
refl 5644
law 9892
subst 9891 5644 1 5648 9893
refl 8
law 9895
subst 9890 1 5644 9894 9896
add0 8
law 9898
subst 9889 8 9885 9897 9899
mp 9886 9887 9900
+ 5105 6
= 9902 1
s 19
s 9830
= 9905 1
s 20
s 9828
= 9908 1
+ 17 9
+ 127 8233
= 9911 128
refl 9910
law 9913
subst 9912 9 8220 8241 9914
= 1 9911
addS 17 8
law 9917
subst 9916 9910 9907 9918 9914
subst 9909 9910 9880 9915 9919
= 9905 208
refl 9904
law 9922
subst 9921 19 20 1186 9923
subst 9906 9907 9880 9920 9924
addS 18 1
law 9926
subst 9903 9904 9880 9925 9927
intro 9928
gen 9929
mp 9883 9901 9930
gen 9931
gen 9932
mp 24 9878 9933
intro 9934
+ 208 5
= 8220 9936
imp 14 9937
all 9938
= 5644 2
ind 14
= 1 5131
refl 2
law 9943
subst 9942 2 1 3095 9944
subst 9319 1 2 9945 5648
mp 9940 9941 9946
s 13
+ 6 17
= 1 9949
spec 11 1 1186
spec 10 5 9951
refl 9936
law 9953
subst 9950 9936 9948 9952 9954
= 8233 208
refl 9
law 9957
subst 9956 8 13 1186 9958
subst 8234 9948 9936 9955 9959
subst 8518 9 9936 9960 8238
intro 9961
gen 9962
mp 9939 9947 9963
gen 9964
mp 16 9935 9965
intro 9966
+ 6 208
s 8220
= 9968 9969
imp 10 9970
all 9971
+ 208 0
= 9973 5645
ind 10
+ 6 0
= 9976 1
subst 8459 1 5644 9894 8481
add0 208
law 9979
subst 9977 208 5645 9978 9980
mp 9974 9975 9981
+ 183 6
= 9983 1
s 7
s 8519
= 9986 1
s 9
s 8233
= 9989 208
refl 9988
law 9991
subst 9990 9 8220 8241 9992
= 9986 208
refl 9985
law 9995
subst 9994 7 9 1186 9996
subst 9987 9988 9969 9993 9997
addS 6 1
law 9999
subst 9984 9985 9969 9998 10000
intro 10001
gen 10002
mp 9972 9982 10003
gen 10004
mp 12 9967 10005
intro 10006
+ 0 208
= 10008 208
imp 3 10009
all 10010
+ 0 0
= 10012 0
ind 3
add0 0
law 10015
mp 10013 10014 10016
+ 0 6
= 10018 1
s 2
s 5131
= 10021 208
refl 10020
law 10023
subst 10022 2 1 1186 10024
addS 0 1
law 10026
subst 10019 10020 208 10025 10027
intro 10028
gen 10029
mp 10011 10017 10030
mp 4 10007 10031"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 13
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 9
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 11
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 13 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 9 result5
    (link Peanis.Theory.pa target part5.rest 11 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → (∃ n3 : Nat, ((n0 + n3) = n1)))))))) :=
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
