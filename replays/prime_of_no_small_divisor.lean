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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
s 5
+ 11 3
v n1
s 13
* 14 14
= 12 15
imp 16 7
all 17
imp 18 7
= 4 13
imp 20 7
all 21
imp 22 7
+ 13 3
= 24 5
imp 25 7
all 26
imp 27 7
* 13 3
v n3
= 29 30
imp 31 7
all 32
imp 33 7
imp 34 7
imp 28 35
imp 23 36
all 37
= 3 1
imp 39 7
= 3 5
imp 40 41
imp 34 42
all 43
imp 44 7
imp 10 45
imp 46 7
imp 38 47
imp 19 48
imp 10 49
all 50
all 51"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
* 0 0
+ 201 1
= 202 0
imp 203 83
all 204
imp 205 83
+ 51 1
* 51 51
= 207 208
imp 209 83
all 210
imp 211 83
imp 212 83
imp 206 213
imp 214 83
= 7 17
imp 216 83
all 217
imp 218 83
imp 185 219
all 220
all 221
imp 171 83
imp 223 189
all 224
all 225
* 5 5
s 227
+ 228 1
* 6 6
= 229 230
imp 231 83
all 232
imp 233 83
all 234
+ 227 1
= 236 227
imp 237 83
all 238
imp 239 83
imp 234 83
imp 240 241
imp 242 83
all 243
= 236 17
imp 245 83
all 246
imp 247 83
= 154 230
imp 249 83
all 250
imp 251 83
imp 252 83
imp 248 253
imp 254 83
s 106
= 236 256
imp 257 83
all 258
imp 259 83
s 256
+ 261 1
= 262 230
imp 263 83
all 264
imp 265 83
imp 266 83
imp 260 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 255 272
all 273
all 274
imp 255 83
all 276
imp 277 83
all 278
= 70 5
imp 280 83
all 281
imp 282 83
= 5 51
imp 284 83
s 51
+ 286 1
= 287 5
imp 288 83
all 289
imp 290 83
= 59 17
imp 292 83
all 293
imp 294 83
= 1 51
imp 296 83
= 1 5
imp 297 298
imp 295 299
all 300
imp 301 83
imp 291 302
imp 303 83
imp 304 83
imp 172 305
imp 285 306
imp 283 307
all 308
all 309
= 287 17
imp 311 83
all 312
imp 313 83
imp 171 305
imp 314 315
imp 283 316
all 317
all 318
s 121
+ 320 1
= 321 106
imp 322 83
all 323
imp 324 83
= 207 17
imp 326 83
all 327
imp 328 83
s 140
+ 330 1
= 331 142
imp 332 83
all 333
imp 334 83
imp 102 335
imp 329 336
imp 325 337
all 338
all 339
all 340
all 341
= 7 227
imp 343 83
all 344
imp 345 83
imp 291 346
all 347
imp 255 219
imp 314 349
all 350
all 351
all 349
imp 291 353
all 354
imp 298 83
imp 356 83
imp 297 357
imp 358 83
imp 359 83
imp 295 360
imp 361 83
imp 362 83
all 363
imp 364 83
imp 305 365
imp 291 366
all 367
= 48 5
imp 369 83
all 370
imp 371 83
imp 372 176
all 373
= 5 0
imp 375 83
imp 177 376
imp 283 377
all 378
all 379
= 207 5
imp 381 83
all 382
imp 383 83
= 25 69
imp 385 83
all 386
imp 387 83
imp 384 388
all 389
all 390
imp 177 102
imp 283 392
all 393
all 394
imp 219 83
imp 291 396
imp 397 83
imp 398 83
imp 295 399
imp 400 83
imp 401 83
all 402
imp 403 83
imp 305 404
imp 291 405
all 406
* 17 17
+ 408 1
= 409 106
imp 410 83
all 411
imp 412 83
= 236 106
imp 414 83
all 415
imp 416 83
+ 256 1
= 418 230
imp 419 83
all 420
imp 421 83
imp 422 83
imp 417 423
imp 424 83
imp 425 102
imp 413 426
all 427
all 428
all 429
all 426
imp 295 83
imp 431 432
imp 291 433
all 434
imp 435 83
imp 291 436
imp 437 83
imp 304 438
imp 438 304
imp 440 83
imp 439 441
imp 442 83
all 443
= 236 121
imp 445 83
all 446
imp 447 83
= 321 230
imp 449 83
all 450
imp 451 83
imp 452 83
imp 448 453
imp 454 83
imp 455 102
all 456
= 59 106
imp 458 83
all 459
imp 460 83
imp 461 83
imp 457 462
imp 291 463
all 464
imp 465 83
imp 314 466
imp 467 83
= 1 17
imp 297 469
imp 461 470
all 471
imp 472 83
imp 314 473
imp 474 83
imp 475 468
imp 468 475
imp 477 83
imp 476 478
hyp
spec 443 5 480
mp 477 480 480
intro 482
intro 483
mp 479 481 484
intro 485
dne 486
mp 314 480 480
= 8 106
imp 489 83
all 490
imp 491 83
= 59 121
imp 493 83
all 494
imp 495 83
imp 496 83
imp 492 497
imp 291 498
spec 499 1 480
mp 291 500 480
= 418 5
imp 502 83
all 503
imp 504 83
imp 505 83
imp 506 492
spec 225 5 480
spec 507 1 508
imp 455 83
all 510
spec 278 17 480
= 321 121
imp 513 83
all 514
imp 515 83
spec 166 106 480
* 256 256
+ 518 1
= 519 121
imp 520 83
all 521
imp 522 83
= 321 518
imp 524 83
all 525
imp 526 83
v n5
s 528
+ 529 1
* 320 320
= 530 531
imp 532 83
all 533
imp 534 83
+ 531 1
= 536 5
imp 537 83
all 538
imp 539 83
= 530 5
imp 541 83
all 542
imp 543 83
imp 540 544
imp 535 545
v n6
s 547
+ 548 1
= 549 17
imp 550 83
all 551
imp 552 83
= 549 5
imp 554 83
all 555
imp 556 83
imp 102 557
imp 553 558
all 559
* 153 153
spec 119 256 480
spec 560 561 562
spec 546 106 563
mp 527 564 480
= 519 227
imp 566 83
all 567
imp 568 83
= 536 408
imp 570 83
all 571
imp 572 83
= 409 5
imp 574 83
all 575
imp 576 83
imp 577 540
imp 573 578
* 529 529
+ 580 1
= 581 17
imp 582 83
all 583
imp 584 83
= 581 5
imp 586 83
all 587
imp 588 83
imp 102 589
imp 585 590
all 591
* 1 1
spec 119 561 480
spec 592 593 594
spec 579 106 595
= 321 17
imp 597 83
all 598
imp 599 83
= 321 5
imp 601 83
all 602
imp 603 83
= 536 69
imp 605 83
all 606
imp 607 83
imp 604 608
imp 600 609
= 530 106
imp 611 83
all 612
imp 613 83
* 529 17
+ 615 1
= 616 142
imp 617 83
all 618
imp 619 83
imp 102 620
imp 614 621
all 622
= 549 106
imp 624 83
all 625
imp 626 83
* 548 17
+ 628 1
= 629 142
imp 630 83
all 631
imp 632 83
imp 102 633
imp 627 634
all 635
all 636
spec 151 153 480
spec 637 1 638
spec 623 153 639
spec 610 1 640
= 418 17
imp 642 83
all 643
imp 644 83
imp 115 604
imp 325 646
= 530 17
imp 648 83
all 649
imp 650 83
imp 102 544
imp 651 652
all 653
spec 119 153 480
spec 654 5 655
spec 647 1 656
mp 645 657 480
= 236 528
imp 659 83
all 660
imp 661 83
= 530 230
imp 663 83
all 664
imp 665 83
imp 666 83
imp 662 667
imp 668 83
imp 669 115
spec 670 1 480
mp 455 671 480
mp 102 658 672
mp 505 641 673
mp 505 674 673
mp 569 596 675
mp 448 480 480
intro 677
intro 678
mp 454 480 679
intro 680
dne 681
mp 448 676 682
mp 523 565 683
mp 516 517 684
mp 83 480 685
intro 686
gen 687
mp 511 512 688
intro 689
dne 690
intro 691
mp 223 509 692
mp 189 501 693
mp 461 694 480
intro 695
intro 696
intro 697
gen 698
mp 465 488 699
intro 700
mp 468 487 701
intro 702
intro 703
intro 704
gen 705
gen 706
intro 707
mp 291 480 480
intro 709
intro 710
mp 303 480 711
intro 712
dne 713
mp 291 480 714
imp 425 83
all 716
spec 278 5 480
= 287 106
imp 719 83
all 720
imp 721 83
= 1 106
imp 297 723
imp 496 724
all 725
imp 726 83
imp 722 727
imp 728 83
= 154 106
imp 730 83
all 731
imp 732 83
= 70 106
imp 734 83
all 735
imp 736 83
* 106 1
= 738 5
imp 739 83
all 740
imp 741 83
imp 505 305
imp 722 743
imp 742 744
spec 318 5 480
spec 745 17 746
mp 737 747 480
mp 314 748 480
= 7 106
imp 750 83
all 751
imp 752 83
= 418 153
imp 754 83
all 755
imp 756 83
imp 171 505
imp 757 758
imp 102 604
imp 600 760
all 761
spec 119 6 480
spec 762 178 763
spec 759 17 764
= 418 6
imp 766 83
all 767
imp 768 83
imp 115 769
spec 160 5 480
spec 770 1 771
imp 455 115
spec 773 1 480
mp 425 774 480
mp 102 772 775
mp 158 765 776
= 7 121
imp 778 83
all 779
imp 780 83
imp 455 781
spec 354 17 480
mp 722 480 480
intro 784
intro 785
mp 728 480 786
intro 787
dne 788
mp 722 783 789
spec 782 1 790
mp 425 791 480
mp 753 777 792
mp 733 749 793
mp 729 794 480
mp 83 480 795
intro 796
gen 797
mp 717 718 798
intro 799
dne 800
intro 801
intro 802
intro 803
gen 804
mp 435 715 805
intro 806
intro 807
mp 439 480 808
spec 406 1 480
mp 291 810 480
mp 305 811 480
imp 669 102
all 813
imp 814 497
imp 291 815
spec 816 1 480
= 51 1
imp 818 83
imp 819 291
imp 384 820
spec 195 51 480
spec 821 1 822
= 0 1
imp 824 83
imp 825 384
imp 91 826
spec 195 0 480
spec 827 1 828
spec 91 1 480
mp 91 829 830
= 17 0
imp 832 83
spec 379 1 480
spec 378 17 834
= 64 17
spec 459 5 480
* 5 17
= 838 1
= 1 69
* 1 17
= 70 841
spec 66 5 480
spec 842 1 843
refl 59
law 845
subst 840 59 64 844 846
subst 839 59 17 480 847
mp 836 837 848
intro 849
mp 461 835 850
= 0 17
= 207 106
imp 853 83
all 854
imp 855 83
imp 384 825
spec 174 0 480
spec 857 17 858
= 207 286
imp 860 83
all 861
imp 862 83
imp 291 384
imp 863 864
imp 102 384
imp 329 866
all 867
spec 119 51 480
spec 868 286 869
spec 865 17 870
spec 96 51 480
mp 863 871 872
mp 722 873 480
mp 856 859 874
refl 17
law 876
subst 723 17 0 480 877
mp 852 875 878
intro 879
mp 833 851 880
refl 0
law 882
subst 176 0 1 480 883
mp 176 881 884
intro 885
mp 825 831 886
mp 384 823 887
= 5 17
= 17 1
imp 890 83
imp 505 891
spec 174 5 480
spec 892 17 893
mp 733 894 480
= 70 17
refl 1
law 897
subst 298 1 51 480 898
spec 53 5 480
subst 896 51 1 899 900
subst 840 59 5 901 846
subst 890 59 17 480 902
mp 889 895 903
intro 904
refl 51
law 906
subst 296 51 1 480 907
mp 296 905 908
intro 909
mp 819 888 910
mp 291 817 911
= 409 121
imp 913 83
all 914
imp 915 83
* 106 106
+ 917 1
= 918 528
imp 919 83
all 920
imp 921 83
imp 922 670
= 409 547
imp 924 83
all 925
imp 926 83
= 236 547
imp 928 83
all 929
imp 930 83
= 549 230
imp 932 83
all 933
imp 934 83
imp 935 83
imp 931 936
imp 937 83
imp 938 102
imp 927 939
all 940
spec 429 106 480
spec 941 5 942
spec 923 1 943
* 106 17
+ 945 1
= 946 121
imp 947 83
all 948
imp 949 83
= 409 945
imp 951 83
all 952
imp 953 83
* 121 106
= 918 955
imp 956 83
all 957
imp 958 83
+ 955 1
= 960 5
imp 961 83
all 962
imp 963 83
= 918 5
imp 965 83
all 966
imp 967 83
imp 964 968
imp 959 969
* 121 121
+ 971 1
= 972 17
imp 973 83
all 974
imp 975 83
= 972 5
imp 977 83
all 978
imp 979 83
imp 102 980
imp 976 981
all 982
spec 119 227 480
spec 983 69 984
spec 970 106 985
= 25 17
imp 987 83
all 988
imp 989 83
= 25 106
imp 991 83
all 992
imp 993 83
= 107 121
imp 995 83
all 996
imp 997 83
* 121 5
= 918 999
imp 1000 83
all 1001
imp 1002 83
imp 115 1003
imp 998 1004
= 122 528
imp 1006 83
all 1007
imp 1008 83
* 528 5
= 141 1010
imp 1011 83
all 1012
imp 1013 83
imp 102 1014
imp 1009 1015
all 1016
+ 528 1
= 1018 106
imp 1019 83
all 1020
imp 1021 83
* 528 17
+ 1023 1
= 1024 142
imp 1025 83
all 1026
imp 1027 83
imp 102 1028
imp 1022 1029
all 1030
all 1031
spec 151 5 480
spec 1032 17 1033
spec 1017 5 1034
spec 1005 5 1035
imp 111 83
= 122 5
imp 1038 83
all 1039
imp 1040 83
imp 1041 83
= 8 121
imp 1043 83
all 1044
imp 1045 83
imp 1042 1046
spec 191 17 480
spec 1047 5 1048
mp 1037 1049 480
mp 994 1036 1050
spec 86 5 480
mp 990 1051 1052
mp 954 986 1053
= 69 106
= 945 1
imp 1056 964
spec 104 69 480
spec 1057 106 1058
mp 1055 1059 480
mp 950 1054 1060
mp 916 944 1061
mp 455 1062 480
intro 1063
gen 1064
mp 457 912 1065
mp 461 1066 850
mp 83 480 1067
intro 1068
all 773
spec 816 5 480
mp 314 1071 480
= 918 121
imp 1073 83
all 1074
imp 1075 83
= 972 528
imp 1077 83
all 1078
imp 1079 83
imp 669 1041
imp 1080 1081
spec 941 17 942
spec 1082 1 1083
= 918 945
imp 1085 83
all 1086
imp 1087 83
= 972 955
imp 1089 83
all 1090
imp 1091 83
imp 964 980
imp 1092 1093
* 528 528
+ 1095 1
= 1096 17
imp 1097 83
all 1098
imp 1099 83
= 1096 5
imp 1101 83
all 1102
imp 1103 83
imp 102 1104
imp 1100 1105
all 1106
spec 119 408 480
spec 1107 69 1108
spec 1094 106 1109
= 107 106
imp 1111 83
all 1112
imp 1113 83
= 122 121
imp 1115 83
all 1116
imp 1117 83
= 972 999
imp 1119 83
all 1120
imp 1121 83
imp 1041 1122
imp 1118 1123
= 1018 528
imp 1125 83
all 1126
imp 1127 83
= 1024 1010
imp 1129 83
all 1130
imp 1131 83
imp 102 1132
imp 1128 1133
all 1134
+ 547 1
= 1136 106
imp 1137 83
all 1138
imp 1139 83
* 547 17
+ 1141 1
= 1142 142
imp 1143 83
all 1144
imp 1145 83
imp 102 1146
imp 1140 1147
all 1148
all 1149
spec 151 17 480
spec 1150 17 1151
spec 1135 17 1152
spec 1124 5 1153
spec 86 17 480
mp 1114 1154 1155
mp 111 1156 480
mp 1088 1110 1157
mp 950 1158 1060
mp 1076 1084 1159
mp 455 1160 480
intro 1161
gen 1162
mp 1070 1072 1163
mp 737 1164 480
mp 83 480 1165
intro 1166
mp 185 1069 1167
intro 1168
dne 1169
mp 83 480 1170
intro 1171
gen 1172
mp 294 480 1173
intro 1174
dne 1175
intro 1176
mp 219 480 480
intro 1178
intro 1179
mp 397 480 1180
intro 1181
dne 1182
mp 219 1177 1183
intro 1184
mp 397 480 711
intro 1186
dne 1187
mp 291 1185 1188
intro 1189
mp 398 480 480
intro 1191
intro 1192
mp 400 480 1193
intro 1194
dne 1195
mp 398 1190 1196
intro 1197
mp 295 480 480
intro 1199
intro 1200
mp 400 480 1201
intro 1202
dne 1203
mp 295 1198 1204
intro 1205
mp 401 1206 480
mp 83 480 1207
intro 1208
gen 1209
mp 403 812 1210
intro 1211
dne 1212
intro 1213
dne 1214
intro 1215
mp 435 480 480
intro 1217
intro 1218
mp 437 480 1219
intro 1220
dne 1221
mp 435 1216 1222
intro 1223
mp 437 480 711
intro 1225
dne 1226
mp 291 1224 1227
intro 1228
mp 438 1229 480
intro 1230
mp 440 809 1231
intro 1232
gen 1233
mp 444 708 1234
intro 1235
spec 225 1 480
spec 224 5 1237
= 418 106
imp 1239 83
all 1240
imp 1241 83
spec 166 17 480
+ 230 1
= 1244 106
imp 1245 83
all 1246
imp 1247 83
= 321 561
imp 1249 83
all 1250
imp 1251 83
+ 561 1
= 1253 5
imp 1254 83
all 1255
imp 1256 83
imp 1257 604
imp 1252 1258
* 178 178
spec 654 1260 655
spec 1259 17 1261
mp 422 480 480
intro 1263
intro 1264
mp 424 480 1265
intro 1266
dne 1267
mp 422 1262 1268
= 1244 408
imp 1270 83
all 1271
imp 1272 83
= 1253 917
imp 1274 83
all 1275
imp 1276 83
imp 968 1257
imp 1277 1278
= 519 17
imp 1280 83
all 1281
imp 1282 83
= 519 5
imp 1284 83
all 1285
imp 1286 83
imp 102 1287
imp 1283 1288
all 1289
spec 119 1260 480
spec 1290 227 1291
spec 1279 17 1292
= 1253 142
imp 1294 83
all 1295
imp 1296 83
imp 171 1297
imp 733 1298
= 418 121
imp 1300 83
all 1301
imp 1302 83
* 256 17
+ 1304 1
= 1305 999
imp 1306 83
all 1307
imp 1308 83
imp 102 1309
imp 1303 1310
all 1311
* 320 17
+ 1313 1
= 1314 142
imp 1315 83
all 1316
imp 1317 83
imp 102 1318
imp 325 1319
all 1320
all 1321
spec 151 178 480
spec 1322 5 1323
spec 1312 178 1324
spec 1299 5 1325
mp 219 1326 480
mp 219 1327 480
mp 1273 1293 1328
mp 413 1329 480
mp 1248 1269 1330
mp 1242 1243 1331
intro 1332
mp 396 1238 1333
intro 1334
intro 1335
gen 1336
gen 1337
gen 1338
mp 430 1236 1339
intro 1340
spec 367 1 480
mp 291 1342 480
mp 305 1343 480
imp 753 83
imp 291 1345
imp 1346 83
imp 1347 83
imp 461 1348
imp 1349 83
imp 1350 83
all 1351
imp 1352 83
spec 1351 1 480
spec 378 5 834
mp 295 1355 480
= 0 5
spec 857 5 858
spec 865 5 870
mp 863 1359 872
mp 314 1360 480
mp 329 1358 1361
refl 5
law 1363
subst 469 5 0 480 1364
mp 1357 1362 1365
intro 1366
mp 376 1356 1367
mp 176 1368 884
intro 1369
mp 825 831 1370
mp 384 823 1371
mp 296 480 908
intro 1373
mp 819 1372 1374
mp 291 480 1375
spec 195 1 480
spec 194 5 1377
spec 394 1 480
spec 393 5 1379
mp 295 1380 480
mp 376 1381 1367
mp 189 1378 1382
mp 356 1383 480
mp 219 1376 1384
intro 1385
mp 398 1199 1386
intro 1387
mp 401 1354 1388
intro 1389
intro 1390
mp 356 480 480
intro 1392
intro 1393
mp 358 480 1394
intro 1395
dne 1396
mp 356 1391 1397
intro 1398
mp 297 480 480
intro 1400
intro 1401
mp 358 480 1402
intro 1403
dne 1404
mp 297 1399 1405
intro 1406
mp 359 480 480
intro 1408
intro 1409
mp 361 480 1410
intro 1411
dne 1412
mp 359 1407 1413
intro 1414
mp 361 480 1201
intro 1416
dne 1417
mp 295 1415 1418
intro 1419
mp 362 1420 480
mp 1353 480 1421
intro 1422
gen 1423
mp 364 1344 1424
intro 1425
dne 1426
intro 1427
intro 1428
gen 1429
mp 407 1341 1430
intro 1431
+ 142 1
= 1433 17
imp 1434 83
all 1435
imp 1436 83
= 107 142
imp 1438 83
all 1439
imp 1440 83
= 122 140
imp 1442 83
all 1443
imp 1444 83
= 141 5
imp 1446 83
all 1447
imp 1448 83
imp 1449 1041
imp 1445 1450
= 1018 17
imp 1452 83
all 1453
imp 1454 83
= 1018 5
imp 1456 83
all 1457
imp 1458 83
imp 102 1459
imp 1455 1460
all 1461
spec 119 17 480
spec 1462 70 1463
spec 1451 5 1464
= 122 999
imp 1466 83
all 1467
imp 1468 83
imp 384 1469
spec 390 17 480
spec 1470 1 1471
mp 176 480 884
intro 1473
mp 825 831 1474
mp 384 1472 1475
mp 1441 1465 1476
= 142 1
imp 1478 1449
spec 104 70 480
spec 1479 5 1480
mp 280 1481 480
mp 1437 1477 1482
intro 1483
* 17 0
mul0 17
law 1486
= 142 738
refl 70
law 1489
subst 1488 1 0 480 1490
subst 1478 1485 0 1487 1491
= 1 142
subst 1493 70 5 480 1490
subst 890 70 0 1492 1494
mp 375 480 1495
intro 1496
mp 177 1484 1497
mp 111 480 1498
intro 1499
gen 1500
mp 282 480 1501
intro 1502
dne 1503
intro 1504
intro 1505
gen 1506
gen 1507
mp 395 1432 1508
intro 1509
* 17 51
+ 1511 1
= 1512 69
imp 1513 83
all 1514
imp 1515 83
= 25 1511
imp 1517 83
all 1518
imp 1519 83
* 106 51
= 107 1521
imp 1522 83
all 1523
imp 1524 83
+ 1521 1
= 1526 5
imp 1527 83
all 1528
imp 1529 83
imp 1530 115
imp 1525 1531
= 122 17
imp 1533 83
all 1534
imp 1535 83
imp 102 1041
imp 1536 1537
all 1538
* 5 51
spec 119 5 480
spec 1539 1540 1541
spec 1532 59 1542
= 5 1540
imp 890 115
spec 104 5 480
spec 1545 1540 1546
= 1 1511
refl 1540
law 1549
subst 1548 1540 5 900 1550
mp 1544 1547 1551
mp 1520 1543 1552
= 1526 142
imp 1554 83
all 1555
imp 1556 83
imp 384 1557
imp 1114 1558
= 141 999
imp 1560 83
all 1561
imp 1562 83
imp 102 1563
imp 1118 1564
all 1565
spec 1032 5 1033
spec 1566 51 1567
spec 1559 1 1568
mp 990 1569 1052
mp 384 1570 480
mp 1516 1553 1571
intro 1572
gen 1573
gen 1574
mp 391 1510 1575
intro 1576
spec 373 1 480
subst 295 5 0 480 480
mp 372 1578 1579
mp 176 480 1580
intro 1581
intro 1582
intro 1583
gen 1584
gen 1585
mp 380 1577 1586
intro 1587
spec 49 1 480
* 0 5
= 1 1590
refl 48
law 1592
subst 1591 48 5 480 1593
subst 890 48 0 1589 1594
mp 375 480 1595
intro 1596
gen 1597
mp 371 480 1598
intro 1599
dne 1600
intro 1601
gen 1602
mp 374 1588 1603
intro 1604
imp 469 83
imp 1606 83
imp 297 1607
imp 1608 83
imp 1609 83
imp 461 1610
imp 1611 83
imp 1612 83
all 1613
imp 1614 83
spec 1613 1 480
mp 356 1400 480
intro 1617
mp 359 1199 1618
intro 1619
mp 362 1616 1620
intro 1621
mp 1615 480 1622
intro 1623
dne 1624
intro 1625
intro 1626
gen 1627
mp 301 709 1628
intro 1629
mp 304 480 1630
intro 1631
dne 1632
intro 1633
intro 1634
gen 1635
mp 368 1605 1636
intro 1637
imp 425 753
imp 722 1639
spec 351 5 480
spec 1640 1 1641
mp 314 1642 480
mp 255 1643 480
intro 1644
gen 1645
intro 1646
gen 1647
mp 355 1638 1648
intro 1649
imp 115 83
imp 1651 753
spec 221 5 480
spec 1652 1 1653
= 154 17
imp 1655 83
all 1656
imp 1657 83
spec 166 5 480
= 409 17
imp 1660 83
all 1661
imp 1662 83
= 154 408
imp 1664 83
all 1665
imp 1666 83
= 418 917
imp 1668 83
all 1669
imp 1670 83
imp 968 505
imp 1671 1672
spec 762 227 763
spec 1673 5 1674
spec 347 5 480
mp 314 1676 480
mp 1667 1675 1677
= 409 227
imp 1679 83
all 1680
imp 1681 83
= 918 408
imp 1683 83
all 1684
imp 1685 83
imp 577 968
imp 1686 1687
spec 983 593 984
spec 1688 5 1689
= 918 69
imp 1691 83
all 1692
imp 1693 83
imp 115 1694
imp 111 1695
spec 1032 1 1033
spec 149 5 1697
spec 1696 1 1698
mp 102 1699 480
mp 102 1700 480
mp 1682 1690 1701
mp 248 480 480
intro 1703
intro 1704
mp 254 480 1705
intro 1706
dne 1707
mp 248 1702 1708
mp 1663 1678 1709
mp 1658 1659 1710
intro 1711
mp 185 1654 1712
intro 1713
intro 1714
gen 1715
gen 1716
mp 352 1650 1717
intro 1718
* 51 5
s 1720
+ 1721 1
= 1722 227
imp 1723 83
all 1724
imp 1725 83
= 7 1721
imp 1727 83
all 1728
imp 1729 83
* 51 17
s 1731
= 154 1732
imp 1733 83
all 1734
imp 1735 83
+ 1732 1
= 1737 5
imp 1738 83
all 1739
imp 1740 83
imp 1741 171
imp 1736 1742
imp 102 505
imp 645 1744
all 1745
s 55
spec 119 178 480
spec 1746 1747 1748
spec 1743 593 1749
= 178 1747
= 6 1
imp 1752 171
spec 104 178 480
spec 1753 1747 1754
= 1 1721
= 1721 1
+ 1 51
spec 15 1 480
spec 14 51 1759
+ 5 51
= 1 1761
= 1761 1
+ 1 0
s 1764
+ 5 0
s 1766
= 1767 178
add0 1
law 1769
refl 1765
law 1771
subst 1768 1764 1 1770 1772
addS 1 0
law 1774
subst 1763 1765 178 1773 1775
refl 1758
law 1777
subst 1762 1758 178 1776 1778
= 1721 178
spec 56 1 480
refl 1747
law 1782
subst 1780 55 1 1781 1783
subst 1757 178 1758 1779 1784
subst 1757 1758 207 1760 1785
subst 1756 1747 207 1786 1783
subst 1752 1758 207 1760 1779
subst 1752 207 1747 1787 1788
mp 1751 1755 1789
mp 1730 1750 1790
= 1737 408
imp 1792 83
all 1793
imp 1794 83
imp 577 1741
imp 1795 1796
* 51 106
s 1798
+ 1799 1
= 1800 17
imp 1801 83
all 1802
imp 1803 83
= 1800 5
imp 1805 83
all 1806
imp 1807 83
imp 102 1808
imp 1804 1809
all 1810
spec 119 1747 480
spec 1811 593 1812
spec 1797 593 1813
= 1737 69
imp 1815 83
all 1816
imp 1817 83
imp 102 1818
imp 329 1819
imp 314 1820
= 1737 142
imp 1822 83
all 1823
imp 1824 83
imp 102 1825
imp 329 1826
imp 722 1827
all 1828
all 1829
spec 341 51 480
spec 1830 1 1831
spec 1829 1 1832
spec 1821 1 1833
mp 291 1834 480
spec 865 1 870
mp 863 1836 872
mp 291 1837 480
mp 384 1835 1838
spec 86 1 480
mp 86 1839 1840
mp 1726 1814 1841
= 593 593
= 227 1
imp 1844 577
spec 104 593 480
spec 1845 593 1846
refl 593
law 1848
mp 1843 1847 1849
mp 240 1842 1850
mp 1726 1791 1851
intro 1852
gen 1853
mp 348 1719 1854
intro 1855
= 331 1313
imp 1857 83
all 1858
imp 1859 83
* 528 106
s 1861
+ 1862 1
* 529 106
= 1863 1864
imp 1865 83
all 1866
imp 1867 83
+ 1864 1
= 1869 5
imp 1870 83
all 1871
imp 1872 83
= 1863 5
imp 1874 83
all 1875
imp 1876 83
imp 1873 1877
imp 1868 1878
* 547 121
s 1880
+ 1881 1
= 1882 17
imp 1883 83
all 1884
imp 1885 83
= 1882 5
imp 1887 83
all 1888
imp 1889 83
imp 102 1890
imp 1886 1891
all 1892
* 256 5
s 142
spec 119 1895 480
spec 1893 1894 1896
spec 1879 70 1897
+ 140 51
+ 1899 1
= 1900 1313
imp 1901 83
all 1902
imp 1903 83
= 331 1899
imp 1905 83
all 1906
imp 1907 83
+ 1861 51
= 1863 1909
imp 1910 83
all 1911
imp 1912 83
+ 1909 1
= 1914 5
imp 1915 83
all 1916
imp 1917 83
imp 1918 1877
imp 1913 1919
+ 142 51
spec 1893 1921 1896
spec 1920 1894 1922
= 1895 1921
= 330 1
imp 1925 1877
spec 104 1895 480
spec 1926 1921 1927
* 5 106
+ 51 1929
= 1 1899
= 1899 1
+ 1929 51
* 17 121
+ 1934 1
+ 1 1934
= 1935 1936
spec 15 1929 480
spec 1937 51 1938
= 1899 1758
* 121 1
* 1 121
= 1941 1942
spec 66 106 480
spec 1943 5 1944
refl 1921
law 1946
subst 1940 142 1929 1945 1947
subst 1932 1933 1930 1939 1948
subst 1931 1921 1930 1949 1947
s 1929
+ 1934 51
= 1 1952
= 1952 1
+ 1929 0
s 1955
+ 1934 0
s 1957
= 1958 178
add0 1929
law 1960
refl 1956
law 1962
subst 1959 1955 1929 1961 1963
addS 1929 0
law 1965
subst 1954 1956 1951 1964 1966
refl 1933
law 1968
subst 1953 1933 1951 1967 1969
= 330 178
refl 1895
law 1972
subst 1971 142 1929 1945 1973
subst 1925 1951 1933 1970 1974
subst 1925 1933 1930 1939 1975
subst 1925 1930 1921 1950 1976
mp 1924 1928 1977
mp 1908 1923 1978
+ 140 17
+ 1980 1
= 1981 1313
imp 1982 83
all 1983
imp 1984 83
= 1900 1980
imp 1986 83
all 1987
imp 1988 83
+ 1861 106
= 1914 1990
imp 1991 83
all 1992
imp 1993 83
+ 1990 1
= 1995 5
imp 1996 83
all 1997
imp 1998 83
imp 1999 1918
imp 1994 2000
+ 1880 51
+ 2002 1
= 2003 17
imp 2004 83
all 2005
imp 2006 83
= 2003 5
imp 2008 83
all 2009
imp 2010 83
imp 102 2011
imp 2007 2012
all 2013
+ 142 5
spec 119 1921 480
spec 2014 2015 2016
spec 2001 1894 2017
= 141 140
imp 2019 83
all 2020
imp 2021 83
+ 1861 1
= 2023 1861
imp 2024 83
all 2025
imp 2026 83
+ 1861 5
= 1914 2028
imp 2029 83
all 2030
imp 2031 83
imp 384 2032
imp 2027 2033
+ 1880 1
= 2035 1880
imp 2036 83
all 2037
imp 2038 83
+ 1880 17
+ 2040 1
+ 1880 5
= 2041 2042
imp 2043 83
all 2044
imp 2045 83
imp 102 2046
imp 2039 2047
all 2048
v n7
* 2050 528
+ 2051 1
= 2052 106
imp 2053 83
all 2054
imp 2055 83
+ 2051 17
+ 2057 1
= 2058 129
imp 2059 83
all 2060
imp 2061 83
imp 102 2062
imp 2056 2063
all 2064
all 2065
spec 138 142 480
spec 2066 142 2067
spec 2049 51 2068
spec 2034 5 2069
spec 86 142 480
mp 2022 2070 2071
mp 329 2072 480
mp 1989 2018 2073
= 2015 1894
= 1980 1
imp 2076 1999
spec 104 2015 480
spec 2077 1894 2078
+ 5 1929
= 1 1313
= 1313 1
+ 51 106
* 2083 5
+ 51 121
* 2085 17
= 2086 1
+ 1720 142
+ 1731 140
= 2089 1
+ 5 142
+ 17 140
= 2092 25
refl 2091
law 2094
subst 2093 142 1929 1945 2095
+ 1 140
= 2089 2097
spec 56 5 480
refl 2088
law 2100
subst 2098 1720 5 2099 2101
subst 2090 2091 2080 2096 2102
* 2085 1
+ 55 1941
= 2104 2105
+ 51 5
* 2107 1
+ 55 59
= 2108 2109
all 2110
spec 80 51 480
spec 2111 106 2112
spec 2106 5 2113
subst 2087 2088 2080 2103 2114
= 1313 841
= 320 1
+ 106 51
+ 1 121
= 122 2119
spec 15 106 480
spec 2120 51 2121
+ 121 51
= 1 2123
= 2123 1
+ 106 0
s 2126
+ 121 0
s 2128
= 2129 178
add0 106
law 2131
refl 2127
law 2133
subst 2130 2126 106 2132 2134
addS 106 0
law 2136
subst 2125 2127 256 2135 2137
refl 2118
law 2139
subst 2124 2118 256 2138 2140
subst 2117 2118 2083 2122 2141
refl 1894
law 2143
subst 2116 256 2083 2142 2144
subst 2082 2084 2080 2115 2145
subst 2081 1894 2080 2146 2144
+ 1929 5
spec 1937 5 1938
= 1980 42
refl 2015
law 2151
subst 2150 142 1929 1945 2152
subst 2076 2148 2080 2149 2153
subst 2076 2080 1894 2147 2154
mp 2075 2079 2155
mp 1985 2074 2156
mp 1904 1979 2157
mp 1860 1898 2158
= 530 121
imp 2160 83
all 2161
imp 2162 83
= 1869 999
imp 2164 83
all 2165
imp 2166 83
imp 115 2167
imp 2163 2168
= 549 528
imp 2170 83
all 2171
imp 2172 83
= 629 1010
imp 2174 83
all 2175
imp 2176 83
imp 102 2177
imp 2173 2178
all 2179
s 2050
+ 2181 1
= 2182 106
imp 2183 83
all 2184
imp 2185 83
* 2181 17
+ 2187 1
= 2188 142
imp 2189 83
all 2190
imp 2191 83
imp 102 2192
imp 2186 2193
all 2194
all 2195
spec 151 256 480
spec 2196 17 2197
spec 2180 5 2198
spec 2169 1 2199
mp 325 2200 480
mp 102 2201 480
mp 1318 2159 2202
intro 2203
intro 2204
intro 2205
gen 2206
gen 2207
gen 2208
gen 2209
mp 342 1856 2210
intro 2211
= 17 51
imp 2213 83
imp 891 305
imp 2214 2215
imp 742 2216
spec 309 5 480
spec 2217 1 2218
mp 283 2219 480
= 51 5
imp 291 819
spec 174 51 480
spec 2222 5 2223
mp 314 2224 480
subst 469 5 51 480 1364
mp 2221 2225 2226
intro 2227
mp 285 2220 2228
spec 892 1 893
mp 171 2230 480
mp 172 2229 2231
intro 2232
intro 2233
intro 2234
gen 2235
gen 2236
mp 319 2212 2237
intro 2238
mp 301 480 480
intro 2240
intro 2241
mp 303 480 2242
intro 2243
dne 2244
spec 300 5 2245
mp 283 2246 480
mp 285 2247 480
mp 98 480 2248
intro 2249
intro 2250
intro 2251
intro 2252
gen 2253
gen 2254
mp 310 2239 2255
intro 2256
= 236 153
imp 2258 83
all 2259
imp 2260 83
s 153
+ 2262 1
= 2263 230
imp 2264 83
all 2265
imp 2266 83
imp 2267 83
imp 2261 2268
imp 2269 83
imp 2270 83
all 2271
imp 2272 83
imp 278 2273
all 2274
= 236 0
imp 2276 83
all 2277
imp 2278 83
= 207 230
imp 2280 83
all 2281
imp 2282 83
imp 2283 83
imp 2279 2284
imp 2285 83
imp 2286 83
all 2287
imp 2288 83
ind 278
spec 2287 0 480
mp 215 2291 480
intro 2292
mp 2289 2290 2293
= 236 320
imp 2295 83
all 2296
imp 2297 83
s 320
+ 2299 1
= 2300 230
imp 2301 83
all 2302
imp 2303 83
imp 2304 83
imp 2298 2305
imp 2306 83
imp 2307 83
all 2308
imp 2309 83
imp 425 2310
spec 274 5 480
spec 2311 1 2312
mp 255 2313 480
mp 272 480 2314
intro 2315
gen 2316
mp 277 480 2317
intro 2318
dne 2319
intro 2320
gen 2321
mp 2275 2294 2322
mp 279 2257 2323
intro 2324
= 1244 153
imp 2326 83
all 2327
imp 2328 83
s 6
* 2330 2330
= 2263 2331
imp 2332 83
all 2333
imp 2334 83
imp 2335 83
imp 2329 2336
imp 2337 83
spec 270 178 480
* 2262 2262
= 7 2340
imp 2341 83
all 2342
imp 2343 83
imp 2344 83
imp 1257 2345
imp 2346 83
= 8 561
imp 2348 83
all 2349
imp 2350 83
= 230 1
imp 2351 2352
imp 1257 2353
spec 199 1260 480
spec 2354 6 2355
= 262 5
imp 2357 83
all 2358
imp 2359 83
imp 2360 83
= 8 256
imp 2362 83
all 2363
imp 2364 83
imp 2361 2365
spec 225 6 480
spec 2366 1260 2367
mp 2268 2368 480
mp 2329 2356 2369
mp 252 480 480
intro 2371
intro 2372
mp 254 480 2373
intro 2374
dne 2375
mp 252 2370 2376
spec 243 178 480
subst 2347 1260 6 2377 2378
mp 2338 2339 2379
intro 2380
mp 272 480 2381
intro 2382
spec 270 1 480
= 25 153
imp 2385 83
all 2386
imp 2387 83
imp 115 577
imp 413 2389
= 918 17
imp 2391 83
all 2392
imp 2393 83
imp 102 968
imp 2394 2395
all 2396
spec 119 593 480
spec 2397 5 2398
spec 2390 6 2399
mp 248 2400 1708
spec 96 5 480
mp 2388 2401 2402
mp 2261 480 2403
mp 2267 2404 480
intro 2405
mp 2270 2384 2406
intro 2407
mp 272 480 2408
intro 2409
mp 2268 2383 2410
intro 2411
dne 2412
intro 2413
gen 2414
gen 2415
mp 275 2325 2416
intro 2417
spec 86 593 480
mp 240 480 2419
spec 234 1 480
mp 234 2420 2421
intro 2422
gen 2423
mp 244 2418 2424
intro 2425
s 593
+ 1 1
+ 2427 2428
= 2429 1260
spec 232 2428 480
+ 5 5
+ 228 2432
= 2433 1
+ 1 593
+ 1 2435
+ 51 2436
= 1 230
* 207 207
* 2107 2107
= 2440 1
+ 207 2435
+ 2107 1
+ 51 8
= 2443 2444
all 2445
spec 23 51 480
spec 2446 1 2447
spec 2445 2435 2448
* 51 207
* 1 207
+ 2450 2451
* 51 2107
* 5 2107
+ 2453 2454
= 2455 1
+ 207 2451
+ 2107 2454
= 2458 2443
= 2454 1
+ 52 593
+ 1540 227
+ 1 227
= 2462 2463
spec 53 1 480
refl 2461
law 2466
subst 2464 52 1 2465 2467
* 5 207
+ 1540 59
= 2469 2470
spec 74 1 480
spec 73 51 2472
spec 2471 1 2473
subst 2460 2461 2435 2468 2474
refl 2457
law 2476
subst 2459 2451 2435 2475 2477
+ 1 2454
= 2455 2479
= 2453 1
+ 208 55
+ 208 1720
= 2483 1
+ 51 55
+ 51 1720
= 2486 207
refl 2485
law 2488
subst 2487 55 1 1781 2489
+ 1 1720
= 2483 2491
spec 56 51 480
refl 2482
law 2494
subst 2492 208 51 2493 2495
subst 2484 2485 207 2490 2496
= 2450 2482
* 51 8
+ 1720 55
= 2499 2500
all 2501
spec 74 51 480
spec 2502 51 2503
spec 2498 1 2504
subst 2481 2482 207 2497 2505
refl 2452
law 2507
subst 2480 2450 207 2506 2508
subst 2456 2457 2442 2478 2509
spec 2111 1 2112
spec 2110 207 2511
subst 2441 2452 2442 2510 2512
subst 2441 2442 2437 2449 2513
* 207 178
* 2107 6
= 2516 2108
refl 2515
law 2518
subst 2517 178 207 1788 2519
* 1 6
= 230 2521
refl 1260
law 2523
subst 2522 178 207 1788 2524
subst 2352 2515 2439 2520 2525
subst 2352 2439 2437 2514 2526
subst 2438 1260 2437 2527 2524
+ 51 593
+ 2529 2428
+ 51 227
+ 2531 2432
= 2532 1
+ 593 2428
+ 51 2534
+ 227 2432
+ 51 2536
= 2537 207
= 2536 1
+ 593 1
+ 1 2540
+ 227 5
+ 5 2542
= 2543 8
= 236 2463
spec 15 593 480
spec 2545 1 2546
refl 2541
law 2548
subst 2544 2540 2435 2547 2549
+ 227 8
+ 5 236
= 2551 2552
+ 408 8
+ 5 409
= 2554 2555
all 2556
spec 34 593 480
spec 2557 1 2558
spec 2553 1 2559
subst 2539 2541 2436 2550 2560
refl 2535
law 2562
subst 2538 2534 2436 2561 2563
+ 2531 1
+ 51 236
= 2565 2566
spec 2446 593 2447
spec 2567 2428 2568
subst 2533 2535 2437 2564 2569
+ 1 2432
= 2433 2571
= 228 1
+ 593 51
spec 2545 51 2546
+ 227 51
= 1 2576
= 2576 1
+ 593 0
s 2579
+ 227 0
s 2581
= 2582 178
add0 593
law 2584
refl 2580
law 2586
subst 2583 2579 593 2585 2587
addS 593 0
law 2589
subst 2578 2580 2427 2588 2590
refl 2574
law 2592
subst 2577 2574 2427 2591 2593
subst 2573 2574 2529 2575 2594
refl 2429
law 2596
subst 2572 2427 2529 2595 2597
subst 2434 2530 2437 2570 2598
subst 2434 2437 1260 2528 2599
mp 2430 2431 2600
intro 2601
gen 2602
mp 235 2426 2603
intro 2604
imp 189 83
spec 221 1 480
spec 220 5 2607
mp 2606 2608 480
mp 171 480 2609
intro 2610
dne 2611
intro 2612
gen 2613
gen 2614
mp 226 2605 2615
intro 2616
imp 1651 492
spec 191 5 480
spec 2618 1 2619
mp 185 2620 480
mp 189 1378 2621
spec 1545 1 1546
subst 298 1 5 480 898
mp 98 2623 2624
mp 102 480 2625
intro 2626
mp 356 2622 2627
intro 2628
gen 2629
gen 2630
mp 222 2617 2631
intro 2632
+ 201 0
= 2634 0
spec 204 0 480
= 2634 1
+ 0 0
add0 0
law 2639
= 2634 1764
mul0 0
law 2642
refl 2634
law 2644
subst 2641 201 0 2643 2645
subst 2637 2638 0 2640 2646
mp 2635 2636 2647
intro 2648
mp 206 480 2649
+ 51 0
= 2651 208
spec 210 0 480
= 2651 1
= 1 208
refl 208
law 2656
subst 2655 208 51 2493 2657
add0 51
law 2659
subst 2654 51 208 2658 2660
mp 2652 2653 2661
intro 2662
mp 212 2650 2663
intro 2664
mp 215 2633 2665
intro 2666
spec 762 1 763
spec 1745 5 2668
imp 891 505
imp 115 2670
spec 195 5 480
spec 2671 1 2672
mp 102 2673 480
mp 172 2674 480
mp 171 2669 2675
mp 189 2676 480
mp 1658 1659 2677
intro 2678
dne 2679
intro 2680
intro 2681
gen 2682
gen 2683
mp 200 2667 2684
intro 2685
spec 183 1 480
mp 177 2687 480
spec 323 1 480
+ 320 5
= 2690 1
= 1 127
refl 129
law 2693
subst 2692 129 17 480 2694
subst 723 17 129 2695 877
= 2690 122
subst 469 5 178 480 1364
+ 1 106
+ 51 2699
+ 106 178
+ 121 6
= 1 2702
= 2702 1
+ 106 207
+ 121 2107
= 2706 1
+ 51 107
+ 121 5
+ 51 2709
= 2710 207
spec 2120 1 2121
refl 2708
law 2713
subst 2711 107 2699 2712 2714
+ 121 207
+ 51 122
= 2716 2717
+ 528 8
+ 5 1018
= 2719 2720
all 2721
spec 34 106 480
spec 2722 51 2723
spec 2718 1 2724
subst 2707 2708 2700 2715 2725
= 2702 122
refl 2701
law 2728
subst 2727 178 207 1788 2729
subst 2704 2705 2700 2726 2730
subst 2703 2701 2700 2731 2729
+ 2083 1
+ 2085 5
= 2734 1
+ 2085 1
= 2736 2717
spec 2446 106 2447
spec 2737 1 2738
subst 2735 2708 2700 2715 2739
= 2690 13
refl 418
law 2742
subst 2741 256 2083 2142 2743
subst 2691 2733 2700 2740 2744
subst 2691 2700 2701 2732 2745
subst 2697 178 5 2698 2746
subst 2691 129 17 2696 2747
mp 642 2689 2748
intro 2749
mp 325 480 2750
intro 2751
gen 2752
mp 181 2688 2753
intro 2754
dne 2755
mp 645 480 2756
intro 2757
= 106 1
= 106 107
subst 298 1 0 480 898
= 1 2126
+ 17 0
add0 17
law 2764
refl 2763
law 2766
subst 2762 2763 17 2765 2767
subst 2760 0 1 2761 2768
subst 2759 25 5 480 2769
mp 37 480 2770
intro 2771
dne 2772
mp 645 480 2773
intro 2774
mp 177 2758 2775
intro 2776
dne 2777
mp 645 480 2778
intro 2779
gen 2780
mp 101 480 2781
intro 2782
dne 2783
intro 2784
intro 2785
gen 2786
gen 2787
mp 196 2686 2788
intro 2789
= 8 153
imp 2791 83
all 2792
imp 2793 83
imp 223 2794
all 2795
imp 191 2796
all 2797
imp 91 83
= 8 0
imp 2800 83
all 2801
imp 2802 83
imp 2799 2803
all 2804
ind 191
mp 91 480 830
intro 2807
dne 2808
intro 2809
gen 2810
mp 2805 2806 2811
= 25 256
imp 2813 83
all 2814
imp 2815 83
= 8 320
imp 2817 83
all 2818
imp 2819 83
spec 160 1 480
spec 159 17 2821
spec 1047 1 480
= 321 6
imp 2824 83
all 2825
imp 2826 83
imp 1041 2827
spec 160 17 480
spec 2828 1 2829
mp 115 2830 480
subst 604 178 5 2698 2831
mp 645 480 2832
intro 2833
mp 1651 2823 2834
mp 492 2822 2835
subst 2820 178 5 2698 2836
mp 2816 480 2837
intro 2838
gen 2839
mp 181 2688 2840
intro 2841
dne 2842
mp 2794 480 2843
intro 2844
spec 91 6 480
subst 2365 0 1 2761 2846
mp 2794 480 2847
intro 2848
mp 177 2845 2849
intro 2850
dne 2851
intro 2852
gen 2853
intro 2854
gen 2855
mp 2798 2812 2856
mp 192 2790 2857
intro 2858
= 178 0
imp 2860 83
= 6 178
imp 2862 83
all 2863
imp 2864 83
imp 2861 2865
imp 183 2866
all 2867
= 0 0
imp 2869 83
= 0 178
imp 2871 83
all 2872
imp 2873 83
imp 2870 2874
ind 183
mp 2869 480 883
intro 2877
dne 2878
intro 2879
mp 2875 2876 2880
= 178 178
spec 2863 1 480
refl 178
law 2884
mp 2882 2883 2885
intro 2886
intro 2887
intro 2888
gen 2889
mp 2868 2881 2890
mp 184 2859 2891
intro 2892
mp 171 2669 480
spec 104 1 480
spec 103 5 2895
subst 469 5 1 480 1364
mp 298 2896 2897
mp 189 2894 2898
mp 1658 1659 2899
intro 2900
intro 2901
gen 2902
gen 2903
mp 175 2893 2904
intro 2905
nz 1
law 2907
+ 5 178
= 2909 1766
+ 1 6
= 2911 1764
= 6 0
imp 2912 2913
+ 1 153
= 2915 13
= 153 5
imp 2916 2917
all 2918
spec 46 178 480
spec 2919 0 2920
spec 2914 5 2921
+ 17 6
= 2923 1
+ 153 5
= 2925 1
= 1 2763
add0 5
law 2928
refl 1766
law 2930
subst 2927 1766 5 2929 2931
subst 2926 5 1766 2932 480
+ 51 13
= 1 2925
+ 51 17
+ 2936 5
= 2937 1
+ 51 18
= 2939 207
= 25 42
spec 15 5 480
spec 2941 1 2942
refl 2444
law 2944
subst 2940 8 13 2943 2945
+ 2936 1
+ 51 25
= 2947 2948
spec 2446 5 2447
spec 2949 1 2950
subst 2938 2444 2934 2946 2951
= 2925 13
= 153 1
spec 2941 51 2942
+ 17 51
= 1 2956
= 2956 1
s 2763
= 2959 178
refl 1767
law 2961
subst 2960 1766 5 2929 2962
addS 5 0
law 2964
subst 2958 1767 6 2963 2965
refl 1761
law 2967
subst 2957 1761 6 2966 2968
subst 2954 1761 2107 2955 2969
refl 7
law 2971
subst 2953 6 2107 2970 2972
subst 2926 2443 2934 2952 2973
subst 2935 7 2934 2974 2972
+ 5 207
+ 17 2107
= 2977 1
+ 17 207
= 2979 2948
+ 106 8
+ 5 107
= 2981 2982
all 2983
spec 34 5 480
spec 2984 51 2985
spec 2980 1 2986
subst 2978 2444 2934 2946 2987
= 2923 25
refl 2909
law 2990
subst 2989 178 207 1788 2991
subst 2924 2976 2934 2988 2992
subst 2924 2934 7 2975 2993
subst 2924 7 1766 2933 2994
mp 2910 2922 2995
mp 2860 2908 2996
mp 83 480 2997
intro 2998
gen 2999
mp 164 480 3000
intro 3001
dne 3002
intro 3003
gen 3004
mp 167 2906 3005
intro 3006
spec 755 1 480
+ 256 5
= 3009 178
= 1 129
refl 25
law 3012
subst 3011 25 5 480 3013
subst 469 5 25 3014 1364
= 3009 1
+ 51 42
s 25
s 129
= 1 3019
= 3019 1
+ 42 51
+ 5 106
+ 3023 51
= 3024 1
+ 1 2936
= 2976 2444
spec 34 1 480
spec 33 51 3028
spec 3027 17 3029
+ 1 2956
+ 5 2118
= 3032 8
= 107 2699
spec 15 17 480
spec 3034 51 3035
refl 3031
law 3037
subst 3033 2956 2936 3036 3038
+ 3023 1
= 3040 2982
spec 23 1 480
spec 22 17 3042
spec 3041 51 3043
subst 3025 3031 3026 3039 3044
subst 3025 3026 3017 3030 3045
s 42
= 1 3024
+ 42 0
s 3049
+ 3023 0
s 3051
= 3052 178
add0 42
law 3054
refl 3050
law 3056
subst 3053 3049 42 3055 3057
addS 42 0
law 3059
subst 3025 3050 3047 3058 3060
refl 3022
law 3062
subst 3048 3022 3047 3061 3063
= 3019 178
spec 3034 1 3035
refl 3018
law 3067
subst 3065 25 42 3066 3068
subst 3021 3047 3022 3064 3069
subst 3021 3022 3017 3046 3070
subst 3020 3018 3017 3071 3068
+ 2083 5
= 3073 1
+ 51 129
= 3075 207
refl 2948
law 3077
subst 3076 25 42 3066 3078
= 2733 2708
spec 2446 17 2447
spec 3080 1 3081
subst 3074 2948 3017 3079 3082
= 3009 13
= 256 1
= 1 2118
= 2118 1
= 2127 178
refl 2959
law 3089
subst 3088 2763 17 2765 3090
addS 17 0
law 3092
subst 3087 2959 153 3091 3093
refl 2956
law 3095
subst 3086 2956 153 3094 3096
subst 3085 2956 2936 3036 3097
refl 154
law 3099
subst 3084 153 2936 3098 3100
subst 3016 2947 3017 3083 3101
subst 3016 3017 3018 3072 3102
subst 3010 25 5 3015 3103
mp 155 3008 3104
intro 3105
mp 757 480 3106
intro 3107
gen 3108
mp 101 480 3109
intro 3110
dne 3111
intro 3112
gen 3113
gen 3114
mp 161 3007 3115
intro 3116
= 2023 140
imp 3118 83
all 3119
imp 3120 83
= 2035 1861
imp 3122 83
all 3123
imp 3124 83
+ 1929 1941
+ 1861 3126
= 3127 140
spec 3123 3126 480
+ 1934 64
+ 1880 3130
* 1 106
= 3131 3132
+ 528 5
= 1 528
+ 547 17
= 1 3136
refl 3134
law 3138
subst 3137 3134 121 480 3139
refl 121
law 3141
subst 3135 121 3134 3140 3142
* 3136 5
+ 1934 3144
+ 1880 3145
* 3136 1
= 3146 3147
= 1 2709
refl 107
law 3150
subst 3149 107 17 480 3151
subst 723 17 107 3152 877
= 3146 1
* 1 528
* 106 528
+ 1929 3156
+ 3155 3157
+ 64 3158
* 3134 107
* 3136 2709
= 1 3161
= 3161 1
+ 5 528
* 3164 2699
+ 17 547
+ 5 121
* 3166 3167
= 3168 1
+ 64 1929
+ 3155 3156
+ 3170 3171
+ 838 1934
* 5 547
* 121 547
+ 3174 3175
+ 3173 3176
= 3177 1
+ 1929 3171
+ 64 3179
+ 1934 3176
+ 838 3181
+ 838 1
= 3182 3183
+ 3174 1
+ 1934 3185
+ 3174 1935
= 3186 3187
+ 3156 8
+ 3156 1
+ 5 3190
= 3189 3191
all 3192
spec 34 1929 480
spec 3193 3155 3194
spec 3188 3156 3195
refl 3180
law 3197
subst 3184 3179 3158 3196 3198
+ 3173 1
+ 838 1935
= 3200 3201
* 17 106
+ 3203 5
+ 3204 1
+ 3203 8
= 3205 3206
all 3207
spec 23 64 480
spec 3208 1929 3209
spec 3202 3171 3210
subst 3178 3180 3159 3199 3211
* 5 2699
* 528 2699
+ 3213 3214
* 17 3167
* 547 3167
+ 3216 3217
= 3218 1
+ 3170 3214
+ 3173 3217
= 3221 3200
= 3217 1
* 528 1
+ 3224 1861
* 547 5
+ 3226 1880
= 3227 1
+ 3155 1861
+ 3174 1880
= 3230 3185
* 547 1
* 1 547
= 3232 3233
spec 66 528 480
spec 3234 106 3235
refl 3229
law 3237
subst 3231 1861 3156 3236 3238
+ 1 1880
= 3227 3240
spec 3234 1 3235
refl 3225
law 3243
subst 3241 3224 3155 3242 3244
subst 3228 3229 3171 3239 3245
* 547 8
+ 3226 3232
= 3247 3248
* 2050 8
* 2050 5
* 2050 1
+ 3251 3252
= 3250 3253
all 3254
spec 74 528 480
spec 3255 1 3256
spec 3249 106 3257
subst 3223 3225 3171 3246 3258
refl 3220
law 3260
subst 3222 3214 3171 3259 3261
+ 1 3217
= 3218 3263
= 3216 1
+ 59 1929
+ 69 1934
= 3267 1936
refl 3266
law 3269
subst 3268 59 64 844 3270
* 106 8
+ 142 738
= 3272 3273
all 3274
spec 74 5 480
spec 3275 1 3276
spec 72 106 3277
subst 3265 3266 3170 3271 3278
refl 3215
law 3280
subst 3264 3213 3170 3279 3281
subst 3219 3220 3172 3262 3282
* 3166 1
+ 70 3232
= 3284 3285
* 129 1
+ 738 59
= 3287 3288
all 3289
spec 80 5 480
spec 3290 528 3291
spec 3286 2699 3292
subst 3169 3215 3172 3283 3293
subst 3169 3172 3159 3212 3294
* 3164 107
* 3166 2709
= 3297 3284
refl 3296
law 3299
subst 3298 107 2699 2712 3300
* 1 2709
= 3161 3302
+ 1 547
= 1136 3304
spec 15 528 480
spec 3305 5 3306
refl 3160
law 3308
subst 3303 3134 3164 3307 3309
subst 3163 3296 3165 3301 3310
subst 3163 3165 3159 3295 3311
subst 3162 3160 3159 3312 3309
+ 3155 1929
+ 64 3314
+ 3156 3315
+ 3174 1934
+ 838 3317
+ 3175 3318
= 3319 1
+ 3156 3314
+ 64 3321
+ 3175 3317
+ 838 3323
= 3324 3183
= 3323 1
+ 3156 1929
+ 3155 3327
+ 3175 1934
+ 3174 3329
= 3330 3185
+ 3175 1
+ 1 3175
= 3332 3333
spec 15 3156 480
spec 3334 1929 3335
refl 3328
law 3337
subst 3331 3327 3157 3336 3338
+ 3175 3185
+ 3174 3332
= 3340 3341
* 528 2050
+ 3343 8
+ 3343 1
+ 5 3345
= 3344 3346
all 3347
spec 34 3156 480
spec 3348 3155 3349
spec 3342 1929 3350
subst 3326 3328 3158 3339 3351
refl 3322
law 3353
subst 3325 3321 3158 3352 3354
+ 3175 3183
+ 838 3332
= 3356 3357
spec 3348 64 3349
spec 3358 3314 3359
subst 3320 3322 3159 3355 3360
* 3134 1
+ 1929 3362
+ 3156 3363
+ 3175 3145
= 3365 3332
= 3145 1
+ 64 3155
+ 1929 3368
+ 838 3174
+ 1934 3370
= 3371 1
+ 1929 3155
+ 64 3373
+ 1934 3174
+ 838 3375
= 3376 3183
spec 1937 3155 1938
refl 3374
law 3379
subst 3377 3373 3314 3378 3380
+ 1934 3183
= 3382 3201
spec 3193 64 3194
spec 3383 3155 3384
subst 3372 3374 3315 3381 3385
= 3145 1935
= 3144 1
* 3164 1
* 3166 5
= 3390 1
+ 59 3224
+ 69 3226
= 3393 1
+ 64 3224
+ 838 3226
= 3396 3183
refl 3395
law 3398
subst 3397 3224 3155 3242 3399
+ 1 3226
= 3393 3401
refl 3392
law 3403
subst 3402 59 64 844 3404
subst 3394 3395 3368 3400 3405
spec 3286 1 3292
subst 3391 3392 3368 3406 3407
= 3144 64
refl 3362
law 3410
subst 3409 3134 3164 3307 3411
subst 3388 3389 3368 3408 3412
refl 3363
law 3414
subst 3387 3362 3368 3413 3415
subst 3367 3369 3315 3386 3416
refl 3364
law 3418
subst 3366 3363 3315 3417 3419
+ 1 3145
= 3146 3421
+ 1861 3363
refl 3423
law 3424
subst 3422 1861 3156 3236 3425
subst 3154 3364 3316 3420 3426
subst 3154 3316 3159 3361 3427
subst 3154 3159 3160 3313 3428
subst 3148 107 17 3153 3429
subst 3133 3134 121 3143 3430
mp 3128 3129 3431
intro 3432
mp 3125 480 3433
intro 3434
gen 3435
mp 110 480 3436
intro 3437
dne 3438
mp 3121 480 3439
intro 3440
gen 3441
mp 125 480 3442
intro 3443
dne 3444
intro 3445
intro 3446
gen 3447
gen 3448
gen 3449
gen 3450
mp 152 3117 3451
intro 3452
+ 528 106
+ 3454 1
= 3455 127
imp 3456 83
all 3457
imp 3458 83
+ 547 121
+ 3460 1
= 3461 3454
imp 3462 83
all 3463
imp 3464 83
+ 3454 8
= 3466 127
spec 3463 8 480
+ 3460 18
= 3469 2699
+ 3136 1
= 3469 3471
= 3469 1
+ 106 528
+ 5 3474
+ 1 3475
+ 3134 107
+ 3136 2709
= 1 3478
= 3478 1
+ 3164 2699
+ 3166 3167
= 3482 1
+ 1 3474
+ 5 3484
spec 2984 1 2985
spec 32 3474 3486
+ 528 2699
+ 5 3488
+ 547 3167
+ 17 3490
= 3491 25
= 3490 1
+ 1 3454
+ 5 3460
= 3495 8
spec 3305 106 3306
refl 3494
law 3498
subst 3496 3454 3474 3497 3499
+ 547 8
+ 5 1136
= 3501 3502
+ 2050 8
+ 2050 1
+ 5 3505
= 3504 3506
all 3507
spec 34 528 480
spec 3508 1 3509
spec 3503 106 3510
subst 3493 3494 3484 3500 3511
refl 3489
law 3513
subst 3492 3488 3484 3512 3514
+ 3166 1
+ 17 1136
= 3516 3517
+ 129 1
= 3519 2981
all 3520
spec 23 5 480
spec 3521 528 3522
spec 3518 2699 3523
subst 3483 3489 3485 3515 3524
subst 3483 3485 3476 3487 3525
+ 3164 107
+ 3166 2709
= 3528 3516
refl 3527
law 3530
subst 3529 107 2699 2712 3531
+ 1 2709
= 3478 3533
refl 3477
law 3535
subst 3534 3134 3164 3307 3536
subst 3480 3527 3481 3532 3537
subst 3480 3481 3476 3526 3538
subst 3479 3477 3476 3539 3536
+ 3474 13
+ 121 547
+ 5 17
+ 3542 3543
= 3544 1
+ 1 3164
+ 106 3546
+ 5 3166
+ 121 3548
= 3549 1
+ 106 3164
+ 1 3551
+ 121 3166
+ 5 3553
= 3554 8
+ 121 25
+ 17 122
= 3556 3557
spec 2722 5 2723
spec 3558 528 3559
refl 3552
law 3561
subst 3555 3551 3475 3560 3562
+ 121 8
+ 5 122
= 3564 3565
spec 2722 1 2723
spec 3566 3164 3567
subst 3550 3552 3476 3563 3568
+ 528 13
+ 106 3570
+ 547 3543
+ 121 3572
= 3573 122
= 3572 1
+ 1 3134
+ 5 3136
= 3577 8
refl 3576
law 3579
subst 3578 3134 3164 3307 3580
spec 3503 5 3510
subst 3575 3576 3546 3581 3582
refl 3571
law 3584
subst 3574 3570 3546 3583 3585
+ 3542 1
+ 121 1136
= 3587 3588
+ 3134 1
= 3590 2719
all 3591
spec 23 106 480
spec 3592 528 3593
spec 3589 13 3594
subst 3545 3571 3547 3586 3595
subst 3545 3547 3476 3569 3596
+ 3474 8
+ 3542 18
= 3599 3587
refl 3598
law 3601
subst 3600 8 13 2943 3602
+ 1 18
= 3469 3604
refl 3466
law 3606
subst 3605 3454 3474 3497 3607
subst 3473 3598 3541 3603 3608
subst 3473 3541 3476 3597 3609
subst 3473 3476 3477 3540 3610
subst 3472 107 17 3153 3611
subst 3470 3134 121 3143 3612
mp 3467 3468 3613
intro 3614
mp 3465 480 3615
intro 3616
gen 3617
mp 110 480 3618
intro 3619
dne 3620
mp 3459 480 3621
intro 3622
gen 3623
mp 125 480 3624
intro 3625
dne 3626
intro 3627
intro 3628
gen 3629
gen 3630
gen 3631
gen 3632
mp 139 3453 3633
intro 3634
= 3564 17
spec 1020 8 480
+ 528 18
= 3638 1
= 3638 13
= 1 121
+ 528 17
= 1 3642
refl 2709
law 3644
subst 3643 2709 106 480 3645
refl 106
law 3647
subst 3641 106 2709 3646 3648
+ 1 3167
+ 2709 1
+ 3642 5
= 1 3652
= 3652 1
+ 3167 1
+ 17 528
+ 3656 5
= 3657 1
+ 5 2119
spec 32 121 3486
+ 17 3134
= 3661 25
+ 1 528
= 1018 3663
spec 15 121 480
spec 3664 1 3665
refl 3565
law 3667
subst 3662 122 2119 3666 3668
+ 3656 1
+ 17 1018
= 3670 3671
spec 3521 121 3522
spec 3672 1 3673
subst 3658 3565 3659 3669 3674
subst 3658 3659 3650 3660 3675
= 3652 13
spec 3664 5 3665
refl 3651
law 3679
subst 3677 2709 3167 3678 3680
subst 3654 3655 3650 3676 3681
subst 3653 3651 3650 3682 3680
+ 121 13
+ 528 3543
= 3685 1
+ 5 3642
= 3687 8
refl 3533
law 3689
subst 3688 2709 3167 3678 3690
all 3503
spec 34 121 480
spec 3692 1 3693
spec 2721 5 3694
subst 3686 3533 3650 3691 3695
= 3638 1018
refl 3564
law 3698
subst 3697 8 13 2943 3699
subst 3639 3684 3650 3696 3700
subst 3639 3650 3651 3683 3701
subst 3640 2709 106 3649 3702
subst 3639 107 17 3153 3703
mp 3636 3637 3704
intro 3705
mp 1022 480 3706
intro 3707
gen 3708
mp 110 480 3709
intro 3710
dne 3711
mp 1536 480 3712
intro 3713
gen 3714
mp 110 480 3715
intro 3716
dne 3717
intro 3718
intro 3719
gen 3720
gen 3721
gen 3722
mp 120 3635 3723
intro 3724
= 1766 1
spec 100 0 480
= 2763 1
subst 3728 5 1 480 2929
mp 3726 3727 3729
intro 3730
intro 3731
gen 3732
gen 3733
mp 105 3725 3734
intro 3735
= 1758 178
spec 94 51 480
= 1 6
subst 3739 178 207 1788 2885
subst 1763 207 178 3740 1760
mp 3737 3738 3741
intro 3742
gen 3743
mp 97 3736 3744
intro 3745
spec 89 1 480
spec 3 1 480
mp 3 3747 3748
intro 3749
gen 3750
mp 92 3746 3751
intro 3752
= 1764 1
spec 84 0 480
mp 3754 3755 1770
intro 3756
gen 3757
mp 87 3753 3758
intro 3759
+ 106 17
* 3761 5
= 3762 1
* 1 18
* 5 3761
= 3765 1
+ 841 64
+ 1929 838
= 3768 1
+ 70 64
+ 142 838
= 3771 1433
spec 66 1 480
spec 65 5 3773
refl 3770
law 3775
subst 3772 64 59 3774 3776
+ 1 838
= 3768 3778
spec 65 17 3773
refl 3767
law 3781
subst 3779 841 70 3780 3782
subst 3769 3770 77 3777 3783
* 5 107
+ 1929 59
= 3785 3786
spec 73 17 2472
spec 3787 5 3788
subst 3766 3767 77 3784 3789
* 3761 1
* 1 3761
= 3791 3792
spec 66 18 480
spec 3793 1 3794
subst 3763 3764 77 3790 3795
gen 3796
gen 3797
gen 3798
mp 81 3760 3799
intro 3800
* 17 2909
* 17 178
+ 69 3803
= 3802 3804
imp 72 3805
all 3806
* 5 1764
* 5 0
+ 59 3809
= 3808 3810
ind 72
* 17 1766
= 3813 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3817 3818
= 1 1485
mul0 5
law 3821
refl 3809
law 3823
subst 3820 3809 0 3822 3824
refl 3816
law 3826
subst 3819 0 3809 3825 3827
= 1 3817
add0 59
law 3830
subst 3829 3816 59 3831 3827
subst 3815 3816 3810 3828 3832
= 3813 70
refl 3808
law 3835
subst 3834 1764 1 1770 3836
subst 3814 59 3810 3833 3837
mp 3811 3812 3838
* 106 2923
= 3840 1
* 17 9
s 18
* 106 3843
= 3844 1
+ 68 17
* 106 18
+ 3847 106
= 3848 1
+ 71 17
+ 945 142
+ 3851 106
= 3852 1
+ 70 17
+ 69 3854
+ 142 106
+ 945 3856
= 3857 946
* 106 6
= 1 3859
mulS 17 1
law 3861
refl 3803
law 3863
subst 3860 3803 3854 3862 3864
refl 3855
law 3866
subst 3858 3854 3803 3865 3867
+ 3851 1
+ 945 1433
= 3869 3870
+ 955 5
+ 3872 1
+ 955 8
= 3873 3874
all 3875
spec 23 69 480
spec 3876 70 3877
spec 3871 17 3878
subst 3853 3855 3804 3868 3879
= 3848 2699
refl 3846
law 3882
subst 3881 68 71 480 3883
subst 3849 3850 3804 3880 3884
mulS 17 8
law 3886
subst 3845 3846 3804 3885 3887
= 3840 738
addS 5 1
law 3890
refl 3802
law 3892
subst 3889 2909 9 3891 3893
subst 3841 3842 3804 3888 3894
intro 3895
gen 3896
mp 3807 3839 3897
gen 3898
gen 3899
mp 75 3801 3900
intro 3901
* 5 178
* 178 5
= 3903 3904
imp 65 3905
all 3906
* 1 0
= 3908 48
ind 65
= 3809 1
subst 1591 48 0 1589 1593
mul0 1
law 3913
subst 3911 0 48 3912 3914
mp 3909 3910 3915
* 17 6
= 3917 1
+ 59 5
+ 69 17
= 3920 1
+ 64 5
* 6 17
= 1 3923
spec 62 1 480
spec 61 5 3925
refl 3904
law 3927
subst 3924 3904 3922 3926 3928
= 3920 42
refl 3919
law 3931
subst 3930 59 64 480 3932
subst 3921 3922 3904 3929 3933
mulS 5 1
law 3935
subst 3918 3919 3904 3934 3936
intro 3937
gen 3938
mp 3907 3916 3939
gen 3940
mp 67 3902 3941
intro 3942
* 6 178
+ 3903 178
= 3944 3945
imp 61 3946
all 3947
* 178 0
+ 3908 0
= 3949 3950
ind 61
* 6 0
= 3953 1
+ 3809 0
= 1 3955
add0 3908
law 3957
refl 3950
law 3959
subst 3956 3950 3908 3958 3960
= 1 3809
refl 3908
law 3963
subst 3962 3908 0 3914 3964
subst 824 3908 3950 3961 3965
mul0 178
law 3967
subst 3954 0 3950 3966 3968
mp 3951 3952 3969
* 153 6
= 3971 1
+ 58 6
* 153 5
+ 3974 153
= 3975 1
+ 60 6
+ 69 5
+ 3978 153
= 3979 1
+ 60 5
s 3981
+ 3978 17
s 3983
= 3984 1
+ 3919 1
s 3986
+ 3920 5
s 3988
= 3989 1
+ 3919 178
+ 3920 6
= 3992 2911
= 1 3917
refl 3903
law 3995
subst 3994 3903 3919 3936 3996
refl 3991
law 3998
subst 3993 3919 3903 3997 3999
= 1 3992
addS 3919 1
law 4002
subst 4001 3991 3987 4003 3999
subst 3990 3991 3945 4000 4004
= 3984 178
+ 3978 1
+ 3818 5
= 4007 4008
+ 945 5
+ 4010 1
+ 946 5
= 4011 4012
all 4013
spec 29 59 480
spec 4014 1 4015
spec 4009 5 4016
refl 3982
law 4018
subst 4006 3981 3986 4017 4019
subst 3985 3987 3945 4005 4020
addS 60 5
law 4022
subst 3980 3982 3945 4021 4023
= 3975 2915
refl 3973
law 4026
subst 4025 58 60 480 4027
subst 3976 3977 3945 4024 4028
mulS 6 1
law 4030
subst 3972 3973 3945 4029 4031
intro 4032
gen 4033
mp 3948 3970 4034
gen 4035
mp 63 3943 4036
intro 4037
* 51 178
= 4039 178
imp 56 4040
all 4041
* 51 0
= 4043 0
ind 56
mul0 51
law 4046
mp 4044 4045 4047
* 51 6
= 4049 1
+ 55 51
+ 1720 51
= 4052 1
+ 55 0
s 4054
+ 1720 0
s 4056
= 4057 1
subst 1780 55 1 480 1783
= 4057 178
add0 55
law 4061
refl 4055
law 4063
subst 4060 4054 55 4062 4064
subst 4058 1747 178 4059 4065
addS 55 0
law 4067
subst 4053 4055 178 4066 4068
mulS 51 1
law 4070
subst 4050 4051 178 4069 4071
intro 4072
gen 4073
mp 4042 4048 4074
mp 57 4038 4075
intro 4076
= 1540 1
+ 3908 1
+ 3809 5
= 4080 1
= 4080 13
refl 4079
law 4083
subst 4082 3908 0 3914 4084
subst 4081 2 1 3748 4085
mulS 1 0
law 4087
subst 4078 4079 1 4086 4088
gen 4089
mp 54 4077 4090
intro 4091
* 0 178
= 4093 0
imp 49 4094
all 4095
= 201 0
ind 49
mp 4097 4098 2643
* 0 6
= 4100 1
+ 48 0
+ 1590 0
= 4103 1
add0 48
law 4105
subst 4104 48 0 480 4106
mulS 0 1
law 4108
subst 4101 4102 0 4107 4109
intro 4110
gen 4111
mp 4096 4099 4112
mp 50 4092 4113
intro 4114
= 107 25
= 106 17
imp 4116 4117
= 122 8
= 121 5
imp 4119 4120
all 4121
spec 40 17 480
spec 4122 5 4123
spec 4118 1 4124
= 129 1
= 3023 1
spec 14 5 1759
subst 4127 13 8 4128 480
subst 4126 42 8 4129 3066
mp 36 4125 4130
intro 4131
gen 4132
gen 4133
gen 4134
mp 47 4115 4135
intro 4136
+ 17 178
= 4138 2909
imp 4139 37
imp 38 4140
all 4141
= 1766 1764
imp 4143 98
ind 38
subst 3728 1764 1 1770 480
subst 890 1766 1 4146 2932
intro 4147
mp 4144 4145 4148
= 3018 9
inj 25 8
law 4151
+ 106 6
= 4153 1
subst 4154 2909 9 3891 480
= 1 4153
addS 17 1
law 4157
refl 4138
law 4159
subst 4156 4138 3018 4158 4160
subst 3021 4138 9 4155 4161
mp 4150 4152 4162
mp 36 480 4163
intro 4164
intro 4165
gen 4166
mp 4142 4149 4167
gen 4168
gen 4169
mp 41 4137 4170
intro 4171
+ 106 18
= 4173 1
+ 3761 5
= 4175 1
+ 3543 1
+ 17 106
+ 4178 1
+ 17 107
= 4179 4180
spec 3521 17 3522
spec 4181 1 4182
= 4175 13
spec 3034 5 3035
refl 19
law 4186
subst 4184 18 3543 4185 4187
subst 4176 4177 31 4183 4188
= 1 4175
+ 3761 1
+ 106 25
= 4191 4192
= 3651 3564
all 4194
spec 23 17 480
spec 4195 5 4196
spec 4193 1 4197
subst 4190 19 20 4198 4187
subst 4174 19 31 4189 4199
gen 4200
gen 4201
gen 4202
mp 35 4172 4203
intro 4204
+ 17 13
+ 129 17
= 1 4207
spec 4195 1 4196
spec 3520 5 4209
refl 26
law 4211
subst 4208 26 4206 4210 4212
= 4173 107
refl 20
law 4215
subst 4214 8 13 2943 4216
subst 4174 4206 26 4213 4217
subst 4176 20 26 4218 4198
gen 4219
gen 4220
gen 4221
mp 30 4205 4222
intro 4223
+ 18 178
+ 17 2909
= 4225 4226
imp 21 4227
all 4228
+ 8 0
+ 5 1764
= 4230 4231
ind 21
+ 18 0
= 4234 1
= 18 25
= 1 1766
refl 1764
law 4238
subst 4237 1764 1 1770 4239
refl 8
law 4241
subst 4236 1 1764 4240 4242
add0 8
law 4244
subst 4235 8 4231 4243 4245
mp 4232 4233 4246
+ 3761 6
= 4248 1
s 19
s 4175
= 4251 1
s 20
s 4173
= 4254 1
+ 17 9
+ 106 3843
= 4257 107
= 1 2923
subst 4259 2909 9 3891 2991
refl 4256
law 4261
subst 4258 9 2909 4260 4262
= 1 4257
addS 17 8
law 4265
subst 4264 4256 4253 4266 4262
subst 4255 4256 4226 4263 4267
= 4251 178
refl 4250
law 4270
subst 4269 19 20 480 4271
subst 4252 4253 4226 4268 4272
addS 18 1
law 4274
subst 4249 4250 4226 4273 4275
intro 4276
gen 4277
mp 4229 4247 4278
gen 4279
gen 4280
mp 24 4224 4281
intro 4282
+ 178 5
= 2909 4284
imp 14 4285
all 4286
= 1764 2
ind 14
+ 0 5
= 1 4290
refl 2
law 4292
subst 4291 2 1 3748 4293
subst 3726 1 2 4294 1770
mp 4288 4289 4295
= 3843 1
s 13
+ 6 17
= 1 4299
spec 11 1 480
spec 10 5 4301
refl 4284
law 4303
subst 4300 4284 4298 4302 4304
= 3843 178
refl 9
law 4307
subst 4306 8 13 480 4308
subst 4297 4298 4284 4305 4309
subst 2924 9 4284 4310 3891
intro 4311
gen 4312
mp 4287 4296 4313
gen 4314
mp 16 4283 4315
intro 4316
+ 6 178
s 2909
= 4318 4319
imp 10 4320
all 4321
+ 178 0
= 4323 1765
ind 10
+ 6 0
= 4326 1
subst 2862 1 1764 4240 2885
add0 178
law 4329
subst 4327 178 1765 4328 4330
mp 4324 4325 4331
+ 153 6
= 4333 1
s 7
s 2925
= 4336 1
s 9
s 3843
= 4339 178
refl 4338
law 4341
subst 4340 9 2909 4260 4342
= 4336 178
refl 4335
law 4345
subst 4344 7 9 480 4346
subst 4337 4338 4319 4343 4347
addS 6 1
law 4349
subst 4334 4335 4319 4348 4350
intro 4351
gen 4352
mp 4322 4332 4353
gen 4354
mp 12 4317 4355
intro 4356
+ 0 178
= 4358 178
imp 3 4359
all 4360
= 2638 0
ind 3
mp 4362 4363 2640
+ 0 6
= 4365 1
s 2
s 4290
= 4368 178
refl 4367
law 4370
subst 4369 2 1 480 4371
addS 0 1
law 4373
subst 4366 4367 178 4372 4374
intro 4375
gen 4376
mp 4361 4364 4377
mp 4 4357 4378"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1)))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, ((n2 + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))))))))) :=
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
