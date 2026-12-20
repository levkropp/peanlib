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
v n6
* 2 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 5 2
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 33
+ 73 3
* 2 40
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 33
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
* 13 13
* 2 104
+ 105 1
+ 106 3
= 107 5
imp 108 9
all 109
imp 110 9
imp 103 111
all 112
all 113"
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
= 447 17
imp 453 89
all 454
imp 455 89
= 447 5
imp 457 89
all 458
imp 459 89
= 447 69
imp 461 89
all 462
imp 463 89
imp 460 464
imp 456 465
all 466
all 467
* 112 1
= 469 17
imp 470 89
all 471
imp 472 89
= 469 69
imp 474 89
all 475
imp 476 89
imp 473 477
all 478
all 479
all 480
imp 173 108
all 482
all 483
= 25 69
imp 485 89
all 486
imp 487 89
imp 460 488
all 489
all 490
= 8 112
imp 492 89
all 493
imp 494 89
= 59 17
imp 496 89
all 497
imp 498 89
imp 495 499
imp 460 500
all 501
imp 121 89
imp 502 503
imp 504 89
imp 505 89
imp 460 506
imp 507 89
imp 508 89
all 509
imp 510 89
all 511
all 512
= 264 17
imp 514 89
all 515
imp 516 89
imp 517 89
imp 263 518
imp 519 89
imp 520 89
all 521
imp 522 89
all 523
all 524
imp 301 292
all 526
all 527
all 528
all 529
imp 292 89
all 531
imp 532 89
all 533
all 534
all 535
imp 460 197
all 537
* 5 5
* 5 539
s 540
= 58 541
imp 542 89
all 543
imp 544 89
imp 460 545
all 546
* 112 17
* 548 59
* 148 70
= 549 550
all 551
all 552
all 553
all 554
= 447 127
imp 556 89
all 557
imp 558 89
= 8 127
imp 560 89
all 561
imp 562 89
= 59 225
imp 564 89
all 565
imp 566 89
imp 563 567
imp 460 568
all 569
= 25 112
imp 571 89
all 572
imp 573 89
* 168 225
s 575
* 576 5
* 246 225
s 578
* 579 1
s 580
= 577 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 219 588
imp 574 589
imp 570 590
imp 559 591
all 592
all 593
all 594
all 595
s 70
* 5 597
+ 598 1
* 17 599
s 600
s 69
* 602 597
= 601 603
all 604
all 605
all 606
= 59 112
imp 608 89
all 609
imp 610 89
imp 204 611
imp 460 612
all 613
= 7 112
imp 615 89
all 616
imp 617 89
* 6 127
s 619
* 620 1
* 308 17
s 622
= 621 623
imp 624 89
all 625
imp 626 89
imp 618 627
all 628
imp 629 89
all 630
imp 631 89
imp 614 632
imp 456 633
all 634
all 635
s 251
+ 548 5
* 637 638
+ 17 639
* 1 638
+ 641 17
* 642 246
+ 643 5
= 640 644
all 645
all 646
all 647
all 648
* 308 1
= 650 5
imp 651 89
all 652
imp 653 89
+ 225 5
= 655 314
imp 656 89
all 657
imp 658 89
imp 659 89
imp 312 660
imp 661 89
imp 654 662
imp 321 663
all 664
all 665
all 666
all 667
all 668
= 447 112
imp 670 89
all 671
imp 672 89
= 59 127
imp 674 89
all 675
imp 676 89
imp 495 677
imp 460 678
all 679
= 5 314
imp 681 89
all 682
imp 683 89
imp 684 89
imp 312 685
imp 686 89
= 169 225
imp 688 89
all 689
imp 690 89
* 168 362
s 692
= 7 693
imp 694 89
all 695
imp 696 89
v n7
* 1 693
+ 699 5
= 698 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 697 705
imp 706 89
= 112 700
imp 708 89
all 709
imp 710 89
imp 711 89
imp 697 712
imp 713 89
imp 707 714
imp 691 715
all 716
all 717
imp 718 89
imp 687 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 495 724
imp 680 725
imp 673 726
all 727
all 728
all 729
all 730
imp 292 563
all 732
all 733
all 734
all 735
= 128 5
imp 737 89
all 738
imp 739 89
* 168 127
s 741
= 7 742
imp 743 89
all 744
imp 745 89
* 1 742
+ 747 5
= 112 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 746 753
imp 754 89
imp 707 755
imp 691 756
all 757
all 758
imp 759 89
all 760
imp 761 89
imp 740 762
imp 502 763
imp 460 764
all 765
all 766
all 767
all 768
s 231
= 386 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 112
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 169 362
imp 784 89
all 785
imp 786 89
* 168 698
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 292
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 168 794
s 821
= 7 822
imp 823 89
all 824
imp 825 89
v n9
* 1 822
+ 828 5
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 826 834
imp 835 89
imp 836 707
imp 691 837
all 838
all 839
= 169 112
imp 841 89
all 842
imp 843 89
= 225 748
imp 845 89
all 846
imp 847 89
imp 848 89
imp 746 849
imp 850 89
imp 851 707
imp 844 852
imp 840 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
* 5 698
s 862
+ 863 1
= 864 368
imp 865 89
all 866
imp 867 89
+ 373 862
= 127 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 868 874
imp 875 89
imp 292 876
imp 787 877
all 878
all 879
imp 783 89
imp 880 881
imp 882 89
imp 883 89
imp 357 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 362
= 169 893
imp 894 89
all 895
imp 896 89
imp 897 877
all 898
all 899
* 112 225
s 901
+ 902 1
s 223
* 904 5
s 905
= 903 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 901
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 357 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 892 931
all 932
all 933
all 934
imp 892 89
all 936
imp 937 89
all 938
all 939
= 8 539
imp 941 89
all 942
imp 943 89
all 944
* 6 6
* 341 946
+ 947 51
+ 948 1
* 341 539
+ 950 51
s 341
s 952
* 951 953
= 949 954
imp 955 89
all 956
imp 957 89
all 958
= 386 906
imp 960 89
all 961
imp 962 89
+ 911 112
= 17 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 963 969
imp 970 89
imp 971 89
imp 900 972
imp 973 89
imp 974 89
imp 357 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
= 169 698
imp 984 89
all 985
imp 986 89
* 5 794
s 988
+ 989 1
= 990 368
imp 991 89
all 992
imp 993 89
+ 373 988
= 127 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
imp 292 1002
imp 987 1003
all 1004
all 1005
* 226 5
s 1007
= 386 1008
imp 1009 89
all 1010
imp 1011 89
* 1 1008
+ 1013 112
= 17 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1012 1019
imp 1020 89
imp 1021 89
imp 1006 1022
imp 1023 89
imp 1024 89
imp 357 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
* 1 112
= 5 1034
imp 1035 89
imp 1033 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 983 1041
all 1042
all 1043
all 1044
= 224 1008
imp 1046 89
all 1047
imp 1048 89
+ 1013 127
= 17 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1049 1055
imp 1056 89
imp 1057 89
imp 1006 1058
imp 1059 89
imp 1060 89
imp 357 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1033 104
imp 1069 1070
all 1071
all 1072
all 1073
all 1074
* 5 827
s 1076
+ 1077 1
= 1078 368
imp 1079 89
all 1080
imp 1081 89
+ 373 1076
= 127 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
imp 292 1090
imp 787 1091
all 1092
all 1093
imp 1094 881
imp 1095 89
imp 1096 89
imp 357 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
+ 794 362
= 169 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 1091
all 1111
all 1112
* 225 112
s 1114
+ 1115 1
+ 362 127
s 1117
* 1118 5
s 1119
= 1116 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 1114
= 17 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1133 89
imp 1113 1134
imp 1135 89
imp 1136 89
imp 357 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1105 1145
all 1146
all 1147
imp 892 1148
all 1149
all 1150
all 1151
= 169 51
imp 1153 89
all 1154
imp 1155 89
imp 1156 430
all 1157
all 1158
* 341 5
s 1160
= 386 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 112
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1159 1175
imp 1176 89
imp 1177 89
imp 357 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
all 1186
= 169 341
imp 1188 89
all 1189
imp 1190 89
imp 1191 430
all 1192
all 1193
* 112 112
s 1195
+ 1196 1
* 952 5
s 1198
= 1197 1199
imp 1200 89
all 1201
imp 1202 89
* 1 1199
+ 1204 1195
= 17 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1203 1210
imp 1211 89
imp 1212 89
imp 1194 1213
imp 1214 89
imp 1215 89
imp 357 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
all 1224
* 341 362
= 169 1226
imp 1227 89
all 1228
imp 1229 89
* 5 341
s 1231
+ 1232 1
= 1233 368
imp 1234 89
all 1235
imp 1236 89
+ 373 1231
= 127 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 292 1245
imp 1230 1246
all 1247
all 1248
* 341 127
s 1250
* 1251 5
s 1252
= 386 1253
imp 1254 89
all 1255
imp 1256 89
* 1 1253
+ 1258 112
= 17 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
imp 1266 89
imp 1249 1267
imp 1268 89
imp 1269 89
imp 357 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
* 17 17
* 341 1279
+ 1280 51
+ 1281 1
= 1282 5
imp 1283 89
all 1284
imp 1285 89
imp 1278 1286
all 1287
* 341 893
= 169 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 1246
all 1294
all 1295
* 341 223
s 1297
* 1298 5
s 1299
= 386 1300
imp 1301 89
all 1302
imp 1303 89
* 1 1300
+ 1305 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1304 1311
imp 1312 89
imp 1313 89
imp 1296 1314
imp 1315 89
imp 1316 89
imp 357 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
* 168 168
* 341 1326
+ 1327 51
+ 1328 1
= 1329 5
imp 1330 89
all 1331
imp 1332 89
imp 1325 1333
all 1334
imp 1288 1335
all 1336
* 341 0
= 169 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 1246
all 1343
all 1344
s 1338
* 1346 5
s 1347
= 386 1348
imp 1349 89
all 1350
imp 1351 89
* 1 1348
+ 1353 112
= 17 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1352 1359
imp 1360 89
imp 1361 89
imp 1345 1362
imp 1363 89
imp 1364 89
imp 357 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
* 0 0
* 341 1374
+ 1375 51
+ 1376 1
= 1377 5
imp 1378 89
all 1379
imp 1380 89
imp 1373 1381
all 1382
ind 1288
= 1376 1
imp 1385 1381
hyp
spec 110 1376 1387
spec 1386 1 1388
= 1 5
imp 361 1246
all 1391
all 1392
imp 1393 399
imp 1394 89
imp 1395 89
imp 357 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 411
spec 413 341 1387
spec 1405 1 1406
imp 691 1246
all 1408
all 1409
* 246 5
s 1411
= 224 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
imp 1425 89
imp 1410 1426
imp 1427 89
imp 1428 89
imp 357 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
= 1338 1
+ 51 51
* 1439 0
mul0 1439
law 1441
* 1 0
= 1338 1443
= 1 1439
= 1439 1
+ 51 0
s 1447
= 1448 193
add0 51
law 1450
refl 1448
law 1452
subst 1449 1447 51 1451 1453
addS 51 0
law 1455
subst 1446 1448 341 1454 1456
refl 1439
law 1458
subst 1445 1439 341 1457 1459
refl 1338
law 1461
subst 1444 341 1439 1460 1462
subst 1438 1440 0 1442 1463
subst 1437 1338 0 1464 1387
mp 1404 1407 1465
refl 1
law 1467
subst 1390 1 51 1466 1468
+ 0 51
spec 3 51 1387
+ 1 51
= 1376 1472
= 1375 1
* 1439 1374
* 1439 1
= 1475 1476
mul0 0
law 1478
refl 1475
law 1480
subst 1477 1374 0 1479 1481
* 1 1374
= 1375 1483
refl 1375
law 1485
subst 1484 341 1439 1460 1486
subst 1474 1475 1440 1482 1487
subst 1474 1440 0 1442 1488
refl 1376
law 1490
subst 1473 1375 0 1489 1491
subst 1385 1470 51 1471 1492
subst 1385 51 1 1469 1493
mp 1385 1389 1494
intro 1495
gen 1496
mp 1383 1384 1497
* 341 698
= 169 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 1246
all 1504
all 1505
* 341 225
s 1507
* 1508 5
s 1509
= 386 1510
imp 1511 89
all 1512
imp 1513 89
* 1 1510
+ 1515 112
= 17 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1514 1521
imp 1522 89
imp 1523 89
imp 1506 1524
imp 1525 89
imp 1526 89
imp 357 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 787 1246
all 1538
all 1539
imp 1540 881
imp 1541 89
imp 1542 89
imp 357 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
spec 939 341 1387
spec 1554 1160 1555
* 246 246
* 341 1557
+ 1558 51
+ 1559 1
= 1560 17
imp 1561 89
all 1562
imp 1563 89
* 341 1195
+ 1565 51
* 1566 953
+ 1567 1
= 1568 17
imp 1569 89
all 1570
imp 1571 89
= 1560 1567
imp 1573 89
all 1574
imp 1575 89
* 223 223
* 341 1577
+ 1578 51
+ 1579 1
* 127 127
* 341 1581
+ 1582 51
* 1583 953
= 1580 1584
imp 1585 89
all 1586
imp 1587 89
+ 1584 1
= 1589 5
imp 1590 89
all 1591
imp 1592 89
= 1580 5
imp 1594 89
all 1595
imp 1596 89
imp 1593 1597
imp 1588 1598
* 226 226
* 341 1600
+ 1601 51
+ 1602 1
= 1603 17
imp 1604 89
all 1605
imp 1606 89
= 1603 5
imp 1608 89
all 1609
imp 1610 89
imp 108 1611
imp 1607 1612
all 1613
* 1281 953
spec 125 1328 1387
spec 1614 1615 1616
spec 1599 5 1617
spec 958 17 1387
mp 1576 1618 1619
* 1 953
s 698
* 341 1622
= 169 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 1246
all 1628
all 1629
* 341 226
s 1631
* 1632 5
s 1633
= 224 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 127
= 17 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
imp 1647 89
imp 1630 1648
imp 1649 89
imp 1650 89
imp 357 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
* 112 953
s 1660
+ 1661 1
= 1662 1634
imp 1663 89
all 1664
imp 1665 89
+ 1639 1660
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 1674 89
imp 1630 1675
imp 1676 89
imp 1677 89
imp 357 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
s 794
* 341 1687
= 169 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 1246
all 1693
all 1694
* 127 953
s 1696
+ 1697 1
s 1289
* 1699 5
s 1700
= 1698 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 1696
= 17 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
imp 1714 89
imp 1695 1715
imp 1716 89
imp 1717 89
imp 357 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
= 386 1701
imp 1727 89
all 1728
imp 1729 89
+ 1706 112
= 17 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1730 1736
imp 1737 89
imp 1738 89
imp 1695 1739
imp 1740 89
imp 1741 89
imp 357 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
* 5 953
= 1751 1
imp 1750 1752
imp 1726 1753
s 827
* 341 1755
= 169 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 1246
all 1761
all 1762
s 1623
* 1764 5
s 1765
= 224 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 127
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
imp 1779 89
imp 1763 1780
imp 1781 89
imp 1782 89
imp 357 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
= 386 1766
imp 1792 89
all 1793
imp 1794 89
+ 1771 112
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 1803 89
imp 1763 1804
imp 1805 89
imp 1806 89
imp 357 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 104
imp 1791 1816
all 1817
imp 987 1246
all 1819
all 1820
imp 1821 1058
imp 1822 89
imp 1823 89
imp 357 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1821 1022
imp 1833 89
imp 1834 89
imp 357 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 104
imp 1832 1844
all 1845
all 1846
* 341 168
spec 1074 341 1387
spec 1847 1848 1849
spec 1818 1621 1850
spec 1754 5 1851
= 1698 1412
imp 1853 89
all 1854
imp 1855 89
+ 1417 1696
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 1864 89
imp 1410 1865
imp 1866 89
imp 1867 89
imp 357 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
* 341 17
+ 1877 341
* 341 112
+ 1879 341
= 1880 1
+ 17 17
+ 51 1882
+ 51 1883
* 341 246
= 1 1885
= 1885 1
+ 51 17
* 1439 1888
+ 51 112
* 1439 1890
= 1891 1
+ 1888 1888
+ 1890 1890
= 1894 1
+ 17 1888
+ 51 1896
+ 112 1890
+ 51 1898
= 1899 447
+ 112 447
+ 51 113
= 1901 1902
+ 127 8
+ 5 128
= 1904 1905
all 1906
spec 34 17 1387
spec 1907 51 1908
spec 1903 17 1909
refl 1897
law 1911
subst 1900 1896 1883 1910 1912
+ 1890 1
= 1914 1902
+ 51 5
+ 1916 1
+ 51 8
= 1917 1918
all 1919
spec 23 51 1387
spec 1920 17 1921
spec 1915 1888 1922
subst 1895 1897 1884 1913 1923
* 51 1888
+ 1925 1925
* 51 1890
+ 1927 1927
= 1928 1
+ 1888 1925
+ 1890 1927
= 1931 1914
= 1927 1
* 51 51
* 51 17
+ 1934 1935
* 51 112
+ 1934 1937
= 1938 1
+ 51 1935
+ 51 1937
= 1941 447
spec 56 17 1387
refl 1940
law 1944
subst 1942 1935 17 1943 1945
+ 1 1937
= 1938 1947
spec 56 51 1387
refl 1936
law 1950
subst 1948 1934 51 1949 1951
subst 1939 1940 1888 1946 1952
* 51 447
+ 1934 55
= 1954 1955
* 51 8
+ 343 55
= 1957 1958
all 1959
spec 74 51 1387
spec 1960 51 1961
spec 1956 17 1962
subst 1933 1936 1888 1953 1963
refl 1930
law 1965
subst 1932 1925 1888 1964 1966
+ 1 1927
= 1928 1968
refl 1926
law 1970
subst 1969 1925 1888 1964 1971
subst 1929 1930 1893 1967 1972
+ 55 55
= 1476 1974
* 1916 1
+ 55 59
= 1976 1977
all 1978
spec 80 51 1387
spec 1979 51 1980
spec 1975 1888 1981
subst 1892 1926 1893 1973 1982
subst 1892 1893 1884 1924 1983
* 1439 168
* 1439 246
= 1986 1476
= 246 1
+ 17 51
+ 1 112
= 113 1990
spec 15 17 1387
spec 1991 51 1992
+ 112 51
= 1 1994
= 1994 1
+ 17 0
s 1997
+ 112 0
s 1999
= 2000 193
add0 17
law 2002
refl 1998
law 2004
subst 2001 1997 17 2003 2005
addS 17 0
law 2007
subst 1996 1998 168 2006 2008
refl 1989
law 2010
subst 1995 1989 168 2009 2011
subst 1988 1989 1888 1993 2012
refl 1985
law 2014
subst 1987 168 1888 2013 2015
* 1 246
= 1885 2017
refl 1848
law 2019
subst 2018 341 1439 1460 2020
subst 1887 1985 1889 2016 2021
subst 1887 1889 1884 1984 2022
subst 1886 1848 1884 2023 2020
+ 1882 1439
+ 112 112
+ 2026 1439
= 2027 1
+ 51 1888
+ 17 2029
+ 51 1890
+ 112 2031
= 2032 1
spec 1903 1888 1909
subst 2033 1897 1884 1913 2034
+ 17 1439
+ 17 2036
+ 112 1439
+ 112 2038
= 2039 113
= 2038 1
+ 51 1989
+ 51 1994
= 2043 447
refl 2042
law 2045
subst 2044 1989 1888 1993 2046
spec 1903 51 1909
subst 2041 2042 2029 2047 2048
refl 2037
law 2050
subst 2040 2036 2029 2049 2051
+ 2026 1
+ 112 113
= 2053 2054
+ 127 5
+ 2056 1
= 2057 1904
all 2058
spec 23 17 1387
spec 2059 17 2060
spec 2055 1439 2061
subst 2028 2037 2030 2052 2062
subst 2028 2030 1884 2035 2063
+ 1882 341
+ 2026 341
= 2066 2053
refl 2065
law 2068
subst 2067 341 1439 1460 2069
+ 1 341
= 1880 2071
= 1879 1
* 1439 17
* 1439 112
= 2075 1
+ 1935 1935
+ 1937 1937
= 2078 1
+ 17 1935
+ 112 1937
= 2081 113
refl 2080
law 2083
subst 2082 1935 17 1943 2084
= 2078 1947
refl 2077
law 2087
subst 2086 1935 17 1943 2088
subst 2079 2080 1882 2085 2089
spec 1975 17 1981
subst 2076 2077 1882 2090 2091
= 1879 1034
refl 1877
law 2094
subst 2093 341 1439 1460 2095
subst 2073 2074 1882 2092 2096
refl 1878
law 2098
subst 2072 1877 1882 2097 2099
subst 1881 2065 2025 2070 2100
subst 1881 2025 1884 2064 2101
subst 1881 1884 1848 2024 2102
imp 1191 1246
all 2104
all 2105
s 953
+ 2107 1
= 2108 1199
imp 2109 89
all 2110
imp 2111 89
+ 1204 953
= 17 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2112 2118
imp 2119 89
imp 2120 89
imp 2106 2121
imp 2122 89
imp 2123 89
imp 357 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
= 386 1199
imp 2133 89
all 2134
imp 2135 89
+ 1204 112
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 2144 89
imp 2106 2145
imp 2146 89
imp 2147 89
imp 357 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
* 341 794
+ 2157 341
= 169 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 1246
all 2163
all 2164
* 127 112
s 2166
+ 2167 1
+ 1226 341
s 2169
* 2170 5
s 2171
= 2168 2172
imp 2173 89
all 2174
imp 2175 89
* 1 2172
+ 2177 2166
= 17 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2176 2183
imp 2184 89
imp 2185 89
imp 2165 2186
imp 2187 89
imp 2188 89
imp 357 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2156 2197
* 341 827
+ 2199 362
= 169 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 1246
all 2205
all 2206
+ 1499 127
s 2208
* 2209 5
s 2210
= 1116 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 1114
= 17 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2224 89
imp 2207 2225
imp 2226 89
imp 2227 89
imp 357 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 1551 2236
all 2237
= 169 2157
imp 2239 89
all 2240
imp 2241 89
imp 2242 1246
all 2243
all 2244
s 1226
* 2246 5
s 2247
= 386 2248
imp 2249 89
all 2250
imp 2251 89
* 1 2248
+ 2253 112
= 17 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2252 2259
imp 2260 89
imp 2261 89
imp 2245 2262
imp 2263 89
imp 2264 89
imp 357 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
v n10
* 341 2274
+ 2275 362
= 169 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 1246
all 2281
all 2282
+ 2157 127
s 2284
* 2285 5
s 2286
= 1116 2287
imp 2288 89
all 2289
imp 2290 89
* 1 2287
+ 2292 1114
= 17 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
imp 2300 89
imp 2283 2301
imp 2302 89
imp 2303 89
imp 357 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 1551 2312
all 2313
all 2314
imp 2273 2315
imp 1110 1246
all 2317
all 2318
imp 2319 1134
imp 2320 89
imp 2321 89
imp 357 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 1551 2330
all 2331
all 2332
imp 1551 2333
all 2334
spec 1151 341 1387
spec 2335 1877 2336
spec 2316 1 2337
mp 1535 2338 1387
spec 2238 341 2339
spec 2198 953 2340
* 341 341
= 2342 1
+ 51 1439
+ 51 2344
= 1 953
= 953 1
+ 2344 51
= 2348 1
+ 1439 51
+ 51 2350
= 2351 447
+ 1439 1
+ 51 447
= 2353 2354
spec 1920 51 1921
spec 2355 51 2356
refl 2351
law 2358
subst 2352 2350 2344 2357 2359
+ 2344 1
+ 51 2353
= 2361 2362
spec 1920 1439 1921
spec 2363 51 2364
subst 2349 2351 2345 2360 2365
s 2344
= 1 2348
+ 2344 0
s 2369
= 2370 193
add0 2344
law 2372
refl 2370
law 2374
subst 2371 2369 2344 2373 2375
addS 2344 0
law 2377
subst 2349 2370 2367 2376 2378
refl 2348
law 2380
subst 2368 2348 2367 2379 2381
= 953 193
= 952 1
s 1439
= 1 2350
= 2350 1
+ 1439 0
s 2388
= 2389 193
add0 1439
law 2391
refl 2389
law 2393
subst 2390 2388 1439 2392 2394
addS 1439 0
law 2396
subst 2387 2389 2385 2395 2397
refl 2350
law 2399
subst 2386 2350 2385 2398 2400
= 952 193
refl 952
law 2403
subst 2402 341 1439 1460 2404
subst 2384 2385 2350 2401 2405
subst 2384 2350 2344 2357 2406
refl 953
law 2408
subst 2383 952 2344 2407 2409
subst 2347 2367 2348 2382 2410
subst 2347 2348 2345 2366 2411
subst 2346 953 2345 2412 2409
* 1439 1439
= 2414 1
+ 1439 1439
spec 2355 1439 2356
* 51 1439
+ 2418 2418
= 2419 1
+ 1439 2418
= 2421 2353
= 2418 1
+ 1934 1934
= 2424 1
+ 51 1934
= 2426 447
refl 2426
law 2428
subst 2427 1934 51 1949 2429
+ 1 1934
= 2424 2431
refl 2424
law 2433
subst 2432 1934 51 1949 2434
subst 2425 2426 1439 2430 2435
spec 1956 51 1962
subst 2423 2424 1439 2436 2437
refl 2421
law 2439
subst 2422 2418 1439 2438 2440
+ 1 2418
= 2419 2442
refl 2419
law 2444
subst 2443 2418 1439 2438 2445
subst 2420 2421 2416 2441 2446
spec 1975 1439 1981
subst 2415 2419 2416 2447 2448
subst 2415 2416 2345 2417 2449
* 1439 341
= 2451 1476
refl 2451
law 2453
subst 2452 341 1439 1460 2454
* 1 341
= 2342 2456
refl 2342
law 2458
subst 2457 341 1439 1460 2459
subst 2343 2451 2414 2455 2460
subst 2343 2414 2345 2450 2461
subst 2343 2345 953 2413 2462
spec 1224 341 1387
subst 2156 2342 953 2463 2464
mp 2132 2341 2465
subst 1876 1878 1848 2103 2466
mp 1686 1852 2467
mp 1659 2468 1387
+ 953 1
= 2470 953
imp 2471 89
all 2472
imp 2473 89
+ 1566 1
= 2475 5
imp 2476 89
all 2477
imp 2478 89
+ 1583 1
= 2480 17
imp 2481 89
all 2482
imp 2483 89
= 2470 5
imp 2485 89
all 2486
imp 2487 89
= 1589 69
imp 2489 89
all 2490
imp 2491 89
imp 2488 2492
imp 2484 2493
* 225 225
* 341 2495
+ 2496 51
+ 2497 1
= 2498 112
imp 2499 89
all 2500
imp 2501 89
* 2497 17
+ 2503 1
= 2504 148
imp 2505 89
all 2506
imp 2507 89
imp 108 2508
imp 2502 2509
all 2510
* 362 362
* 341 2512
+ 2513 51
+ 2514 1
= 2515 112
imp 2516 89
all 2517
imp 2518 89
* 2514 17
+ 2520 1
= 2521 148
imp 2522 89
all 2523
imp 2524 89
imp 108 2525
imp 2519 2526
all 2527
all 2528
spec 157 1281 1387
spec 2529 1 2530
spec 2511 953 2531
spec 2494 953 2532
= 2480 5
imp 2534 89
all 2535
imp 2536 89
imp 2273 2537
spec 2538 1 1387
mp 1535 2539 1387
mp 2479 2533 2540
spec 92 953 1387
mp 2474 2541 2542
subst 1593 1621 5 2469 2543
mp 1572 1620 2544
mp 1564 1387 2545
intro 2546
gen 2547
mp 1537 1556 2548
intro 2549
dne 2550
intro 2551
gen 2552
intro 2553
gen 2554
mp 1337 1498 2555
intro 2556
imp 1156 382
all 2558
all 2559
imp 2560 1175
imp 2561 89
imp 2562 89
imp 357 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 1191 382
all 2572
all 2573
* 112 127
s 2575
+ 2576 1
= 2577 1199
imp 2578 89
all 2579
imp 2580 89
+ 1204 2575
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 2589 89
imp 2574 2590
imp 2591 89
imp 2592 89
imp 357 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2571 2601
spec 934 1 1387
spec 933 51 2603
spec 2602 1 2604
spec 1186 1 1387
mp 1186 2605 2606
gen 2607
mp 1225 2557 2608
intro 2609
spec 56 1 1387
= 2577 1161
imp 2612 89
all 2613
imp 2614 89
+ 1166 2575
= 17 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 89
imp 2560 2624
imp 2625 89
imp 2626 89
imp 357 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 410 2635
spec 933 0 2603
spec 2636 51 2637
spec 445 1 1387
mp 445 2638 2639
subst 2571 55 1 2611 2640
gen 2641
mp 1187 2610 2642
intro 2643
imp 897 1091
all 2645
all 2646
imp 2647 972
imp 2648 89
imp 2649 89
imp 357 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
+ 794 893
= 169 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 1091
all 2664
all 2665
+ 362 223
s 2667
* 2668 5
s 2669
= 1116 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 1114
= 17 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
imp 2683 89
imp 2666 2684
imp 2685 89
imp 2686 89
imp 357 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2658 2695
all 2696
imp 1147 2697
all 2698
imp 361 1003
all 2700
all 2701
imp 2702 399
imp 2703 89
imp 2704 89
imp 357 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
+ 698 0
= 169 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 1003
all 2719
all 2720
+ 225 0
s 2722
* 2723 5
s 2724
= 2168 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 2166
= 17 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
imp 2738 89
imp 2721 2739
imp 2740 89
imp 2741 89
imp 357 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2713 2750
all 2751
ind 1147
+ 794 0
= 169 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 1091
all 2759
all 2760
+ 362 0
s 2762
* 2763 5
s 2764
= 386 2765
imp 2766 89
all 2767
imp 2768 89
* 1 2765
+ 2770 112
= 17 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2769 2776
imp 2777 89
imp 2778 89
imp 2761 2779
imp 2780 89
imp 2781 89
imp 357 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
= 1 69
= 70 17
imp 361 1091
all 2793
all 2794
imp 2795 399
imp 2796 89
imp 2797 89
imp 357 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 411
spec 413 112 1387
spec 2807 1 2808
mp 2713 2809 1387
subst 1390 1 51 2810 1468
spec 53 5 1387
subst 2792 51 1 2811 2812
refl 59
law 2814
subst 2791 59 5 2813 2815
imp 691 1091
all 2817
all 2818
+ 226 1
= 2820 1412
imp 2821 89
all 2822
imp 2823 89
+ 1417 225
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2824 2830
imp 2831 89
imp 2832 89
imp 2819 2833
imp 2834 89
imp 2835 89
imp 357 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
= 1 1999
refl 1997
law 2846
subst 2845 1997 17 2003 2847
subst 2844 17 1997 2848 1387
subst 2790 5 59 2816 2849
intro 2850
gen 2851
mp 2752 2753 2852
* 5 2274
s 2854
+ 2855 1
= 2856 368
imp 2857 89
all 2858
imp 2859 89
+ 373 2854
= 127 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2860 2866
imp 2867 89
imp 292 2868
imp 987 2869
all 2870
all 2871
imp 2872 1022
imp 2873 89
imp 2874 89
imp 357 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
* 1 225
= 5 2884
imp 2885 89
imp 2883 2886
imp 2887 89
imp 2888 89
all 2889
= 169 1622
imp 2891 89
all 2892
imp 2893 89
imp 2894 2869
all 2895
all 2896
s 226
* 2898 5
s 2899
= 386 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 112
= 17 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
imp 2913 89
imp 2897 2914
imp 2915 89
imp 2916 89
imp 357 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
= 169 794
imp 2926 89
all 2927
imp 2928 89
v n11
* 5 2930
s 2931
+ 2932 1
= 2933 368
imp 2934 89
all 2935
imp 2936 89
+ 373 2931
= 127 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2937 2943
imp 2944 89
imp 292 2945
imp 2929 2946
all 2947
all 2948
* 893 5
s 2950
= 386 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 112
= 17 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
imp 2964 89
imp 2949 2965
imp 2966 89
imp 2967 89
imp 357 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
* 1 362
= 5 2977
imp 2978 89
imp 2976 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2925 2984
imp 897 2946
all 2986
all 2987
imp 2988 972
imp 2989 89
imp 2990 89
imp 357 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
v n12
* 5 3000
s 3001
+ 3002 1
= 3003 368
imp 3004 89
all 3005
imp 3006 89
+ 373 3001
= 127 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 292 3015
imp 987 3016
all 3017
all 3018
imp 3019 1022
imp 3020 89
imp 3021 89
imp 357 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
* 1 698
= 5 3031
imp 3032 89
imp 3030 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 2999 3038
all 3039
spec 1044 127 1387
spec 3040 5 3041
spec 2985 1 3042
mp 2658 3043 1387
+ 827 1622
= 169 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 2869
all 3050
all 3051
* 362 127
s 3053
+ 3054 1
+ 698 226
s 3056
* 3057 5
s 3058
= 3055 3059
imp 3060 89
all 3061
imp 3062 89
* 1 3059
+ 3064 3053
= 17 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 3063 3070
imp 3071 89
imp 3072 89
imp 3052 3073
imp 3074 89
imp 3075 89
imp 357 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
+ 2274 1687
= 169 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 2946
all 3090
all 3091
s 2659
* 3093 5
s 3094
= 386 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 112
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
imp 3108 89
imp 3092 3109
imp 3110 89
imp 3111 89
imp 357 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
* 469 225
* 127 5
* 3122 362
= 3123 1
* 112 2884
* 127 363
* 127 1
= 3126 3127
= 1 17
refl 5
law 3130
subst 3129 5 2884 1387 3131
refl 3125
law 3133
subst 3128 2884 5 3132 3134
* 1 901
= 1 3126
= 3126 1
* 1034 225
* 5 127
* 3140 1
* 5 3127
= 3141 3142
spec 86 1 1387
spec 85 112 3144
spec 3143 225 3145
= 3123 2977
* 1 127
= 3127 3148
spec 66 112 1387
spec 3149 1 3150
refl 3121
law 3152
subst 3147 469 1034 3151 3153
= 1 3123
* 3122 1
* 127 59
= 3156 3157
* 225 5
* 3159 1
* 225 59
= 3160 3161
all 3162
spec 86 112 1387
spec 3163 1 3164
spec 3158 225 3165
subst 3155 3121 3125 3166 3153
subst 3138 3121 3139 3154 3167
subst 3138 3139 3136 3146 3168
subst 3137 3125 3136 3169 3134
subst 3124 3139 3136 3146 3154
subst 3124 3136 3125 3170 3171
subst 3124 3125 148 3135 3172
imp 691 2946
all 3174
all 3175
* 698 127
* 3177 827
s 3178
+ 3179 1
= 3180 1412
imp 3181 89
all 3182
imp 3183 89
+ 1417 3178
= 17 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3184 3190
imp 3191 89
imp 3192 89
imp 3176 3193
imp 3194 89
imp 3195 89
imp 357 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
s 133
+ 127 168
+ 225 112
s 3207
= 3208 1
+ 17 127
+ 51 3210
+ 225 246
= 1 3212
= 3212 1
+ 127 1888
+ 225 1890
= 3216 1
+ 51 133
+ 51 3207
= 3219 447
+ 225 1
+ 1 225
= 3221 3222
spec 15 127 1387
spec 3223 17 3224
refl 3218
law 3226
subst 3220 133 3210 3225 3227
+ 225 447
+ 51 3221
= 3229 3230
+ 362 8
+ 362 1
+ 5 3233
= 3232 3234
all 3235
spec 34 127 1387
spec 3236 51 3237
spec 3231 17 3238
subst 3217 3218 3211 3228 3239
= 3212 3221
refl 3206
law 3242
subst 3241 168 1888 2013 3243
subst 3214 3215 3211 3240 3244
subst 3213 3206 3211 3245 3243
+ 3210 51
+ 112 225
+ 3248 51
= 3249 1
+ 51 127
+ 17 3251
spec 1903 127 1909
+ 127 51
+ 17 3254
+ 225 51
+ 112 3256
= 3257 113
spec 3223 51 3224
refl 3255
law 3260
subst 3258 3254 3251 3259 3261
+ 3248 1
+ 112 3221
= 3263 3264
spec 2059 127 2060
spec 3265 51 3266
subst 3250 3255 3252 3262 3267
subst 3250 3252 3211 3253 3268
s 3210
= 1 3249
+ 3210 0
s 3272
+ 3248 0
s 3274
= 3275 193
add0 3210
law 3277
refl 3273
law 3279
subst 3276 3272 3210 3278 3280
addS 3210 0
law 3282
subst 3250 3273 3270 3281 3283
refl 3247
law 3285
subst 3271 3247 3270 3284 3286
= 3208 193
refl 3205
law 3289
subst 3288 133 3210 3225 3290
subst 3209 3270 3247 3287 3291
subst 3209 3247 3211 3269 3292
subst 3209 3211 3206 3246 3293
+ 827 698
= 169 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 2869
all 3300
all 3301
* 362 112
s 3303
+ 3304 1
+ 698 225
s 3306
* 3307 5
s 3308
= 3305 3309
imp 3310 89
all 3311
imp 3312 89
* 1 3309
+ 3314 3303
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3313 3320
imp 3321 89
imp 3322 89
imp 3302 3323
imp 3324 89
imp 3325 89
imp 357 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
+ 2274 794
= 169 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 2946
all 3340
all 3341
s 1106
* 3343 5
s 3344
= 386 3345
imp 3346 89
all 3347
imp 3348 89
* 1 3345
+ 3350 112
= 17 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3349 3356
imp 3357 89
imp 3358 89
imp 3342 3359
imp 3360 89
imp 3361 89
imp 357 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
s 3335
= 169 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 2946
all 3376
all 3377
* 112 827
s 3379
+ 3380 1
s 3343
* 3382 5
s 3383
= 3381 3384
imp 3385 89
all 3386
imp 3387 89
* 1 3384
+ 3389 3379
= 17 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3388 3395
imp 3396 89
imp 3397 89
imp 3378 3398
imp 3399 89
imp 3400 89
imp 357 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3370 3409
imp 787 3016
all 3411
all 3412
imp 3413 881
imp 3414 89
imp 3415 89
imp 357 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 897 3016
all 3425
all 3426
* 112 2274
s 3428
+ 3429 1
= 3430 906
imp 3431 89
all 3432
imp 3433 89
+ 911 3428
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3434 3440
imp 3441 89
imp 3442 89
imp 3427 3443
imp 3444 89
imp 3445 89
imp 357 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3424 3454
all 3455
spec 934 225 1387
spec 3456 133 3457
spec 3410 469 3458
* 698 112
s 3460
+ 3461 1
= 3462 3345
imp 3463 89
all 3464
imp 3465 89
+ 3350 3460
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3466 3472
imp 3473 89
imp 3474 89
imp 3342 3475
imp 3476 89
imp 3477 89
imp 357 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 2976 3486
spec 3487 1 1387
mp 2883 3488 1387
mp 3334 3459 3489
subst 3204 3205 3206 3294 3490
subst 3120 3121 148 3173 3491
intro 3492
mp 2885 1387 1387
intro 3494
intro 3495
mp 2887 1387 3496
intro 3497
dne 3498
mp 2885 3493 3499
intro 3500
mp 2883 1387 1387
intro 3502
intro 3503
mp 2887 1387 3504
intro 3505
dne 3506
mp 2883 3501 3507
intro 3508
mp 2888 3509 1387
mp 3084 1387 3510
intro 3511
gen 3512
mp 2890 3044 3513
intro 3514
dne 3515
intro 3516
gen 3517
intro 3518
gen 3519
mp 2699 2853 3520
intro 3521
gen 3522
gen 3523
gen 3524
mp 1152 2644 3525
intro 3526
imp 2894 1003
all 3528
all 3529
= 224 2900
imp 3531 89
all 3532
imp 3533 89
+ 2905 127
= 17 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3534 3540
imp 3541 89
imp 3542 89
imp 3530 3543
imp 3544 89
imp 3545 89
imp 357 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3530 2914
imp 3555 89
imp 3556 89
imp 357 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 104
imp 3554 3566
all 3567
all 3568
imp 1073 3569
all 3570
imp 361 877
all 3572
all 3573
= 224 344
imp 3575 89
all 3576
imp 3577 89
+ 349 127
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3578 3584
imp 3585 89
imp 3586 89
imp 3574 3587
imp 3588 89
imp 3589 89
imp 357 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3574 399
imp 3599 89
imp 3600 89
imp 357 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 104
imp 3598 3610
all 3611
all 3612
ind 1073
= 17 1
imp 2713 411
spec 413 17 1387
spec 3616 1 3617
mp 3609 3618 1387
subst 1390 1 51 3619 1468
spec 3616 5 3617
mp 3598 3621 1387
subst 3615 51 1 3620 3622
intro 3623
intro 3624
gen 3625
gen 3626
mp 3613 3614 3627
imp 2929 1091
all 3629
all 3630
imp 3631 2965
imp 3632 89
imp 3633 89
imp 357 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 17 3148
imp 3643 89
imp 3642 3644
imp 3645 89
imp 3646 89
all 3647
= 169 1687
imp 3649 89
all 3650
imp 3651 89
imp 3652 1091
all 3653
all 3654
s 893
* 3656 5
s 3657
= 386 3658
imp 3659 89
all 3660
imp 3661 89
* 1 3658
+ 3663 112
= 17 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3662 3669
imp 3670 89
imp 3671 89
imp 3655 3672
imp 3673 89
imp 3674 89
imp 357 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
= 169 827
imp 3684 89
all 3685
imp 3686 89
imp 3687 2869
all 3688
all 3689
* 1622 5
s 3691
= 386 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 112
= 17 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
imp 3705 89
imp 3690 3706
imp 3707 89
imp 3708 89
imp 357 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 2886
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3683 3722
imp 897 2869
all 3724
all 3725
imp 3726 972
imp 3727 89
imp 3728 89
imp 357 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 987 2946
all 3738
all 3739
imp 3740 1022
imp 3741 89
imp 3742 89
imp 357 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 2979
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3737 3756
all 3757
spec 1044 112 1387
spec 3758 17 3759
spec 3723 5 3760
mp 3554 3761 1387
= 17 2884
imp 3763 89
imp 3717 3764
imp 3765 89
imp 3766 89
all 3767
= 224 3658
imp 3769 89
all 3770
imp 3771 89
+ 3663 127
= 17 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3772 3778
imp 3779 89
imp 3780 89
imp 3655 3781
imp 3782 89
imp 3783 89
imp 357 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
= 169 1755
imp 3793 89
all 3794
imp 3795 89
imp 3796 2869
all 3797
all 3798
s 1622
* 3800 5
s 3801
= 386 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 112
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 89
imp 3799 3816
imp 3817 89
imp 3818 89
imp 357 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
= 169 2274
imp 3828 89
all 3829
imp 3830 89
imp 3831 2946
all 3832
all 3833
* 1687 5
s 3835
= 386 3836
imp 3837 89
all 3838
imp 3839 89
* 1 3836
+ 3841 112
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3840 3847
imp 3848 89
imp 3849 89
imp 3834 3850
imp 3851 89
imp 3852 89
imp 357 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 2979
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3827 3866
spec 3040 112 3041
spec 3867 5 3868
mp 3792 3869 1387
= 112 17
= 127 1
* 17 362
= 3873 1
= 1 112
mp 3763 1387 1387
intro 3876
intro 3877
mp 3765 1387 3878
intro 3879
dne 3880
refl 17
law 3882
subst 3875 17 2884 3881 3883
= 3873 2977
= 224 3692
imp 3886 89
all 3887
imp 3888 89
+ 3697 127
= 17 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3889 3895
imp 3896 89
imp 3897 89
imp 3690 3898
imp 3899 89
imp 3900 89
imp 357 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
= 2820 3836
imp 3910 89
all 3911
imp 3912 89
+ 3841 225
= 17 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3913 3919
imp 3920 89
imp 3921 89
imp 3834 3922
imp 3923 89
imp 3924 89
imp 357 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3861 3615
imp 3933 3934
= 169 2930
imp 3936 89
all 3937
imp 3938 89
imp 3939 3016
all 3940
all 3941
* 1755 5
s 3943
= 224 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 127
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
imp 3957 89
imp 3942 3958
imp 3959 89
imp 3960 89
imp 357 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
= 386 3944
imp 3970 89
all 3971
imp 3972 89
+ 3949 112
= 17 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3973 3979
imp 3980 89
imp 3981 89
imp 3942 3982
imp 3983 89
imp 3984 89
imp 357 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 104
imp 3969 3994
all 3995
spec 3996 5 1387
spec 3935 1 3997
= 112 415
imp 3999 89
imp 3909 4000
mp 3909 1387 1387
intro 4002
intro 4003
mp 4001 1387 4004
intro 4005
dne 4006
mp 3909 3998 4007
mp 3717 1387 1387
intro 4009
intro 4010
mp 3765 1387 4011
intro 4012
dne 4013
mp 3717 4008 4014
refl 415
law 4016
subst 3885 5 1 4015 4017
subst 3874 2884 17 3884 4018
mp 3999 1387 1387
intro 4020
intro 4021
mp 4001 1387 4022
intro 4023
dne 4024
subst 3872 415 17 4019 4025
mp 3871 1387 4026
intro 4027
gen 4028
mp 3768 3870 4029
intro 4030
dne 4031
mp 37 1387 4032
intro 4033
gen 4034
mp 3648 3762 4035
intro 4036
dne 4037
intro 4038
intro 4039
gen 4040
gen 4041
intro 4042
gen 4043
mp 3571 3628 4044
gen 4045
mp 1075 3527 4046
intro 4047
imp 3648 89
= 112 2884
imp 4050 89
imp 3717 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
* 226 17
s 4057
= 7 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 5
= 112 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
imp 4071 89
all 4072
= 225 285
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 283 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
all 4083
spec 535 5 1387
spec 4084 1 4085
spec 533 112 4086
= 127 2977
imp 4088 89
imp 3861 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
spec 4092 1 1387
= 127 350
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 348 4100
imp 4101 89
= 362 285
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 283 4107
imp 4108 89
= 362 1083
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 1082 4114
imp 4115 89
imp 4109 4116
imp 2929 4117
all 4118
all 4119
= 169 2951
imp 4121 89
all 4122
imp 4123 89
+ 2956 17
= 127 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 89
imp 4120 4133
imp 4134 89
imp 4135 89
imp 4102 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
spec 3715 17 1387
s 1935
= 342 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 51
= 112 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
* 366 127
s 4157
= 990 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 988
= 225 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
imp 851 4171
imp 987 4172
all 4173
all 4174
imp 4175 4072
imp 4176 89
imp 4177 89
imp 4156 4178
imp 4179 89
spec 4139 5 1387
mp 4156 1387 1387
= 386 1687
imp 4183 89
all 4184
imp 4185 89
= 7 579
imp 4187 89
all 4188
imp 4189 89
* 1 579
+ 4191 5
= 362 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
s 246
* 4200 225
s 4201
= 1078 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 1076
= 362 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
imp 4199 4215
imp 4186 4216
* 366 362
s 4218
= 2856 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 2854
= 698 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 707 4232
imp 3796 4233
all 4234
spec 4235 5 1387
spec 4217 1 4236
+ 698 1
= 4238 1622
imp 4239 89
all 4240
imp 4241 89
= 386 794
imp 4243 89
all 4244
imp 4245 89
+ 794 1
= 4247 5
imp 4248 89
all 4249
imp 4250 89
= 386 5
imp 4252 89
all 4253
imp 4254 89
imp 4251 4255
imp 4246 4256
= 224 17
imp 4258 89
all 4259
imp 4260 89
= 224 5
imp 4262 89
all 4263
imp 4264 89
imp 108 4265
imp 4261 4266
all 4267
spec 125 6 1387
spec 4268 362 4269
spec 4257 893 4270
mp 987 4271 1387
spec 102 362 1387
mp 4242 4272 4273
mp 2894 4237 4274
mp 851 4275 1387
intro 4276
intro 4277
gen 4278
gen 4279
mp 4175 1387 4280
mp 4071 4281 1387
intro 4282
mp 4177 4182 4283
intro 4284
mp 4180 4181 4285
intro 4286
mp 4141 4142 4287
intro 4288
mp 3717 1387 4289
* 2898 17
s 4291
= 365 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 363
= 112 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
= 224 4292
imp 4306 89
all 4307
imp 4308 89
+ 4297 127
= 112 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4309 4315
imp 4316 89
* 3656 112
s 4318
= 2820 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 225
= 127 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
= 7 4319
imp 4333 89
all 4334
imp 4335 89
+ 4324 5
= 127 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4336 4342
imp 4343 89
imp 4344 3872
imp 4332 4345
* 3800 127
s 4347
= 169 4348
imp 4349 89
all 4350
imp 4351 89
* 1 4348
+ 4353 17
= 225 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4352 4359
imp 4360 89
= 7 4348
imp 4362 89
all 4363
imp 4364 89
+ 4353 5
= 225 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4365 4371
imp 4372 89
imp 4373 104
imp 4361 4374
all 4375
= 169 579
imp 4377 89
all 4378
imp 4379 89
+ 4191 17
= 362 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4380 4386
imp 4387 89
imp 4199 104
imp 4388 4389
all 4390
all 4391
= 698 314
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 312 4397
imp 4398 89
= 698 326
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 325 4404
imp 4405 89
imp 4406 104
imp 4399 4407
all 4408
all 4409
all 4410
spec 339 17 1387
spec 4411 5 4412
spec 4392 223 4413
spec 4376 112 4414
spec 4346 2884 4415
mp 4317 4416 1387
= 2820 226
imp 4418 89
all 4419
imp 4420 89
+ 893 1
= 4422 893
imp 4423 89
all 4424
imp 4425 89
* 893 112
s 4427
= 7 4428
imp 4429 89
all 4430
imp 4431 89
* 1 4428
+ 4433 5
= 127 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4432 4439
imp 4440 89
= 864 4319
imp 4442 89
all 4443
imp 4444 89
+ 4324 862
= 127 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4441 4453
imp 4426 4454
imp 2894 4172
all 4456
spec 4457 127 1387
spec 4455 1 4458
spec 92 223 1387
mp 4421 4459 4460
mp 4071 4461 1387
mp 4305 4417 4462
mp 4050 4290 4463
intro 4464
mp 4053 4095 4465
intro 4466
mp 4094 1387 4467
intro 4468
gen 4469
mp 4073 4087 4470
intro 4471
dne 4472
intro 4473
mp 971 1387 1387
intro 4475
intro 4476
mp 973 1387 4477
intro 4478
dne 4479
mp 971 4474 4480
intro 4481
mp 900 1387 1387
intro 4483
intro 4484
mp 973 1387 4485
intro 4486
dne 4487
mp 900 4482 4488
intro 4489
mp 974 1387 1387
intro 4491
intro 4492
mp 976 1387 4493
intro 4494
dne 4495
mp 974 4490 4496
intro 4497
mp 357 1387 1387
intro 4499
intro 4500
mp 976 1387 4501
intro 4502
dne 4503
mp 357 4498 4504
intro 4505
mp 977 4506 1387
mp 4056 1387 4507
intro 4508
gen 4509
mp 979 1387 4510
intro 4511
dne 4512
mp 4049 1387 4513
intro 4514
gen 4515
mp 982 1387 4516
intro 4517
dne 4518
intro 4519
gen 4520
gen 4521
gen 4522
mp 1045 4048 4523
intro 4524
+ 950 952
* 953 5
+ 4526 4527
+ 4528 1
= 4529 954
imp 4530 89
all 4531
imp 4532 89
= 949 4528
imp 4534 89
all 4535
imp 4536 89
+ 1280 952
* 953 17
+ 4538 4539
= 1329 4540
imp 4541 89
all 4542
imp 4543 89
+ 4540 1
= 4545 5
imp 4546 89
all 4547
imp 4548 89
imp 4549 1333
imp 4544 4550
* 1 1
* 341 4552
+ 4553 51
* 4554 953
= 1560 5
imp 4556 89
all 4557
imp 4558 89
imp 108 4559
imp 1564 4560
all 4561
+ 4553 952
* 953 1
+ 4563 4564
* 193 193
* 341 4566
+ 4567 51
spec 125 4568 1387
spec 4562 4565 4569
spec 4551 4555 4570
= 4568 4565
= 948 1
imp 4573 1333
spec 110 4568 1387
spec 4574 4565 4575
+ 4552 4552
+ 1 4577
+ 1 4578
+ 1 4579
+ 1 4580
+ 51 4581
+ 51 4582
+ 51 4583
= 1 4528
= 4528 1
+ 51 4577
+ 51 4587
+ 51 4588
+ 1 1
+ 1 4590
+ 1 4591
+ 4589 4592
+ 539 539
+ 51 4594
+ 51 4595
+ 51 4596
+ 5 5
+ 5 4598
+ 5 4599
+ 4597 4600
= 4601 1
+ 4588 4592
+ 51 4603
+ 4596 4600
+ 51 4605
= 4606 447
= 4605 1
+ 4587 4592
+ 51 4609
+ 4595 4600
+ 51 4611
= 4612 447
= 4611 1
+ 4577 4592
+ 51 4615
+ 4594 4600
+ 51 4617
= 4618 447
= 4617 1
+ 1 4552
+ 1 4621
+ 1 4622
+ 1 4623
+ 4552 4624
+ 5 539
+ 5 4626
+ 5 4627
+ 5 4628
+ 539 4629
= 4630 1
+ 4552 4623
+ 1 4632
+ 539 4628
+ 5 4634
= 4635 8
= 4634 1
+ 4552 4622
+ 1 4638
+ 539 4627
+ 5 4640
= 4641 8
= 4640 1
+ 4552 4621
+ 1 4644
+ 539 4626
+ 5 4646
= 4647 8
+ 539 8
+ 539 1
+ 5 4650
= 4649 4651
+ 1279 8
+ 1279 1
+ 5 4654
= 4653 4655
all 4656
spec 34 4552 1387
spec 4657 1 4658
spec 4652 4552 4659
refl 4645
law 4661
subst 4648 4644 4578 4660 4662
spec 4652 4621 4659
subst 4643 4645 4579 4663 4664
refl 4639
law 4666
subst 4642 4638 4579 4665 4667
spec 4652 4622 4659
subst 4637 4639 4580 4668 4669
refl 4633
law 4671
subst 4636 4632 4580 4670 4672
spec 4652 4623 4659
subst 4631 4633 4581 4673 4674
+ 4552 4592
+ 4552 4676
+ 539 4600
+ 539 4678
= 4679 4650
= 4678 1
+ 4552 4591
+ 1 4682
+ 539 4599
+ 5 4684
= 4685 8
= 4684 1
+ 4552 4590
+ 1 4688
+ 539 4598
+ 5 4690
= 4691 8
= 4690 1
+ 4552 1
+ 1 4694
+ 539 5
+ 5 4696
= 4697 8
+ 1 539
= 4650 4699
spec 15 4552 1387
spec 4700 1 4701
refl 4695
law 4703
subst 4698 4694 4621 4702 4704
spec 4652 1 4659
subst 4693 4695 4622 4705 4706
refl 4689
law 4708
subst 4692 4688 4622 4707 4709
spec 4652 4590 4659
subst 4687 4689 4623 4710 4711
refl 4683
law 4713
subst 4686 4682 4623 4712 4714
spec 4652 4591 4659
subst 4681 4683 4624 4715 4716
refl 4677
law 4718
subst 4680 4676 4624 4717 4719
+ 4594 1
+ 539 4650
= 4721 4722
+ 1279 5
+ 4724 1
= 4725 4653
all 4726
spec 23 4552 1387
spec 4727 4552 4728
spec 4723 4592 4729
subst 4620 4677 4625 4720 4730
subst 4620 4625 4581 4675 4731
refl 4616
law 4733
subst 4619 4615 4581 4732 4734
+ 4595 1
+ 51 4721
= 4736 4737
spec 1920 4577 1921
spec 4738 4592 4739
subst 4614 4616 4582 4735 4740
refl 4610
law 4742
subst 4613 4609 4582 4741 4743
+ 4596 1
+ 51 4736
= 4745 4746
spec 1920 4587 1921
spec 4747 4592 4748
subst 4608 4610 4583 4744 4749
refl 4604
law 4751
subst 4607 4603 4583 4750 4752
+ 4597 1
+ 51 4745
= 4754 4755
spec 1920 4588 1921
spec 4756 4592 4757
subst 4602 4604 4584 4753 4758
+ 4589 4564
+ 4597 4527
= 4761 4754
= 4527 1
* 2345 1
* 2345 5
= 4765 1
* 2344 1
+ 55 4767
* 2344 5
+ 343 4769
= 4770 1
+ 1 4767
+ 5 4769
= 4773 8
= 4769 1
+ 55 1476
* 1439 5
+ 343 4777
= 4778 1
+ 1 1476
+ 5 4777
= 4781 8
= 4777 1
+ 343 343
= 4784 1
+ 1 55
+ 5 343
= 4787 8
refl 4786
law 4789
subst 4788 55 1 2611 4790
+ 1 343
= 4784 4792
refl 1974
law 4794
subst 4793 55 1 2611 4795
subst 4785 4786 4590 4791 4796
spec 1975 1 1981
subst 4783 1974 4590 4797 4798
refl 4780
law 4800
subst 4782 1476 4590 4799 4801
+ 1 4777
= 4778 4803
refl 4776
law 4805
subst 4804 55 1 2611 4806
subst 4779 4780 4591 4802 4807
= 4767 4776
spec 1979 1439 1980
spec 4809 1 4810
subst 4775 4776 4591 4808 4811
refl 4772
law 4813
subst 4774 4767 4591 4812 4814
+ 1 4769
= 4770 4816
refl 4768
law 4818
subst 4817 55 1 2611 4819
subst 4771 4772 4592 4815 4820
= 4764 4768
spec 1979 2344 1980
spec 4822 1 4823
subst 4766 4768 4592 4821 4824
= 4527 64
refl 4564
law 4827
subst 4826 953 2345 2412 4828
subst 4763 4764 4592 4825 4829
refl 4760
law 4831
subst 4762 4564 4592 4830 4832
+ 1 4527
= 4528 4834
= 4526 1
+ 4577 2344
+ 4594 2344
= 4838 1
+ 51 4552
+ 51 4840
+ 51 4841
+ 4552 4842
+ 51 539
+ 51 4844
+ 51 4845
+ 539 4846
= 4847 1
+ 4552 4841
+ 51 4849
+ 539 4845
+ 51 4851
= 4852 447
= 4851 1
+ 4552 4840
+ 51 4855
+ 539 4844
+ 51 4857
= 4858 447
+ 539 447
+ 51 4650
= 4860 4861
spec 4657 51 4658
spec 4862 4552 4863
refl 4856
law 4865
subst 4859 4855 4587 4864 4866
spec 4862 4840 4863
subst 4854 4856 4588 4867 4868
refl 4850
law 4870
subst 4853 4849 4588 4869 4871
spec 4862 4841 4863
subst 4848 4850 4589 4872 4873
+ 4552 2344
+ 4552 4875
+ 539 2344
+ 539 4877
= 4878 4650
= 4877 1
+ 4552 1439
+ 51 4881
+ 539 1439
+ 51 4883
= 4884 447
= 4883 1
+ 4552 51
+ 51 4887
+ 539 51
+ 51 4889
= 4890 447
spec 4700 51 4701
refl 4888
law 4893
subst 4891 4887 4840 4892 4894
spec 4862 51 4863
subst 4886 4888 4841 4895 4896
refl 4882
law 4898
subst 4885 4881 4841 4897 4899
spec 4862 1439 4863
subst 4880 4882 4842 4900 4901
refl 4876
law 4903
subst 4879 4875 4842 4902 4904
spec 4723 2344 4729
subst 4839 4876 4843 4905 4906
subst 4839 4843 4589 4874 4907
+ 4577 952
+ 4594 952
= 4910 4721
refl 4909
law 4912
subst 4911 952 2344 2407 4913
+ 1 952
= 4526 4915
= 950 1
* 1439 4552
* 1439 539
= 4919 1
* 51 4552
+ 4921 4921
* 51 539
+ 4923 4923
= 4924 1
+ 4552 4921
+ 539 4923
= 4927 4650
spec 56 4552 1387
refl 4926
law 4930
subst 4928 4921 4552 4929 4931
+ 1 4923
= 4924 4933
refl 4922
law 4935
subst 4934 4921 4552 4929 4936
subst 4925 4926 4577 4932 4937
spec 1975 4552 1981
subst 4920 4922 4577 4938 4939
* 1 539
= 950 4941
refl 4553
law 4943
subst 4942 341 1439 1460 4944
subst 4917 4918 4577 4940 4945
refl 4563
law 4947
subst 4916 4553 4577 4946 4948
subst 4836 4909 4837 4914 4949
subst 4836 4837 4589 4908 4950
refl 4565
law 4952
subst 4835 4563 4589 4951 4953
subst 4586 4760 4593 4833 4954
subst 4586 4593 4584 4759 4955
subst 4585 4565 4584 4956 4953
+ 4583 51
+ 5 4594
+ 5 4959
+ 5 4960
+ 5 4961
+ 51 4962
+ 51 4963
+ 4964 51
= 4965 1
+ 4582 51
+ 51 4967
+ 4963 51
+ 51 4969
= 4970 447
= 4969 1
+ 4581 51
+ 51 4973
+ 4962 51
+ 51 4975
= 4976 447
= 4975 1
+ 51 4580
+ 1 4979
+ 5 447
= 4981 1918
spec 34 1 1387
spec 33 51 4983
spec 4982 4580 4984
+ 4580 51
+ 1 4986
+ 4961 51
+ 5 4988
= 4989 8
= 4988 1
+ 51 4579
+ 1 4992
spec 4982 4579 4984
+ 4579 51
+ 1 4995
+ 4960 51
+ 5 4997
= 4998 8
= 4997 1
+ 51 4578
+ 1 5001
spec 4982 4578 4984
+ 4578 51
+ 1 5004
+ 4959 51
+ 5 5006
= 5007 8
= 5006 1
+ 1 4587
spec 4982 4577 4984
+ 4577 51
+ 1 5012
+ 4594 51
+ 5 5014
= 5015 8
= 5014 1
+ 4552 4887
+ 539 4889
= 5019 4650
refl 5018
law 5021
subst 5020 4887 4840 4892 5022
spec 4723 51 4729
subst 5017 5018 4855 5023 5024
subst 5017 4855 4587 4864 5025
refl 5013
law 5027
subst 5016 5012 4587 5026 5028
+ 4959 1
+ 5 4721
= 5030 5031
spec 23 1 1387
spec 22 4577 5033
spec 5032 51 5034
subst 5009 5013 5010 5029 5035
subst 5009 5010 5001 5011 5036
refl 5005
law 5038
subst 5008 5004 5001 5037 5039
+ 4960 1
+ 5 5030
= 5041 5042
spec 22 4578 5033
spec 5043 51 5044
subst 5000 5005 5002 5040 5045
subst 5000 5002 4992 5003 5046
refl 4996
law 5048
subst 4999 4995 4992 5047 5049
+ 4961 1
+ 5 5041
= 5051 5052
spec 22 4579 5033
spec 5053 51 5054
subst 4991 4996 4993 5050 5055
subst 4991 4993 4979 4994 5056
refl 4987
law 5058
subst 4990 4986 4979 5057 5059
+ 4962 1
+ 5 5051
= 5061 5062
spec 22 4580 5033
spec 5063 51 5064
subst 4978 4987 4980 5060 5065
subst 4978 4980 4582 4985 5066
refl 4974
law 5068
subst 4977 4973 4582 5067 5069
+ 4963 1
+ 51 5061
= 5071 5072
spec 1920 4581 1921
spec 5073 51 5074
subst 4972 4974 4583 5070 5075
refl 4968
law 5077
subst 4971 4967 4583 5076 5078
+ 4964 1
+ 51 5071
= 5080 5081
spec 1920 4582 1921
spec 5082 51 5083
subst 4966 4968 4584 5079 5084
= 948 1472
= 947 1
+ 51 4622
* 1439 5088
+ 51 4627
* 1439 5090
= 5091 1
+ 5088 5088
+ 5090 5090
= 5094 1
+ 4622 5088
+ 51 5096
+ 4627 5090
+ 51 5098
= 5099 447
= 5098 1
+ 4621 5088
+ 1 5102
+ 4626 5090
+ 5 5104
= 5105 8
= 5104 1
+ 4552 5088
+ 1 5108
+ 539 5090
+ 5 5110
= 5111 8
= 5110 1
+ 51 4638
+ 51 4640
= 5115 447
refl 5114
law 5117
subst 5116 4638 4579 4665 5118
spec 4862 4622 4863
subst 5113 5114 4992 5119 5120
refl 5109
law 5122
subst 5112 5108 4992 5121 5123
+ 4626 1
= 5125 4651
spec 22 4552 5033
spec 5126 5088 5127
subst 5107 5109 4993 5124 5128
subst 5107 4993 4979 4994 5129
refl 5103
law 5131
subst 5106 5102 4979 5130 5132
+ 4627 1
+ 5 5125
= 5134 5135
spec 22 4621 5033
spec 5136 5088 5137
subst 5101 5103 4980 5133 5138
subst 5101 4980 4582 4985 5139
refl 5097
law 5141
subst 5100 5096 4582 5140 5142
+ 5090 1
+ 51 5134
= 5144 5145
spec 1920 4622 1921
spec 5146 5088 5147
subst 5095 5097 4583 5143 5148
* 51 5088
+ 5150 5150
* 51 5090
+ 5152 5152
= 5153 1
+ 5088 5150
+ 5090 5152
= 5156 5144
= 5152 1
* 51 4622
+ 1934 5159
* 51 4627
+ 1934 5161
= 5162 1
+ 51 5159
+ 51 5161
= 5165 447
= 5161 1
* 51 4621
+ 55 5168
* 51 4626
+ 343 5170
= 5171 1
+ 1 5168
+ 5 5170
= 5174 8
= 5170 1
+ 55 4921
+ 343 4923
= 5178 1
+ 1 4921
+ 5 4923
= 5181 8
refl 5180
law 5183
subst 5182 4921 4552 4929 5184
= 5178 4933
refl 5177
law 5187
subst 5186 55 1 2611 5188
subst 5179 5180 4621 5185 5189
spec 1960 1 1961
spec 1959 4552 5191
subst 5176 5177 4621 5190 5192
refl 5173
law 5194
subst 5175 5168 4621 5193 5195
+ 1 5170
= 5171 5197
refl 5169
law 5199
subst 5198 55 1 2611 5200
subst 5172 5173 4622 5196 5201
spec 1959 4621 5191
subst 5167 5169 4622 5202 5203
refl 5164
law 5205
subst 5166 5159 4622 5204 5206
+ 1 5161
= 5162 5208
refl 5160
law 5210
subst 5209 1934 51 1949 5211
subst 5163 5164 5088 5207 5212
spec 1956 4622 1962
subst 5158 5160 5088 5213 5214
refl 5155
law 5216
subst 5157 5150 5088 5215 5217
+ 1 5152
= 5153 5219
refl 5151
law 5221
subst 5220 5150 5088 5215 5222
subst 5154 5155 5093 5218 5223
spec 1975 5088 1981
subst 5092 5151 5093 5224 5225
subst 5092 5093 4583 5149 5226
* 1439 4566
* 1439 946
= 5229 1476
= 946 1
* 447 447
* 1916 1916
= 5233 1
+ 447 4621
spec 1920 1 1921
spec 1919 4621 5236
* 1 447
+ 1954 5238
* 51 1916
* 5 1916
+ 5240 5241
= 5242 1
+ 447 5238
+ 1916 5241
= 5245 1917
= 5241 1
+ 52 4552
* 5 51
+ 5249 539
= 5250 4699
spec 53 1 1387
refl 5248
law 5253
subst 5251 52 1 5252 5254
* 5 447
+ 5249 59
= 5256 5257
spec 74 1 1387
spec 73 51 5259
spec 5258 1 5260
subst 5247 5248 4621 5255 5261
refl 5244
law 5263
subst 5246 5238 4621 5262 5264
+ 1 5241
= 5242 5266
= 5240 1
+ 1934 343
= 5269 1
+ 51 55
+ 51 343
= 5272 447
refl 5271
law 5274
subst 5273 55 1 2611 5275
= 5269 4792
refl 1955
law 5278
subst 5277 1934 51 1949 5279
subst 5270 5271 447 5276 5280
spec 1956 1 1962
subst 5268 1955 447 5281 5282
refl 5239
law 5284
subst 5267 1954 447 5283 5285
subst 5243 5244 5235 5265 5286
spec 1979 1 1980
spec 1978 447 5288
subst 5234 5239 5235 5287 5289
subst 5234 5235 5088 5237 5290
* 447 193
* 1916 6
= 5293 1976
= 6 1
spec 15 1 1387
spec 14 51 5296
+ 5 51
= 1 5298
= 5298 1
+ 1 0
s 5301
+ 5 0
s 5303
= 5304 193
add0 1
law 5306
refl 5302
law 5308
subst 5305 5301 1 5307 5309
addS 1 0
law 5311
subst 5300 5302 193 5310 5312
refl 1472
law 5314
subst 5299 1472 193 5313 5315
subst 5295 1472 447 5297 5316
refl 5292
law 5318
subst 5294 193 447 5317 5319
* 1 6
= 946 5321
refl 4566
law 5323
subst 5322 193 447 5317 5324
subst 5231 5292 5232 5320 5325
subst 5231 5232 5088 5291 5326
refl 5228
law 5328
subst 5230 4566 5088 5327 5329
* 1 946
= 947 5331
refl 4567
law 5333
subst 5332 341 1439 1460 5334
subst 5087 5228 5089 5330 5335
subst 5087 5089 4583 5227 5336
refl 4568
law 5338
subst 5086 4567 4583 5337 5339
subst 4573 4958 4584 5085 5340
subst 4573 4584 4565 4957 5341
mp 4572 4576 5342
mp 4537 4571 5343
+ 950 953
s 2107
* 5346 539
+ 5345 5347
+ 5348 1
= 5349 954
imp 5350 89
all 5351
imp 5352 89
= 4529 5348
imp 5354 89
all 5355
imp 5356 89
+ 1280 953
* 5346 1279
+ 5358 5359
= 4545 5360
imp 5361 89
all 5362
imp 5363 89
+ 5360 1
= 5365 5
imp 5366 89
all 5367
imp 5368 89
imp 5369 4549
imp 5364 5370
+ 1565 952
* 953 112
+ 5372 5373
+ 5374 1
= 5375 17
imp 5376 89
all 5377
imp 5378 89
= 5375 5
imp 5380 89
all 5381
imp 5382 89
imp 108 5383
imp 5379 5384
all 5385
+ 4553 953
* 5346 4552
+ 5387 5388
spec 125 4565 1387
spec 5386 5389 5390
spec 5371 4555 5391
+ 4527 1
= 5393 5347
imp 5394 89
all 5395
imp 5396 89
+ 4526 1
= 5398 5345
imp 5399 89
all 5400
imp 5401 89
+ 4538 1
= 5403 5358
imp 5404 89
all 5405
imp 5406 89
+ 4539 1
= 5408 5
imp 5409 89
all 5410
imp 5411 89
+ 5358 5
= 4545 5413
imp 5414 89
all 5415
imp 5416 89
imp 5412 5417
imp 5407 5418
+ 5372 1
+ 1565 953
= 5420 5421
imp 5422 89
all 5423
imp 5424 89
+ 5372 17
+ 5426 1
+ 5421 5
= 5427 5428
imp 5429 89
all 5430
imp 5431 89
imp 108 5432
imp 5425 5433
all 5434
+ 1582 952
+ 5436 1
= 5437 112
imp 5438 89
all 5439
imp 5440 89
+ 5436 17
+ 5442 1
= 5443 135
imp 5444 89
all 5445
imp 5446 89
imp 108 5447
imp 5441 5448
all 5449
all 5450
spec 144 4563 1387
spec 5451 5387 5452
spec 5435 4564 5453
spec 5419 5388 5454
+ 4563 51
= 5456 5387
spec 5400 51 1387
+ 4526 51
= 5459 1
+ 51 4589
= 1 5345
= 5345 1
+ 4577 2345
+ 4594 2345
= 5465 1
+ 51 4842
+ 4552 5467
+ 51 4846
+ 539 5469
= 5470 1
+ 51 4843
+ 51 4847
= 5473 447
refl 5472
law 5475
subst 5474 4843 4589 4874 5476
spec 4862 4842 4863
subst 5471 5472 5461 5477 5478
+ 4552 2345
+ 4552 5480
+ 539 2345
+ 539 5482
= 5483 4650
= 5482 1
+ 51 4875
+ 51 4877
= 5487 447
refl 5486
law 5489
subst 5488 4875 4842 4902 5490
spec 4862 2344 4863
subst 5485 5486 5467 5491 5492
refl 5481
law 5494
subst 5484 5480 5467 5493 5495
spec 4723 2345 4729
subst 5466 5481 5468 5496 5497
subst 5466 5468 5461 5479 5498
+ 4577 953
+ 4594 953
= 5501 4721
refl 5500
law 5503
subst 5502 953 2345 2412 5504
+ 1 953
= 5345 5506
refl 5387
law 5508
subst 5507 4553 4577 4946 5509
subst 5463 5500 5464 5505 5510
subst 5463 5464 5461 5499 5511
subst 5462 5387 5461 5512 5509
+ 4589 51
+ 4597 51
= 5515 1
+ 4588 51
+ 51 5517
+ 4596 51
+ 51 5519
= 5520 447
= 5519 1
+ 4587 51
+ 51 5523
+ 4595 51
+ 51 5525
= 5526 447
= 5525 1
+ 51 5012
+ 51 5014
= 5530 447
refl 5529
law 5532
subst 5531 5012 4587 5026 5533
spec 4738 51 4739
subst 5528 5529 4588 5534 5535
refl 5524
law 5537
subst 5527 5523 4588 5536 5538
spec 4747 51 4748
subst 5522 5524 4589 5539 5540
refl 5518
law 5542
subst 5521 5517 4589 5541 5543
spec 4756 51 4757
subst 5516 5518 5461 5544 5545
= 5459 1472
refl 5456
law 5548
subst 5547 4563 4589 4951 5549
subst 5460 5514 5461 5546 5550
subst 5460 5461 5387 5513 5551
mp 5457 5458 5552
intro 5553
mp 5402 5455 5554
= 2470 5346
imp 5556 89
all 5557
imp 5558 89
* 5346 5
= 5408 5560
imp 5561 89
all 5562
imp 5563 89
imp 108 5564
imp 5559 5565
all 5566
= 2470 112
imp 5568 89
all 5569
imp 5570 89
= 5408 148
imp 5572 89
all 5573
imp 5574 89
imp 108 5575
imp 5571 5576
all 5577
all 5578
spec 157 953 1387
spec 5579 5346 5580
spec 5567 1 5581
spec 5566 4552 5582
+ 953 341
= 5584 5346
spec 5557 341 1387
= 5584 1
+ 51 2345
+ 51 5588
= 1 5346
= 5346 1
+ 5588 51
= 5592 1
+ 2345 51
+ 51 5594
= 5595 447
= 5594 1
+ 51 2348
= 5598 447
refl 5598
law 5600
subst 5599 2348 2345 2366 5601
+ 2345 1
+ 51 2361
= 5603 5604
spec 1920 2344 1921
spec 5605 51 5606
subst 5597 5598 5588 5602 5607
refl 5595
law 5609
subst 5596 5594 5588 5608 5610
+ 5588 1
+ 51 5603
= 5612 5613
spec 1920 2345 1921
spec 5614 51 5615
subst 5593 5595 5589 5611 5616
s 5588
= 1 5592
+ 5588 0
s 5620
= 5621 193
add0 5588
law 5623
refl 5621
law 5625
subst 5622 5620 5588 5624 5626
addS 5588 0
law 5628
subst 5593 5621 5618 5627 5629
refl 5592
law 5631
subst 5619 5592 5618 5630 5632
= 5346 193
= 2107 1
s 2345
= 1 5594
+ 2345 0
s 5638
= 5639 193
add0 2345
law 5641
refl 5639
law 5643
subst 5640 5638 2345 5642 5644
addS 2345 0
law 5646
subst 5597 5639 5636 5645 5647
refl 5594
law 5649
subst 5637 5594 5636 5648 5650
= 2107 193
refl 2107
law 5653
subst 5652 953 2345 2412 5654
subst 5635 5636 5594 5651 5655
subst 5635 5594 5588 5608 5656
refl 5346
law 5658
subst 5634 2107 5588 5657 5659
subst 5591 5618 5592 5633 5660
subst 5591 5592 5589 5617 5661
subst 5590 5346 5589 5662 5659
+ 2345 1439
= 5664 1
+ 2344 1439
+ 51 5666
= 5667 447
= 5666 1
+ 51 2416
= 5670 447
refl 5670
law 5672
subst 5671 2416 2345 2417 5673
spec 2363 1439 2364
subst 5669 5670 5588 5674 5675
refl 5667
law 5677
subst 5668 5666 5588 5676 5678
spec 5605 1439 5606
subst 5665 5667 5589 5679 5680
+ 2345 341
= 5682 5603
refl 5682
law 5684
subst 5683 341 1439 1460 5685
= 5584 2071
refl 5584
law 5688
subst 5687 953 2345 2412 5689
subst 5587 5682 5664 5686 5690
subst 5587 5664 5589 5681 5691
subst 5587 5589 5346 5663 5692
mp 5585 5586 5693
intro 5694
mp 5559 5583 5695
spec 944 1 1387
mp 944 5696 5697
mp 5397 5555 5698
mp 5357 5392 5699
= 5389 4555
= 5348 1
imp 5702 5369
spec 110 5389 1387
spec 5703 4555 5704
+ 4552 4577
+ 4552 5706
+ 4552 5707
+ 4552 5708
+ 4552 5709
+ 4552 5710
+ 51 5711
+ 51 5712
+ 51 5713
+ 51 5714
= 1 954
= 954 1
* 4587 2345
* 4595 2345
= 5719 1
+ 2345 5711
+ 539 4594
+ 539 5722
+ 539 5723
+ 539 5724
+ 539 5725
+ 539 5726
+ 2345 5727
= 5728 1
+ 2344 5711
+ 51 5730
+ 2344 5727
+ 51 5732
= 5733 447
= 5732 1
+ 1439 5711
+ 51 5736
+ 1439 5727
+ 51 5738
= 5739 447
spec 2355 5711 2356
refl 5737
law 5742
subst 5740 5736 5713 5741 5743
spec 2363 5711 2364
subst 5735 5737 5714 5744 5745
refl 5731
law 5747
subst 5734 5730 5714 5746 5748
spec 5605 5711 5606
subst 5729 5731 5715 5749 5750
* 51 2345
* 4577 2345
+ 5752 5753
* 4594 2345
+ 5752 5755
= 5756 1
+ 2345 5753
+ 2345 5755
= 5759 5603
= 5755 1
+ 5707 5707
+ 5723 5723
= 5763 1
+ 5706 5707
+ 4552 5765
+ 5722 5723
+ 539 5767
= 5768 4650
= 5767 1
+ 4577 5707
+ 4552 5771
+ 4594 5723
+ 539 5773
= 5774 4650
spec 4723 5707 4729
refl 5772
law 5777
subst 5775 5771 5709 5776 5778
+ 5722 1
+ 539 4721
= 5780 5781
spec 4727 4577 4728
spec 5782 5707 5783
subst 5770 5772 5710 5779 5784
refl 5766
law 5786
subst 5769 5765 5710 5785 5787
+ 5723 1
+ 539 5780
= 5789 5790
spec 4727 5706 4728
spec 5791 5707 5792
subst 5764 5766 5711 5788 5793
* 4552 2345
+ 5795 5795
* 539 2345
+ 5797 5797
= 5798 1
+ 5707 5795
+ 5723 5797
= 5801 5789
= 5797 1
* 4552 51
* 4552 2344
+ 5804 5805
* 539 51
* 539 2344
+ 5807 5808
= 5809 1
+ 4552 5805
+ 539 5808
= 5812 4650
= 5808 1
* 4552 1439
+ 5804 5815
* 539 1439
+ 5807 5817
= 5818 1
+ 4552 5815
+ 539 5817
= 5821 4650
= 5817 1
+ 5804 5804
+ 5807 5807
= 5825 1
+ 4552 5804
+ 539 5807
= 5828 4650
spec 53 4552 1387
refl 5827
law 5831
subst 5829 5804 4552 5830 5832
+ 1 5807
= 5825 5834
refl 5824
law 5836
subst 5835 5804 4552 5830 5837
subst 5826 5827 4577 5833 5838
* 539 447
* 539 1
+ 5807 5841
= 5840 5842
* 1279 8
* 1279 5
* 1279 1
+ 5845 5846
= 5844 5847
all 5848
spec 74 4552 1387
spec 5849 51 5850
spec 5843 51 5851
subst 5823 5824 4577 5839 5852
refl 5820
law 5854
subst 5822 5815 4577 5853 5855
+ 1 5817
= 5818 5857
refl 5816
law 5859
subst 5858 5804 4552 5830 5860
subst 5819 5820 5706 5856 5861
spec 5843 1439 5851
subst 5814 5816 5706 5862 5863
refl 5811
law 5865
subst 5813 5805 5706 5864 5866
+ 1 5808
= 5809 5868
refl 5806
law 5870
subst 5869 5804 4552 5830 5871
subst 5810 5811 5707 5867 5872
spec 5843 2344 5851
subst 5803 5806 5707 5873 5874
refl 5800
law 5876
subst 5802 5795 5707 5875 5877
+ 1 5797
= 5798 5879
refl 5796
law 5881
subst 5880 5795 5707 5875 5882
subst 5799 5800 5762 5878 5883
* 4594 1
+ 5841 5841
= 5885 5886
* 4724 1
+ 5846 59
= 5888 5889
all 5890
spec 80 4552 1387
spec 5891 4552 5892
spec 5887 2345 5893
subst 5761 5796 5762 5884 5894
subst 5761 5762 5711 5794 5895
refl 5758
law 5897
subst 5760 5753 5711 5896 5898
+ 1 5755
= 5756 5900
= 5752 1
* 51 2344
+ 1934 5903
= 5904 1
+ 51 5903
= 5906 447
= 5903 1
+ 1934 2418
= 5909 1
+ 51 2418
= 5911 447
refl 5911
law 5913
subst 5912 2418 1439 2438 5914
= 5909 2442
refl 5909
law 5917
subst 5916 1934 51 1949 5918
subst 5910 5911 2344 5915 5919
spec 1956 1439 1962
subst 5908 5909 2344 5920 5921
refl 5906
law 5923
subst 5907 5903 2344 5922 5924
+ 1 5903
= 5904 5926
refl 5904
law 5928
subst 5927 1934 51 1949 5929
subst 5905 5906 2345 5925 5930
spec 1956 2344 1962
subst 5902 5904 2345 5931 5932
refl 5754
law 5934
subst 5901 5752 2345 5933 5935
subst 5757 5758 5721 5899 5936
* 4595 1
+ 55 5885
= 5938 5939
spec 1979 4577 1980
spec 5940 2345 5941
subst 5720 5754 5721 5937 5942
subst 5720 5721 5715 5751 5943
* 4587 953
* 4595 953
= 5946 5938
refl 5945
law 5948
subst 5947 953 2345 2412 5949
= 954 1621
= 951 1
= 951 1472
refl 4554
law 5954
subst 5953 4553 4577 4946 5955
subst 5952 5012 4587 5026 5956
refl 4555
law 5958
subst 5951 4554 4587 5957 5959
subst 5717 5945 5718 5950 5960
subst 5717 5718 5715 5944 5961
subst 5716 4555 5715 5962 5959
+ 5461 5709
+ 51 4597
+ 5965 5725
= 5966 1
+ 4589 5709
+ 51 5968
+ 4597 5725
+ 51 5970
= 5971 447
= 5970 1
+ 4588 5709
+ 51 5974
+ 4596 5725
+ 51 5976
= 5977 447
= 5976 1
+ 4587 5709
+ 51 5980
+ 4595 5725
+ 51 5982
= 5983 447
= 5982 1
+ 4577 5709
+ 51 5986
+ 4594 5725
+ 51 5988
= 5989 447
spec 4723 5709 4729
refl 5987
law 5992
subst 5990 5986 5711 5991 5993
spec 4738 5709 4739
subst 5985 5987 5712 5994 5995
refl 5981
law 5997
subst 5984 5980 5712 5996 5998
spec 4747 5709 4748
subst 5979 5981 5713 5999 6000
refl 5975
law 6002
subst 5978 5974 5713 6001 6003
spec 4756 5709 4757
subst 5973 5975 5714 6004 6005
refl 5969
law 6007
subst 5972 5968 5714 6006 6008
+ 5965 1
+ 51 4754
= 6010 6011
spec 1920 4589 1921
spec 6012 5709 6013
subst 5967 5969 5715 6009 6014
+ 5461 5388
+ 5965 5347
= 6017 6010
= 5347 1
* 5589 4552
* 5589 539
= 6021 1
* 5588 4552
+ 4921 6023
* 5588 539
+ 4923 6025
= 6026 1
+ 4552 6023
+ 539 6025
= 6029 4650
= 6025 1
* 2345 4552
+ 4921 6032
* 2345 539
+ 4923 6034
= 6035 1
+ 4552 6032
+ 539 6034
= 6038 4650
= 6034 1
* 2344 4552
+ 4921 6041
* 2344 539
+ 4923 6043
= 6044 1
+ 4552 6041
+ 539 6043
= 6047 4650
= 6043 1
+ 4921 4918
+ 4923 4919
= 6051 1
+ 4552 4918
+ 539 4919
= 6054 4650
refl 6053
law 6056
subst 6055 4918 4577 4940 6057
+ 1 4919
= 6051 6059
refl 6050
law 6061
subst 6060 4921 4552 4929 6062
subst 6052 6053 5706 6058 6063
spec 4809 4552 4810
subst 6049 6050 5706 6064 6065
refl 6046
law 6067
subst 6048 6041 5706 6066 6068
+ 1 6043
= 6044 6070
refl 6042
law 6072
subst 6071 4921 4552 4929 6073
subst 6045 6046 5707 6069 6074
spec 4822 4552 4823
subst 6040 6042 5707 6075 6076
refl 6037
law 6078
subst 6039 6032 5707 6077 6079
+ 1 6034
= 6035 6081
refl 6033
law 6083
subst 6082 4921 4552 4929 6084
subst 6036 6037 5708 6080 6085
* 5588 1
+ 55 4764
= 6087 6088
spec 1979 2345 1980
spec 6089 4552 6090
subst 6031 6033 5708 6086 6091
refl 6028
law 6093
subst 6030 6023 5708 6092 6094
+ 1 6025
= 6026 6096
refl 6024
law 6098
subst 6097 4921 4552 4929 6099
subst 6027 6028 5709 6095 6100
* 5589 1
+ 55 6087
= 6102 6103
spec 1979 5588 1980
spec 6104 4552 6105
subst 6022 6024 5709 6101 6106
= 5347 4941
refl 5388
law 6109
subst 6108 5346 5589 5662 6110
subst 6019 6020 5709 6107 6111
refl 6016
law 6113
subst 6018 5388 5709 6112 6114
+ 1 5347
= 5348 6116
refl 5389
law 6118
subst 6117 5387 5461 5512 6119
subst 5702 6016 5964 6115 6120
subst 5702 5964 5715 6015 6121
subst 5702 5715 4555 5963 6122
mp 5701 5705 6123
mp 5353 5700 6124
mp 4533 5344 6125
gen 6126
mp 959 4525 6127
intro 6128
+ 5249 1
= 6130 539
imp 6131 89
all 6132
imp 6133 89
= 8 5249
imp 6135 89
all 6136
imp 6137 89
* 17 51
= 25 6139
imp 6140 89
all 6141
imp 6142 89
+ 6139 1
= 6144 5
imp 6145 89
all 6146
imp 6147 89
imp 6148 108
imp 6143 6149
spec 125 1 1387
spec 124 52 6151
spec 6150 4552 6152
= 1 52
spec 110 1 1387
spec 109 52 6155
= 1 5249
refl 52
law 6158
subst 6157 52 1 5252 6159
mp 6154 6156 6160
mp 6138 6153 6161
= 4650 539
imp 6163 89
all 6164
imp 6165 89
= 6144 1279
imp 6167 89
all 6168
imp 6169 89
= 4654 5
imp 6171 89
all 6172
imp 6173 89
imp 6174 6148
imp 6170 6175
* 112 51
+ 6177 1
= 6178 17
imp 6179 89
all 6180
imp 6181 89
= 6178 5
imp 6183 89
all 6184
imp 6185 89
imp 108 6186
imp 6182 6187
all 6188
spec 125 52 1387
spec 6189 4552 6190
spec 6176 4552 6191
= 25 17
imp 6193 89
all 6194
imp 6195 89
= 6144 69
imp 6197 89
all 6198
imp 6199 89
imp 460 6200
imp 6196 6201
= 113 112
imp 6203 89
all 6204
imp 6205 89
+ 548 1
= 6207 148
imp 6208 89
all 6209
imp 6210 89
imp 108 6211
imp 6206 6212
all 6213
spec 157 1 1387
spec 156 1 6215
spec 6214 51 6216
spec 6202 1 6217
spec 92 1 1387
mp 92 6218 6219
= 0 1
imp 6221 89
imp 6222 460
imp 97 6223
spec 210 0 1387
spec 6224 1 6225
spec 97 1 1387
mp 97 6226 6227
refl 0
law 6229
subst 191 0 1 1387 6230
mp 191 1387 6231
intro 6232
mp 6222 6228 6233
mp 460 6220 6234
mp 6134 6192 6235
= 4552 4552
= 539 1
imp 6238 6174
spec 110 4552 1387
spec 6239 4552 6240
refl 4552
law 6242
mp 6237 6241 6243
mp 6166 6236 6244
mp 6134 6162 6245
mp 944 1387 6246
intro 6247
= 1 4552
spec 109 4552 6155
subst 1390 1 0 1387 1468
= 1 1374
refl 1374
law 6253
subst 6252 1374 0 1479 6254
subst 6249 0 1 6251 6255
mp 6249 6250 6256
mp 944 1387 6257
intro 6258
mp 192 6248 6259
intro 6260
dne 6261
gen 6262
mp 945 6129 6263
intro 6264
imp 983 89
all 6266
imp 6267 89
imp 938 6268
all 6269
imp 410 89
all 6271
imp 6272 89
ind 938
spec 6271 51 1387
mp 445 6275 2639
intro 6276
mp 6273 6274 6277
imp 3565 89
all 6279
imp 6280 89
* 1 17
spec 6279 6282 1387
* 112 362
s 6284
+ 6285 1
= 6286 2900
imp 6287 89
all 6288
imp 6289 89
+ 2905 6284
= 17 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6290 6296
imp 6297 89
imp 6298 89
imp 3530 6299
imp 6300 89
imp 6301 89
imp 357 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 1033 6310
* 112 698
s 6312
+ 6313 1
= 6314 906
imp 6315 89
all 6316
imp 6317 89
+ 911 6312
= 17 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6318 6324
imp 6325 89
imp 6326 89
imp 2647 6327
imp 6328 89
imp 6329 89
imp 357 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 1105 6338
all 6339
spec 934 17 1387
spec 6340 5 6341
spec 6311 1 6342
mp 892 6343 1387
mp 931 6283 6344
intro 6345
mp 6281 1387 6346
intro 6347
gen 6348
mp 937 1387 6349
intro 6350
dne 6351
intro 6352
gen 6353
mp 6270 6278 6354
gen 6355
mp 940 6265 6356
intro 6357
* 127 362
s 6359
+ 6360 1
= 6361 2900
imp 6362 89
all 6363
imp 6364 89
+ 2905 6359
= 17 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6365 6371
imp 6372 89
imp 6373 89
imp 3530 6374
imp 6375 89
imp 6376 89
imp 357 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
* 225 698
s 6386
+ 6387 1
= 6388 3658
imp 6389 89
all 6390
imp 6391 89
+ 3663 6386
= 17 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6392 6398
imp 6399 89
imp 6400 89
imp 3655 6401
imp 6402 89
imp 6403 89
imp 357 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
= 7 576
imp 6413 89
all 6414
imp 6415 89
* 1 576
+ 6417 5
= 362 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6416 6423
imp 6424 89
imp 6425 292
imp 3652 6426
all 6427
all 6428
imp 6429 89
imp 6400 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 707 292
imp 3796 6438
all 6439
all 6440
imp 6441 89
imp 3815 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
* 17 127
= 827 796
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 793 6456
imp 6457 89
imp 6458 292
imp 787 6459
all 6460
all 6461
imp 6462 89
imp 783 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
all 6471
all 6472
spec 819 5 1387
spec 6473 1 6474
spec 817 246 6475
spec 6450 6451 6476
* 362 794
s 6478
+ 6479 1
= 6480 3802
imp 6481 89
all 6482
imp 6483 89
+ 3807 6478
= 17 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6492 89
imp 3799 6493
imp 6494 89
imp 6495 89
imp 357 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
s 2274
= 169 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 2946
all 6510
all 6511
* 698 827
s 6513
+ 6514 1
s 1687
* 6516 5
s 6517
= 6515 6518
imp 6519 89
all 6520
imp 6521 89
* 1 6518
+ 6523 6513
= 17 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6522 6529
imp 6530 89
imp 6531 89
imp 6512 6532
imp 6533 89
imp 6534 89
imp 357 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
= 112 350
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 348 6548
imp 6549 89
= 225 2861
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 2860 6555
imp 6556 89
imp 4080 6557
imp 3796 6558
all 6559
all 6560
= 112 6485
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6484 6566
imp 6567 89
imp 6568 89
imp 6561 6569
imp 6570 89
imp 6571 89
imp 6550 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
spec 6541 5 1387
spec 6575 1 1387
s 1937
= 342 6580
imp 6581 89
all 6582
imp 6583 89
* 1 6580
+ 6585 51
= 127 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6584 6591
imp 6592 89
= 447 893
imp 6594 89
all 6595
imp 6596 89
= 447 1622
imp 6598 89
all 6599
imp 6600 89
* 51 127
s 6602
= 7 6603
imp 6604 89
all 6605
imp 6606 89
* 1 6603
+ 6608 5
= 225 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6607 6614
imp 6615 89
= 7 4143
imp 6617 89
all 6618
imp 6619 89
+ 4148 5
= 112 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6620 6626
imp 6627 89
imp 6616 6628
imp 6601 6629
spec 6428 0 1387
spec 6630 51 6631
spec 451 225 1387
mp 6597 6632 6633
mp 6593 6634 1387
mp 357 1387 6635
= 5 698
imp 6637 89
* 366 225
s 6639
= 1078 6640
imp 6641 89
all 6642
imp 6643 89
* 1 6640
+ 6645 1076
= 362 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6644 6651
imp 6652 89
+ 366 1
= 6654 1687
imp 6655 89
all 6656
imp 6657 89
+ 4200 1
= 6659 1755
imp 6660 89
all 6661
imp 6662 89
* 4200 362
s 6664
= 7 6665
imp 6666 89
all 6667
imp 6668 89
* 1 6665
+ 6670 5
= 698 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6669 6676
imp 6677 89
* 4200 127
s 6679
= 7 6680
imp 6681 89
all 6682
imp 6683 89
* 1 6680
+ 6685 5
= 225 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6684 6691
imp 6692 89
imp 6678 6693
imp 6663 6694
* 1 794
imp 803 6425
imp 6509 6697
all 6698
spec 6699 6 1387
spec 6695 6696 6700
= 6659 6
imp 6702 89
all 6703
imp 6704 89
imp 4255 6705
spec 175 6 1387
spec 6706 698 6707
mp 2929 6708 1387
mp 6658 6701 6709
= 386 827
imp 6711 89
all 6712
imp 6713 89
* 246 362
s 6715
= 7 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 5
= 698 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
= 2856 6665
imp 6730 89
all 6731
imp 6732 89
+ 6670 2854
= 698 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6733 6739
imp 6740 89
imp 6729 6741
imp 6714 6742
* 366 698
s 6744
= 2933 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 2931
= 794 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
imp 803 6758
imp 3831 6759
all 6760
spec 6761 5 1387
spec 6743 1 6762
mp 2929 6763 1387
all 6699
s 2930
= 169 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 837
all 6771
all 6772
= 386 1755
imp 6774 89
all 6775
imp 6776 89
imp 333 6729
imp 6777 6778
imp 6773 6779
s 3000
= 169 6781
imp 6782 89
all 6783
imp 6784 89
* 168 827
s 6786
= 7 6787
imp 6788 89
all 6789
imp 6790 89
* 1 6787
+ 6792 5
= 2274 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6791 6798
imp 6799 89
imp 6800 803
imp 6785 6801
all 6802
all 6803
imp 6425 803
imp 6509 6805
imp 6804 6806
all 6807
* 168 2274
s 6809
= 7 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 5
= 2930 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
imp 6823 836
imp 691 6824
all 6825
all 6826
imp 707 836
imp 844 6828
imp 6827 6829
all 6830
all 6831
* 168 2930
s 6833
= 7 6834
imp 6835 89
all 6836
imp 6837 89
* 1 6834
+ 6839 5
= 3000 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6838 6845
imp 6846 89
= 2274 700
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 697 6852
imp 6853 89
imp 6847 6854
imp 691 6855
all 6856
all 6857
= 794 748
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 746 6863
imp 6864 89
imp 6865 6800
imp 844 6866
imp 6858 6867
all 6868
all 6869
all 6870
* 168 3000
s 6872
= 7 6873
imp 6874 89
all 6875
imp 6876 89
v n13
* 1 6873
+ 6879 5
= 6878 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6877 6885
imp 6886 89
imp 6887 707
imp 691 6888
all 6889
all 6890
imp 851 6823
imp 844 6892
imp 6891 6893
all 6894
all 6895
all 6896
all 6897
v n14
= 6899 829
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 826 6904
imp 6905 89
imp 6906 707
imp 691 6907
all 6908
all 6909
= 3000 700
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 697 6915
imp 6916 89
imp 851 6917
imp 844 6918
imp 6910 6919
all 6920
all 6921
all 6922
all 6923
all 6924
spec 860 225 1387
spec 6925 127 6926
spec 6898 112 6927
spec 6871 17 6928
spec 6832 1622 6929
spec 6808 5 6930
spec 6780 1 6931
mp 6765 6932 1387
mp 3652 6933 1387
mp 292 6934 1387
mp 6425 6764 6935
mp 6653 6710 6936
intro 6937
= 25 794
imp 6939 89
all 6940
imp 6941 89
imp 3615 89
imp 6943 4255
imp 121 6944
spec 210 5 1387
spec 6945 698 6946
= 386 6
imp 6948 89
all 6949
imp 6950 89
imp 6951 121
spec 483 5 1387
spec 6952 698 6953
mp 3652 6954 1387
mp 6942 6947 6955
mp 6638 6956 1387
mp 2929 6938 6957
mp 1090 1387 6958
intro 6959
* 17 2274
s 6961
+ 6962 1
s 6
* 6964 127
s 6965
= 6963 6966
imp 6967 89
all 6968
imp 6969 89
* 1 6966
+ 6971 6961
= 225 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
subst 3129 5 698 1387 3131
s 1755
* 6981 127
s 6982
= 2856 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 2854
= 225 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
* 1687 112
s 6997
= 7 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 5
= 127 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
+ 1622 1
= 7012 6998
imp 7013 89
all 7014
imp 7015 89
+ 7003 698
= 127 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7016 7022
imp 7023 89
+ 1687 1
* 1755 127
s 7026
= 7025 7027
imp 7028 89
all 7029
imp 7030 89
* 1 7027
+ 7032 794
= 225 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7031 7038
imp 7039 89
= 7 7027
imp 7041 89
all 7042
imp 7043 89
+ 7032 5
= 225 7045
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 7044 7050
imp 7051 89
= 698 1
imp 7052 7053
imp 7040 7054
* 6505 225
s 7056
= 169 7057
imp 7058 89
all 7059
imp 7060 89
* 1 7057
+ 7062 17
= 362 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7061 7068
imp 7069 89
= 7 7057
imp 7071 89
all 7072
imp 7073 89
+ 7062 5
= 362 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
imp 7082 104
imp 7070 7083
all 7084
= 169 6716
imp 7086 89
all 7087
imp 7088 89
+ 6721 17
= 698 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7089 7095
imp 7096 89
imp 6729 104
imp 7097 7098
all 7099
all 7100
= 794 314
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 312 7106
imp 7107 89
= 794 326
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 325 7113
imp 7114 89
imp 7115 104
imp 7108 7116
all 7117
all 7118
all 7119
spec 339 112 1387
spec 7120 17 7121
spec 7101 698 7122
spec 7085 362 7123
spec 7055 1 7124
* 1687 225
s 7126
= 7012 7127
imp 7128 89
all 7129
imp 7130 89
* 1 7127
+ 7132 698
= 362 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7131 7138
imp 7139 89
= 7025 1687
imp 7141 89
all 7142
imp 7143 89
+ 1755 1
= 7145 1755
imp 7146 89
all 7147
imp 7148 89
* 1755 362
s 7150
= 7 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 5
= 698 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7155 7162
imp 7163 89
imp 7164 7052
imp 7149 7165
spec 6699 698 1387
spec 7166 362 7167
spec 92 1622 1387
mp 7144 7168 7169
mp 7140 7170 1387
mp 7024 7125 7171
= 169 620
imp 7173 89
all 7174
imp 7175 89
* 1 620
+ 7177 17
= 225 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
subst 7185 5 698 1387 1387
mp 7011 7172 7186
subst 6996 362 1 7187 1387
subst 6979 698 5 6980 7188
mp 1090 1387 7189
intro 7190
mp 6638 6960 7191
intro 7192
dne 7193
intro 7194
intro 7195
gen 7196
gen 7197
mp 3655 1387 7198
mp 6400 7199 1387
intro 7200
mp 6403 6636 7201
intro 7202
mp 6406 6579 7203
intro 7204
mp 6577 6578 7205
intro 7206
intro 7207
mp 6429 1387 1387
intro 7209
intro 7210
mp 6431 1387 7211
intro 7212
dne 7213
mp 6429 7208 7214
intro 7215
mp 6400 1387 1387
intro 7217
intro 7218
mp 6431 1387 7219
intro 7220
dne 7221
mp 6400 7216 7222
intro 7223
mp 6432 7224 1387
mp 6543 1387 7225
intro 7226
gen 7227
mp 6434 1387 7228
intro 7229
dne 7230
mp 6504 1387 7231
intro 7232
gen 7233
mp 6437 6477 7234
intro 7235
dne 7236
intro 7237
mp 783 1387 1387
intro 7239
intro 7240
mp 882 1387 7241
intro 7242
dne 7243
mp 783 7238 7244
intro 7245
mp 880 1387 1387
intro 7247
intro 7248
mp 882 1387 7249
intro 7250
dne 7251
mp 880 7246 7252
intro 7253
mp 883 1387 1387
intro 7255
intro 7256
mp 885 1387 7257
intro 7258
dne 7259
mp 883 7254 7260
intro 7261
mp 885 1387 4501
intro 7263
dne 7264
mp 357 7262 7265
intro 7266
mp 886 7267 1387
mp 6412 1387 7268
intro 7269
gen 7270
mp 888 1387 7271
intro 7272
dne 7273
mp 6385 1387 7274
intro 7275
gen 7276
mp 891 1387 7277
intro 7278
dne 7279
intro 7280
gen 7281
gen 7282
gen 7283
mp 935 6358 7284
intro 7285
* 246 698
s 7287
= 7 7288
imp 7289 89
all 7290
imp 7291 89
* 1 7288
+ 7293 5
= 794 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7292 7299
imp 7300 89
imp 7301 89
all 7302
imp 836 89
all 7304
imp 7305 89
= 2274 285
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 283 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
all 7316
spec 535 362 1387
spec 7317 225 7318
spec 7306 5 7319
= 169 7288
imp 7321 89
all 7322
imp 7323 89
+ 7293 17
= 794 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7324 7330
imp 7331 89
* 223 794
s 7333
= 7 7334
imp 7335 89
all 7336
imp 7337 89
* 1 7334
+ 7339 5
= 827 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
* 223 362
s 7348
= 169 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 17
= 698 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
= 7 7349
imp 7363 89
all 7364
imp 7365 89
+ 7354 5
= 698 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7366 7372
imp 7373 89
imp 7374 104
imp 7362 7375
* 226 698
s 7377
= 169 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 17
= 794 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
= 7 7378
imp 7392 89
all 7393
imp 7394 89
+ 7383 5
= 794 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7395 7401
imp 7402 89
imp 7403 104
imp 7391 7404
all 7405
* 246 794
s 7407
= 169 7408
imp 7409 89
all 7410
imp 7411 89
* 1 7408
+ 7413 17
= 827 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7412 7419
imp 7420 89
= 7 7408
imp 7422 89
all 7423
imp 7424 89
+ 7413 5
= 827 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7425 7431
imp 7432 89
imp 7433 104
imp 7421 7434
all 7435
all 7436
= 2274 314
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 312 7442
imp 7443 89
= 2274 326
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 325 7449
imp 7450 89
imp 7451 104
imp 7444 7452
all 7453
all 7454
all 7455
spec 339 225 1387
spec 7456 127 7457
spec 7437 17 7458
spec 7406 1 7459
spec 7376 5 7460
= 386 127
imp 7462 89
all 7463
imp 7464 89
= 224 225
imp 7466 89
all 7467
imp 7468 89
imp 7347 7374
imp 7469 7470
imp 787 6801
all 7472
spec 7473 17 1387
spec 7471 1 7474
mp 7465 7475 1387
mp 7301 7476 1387
mp 4199 7461 7477
mp 4388 7478 1387
subst 7347 1 5 7479 1387
mp 7332 1387 7480
intro 7481
gen 7482
mp 7303 7320 7483
intro 7484
dne 7485
intro 7486
intro 7487
intro 7488
gen 7489
gen 7490
gen 7491
gen 7492
gen 7493
gen 7494
gen 7495
mp 861 7286 7496
intro 7497
imp 563 499
imp 460 7499
all 7500
+ 225 17
+ 7502 1
= 7503 5
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
imp 7510 89
imp 460 7511
imp 7512 89
imp 7513 89
all 7514
+ 362 112
+ 7516 1
= 7517 5
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 502 7522
imp 7523 89
imp 7524 89
imp 460 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
spec 512 113 1387
spec 7530 5 7531
imp 836 292
imp 987 7533
all 7534
all 7535
imp 7536 89
imp 1057 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 803 755
imp 787 7546
all 7547
all 7548
imp 7549 89
all 7550
= 3221 5
imp 7552 89
all 7553
imp 7554 89
= 8 225
imp 7556 89
all 7557
imp 7558 89
imp 7559 499
imp 460 7560
all 7561
= 3233 5
imp 7563 89
all 7564
imp 7565 89
imp 836 755
imp 987 7567
all 7568
all 7569
imp 7570 89
all 7571
imp 7572 89
imp 7566 7573
imp 7562 7574
imp 460 7575
= 4238 5
imp 7577 89
all 7578
imp 7579 89
imp 6800 755
imp 691 7581
all 7582
all 7583
imp 7584 89
all 7585
imp 7586 89
imp 7580 7587
imp 502 7588
imp 460 7589
all 7590
= 2930 700
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 697 7596
imp 7597 89
imp 7598 755
imp 691 7599
all 7600
all 7601
imp 7602 89
all 7603
imp 7604 89
imp 4251 7605
imp 502 7606
imp 460 7607
all 7608
all 7609
spec 768 127 1387
spec 7610 112 7611
spec 7591 17 7612
spec 7576 1 7613
mp 460 7614 1387
mp 7501 7615 1387
= 3221 7502
imp 7617 89
all 7618
imp 7619 89
= 3233 7516
imp 7621 89
all 7622
imp 7623 89
imp 7521 7566
imp 7624 7625
= 4238 17
imp 7627 89
all 7628
imp 7629 89
imp 108 7580
imp 7630 7631
all 7632
spec 125 127 1387
spec 7633 2056 7634
spec 7626 1 7635
= 2056 2056
spec 7618 5 1387
refl 2056
law 7639
mp 7637 7638 7640
intro 7641
mp 7620 7636 7642
mp 7507 7643 1387
mp 7555 7616 7644
= 2820 2951
imp 7646 89
all 7647
imp 7648 89
+ 2956 225
= 17 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7649 7655
imp 7656 89
imp 6800 292
imp 2929 7658
all 7659
all 7660
imp 7661 89
imp 7657 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
* 226 112
s 7671
= 224 7672
imp 7673 89
all 7674
imp 7675 89
* 1 7672
+ 7677 127
= 5 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7676 7683
imp 7684 89
= 127 6418
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 6416 7690
imp 7691 89
= 112 6418
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 6416 7697
imp 7698 89
imp 7692 7699
imp 987 7700
all 7701
all 7702
imp 7703 89
imp 7685 7704
imp 7705 89
imp 7706 89
all 7707
imp 7559 611
imp 460 7709
all 7710
= 8 362
imp 7712 89
all 7713
imp 7714 89
imp 7715 677
imp 460 7716
all 7717
* 893 127
s 7719
= 169 7720
imp 7721 89
all 7722
imp 7723 89
* 1 7720
+ 7725 17
= 5 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7724 7731
imp 7732 89
= 225 700
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 697 7738
imp 7739 89
imp 7740 714
imp 2929 7741
all 7742
all 7743
imp 7744 89
imp 7733 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 495 7750
imp 7718 7751
imp 673 7752
imp 495 567
imp 460 7754
all 7755
= 5 4381
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 4380 7761
imp 7762 89
= 362 796
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 793 7768
imp 7769 89
= 112 796
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 793 7775
imp 7776 89
imp 7770 7777
imp 691 7778
all 7779
all 7780
imp 7781 89
imp 7763 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 563 7787
imp 7756 7788
imp 559 7789
all 7790
spec 730 1 1387
spec 729 5 7792
spec 7791 112 7793
spec 7753 17 7794
mp 456 7795 1387
mp 7711 7796 1387
= 7517 17
imp 7798 89
all 7799
imp 7800 89
= 113 7516
imp 7802 89
all 7803
imp 7804 89
+ 698 127
= 128 7806
imp 7807 89
all 7808
imp 7809 89
+ 7806 1
= 7811 5
imp 7812 89
all 7813
imp 7814 89
imp 7815 740
imp 7810 7816
= 3221 17
imp 7818 89
all 7819
imp 7820 89
imp 108 7555
imp 7821 7822
all 7823
spec 125 17 1387
spec 7824 7502 7825
spec 7817 5 7826
+ 17 225
= 7828 7502
spec 7803 225 1387
spec 1991 225 1992
mp 7829 7830 7831
intro 7832
mp 7805 7827 7833
mp 7801 7834 1387
mp 117 7797 7835
= 4422 3692
imp 7837 89
all 7838
imp 7839 89
+ 3697 362
= 17 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7840 7846
imp 7847 89
imp 6823 292
imp 3687 7849
all 7850
all 7851
imp 7852 89
imp 7848 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
spec 7859 1 1387
imp 836 7699
imp 987 7863
all 7864
all 7865
imp 7866 89
imp 7685 7867
imp 7868 89
spec 7665 17 1387
mp 7685 1387 1387
= 225 6722
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 6720 7876
imp 7877 89
= 127 6722
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 6720 7883
imp 7884 89
imp 7878 7885
imp 4246 7886
= 225 796
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 793 7892
imp 7893 89
imp 7770 7894
imp 3687 7895
all 7896
spec 7897 5 1387
spec 7887 1 7898
mp 987 7899 1387
* 246 827
s 7901
= 7 7902
imp 7903 89
all 7904
imp 7905 89
* 1 7902
+ 7907 5
= 2274 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7906 7913
imp 7914 89
imp 7915 7878
imp 4246 7916
imp 6823 7770
imp 3687 7918
all 7919
spec 7920 5 1387
spec 7917 1 7921
mp 987 7922 1387
mp 836 7923 1387
mp 7692 7900 7924
intro 7925
intro 7926
gen 7927
gen 7928
mp 7866 7871 7929
intro 7930
mp 7869 7870 7931
intro 7932
mp 7667 7862 7933
intro 7934
intro 7935
mp 7703 1387 1387
intro 7937
intro 7938
mp 7705 1387 7939
intro 7940
dne 7941
mp 7703 7936 7942
intro 7943
intro 7871
intro 7945
mp 7705 1387 7946
intro 7947
dne 7948
mp 7685 7944 7949
intro 7950
mp 7706 7951 1387
mp 7861 1387 7952
intro 7953
gen 7954
mp 7708 7836 7955
intro 7956
dne 7957
mp 7670 1387 7958
intro 7959
gen 7960
mp 7551 7645 7961
intro 7962
dne 7963
intro 7964
mp 7507 1387 1387
intro 7966
intro 7967
mp 7509 1387 7968
intro 7969
dne 7970
mp 7507 7965 7971
intro 7972
mp 7501 1387 1387
intro 7974
intro 7975
mp 7509 1387 7976
intro 7977
dne 7978
mp 7501 7973 7979
intro 7980
mp 7510 1387 1387
intro 7982
intro 7983
mp 7512 1387 7984
intro 7985
dne 7986
mp 7510 7981 7987
intro 7988
mp 460 1387 1387
intro 7990
intro 7991
mp 7512 1387 7992
intro 7993
dne 7994
mp 460 7989 7995
intro 7996
mp 7513 7997 1387
mp 7545 1387 7998
intro 7999
gen 8000
mp 7515 7532 8001
intro 8002
dne 8003
gen 8004
gen 8005
gen 8006
gen 8007
mp 820 7498 8008
intro 8009
= 169 127
imp 8011 89
all 8012
imp 8013 89
imp 803 7699
imp 8014 8015
all 8016
all 8017
imp 8018 89
all 8019
imp 8020 89
imp 495 8021
all 8022
spec 8022 5 1387
spec 92 5 1387
mp 6196 8024 8025
intro 8026
= 169 223
imp 8028 89
all 8029
imp 8030 89
imp 8031 8015
all 8032
all 8033
imp 8034 89
all 8035
imp 8036 89
imp 618 8037
imp 8022 8038
all 8039
= 2 17
imp 8041 89
all 8042
imp 8043 89
imp 361 756
all 8045
all 8046
imp 8047 89
all 8048
imp 8049 89
imp 8044 8050
ind 8022
= 0 285
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 283 8057
imp 8058 89
imp 6425 8059
imp 361 8060
all 8061
all 8062
spec 8048 0 1387
= 169 17
imp 8065 89
all 8066
imp 8067 89
spec 181 5 1387
= 386 0
imp 8070 89
all 8071
imp 8072 89
imp 97 4255
imp 8073 8074
spec 4268 0 4269
spec 8075 5 8076
mp 361 8077 1387
spec 97 5 1387
mp 8044 8078 8079
mp 8068 8069 8080
intro 8081
dne 8082
intro 8083
intro 8084
gen 8085
gen 8086
mp 8063 8064 8087
intro 8088
intro 8089
mp 8051 8052 8090
mp 495 1387 1387
= 169 226
imp 8093 89
all 8094
imp 8095 89
imp 836 714
imp 8096 8097
all 8098
all 8099
imp 8100 89
all 8101
imp 8102 89
imp 6729 89
all 8104
imp 803 89
all 8106
imp 8107 89
= 827 285
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 283 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
all 8118
spec 535 225 1387
spec 8119 127 8120
spec 8108 5 8121
imp 6800 7777
imp 897 8123
all 8124
all 8125
imp 8126 89
all 8127
imp 8128 89
* 223 225
s 8130
= 169 8131
imp 8132 89
all 8133
imp 8134 89
* 1 8131
+ 8136 17
= 5 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8135 8142
imp 8143 89
imp 7894 7777
imp 787 8145
all 8146
all 8147
imp 8148 89
imp 8144 8149
imp 8150 89
imp 8151 89
all 8152
= 447 225
imp 8154 89
all 8155
imp 8156 89
= 59 362
imp 8158 89
all 8159
imp 8160 89
imp 7559 8161
imp 460 8162
all 8163
* 226 362
s 8165
= 169 8166
imp 8167 89
all 8168
imp 8169 89
* 1 8166
+ 8171 17
= 5 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8170 8177
imp 8178 89
= 362 829
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 826 8184
imp 8185 89
= 112 829
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 826 8191
imp 8192 89
imp 8186 8193
imp 987 8194
all 8195
all 8196
imp 8197 89
imp 8179 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 7559 8203
imp 8164 8204
imp 8157 8205
= 447 362
imp 8207 89
all 8208
imp 8209 89
= 59 698
imp 8211 89
all 8212
imp 8213 89
imp 495 8214
imp 460 8215
all 8216
= 5 7325
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 7324 8222
imp 8223 89
= 698 6793
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 6791 8229
imp 8230 89
= 112 6793
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 6791 8236
imp 8237 89
imp 8231 8238
imp 691 8239
all 8240
all 8241
imp 8242 89
imp 8224 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 7715 8248
imp 8217 8249
imp 8210 8250
all 8251
= 794 700
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 697 8257
imp 8258 89
imp 8259 714
imp 691 8260
all 8261
all 8262
imp 8263 89
imp 687 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 495 8269
imp 680 8270
imp 673 8271
all 8272
all 8273
spec 730 5 1387
spec 8274 112 8275
spec 8252 17 8276
spec 8206 1 8277
mp 559 8278 1387
= 8 698
imp 8280 89
all 8281
imp 8282 89
imp 8283 8161
imp 460 8284
spec 8285 1 1387
mp 460 8286 1387
= 128 362
imp 8288 89
all 8289
imp 8290 89
= 25 225
imp 8292 89
all 8293
imp 8294 89
imp 7555 108
imp 8295 8296
spec 124 112 6151
spec 8297 225 8298
mp 563 8299 1387
mp 8291 8300 1387
mp 7715 8287 8301
intro 8302
intro 8303
gen 8304
mp 570 8279 8305
= 4238 127
imp 8307 89
all 8308
imp 8309 89
imp 4251 108
imp 6942 8311
spec 124 362 6151
spec 8312 112 8313
* 223 698
s 8315
= 7 8316
imp 8317 89
all 8318
imp 8319 89
* 1 8316
+ 8321 5
= 794 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 8320 8327
imp 8328 89
= 8 794
imp 8330 89
all 8331
imp 8332 89
imp 8329 8333
= 8 827
imp 8335 89
all 8336
imp 8337 89
imp 836 8338
all 8339
= 8 2274
imp 8341 89
all 8342
imp 8343 89
imp 7313 8344
all 8345
all 8346
spec 735 362 1387
spec 8347 225 8348
spec 8340 17 8349
spec 8334 1 8350
mp 6729 8351 1387
mp 8283 8314 8352
mp 8310 8353 1387
mp 563 8306 8354
imp 6823 8193
imp 2894 8356
all 8357
all 8358
imp 8359 89
all 8360
imp 8361 89
spec 8360 1 1387
= 5 225
imp 8364 89
= 386 698
imp 8366 89
all 8367
imp 8368 89
= 362 7426
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 7425 8374
imp 8375 89
= 127 7426
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 7425 8381
imp 8382 89
imp 8376 8383
imp 8369 8384
= 225 6793
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 6791 8390
imp 8391 89
imp 8231 8392
imp 2929 8393
all 8394
spec 8395 5 1387
spec 8385 1 8396
mp 787 8397 1387
* 246 2274
s 8399
= 7 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 5
= 2930 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
imp 8413 8376
imp 8369 8414
imp 6847 8231
imp 2929 8416
all 8417
spec 8418 5 1387
spec 8415 1 8419
mp 787 8420 1387
mp 6800 8421 1387
mp 7894 8398 8422
intro 8423
= 25 362
imp 8425 89
all 8426
imp 8427 89
spec 6945 225 6946
spec 6952 225 6953
mp 897 8430 1387
mp 8428 8429 8431
mp 8365 8432 1387
mp 787 8424 8433
mp 7777 1387 8434
intro 8435
* 6 794
s 8437
= 169 8438
imp 8439 89
all 8440
imp 8441 89
* 1 8438
+ 8443 17
= 127 8444
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 8442 8449
imp 8450 89
subst 3129 5 225 1387 3131
* 893 827
s 8453
= 7 8454
imp 8455 89
all 8456
imp 8457 89
* 1 8454
+ 8459 5
= 2274 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8458 8465
imp 8466 89
* 1622 794
s 8468
= 7 8469
imp 8470 89
all 8471
imp 8472 89
* 1 8469
+ 8474 5
= 127 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
= 224 8454
imp 8483 89
all 8484
imp 8485 89
+ 8459 127
= 2274 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8486 8492
imp 8493 89
* 1622 2274
s 8495
= 2820 8496
imp 8497 89
all 8498
imp 8499 89
* 1 8496
+ 8501 225
= 2930 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
= 7 8496
imp 8510 89
all 8511
imp 8512 89
+ 8501 5
= 2930 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8513 8519
imp 8520 89
imp 8521 3872
imp 8509 8522
* 1687 2930
s 8524
= 169 8525
imp 8526 89
all 8527
imp 8528 89
* 1 8525
+ 8530 17
= 3000 8531
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8529 8536
imp 8537 89
= 7 8525
imp 8539 89
all 8540
imp 8541 89
+ 8530 5
= 3000 8543
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
imp 8542 8548
imp 8549 89
imp 8550 104
imp 8538 8551
all 8552
* 246 3000
s 8554
= 169 8555
imp 8556 89
all 8557
imp 8558 89
* 1 8555
+ 8560 17
= 6878 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8559 8566
imp 8567 89
= 7 8555
imp 8569 89
all 8570
imp 8571 89
+ 8560 5
= 6878 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8572 8578
imp 8579 89
imp 8580 104
imp 8568 8581
all 8582
all 8583
= 6899 314
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 312 8589
imp 8590 89
= 6899 326
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 325 8596
imp 8597 89
imp 8598 104
imp 8591 8599
all 8600
all 8601
all 8602
spec 339 827 1387
spec 8603 794 8604
spec 8584 225 8605
spec 8553 112 8606
spec 8523 1 8607
mp 8494 8608 1387
mp 8467 8609 1387
subst 8482 112 1 8610 1387
intro 8611
* 6 2274
s 8613
= 169 8614
imp 8615 89
all 8616
imp 8617 89
* 1 8614
+ 8619 17
= 2930 8620
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
imp 8618 8625
imp 8626 89
= 1 362
refl 225
law 8629
subst 8628 225 5 8452 8630
subst 8627 5 225 8631 1387
mp 8467 8612 8632
subst 8451 225 5 8452 8633
mp 7777 1387 8634
intro 8635
mp 8365 8436 8636
intro 8637
dne 8638
intro 8639
intro 8640
gen 8641
gen 8642
mp 8126 8363 8643
intro 8644
intro 8645
mp 8148 1387 1387
intro 8647
intro 8648
mp 8150 1387 8649
intro 8650
dne 8651
mp 8148 8646 8652
intro 8653
mp 8144 1387 1387
intro 8655
intro 8656
mp 8150 1387 8657
intro 8658
dne 8659
mp 8144 8654 8660
intro 8661
mp 8151 8662 1387
mp 8362 1387 8663
intro 8664
gen 8665
mp 8153 8355 8666
intro 8667
dne 8668
mp 8129 1387 8669
intro 8670
gen 8671
mp 8105 8122 8672
intro 8673
dne 8674
mp 8103 1387 8675
intro 8676
gen 8677
mp 8020 8092 8678
intro 8679
dne 8680
intro 8681
= 25 168
imp 8683 89
all 8684
imp 8685 89
imp 186 108
imp 8686 8687
spec 124 193 6151
spec 8688 17 8689
spec 102 1 1387
mp 102 8690 8691
mp 618 8692 1387
mp 495 8682 8693
intro 8694
intro 8695
gen 8696
mp 8040 8091 8697
mp 8023 8027 8698
intro 8699
intro 8700
intro 8701
gen 8702
gen 8703
gen 8704
gen 8705
mp 769 8010 8706
intro 8707
mp 289 1387 1387
intro 8709
intro 8710
mp 291 1387 8711
intro 8712
dne 8713
+ 5 284
= 8715 127
spec 8293 284 1387
* 5 308
+ 17 8718
= 8719 1
= 1 225
refl 127
law 8722
subst 8721 127 285 1387 8723
= 25 42
spec 15 5 1387
spec 8725 284 8726
subst 8720 285 127 8724 8727
mp 8716 8717 8728
intro 8729
mp 8295 1387 8730
intro 8731
gen 8732
mp 288 8714 8733
intro 8734
dne 8735
intro 8736
gen 8737
gen 8738
gen 8739
gen 8740
mp 736 8708 8741
intro 8742
= 7 127
imp 8744 89
all 8745
imp 8746 89
* 6 225
s 8748
* 8749 1
* 8131 17
s 8751
= 8750 8752
imp 8753 89
all 8754
imp 8755 89
imp 8747 8756
all 8757
imp 8758 89
all 8759
imp 204 567
imp 460 8761
all 8762
* 6 362
s 8764
* 8765 1
* 6716 17
s 8767
= 8766 8768
imp 8769 89
all 8770
imp 8771 89
imp 618 8772
all 8773
imp 8774 89
all 8775
imp 8776 89
imp 8763 8777
imp 559 8778
spec 635 17 1387
spec 8779 5 8780
mp 673 8781 1387
mp 680 8782 1387
= 386 8131
imp 8784 89
all 8785
imp 8786 89
+ 8136 112
= 5 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8787 8793
imp 8794 89
imp 803 7777
imp 787 8796
all 8797
all 8798
imp 8799 89
imp 8795 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
* 308 5
s 8806
* 307 225
+ 8808 17
* 8807 8809
+ 225 8810
= 8811 314
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 312 8816
imp 8817 89
* 8166 112
s 8819
* 8165 698
+ 8821 127
* 8820 8822
+ 698 8823
= 8824 700
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 697 8829
imp 8830 89
imp 707 8831
imp 691 8832
all 8833
all 8834
imp 8835 89
imp 8818 8836
imp 8837 89
s 293
* 278 127
+ 8840 5
* 8839 8841
+ 127 8842
spec 8803 8843 1387
= 25 307
imp 8845 89
all 8846
imp 8847 89
imp 121 6951
spec 175 5 1387
spec 8849 278 8850
= 128 307
imp 8852 89
all 8853
imp 8854 89
= 25 127
imp 8856 89
all 8857
imp 8858 89
= 113 225
imp 8860 89
all 8861
imp 8862 89
imp 7555 121
imp 8863 8864
= 128 17
imp 8866 89
all 8867
imp 8868 89
imp 108 740
imp 8869 8870
all 8871
spec 125 5 1387
spec 8872 112 8873
spec 8865 278 8874
mp 8859 8875 1387
+ 6602 1
= 8877 307
imp 8878 89
all 8879
imp 8880 89
= 128 6602
imp 8882 89
all 8883
imp 8884 89
* 51 225
= 3221 8886
imp 8887 89
all 8888
imp 8889 89
+ 8886 1
= 8891 5
imp 8892 89
all 8893
imp 8894 89
imp 8895 7555
imp 8890 8896
= 3233 17
imp 8898 89
all 8899
imp 8900 89
imp 108 7566
imp 8901 8902
all 8903
spec 125 112 1387
spec 8904 1937 8905
spec 8897 278 8906
= 112 1937
imp 3872 7555
spec 110 112 1387
spec 8909 1937 8910
= 1 6602
spec 56 112 1387
refl 1937
law 8914
subst 8912 1937 112 8913 8915
mp 8908 8911 8916
mp 8885 8907 8917
= 128 127
imp 8919 89
all 8920
imp 8921 89
= 447 246
imp 8923 89
all 8924
imp 8925 89
= 447 223
imp 8927 89
all 8928
imp 8929 89
= 8891 231
imp 8931 89
all 8932
imp 8933 89
imp 7555 8934
imp 8930 8935
= 447 226
imp 8937 89
all 8938
imp 8939 89
+ 1935 1
= 8941 1007
imp 8942 89
all 8943
imp 8944 89
imp 108 8945
imp 8940 8946
all 8947
= 8941 148
imp 8949 89
all 8950
imp 8951 89
imp 108 8952
imp 673 8953
all 8954
all 8955
spec 157 51 1387
spec 8956 168 8957
spec 8948 112 8958
spec 8936 112 8959
spec 451 17 1387
mp 8926 8960 8961
spec 92 112 1387
mp 8922 8962 8963
mp 8881 8918 8964
mp 8855 8876 8965
mp 8848 8851 8966
mp 312 1387 8967
* 1 8841
+ 8969 127
* 8970 279
+ 8971 5
= 8843 8972
spec 8813 8970 1387
s 650
* 8975 8809
+ 225 8976
* 1 8809
+ 8978 225
* 8979 308
+ 8980 17
= 8977 8981
* 8131 1
s 8983
* 8130 362
+ 8985 5
* 8984 8986
+ 362 8987
* 1 8986
+ 8989 362
* 8990 8131
+ 8991 5
= 8988 8992
all 8993
* 8166 1
s 8995
* 8165 17
+ 8997 5
* 8996 8998
+ 17 8999
* 1 8998
+ 9001 17
* 9002 8166
+ 9003 5
= 9000 9004
all 9005
all 9006
spec 648 278 1387
spec 9007 127 9008
spec 8994 5 9009
spec 8982 1 9010
mp 8973 8974 9011
intro 9012
mp 8815 8968 9013
intro 9014
mp 8818 1387 9015
* 693 1
= 9017 8823
imp 9018 89
all 9019
imp 9020 89
* 7288 1
= 9022 5
imp 9023 89
all 9024
imp 9025 89
+ 794 5
= 9027 7325
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 7324 9032
imp 9033 89
imp 9026 9034
imp 7332 9035
+ 8985 112
* 8752 9037
= 169 7334
imp 9039 89
all 9040
imp 9041 89
+ 7339 17
= 827 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 9042 9048
imp 9049 89
* 7334 1
= 9051 5
imp 9052 89
all 9053
imp 9054 89
+ 827 5
= 9056 9043
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9042 9061
imp 9062 89
imp 9055 9063
imp 9050 9064
all 9065
= 169 7902
imp 9067 89
all 9068
imp 9069 89
+ 7907 17
= 2274 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
* 7902 1
= 9079 5
imp 9080 89
all 9081
imp 9082 89
+ 2274 5
= 9084 9071
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9070 9089
imp 9090 89
imp 9083 9091
imp 9078 9092
all 9093
all 9094
= 2930 314
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 312 9100
imp 9101 89
+ 2930 5
= 9103 314
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 312 9108
imp 9109 89
imp 654 9110
imp 9102 9111
all 9112
all 9113
all 9114
spec 668 362 1387
spec 9115 225 9116
spec 9095 5 9117
spec 9066 1 9118
spec 9036 9038 9119
mp 707 9120 1387
= 9017 8820
imp 9122 89
all 9123
imp 9124 89
* 893 698
s 9126
* 9127 127
s 9128
= 9022 9129
imp 9130 89
all 9131
imp 9132 89
* 9129 5
= 9022 9134
imp 9135 89
all 9136
imp 9137 89
imp 9133 9138
= 9051 17
imp 9140 89
all 9141
imp 9142 89
= 9051 69
imp 9144 89
all 9145
imp 9146 89
imp 9143 9147
all 9148
spec 480 8749 1387
spec 9149 8752 9150
spec 9139 9037 9151
= 7 362
imp 9153 89
all 9154
imp 9155 89
* 6 698
s 9157
* 9158 1
= 9159 9129
imp 9160 89
all 9161
imp 9162 89
imp 9156 9163
spec 9164 5 1387
mp 691 9165 1387
mp 9125 9152 9166
mp 9021 9121 9167
intro 9168
intro 9169
gen 9170
gen 9171
mp 8835 9016 9172
intro 9173
mp 8838 8844 9174
intro 9175
mp 8805 1387 9176
intro 9177
gen 9178
mp 8760 8783 9179
intro 9180
dne 9181
intro 9182
intro 9183
intro 9184
gen 9185
gen 9186
gen 9187
gen 9188
mp 731 8743 9189
intro 9190
mp 312 1387 1387
intro 9192
intro 9193
mp 320 1387 9194
intro 9195
dne 9196
mp 312 1387 9197
mp 318 1387 1387
intro 9199
intro 9200
mp 320 1387 9201
intro 9202
dne 9203
+ 362 17
= 9205 8788
imp 9206 89
all 9207
imp 9208 89
= 8983 17
imp 9210 89
all 9211
+ 698 112
+ 8171 127
= 9213 9214
imp 9215 89
all 9216
imp 9217 89
* 8 8131
+ 9219 112
= 9205 9220
spec 9216 8 1387
* 18 8166
+ 9223 127
= 1990 9224
* 5 8131
+ 9226 112
= 1 698
refl 362
law 9229
subst 9228 362 9227 1387 9230
* 17 8166
+ 9232 127
+ 9233 1
= 9234 9224
* 8166 5
= 1 9236
refl 8983
law 9238
subst 9237 8983 17 1387 9239
subst 3875 17 8983 9240 3883
+ 9233 9236
= 9242 1
* 127 225
* 1 9244
* 5 9244
+ 415 112
+ 9246 9247
+ 5 9248
+ 2884 9249
+ 9245 9250
+ 1 9251
= 1 9224
= 9224 1
+ 9246 415
+ 5 9255
+ 2884 9256
+ 9245 9257
+ 1 9258
+ 9259 112
* 225 362
* 5 9261
* 17 9261
+ 9263 3873
+ 17 9264
+ 363 9265
+ 9262 9266
+ 5 9267
+ 9268 127
= 9269 1
+ 9258 112
+ 1 9271
+ 9267 127
+ 5 9273
= 9274 8
= 9273 1
+ 9257 112
+ 9245 9277
+ 9266 127
+ 9262 9279
+ 9262 1
= 9280 9281
= 9279 1
+ 9256 112
+ 2884 9284
+ 9265 127
+ 363 9286
+ 363 1
= 9287 9288
= 9286 1
+ 9255 112
+ 5 9291
+ 9264 127
+ 17 9293
= 9294 25
+ 9264 1
+ 3873 1
+ 9263 9297
= 9296 9298
* 362 698
* 112 9300
+ 9301 5
+ 9302 1
+ 9301 8
= 9303 9304
all 9305
spec 23 9246 1387
spec 9306 415 9307
spec 9299 112 9308
refl 9292
law 9310
subst 9295 9291 9248 9309 9311
+ 9265 1
+ 17 9296
= 9313 9314
+ 112 8
= 159 9316
all 9317
spec 23 5 1387
spec 9318 9255 9319
spec 9315 112 9320
subst 9290 9292 9249 9312 9321
refl 9285
law 9323
subst 9289 9284 9249 9322 9324
+ 9266 1
+ 363 9313
= 9326 9327
* 17 698
+ 9329 5
+ 9330 1
+ 9329 8
= 9331 9332
all 9333
spec 23 2884 1387
spec 9334 9256 9335
spec 9328 112 9336
subst 9283 9285 9250 9325 9337
refl 9278
law 9339
subst 9282 9277 9250 9338 9340
+ 9267 1
+ 9262 9326
= 9342 9343
* 17 9300
+ 9345 5
+ 9346 1
+ 9345 8
= 9347 9348
all 9349
spec 23 9245 1387
spec 9350 9257 9351
spec 9344 112 9352
subst 9276 9278 9251 9341 9353
refl 9272
law 9355
subst 9275 9271 9251 9354 9356
+ 9268 1
+ 5 9342
= 9358 9359
spec 22 9258 5033
spec 9360 112 9361
subst 9270 9272 9252 9357 9362
+ 1 127
= 9224 9364
= 9223 1
+ 9244 225
+ 51 9367
* 13 9368
+ 5 17
+ 9261 362
+ 51 9371
* 9370 9372
= 9373 1
+ 9245 2884
+ 1 9375
+ 9376 9256
+ 9262 363
+ 5 9378
+ 9379 9265
= 9380 1
+ 9375 9256
+ 1 9382
+ 9378 9265
+ 5 9384
= 9385 8
+ 9378 1
+ 9262 9288
= 9387 9388
spec 9350 2884 9351
spec 9389 9256 9390
refl 9383
law 9392
subst 9386 9382 9258 9391 9393
+ 9379 1
+ 5 9387
= 9395 9396
spec 22 9375 5033
spec 9397 9256 9398
subst 9381 9383 9259 9394 9399
* 1 9368
* 5 9368
+ 9401 9402
* 5 9372
* 17 9372
+ 9404 9405
= 9406 1
+ 9376 9402
+ 9379 9405
= 9409 9395
= 9405 1
* 5 9367
+ 5249 9412
* 17 9371
+ 6139 9414
= 9415 1
+ 5 9412
+ 17 9414
= 9418 25
+ 9261 1
* 17 9420
+ 9263 70
= 9421 9422
* 112 8
+ 148 469
= 9424 9425
all 9426
spec 74 5 1387
spec 9427 9244 9428
spec 9423 225 9429
refl 9417
law 9431
subst 9419 9412 9255 9430 9432
+ 1 9414
= 9415 9434
refl 9413
law 9436
subst 9435 5249 5 2812 9437
subst 9416 9417 9256 9433 9438
* 17 447
+ 6139 70
= 9440 9441
spec 9427 51 9428
spec 9442 9367 9443
subst 9411 9413 9256 9439 9444
refl 9408
law 9446
subst 9410 9402 9256 9445 9447
+ 1 9405
= 9406 9449
= 9404 1
* 1 9367
+ 52 9452
* 5 9371
+ 5249 9454
= 9455 1
+ 1 9452
+ 5 9454
= 9458 8
* 5 9420
+ 9262 59
= 9460 9461
spec 73 9244 5259
spec 9462 225 9463
refl 9457
law 9465
subst 9459 9452 9375 9464 9466
+ 1 9454
= 9455 9468
refl 9453
law 9470
subst 9469 52 1 5252 9471
subst 9456 9457 9376 9467 9472
spec 5258 9367 5260
subst 9451 9453 9376 9473 9474
refl 9403
law 9476
subst 9450 9401 9376 9475 9477
subst 9407 9408 9377 9448 9478
* 9370 1
+ 59 70
= 9480 9481
spec 80 1 1387
spec 79 5 9483
spec 9482 9368 9484
subst 9374 9403 9377 9479 9485
subst 9374 9377 9259 9400 9486
* 13 8131
* 9370 8166
= 9489 9480
= 8166 1
+ 9367 51
+ 9371 51
= 9493 1
+ 51 225
+ 9244 9495
+ 9261 447
+ 51 9420
= 9497 9498
+ 9300 8
+ 9300 1
+ 5 9501
= 9500 9502
all 9503
spec 34 9244 1387
spec 9504 51 9505
spec 9499 225 9506
+ 9244 3256
+ 362 51
+ 9261 9509
= 9510 9420
+ 1 362
= 3233 9512
spec 15 225 1387
spec 9513 51 9514
refl 9508
law 9516
subst 9511 3256 9495 9515 9517
+ 9371 1
+ 9261 3233
= 9519 9520
+ 9300 5
+ 9522 1
= 9523 9500
all 9524
spec 23 9244 1387
spec 9525 225 9526
spec 9521 51 9527
subst 9494 9508 9496 9518 9528
subst 9494 9496 9368 9507 9529
s 9367
= 1 9493
+ 9367 0
s 9533
+ 9371 0
s 9535
= 9536 193
add0 9367
law 9538
refl 9534
law 9540
subst 9537 9533 9367 9539 9541
addS 9367 0
law 9543
subst 9494 9534 9531 9542 9544
refl 9492
law 9546
subst 9532 9492 9531 9545 9547
= 8166 193
= 8165 1
* 3251 225
* 9495 362
= 9552 1
+ 225 9244
spec 9513 9244 9514
+ 8886 9244
* 51 362
+ 9557 9261
+ 1 9261
= 9558 9559
spec 56 225 1387
refl 9556
law 9562
subst 9560 8886 225 9561 9563
* 9495 1
* 225 1
+ 55 9566
= 9565 9567
spec 1979 127 1980
spec 9568 225 9569
subst 9553 9556 9554 9564 9570
subst 9553 9554 9367 9555 9571
= 8165 2977
= 226 1
= 1 3256
= 3256 1
+ 127 0
s 9577
= 2723 193
add0 127
law 9580
refl 9578
law 9582
subst 9579 9577 127 9581 9583
addS 127 0
law 9585
subst 9576 9578 223 9584 9586
refl 3254
law 9588
subst 9575 3254 223 9587 9589
subst 9574 3254 3251 3259 9590
refl 8130
law 9592
subst 9573 223 3251 9591 9593
subst 9550 9551 9367 9572 9594
refl 8131
law 9596
subst 9549 8130 9367 9595 9597
subst 9491 9531 9492 9548 9598
subst 9491 9492 9368 9530 9599
refl 9488
law 9601
subst 9490 8131 9368 9600 9602
= 9223 8171
spec 8725 1 8726
refl 9219
law 9606
subst 9604 8 13 9605 9607
subst 9366 9488 9369 9603 9608
subst 9366 9369 9259 9487 9609
refl 9220
law 9611
subst 9365 9219 9259 9610 9612
subst 9254 9260 9252 9363 9613
subst 9253 9220 9252 9614 9612
+ 9249 9376
+ 3873 127
+ 9263 9617
+ 17 9618
+ 9619 9379
= 9620 1
+ 2884 9248
+ 9245 9622
+ 1 9623
+ 5 9624
+ 363 9618
+ 9262 9626
+ 5 9627
+ 17 9628
= 9629 1
+ 5 9623
+ 1 9631
+ 17 9627
+ 5 9633
= 9634 8
= 9633 1
+ 5 9622
+ 9245 9637
+ 17 9626
+ 9262 9639
= 9640 9281
+ 17 9288
+ 363 25
= 9642 9643
+ 5 113
= 9316 9645
all 9646
spec 34 5 1387
spec 9647 2884 9648
spec 9644 9248 9649
refl 9638
law 9651
subst 9641 9637 9250 9650 9652
+ 17 9281
+ 9262 25
= 9654 9655
spec 9647 9245 9648
spec 9656 9622 9657
subst 9636 9638 9251 9653 9658
refl 9632
law 9660
subst 9635 9631 9251 9659 9661
spec 9647 1 9648
spec 32 9623 9663
subst 9630 9632 9252 9662 9664
+ 9248 9376
+ 5 9666
+ 9618 9379
+ 17 9668
= 9669 25
= 9668 1
+ 2884 9247
+ 9245 9672
+ 1 9673
+ 9246 9674
+ 363 9617
+ 9262 9676
+ 5 9677
+ 9263 9678
= 9679 1
+ 9246 9673
+ 1 9681
+ 9263 9677
+ 5 9683
= 9684 8
= 9683 1
+ 9246 9672
+ 9245 9687
+ 9263 9676
+ 9262 9689
= 9690 9281
+ 9263 9288
+ 9263 1
+ 363 9693
= 9692 9694
+ 9301 1
+ 5 9696
= 9304 9697
all 9698
spec 34 9246 1387
spec 9699 2884 9700
spec 9695 9247 9701
refl 9688
law 9703
subst 9691 9687 9622 9702 9704
+ 9263 9281
+ 9262 9693
= 9706 9707
spec 9699 9245 9700
spec 9708 9672 9709
subst 9686 9688 9623 9705 9710
refl 9682
law 9712
subst 9685 9681 9623 9711 9713
+ 9263 8
+ 5 9693
= 9715 9716
spec 9699 1 9700
spec 9717 9673 9718
subst 9680 9682 9624 9714 9719
+ 9247 9376
+ 9246 9721
+ 9617 9379
+ 9263 9723
= 9724 9693
= 9723 1
+ 2884 112
+ 9245 9727
+ 1 9728
+ 415 9729
+ 363 127
+ 9262 9731
+ 5 9732
+ 3873 9733
= 9734 1
+ 415 9728
+ 1 9736
+ 3873 9732
+ 5 9738
= 9739 8
= 9738 1
+ 415 9727
+ 9245 9742
+ 3873 9731
+ 9262 9744
= 9745 9281
+ 3873 9288
+ 363 9297
= 9747 9748
+ 6312 8
+ 6312 1
+ 5 9751
= 9750 9752
all 9753
spec 34 415 1387
spec 9754 2884 9755
spec 9749 112 9756
refl 9743
law 9758
subst 9746 9742 9672 9757 9759
+ 3873 9281
+ 9262 9297
= 9761 9762
spec 9754 9245 9755
spec 9763 9727 9764
subst 9741 9743 9673 9760 9765
refl 9737
law 9767
subst 9740 9736 9673 9766 9768
+ 3873 8
+ 5 9297
= 9770 9771
spec 9754 1 9755
spec 9772 9728 9773
subst 9735 9737 9674 9769 9774
+ 112 9376
+ 415 9776
+ 127 9379
+ 3873 9778
= 9779 9297
= 9778 1
+ 112 9375
+ 1 9782
+ 127 9378
+ 5 9784
= 9785 8
= 9784 1
+ 112 2884
+ 9245 9788
+ 127 363
+ 9262 9790
= 9791 9281
= 128 9364
spec 15 112 1387
spec 9793 2884 9794
refl 9789
law 9796
subst 9792 9788 9727 9795 9797
+ 127 9281
+ 9262 128
= 9799 9800
+ 225 8
+ 5 3221
= 9802 9803
all 9804
spec 34 112 1387
spec 9805 9245 9806
spec 9801 2884 9807
subst 9787 9789 9728 9798 9808
refl 9783
law 9810
subst 9786 9782 9728 9809 9811
spec 9805 1 9806
spec 1906 9375 9813
subst 9781 9783 9729 9812 9814
refl 9777
law 9816
subst 9780 9776 9729 9815 9817
+ 9617 1
+ 3873 128
= 9819 9820
+ 6312 5
+ 9822 1
= 9823 9750
all 9824
spec 23 415 1387
spec 9825 112 9826
spec 9821 9376 9827
subst 9726 9777 9730 9818 9828
subst 9726 9730 9674 9775 9829
refl 9722
law 9831
subst 9725 9721 9674 9830 9832
+ 9618 1
+ 9263 9819
= 9834 9835
spec 9306 9247 9307
spec 9836 9376 9837
subst 9671 9722 9675 9833 9838
subst 9671 9675 9624 9720 9839
refl 9667
law 9841
subst 9670 9666 9624 9840 9842
+ 9619 1
+ 17 9834
= 9844 9845
spec 9318 9248 9319
spec 9846 9376 9847
subst 9621 9667 9625 9843 9848
subst 9621 9625 9252 9665 9849
+ 9249 8983
+ 9619 9236
= 9852 9844
= 9236 1
* 9368 1
* 9372 5
= 9856 1
* 9367 1
+ 55 9858
* 9371 5
+ 343 9860
= 9861 1
+ 1 9858
+ 5 9860
= 9864 8
= 9860 1
* 9244 1
+ 9867 9566
* 9261 5
* 362 5
+ 9869 9870
= 9871 1
+ 9245 9566
+ 9262 9870
= 9874 9281
* 362 1
= 9876 2977
spec 66 225 1387
spec 9877 1 9878
refl 9873
law 9880
subst 9875 9566 2884 9879 9881
+ 1 9870
= 9871 9883
= 9869 1
* 127 2884
* 225 363
= 9887 1
* 3148 225
* 415 1
* 5 9566
= 9890 9891
spec 85 127 3144
spec 9892 225 9893
* 3127 225
* 3159 362
= 9896 2977
= 9566 2884
spec 66 127 1387
spec 9898 1 9899
refl 9895
law 9901
subst 9897 3127 3148 9900 9902
= 1 9896
* 9870 1
* 362 59
= 9905 9906
all 9907
spec 86 127 1387
spec 9908 1 9909
spec 3162 225 9910
subst 9904 9895 9886 9911 9902
subst 9888 9895 9889 9903 9912
subst 9888 9889 9245 9894 9913
* 127 9566
* 225 9870
= 9916 9566
refl 9915
law 9918
subst 9917 9566 2884 9879 9919
* 9261 1
* 225 9876
= 9921 9922
spec 9908 225 9909
spec 9923 1 9924
subst 9885 9915 9886 9920 9925
subst 9885 9886 9245 9914 9926
refl 9868
law 9928
subst 9884 9867 9245 9927 9929
subst 9872 9873 9375 9882 9930
* 9371 1
+ 9921 9876
= 9932 9933
* 9522 1
* 9300 1
+ 9936 59
= 9935 9937
all 9938
spec 80 9244 1387
spec 9939 225 9940
spec 9934 1 9941
subst 9866 9868 9375 9931 9942
refl 9863
law 9944
subst 9865 9858 9375 9943 9945
+ 1 9860
= 9861 9947
refl 9859
law 9949
subst 9948 55 1 2611 9950
subst 9862 9863 9376 9946 9951
* 9372 1
+ 55 9932
= 9953 9954
spec 1979 9367 1980
spec 9955 1 9956
subst 9857 9859 9376 9952 9957
= 9236 64
subst 9959 8131 9368 9600 9239
subst 9854 9855 9376 9958 9960
refl 9851
law 9962
subst 9853 8983 9376 9961 9963
+ 1 9236
= 9242 9965
= 9233 1
= 9233 9364
= 9232 1
= 9232 70
refl 9226
law 9971
subst 9970 8131 9368 9600 9972
subst 9969 9402 9256 9445 9973
refl 9227
law 9975
subst 9968 9226 9256 9974 9976
subst 9967 9284 9249 9322 9977
+ 9227 8983
refl 9979
law 9980
subst 9966 9227 9249 9978 9981
subst 9243 9851 9616 9964 9982
subst 9243 9616 9252 9850 9983
subst 9243 9252 9220 9615 9984
subst 9235 8983 17 9241 9985
subst 9225 9227 362 9231 9986
mp 9221 9222 9987
intro 9988
mp 9218 1387 9989
intro 9990
gen 9991
mp 9212 1387 9992
intro 9993
dne 9994
mp 9209 1387 9995
intro 9996
gen 9997
mp 317 9204 9998
intro 9999
dne 10000
mp 659 9198 10001
intro 10002
intro 10003
intro 10004
gen 10005
gen 10006
gen 10007
gen 10008
gen 10009
mp 669 9191 10010
intro 10011
+ 2166 17
* 770 10013
+ 112 10014
= 10015 1
* 5 112
* 1 10017
* 17 112
* 1 10019
* 17 1195
* 1 10021
+ 17 10019
+ 5 10023
+ 10022 10024
+ 10020 10025
+ 10018 10026
+ 64 10027
* 5 10013
+ 10029 112
* 10030 223
+ 10031 17
= 1 10032
= 10032 1
+ 10022 10023
+ 10020 10035
+ 10018 10036
+ 64 10037
+ 10038 5
* 5 17
* 5 6451
* 5 2575
* 112 1581
* 5 10043
+ 112 2575
+ 10044 10045
+ 10042 10046
+ 10041 10047
+ 10040 10048
+ 10049 17
= 10050 1
+ 10037 5
+ 64 10052
+ 10048 17
+ 10040 10054
+ 10040 1
= 10055 10056
= 10054 1
+ 10036 5
+ 10018 10059
+ 10047 17
+ 10041 10061
+ 10041 1
= 10062 10063
= 10061 1
+ 10035 5
+ 10020 10066
+ 10046 17
+ 10042 10068
+ 10042 1
= 10069 10070
= 10068 1
+ 10023 5
+ 10022 10073
+ 10045 17
+ 10044 10075
+ 10044 1
= 10076 10077
= 10075 1
+ 5 10019
+ 17 10080
+ 112 25
+ 17 113
= 10082 10083
spec 1907 5 1908
spec 10084 10019 10085
+ 10019 5
+ 17 10087
+ 2575 17
+ 112 10089
= 10090 113
+ 2575 1
+ 1 2575
= 10092 10093
spec 15 10019 1387
spec 10094 5 10095
refl 10088
law 10097
subst 10091 10087 10080 10096 10098
+ 10045 1
+ 112 10092
= 10100 10101
spec 2059 10019 2060
spec 10102 5 10103
subst 10079 10088 10081 10099 10104
subst 10079 10081 10024 10086 10105
refl 10074
law 10107
subst 10078 10073 10024 10106 10108
+ 10046 1
+ 10044 10100
= 10110 10111
* 127 2495
* 17 10113
+ 10114 5
+ 10115 1
+ 10114 8
= 10116 10117
all 10118
spec 23 10022 1387
spec 10119 10023 10120
spec 10112 5 10121
subst 10072 10074 10025 10109 10122
refl 10067
law 10124
subst 10071 10066 10025 10123 10125
+ 10047 1
+ 10042 10110
= 10127 10128
* 17 9244
+ 10130 5
+ 10131 1
+ 10130 8
= 10132 10133
all 10134
spec 23 10020 1387
spec 10135 10035 10136
spec 10129 5 10137
subst 10065 10067 10026 10126 10138
refl 10060
law 10140
subst 10064 10059 10026 10139 10141
+ 10048 1
+ 10041 10127
= 10143 10144
* 17 901
+ 10146 5
+ 10147 1
+ 10146 8
= 10148 10149
all 10150
spec 23 10018 1387
spec 10151 10036 10152
spec 10145 5 10153
subst 10058 10060 10027 10142 10154
refl 10053
law 10156
subst 10057 10052 10027 10155 10157
+ 10049 1
+ 10040 10143
= 10159 10160
+ 10087 1
+ 10019 8
= 10162 10163
all 10164
spec 23 64 1387
spec 10165 10037 10166
spec 10161 5 10167
subst 10051 10053 10028 10158 10168
= 10032 42
= 10031 1
+ 10020 17
+ 64 10172
* 10173 1890
+ 10042 112
+ 10040 10175
* 10176 3251
= 10177 1
+ 64 10018
+ 10179 10036
+ 10040 10041
+ 10181 1
+ 10040 10063
= 10182 10183
spec 10165 10018 10166
spec 10184 10036 10185
* 64 1890
* 10172 1890
+ 10187 10188
* 10040 3251
* 10175 3251
+ 10190 10191
= 10192 1
+ 10179 10188
+ 10181 10191
= 10195 10182
= 10191 1
+ 10020 10022
+ 10198 10023
+ 10042 10044
+ 10200 1
+ 10042 10077
= 10201 10202
spec 10135 10022 10136
spec 10203 10023 10204
* 10020 1890
* 17 1890
+ 10206 10207
* 10042 3251
* 112 3251
+ 10209 10210
= 10211 1
+ 10198 10207
+ 10200 10210
= 10214 10201
= 10210 1
+ 6139 10019
+ 6177 2575
= 10218 10093
spec 53 17 1387
refl 10217
law 10221
subst 10219 6139 17 10220 10222
* 112 447
+ 6177 469
= 10224 10225
* 127 8
+ 3122 3127
= 10227 10228
all 10229
spec 74 17 1387
spec 10230 51 10231
spec 10226 112 10232
subst 10216 10217 10023 10223 10233
refl 10213
law 10235
subst 10215 10207 10023 10234 10236
+ 1 10210
= 10211 10238
= 10209 1
* 10020 51
* 10020 112
+ 10241 10242
* 10042 51
* 10042 127
+ 10244 10245
= 10246 1
+ 10020 10242
+ 10042 10245
= 10249 10070
= 10245 1
* 10019 112
* 1 10252
* 2575 127
* 5 10254
= 10255 59
* 2575 1
* 112 3127
= 10257 10258
all 3158
spec 86 17 1387
spec 10260 112 10261
spec 10259 112 10262
refl 10253
law 10264
subst 10256 10252 10021 10263 10265
* 10042 1
* 5 10257
= 10267 10268
spec 85 10019 3144
spec 10269 112 10270
subst 10251 10253 10022 10266 10271
refl 10248
law 10273
subst 10250 10242 10022 10272 10274
+ 1 10245
= 10246 10276
spec 53 10020 1387
refl 10243
law 10279
subst 10277 10241 10020 10278 10280
subst 10247 10248 10198 10275 10281
* 10042 447
+ 10244 10267
= 10283 10284
* 10130 8
* 10130 5
* 10130 1
+ 10287 10288
= 10286 10289
all 10290
spec 74 10020 1387
spec 10291 51 10292
spec 10285 112 10293
subst 10240 10243 10198 10282 10294
refl 10208
law 10296
subst 10239 10206 10198 10295 10297
subst 10212 10213 10199 10237 10298
* 10175 1
+ 10267 469
= 10300 10301
* 10131 1
+ 10288 59
= 10303 10304
all 10305
spec 80 10020 1387
spec 10306 17 10307
spec 10302 1890 10308
subst 10197 10208 10199 10299 10309
subst 10197 10199 10036 10205 10310
refl 10194
law 10312
subst 10196 10188 10036 10311 10313
+ 1 10191
= 10192 10315
= 10190 1
* 64 51
* 64 112
+ 10318 10319
* 10040 51
* 10040 127
+ 10321 10322
= 10323 1
+ 64 10319
+ 10040 10322
= 10326 10056
* 10040 1
* 5 70
= 10328 10329
spec 85 5 3144
spec 10330 112 10331
refl 10325
law 10333
subst 10327 10319 10018 10332 10334
+ 1 10322
= 10323 10336
spec 53 64 1387
refl 10320
law 10339
subst 10337 10318 64 10338 10340
subst 10324 10325 10179 10335 10341
* 10040 447
+ 10321 10328
= 10343 10344
* 10019 8
* 10019 5
* 10019 1
+ 10347 10348
= 10346 10349
all 10350
spec 74 64 1387
spec 10351 51 10352
spec 10345 112 10353
subst 10317 10320 10179 10342 10354
refl 10189
law 10356
subst 10316 10187 10179 10355 10357
subst 10193 10194 10180 10314 10358
* 10176 1
+ 10328 10300
= 10360 10361
* 10087 1
+ 10348 59
= 10363 10364
all 10365
spec 80 64 1387
spec 10366 10172 10367
spec 10362 1890 10368
subst 10178 10189 10180 10359 10369
subst 10178 10180 10038 10186 10370
* 10173 246
* 10176 223
= 10373 10360
= 223 1
spec 9793 51 9794
= 1 3254
= 3254 1
= 9578 193
add0 112
law 10380
refl 2000
law 10382
subst 10379 1999 112 10381 10383
addS 112 0
law 10385
subst 10378 2000 246 10384 10386
refl 1994
law 10388
subst 10377 1994 246 10387 10389
subst 10375 1994 1890 10376 10390
refl 10372
law 10392
subst 10374 246 1890 10391 10393
* 1 223
= 10031 10395
= 10030 1
+ 64 10020
+ 10398 17
+ 10040 10042
+ 10400 1
+ 10040 10070
= 10401 10402
spec 10165 10020 10166
spec 10403 17 10404
= 10030 1990
= 10029 1
* 1 10080
* 5 25
+ 10040 59
= 10409 10410
spec 73 5 5259
spec 10411 10019 10412
= 10029 59
= 10013 1
= 10013 42
spec 3149 17 3150
refl 638
law 10418
subst 10416 548 10019 10417 10419
subst 10415 10087 10080 10096 10420
refl 641
law 10422
subst 10414 638 10080 10421 10423
subst 10407 10408 10398 10413 10424
refl 642
law 10426
subst 10406 641 10398 10425 10427
subst 10397 10399 10173 10405 10428
refl 643
law 10430
subst 10396 642 10173 10429 10431
subst 10171 10372 10174 10394 10432
subst 10171 10174 10038 10371 10433
refl 644
law 10435
subst 10170 643 10038 10434 10436
subst 10034 10039 10028 10169 10437
subst 10033 644 10028 10438 10436
+ 10022 10080
+ 10020 10440
+ 10018 10441
+ 64 10442
+ 17 10443
+ 17 2575
+ 10044 10445
+ 10042 10446
+ 10041 10447
+ 10040 10448
+ 112 10449
= 10450 1
+ 17 10442
+ 64 10452
+ 112 10448
+ 10040 10454
= 10455 10056
= 10454 1
+ 17 10441
+ 10018 10458
+ 112 10447
+ 10041 10460
= 10461 10063
= 10460 1
+ 17 10440
+ 10020 10464
+ 112 10446
+ 10042 10466
= 10467 10070
= 10466 1
+ 10022 10081
+ 112 10445
+ 10044 10471
= 10472 10077
refl 10470
law 10474
subst 10473 10081 10024 10086 10475
+ 112 10077
+ 10044 113
= 10477 10478
spec 1907 10022 1908
spec 10479 10080 10480
subst 10469 10470 10025 10476 10481
refl 10465
law 10483
subst 10468 10464 10025 10482 10484
+ 112 10070
+ 10042 113
= 10486 10487
spec 1907 10020 1908
spec 10488 10440 10489
subst 10463 10465 10026 10485 10490
refl 10459
law 10492
subst 10462 10458 10026 10491 10493
+ 112 10063
+ 10041 113
= 10495 10496
spec 1907 10018 1908
spec 10497 10441 10498
subst 10457 10459 10027 10494 10499
refl 10453
law 10501
subst 10456 10452 10027 10500 10502
+ 112 10056
+ 10040 113
= 10504 10505
spec 1907 64 1908
spec 10506 10442 10507
subst 10451 10453 10028 10503 10508
= 10015 113
= 10014 1
+ 1 1034
+ 51 10512
* 10513 10080
+ 5 3140
+ 51 10515
* 10516 10445
= 10517 1
+ 10018 10198
+ 64 10519
+ 10080 10520
+ 10041 10200
+ 10040 10522
+ 10445 10523
= 10524 1
+ 10022 10019
+ 10020 10526
+ 10018 10527
+ 64 10528
+ 5 10529
+ 10044 2575
+ 10042 10531
+ 10041 10532
+ 10040 10533
+ 17 10534
= 10535 1
+ 5 10528
+ 64 10537
+ 17 10533
+ 10040 10539
= 10540 10056
= 10539 1
+ 5 10527
+ 10018 10543
+ 17 10532
+ 10041 10545
= 10546 10063
= 10545 1
+ 5 10526
+ 10020 10549
+ 17 10531
+ 10042 10551
= 10552 10070
+ 17 10077
+ 10044 25
= 10554 10555
spec 9647 10022 9648
spec 10556 10019 10557
refl 10550
law 10559
subst 10553 10549 10440 10558 10560
+ 17 10070
+ 10042 25
= 10562 10563
spec 9647 10020 9648
spec 10564 10526 10565
subst 10548 10550 10441 10561 10566
refl 10544
law 10568
subst 10547 10543 10441 10567 10569
+ 17 10063
+ 10041 25
= 10571 10572
spec 9647 10018 9648
spec 10573 10527 10574
subst 10542 10544 10442 10570 10575
refl 10538
law 10577
subst 10541 10537 10442 10576 10578
+ 17 10056
+ 10040 25
= 10580 10581
spec 9647 64 9648
spec 10582 10528 10583
subst 10536 10538 10443 10579 10584
+ 10019 10520
+ 5 10586
+ 2575 10523
+ 17 10588
= 10589 25
= 10588 1
+ 10019 10519
+ 64 10592
+ 2575 10522
+ 10040 10594
= 10595 10056
= 10594 1
+ 10019 10198
+ 10018 10598
+ 2575 10200
+ 10041 10600
= 10601 10063
= 10600 1
+ 10019 10022
+ 10020 10604
+ 2575 10044
+ 10042 10606
= 10607 10070
spec 10094 10022 10095
refl 10605
law 10610
subst 10608 10604 10526 10609 10611
+ 2575 10070
+ 10042 10092
= 10613 10614
+ 9244 8
+ 9244 1
+ 5 10617
= 10616 10618
all 10619
spec 34 10019 1387
spec 10620 10020 10621
spec 10615 10022 10622
subst 10603 10605 10527 10612 10623
refl 10599
law 10625
subst 10602 10598 10527 10624 10626
+ 2575 10063
+ 10041 10092
= 10628 10629
spec 10620 10018 10621
spec 10630 10198 10631
subst 10597 10599 10528 10627 10632
refl 10593
law 10634
subst 10596 10592 10528 10633 10635
+ 2575 10056
+ 10040 10092
= 10637 10638
spec 10620 64 10621
spec 10639 10519 10640
subst 10591 10593 10529 10636 10641
refl 10587
law 10643
subst 10590 10586 10529 10642 10644
+ 10445 1
+ 17 10092
= 10646 10647
spec 9318 10019 9319
spec 10648 10520 10649
subst 10525 10587 10530 10645 10650
subst 10525 10530 10443 10585 10651
* 51 10080
* 10512 10080
+ 10653 10654
* 51 10445
* 10515 10445
+ 10656 10657
= 10658 1
+ 10080 10654
+ 10445 10657
= 10661 10646
= 10657 1
+ 10018 10022
+ 10398 10664
+ 10041 10044
+ 10400 10666
= 10667 1
+ 10020 10664
+ 64 10669
+ 10042 10666
+ 10040 10671
= 10672 10056
+ 10042 10063
+ 10041 10070
= 10674 10675
+ 10130 1
+ 5 10677
= 10133 10678
all 10679
spec 34 10020 1387
spec 10680 10018 10681
spec 10676 10022 10682
refl 10670
law 10684
subst 10673 10669 10519 10683 10685
spec 10403 10664 10404
subst 10668 10670 10520 10686 10687
* 1034 10080
+ 10408 10689
* 5 10445
* 3140 10445
+ 10691 10692
= 10693 1
+ 10398 10689
+ 10400 10692
= 10696 10401
= 10692 1
* 1034 5
* 1034 10019
+ 10699 10700
* 3140 17
* 3140 2575
+ 10702 10703
= 10704 1
+ 10018 10700
+ 10041 10703
= 10707 10063
= 10703 1
* 112 10019
* 1 10710
* 127 2575
* 5 10712
= 10713 59
= 10712 1
* 548 112
* 2166 127
= 10717 3148
refl 10716
law 10719
subst 10718 548 10019 10417 10720
= 1 10717
* 2166 1
* 127 469
= 10723 10724
spec 3163 17 3164
spec 10725 112 10726
subst 10722 10716 10710 10727 10720
subst 10715 10716 10252 10721 10728
subst 10715 10252 10021 10263 10729
refl 10711
law 10731
subst 10714 10710 10021 10730 10732
spec 3143 10019 3145
subst 10709 10711 10022 10733 10734
refl 10706
law 10736
subst 10708 10700 10022 10735 10737
+ 1 10703
= 10704 10739
= 10702 1
* 1 148
* 5 146
= 10743 59
spec 3149 5 3150
refl 10742
law 10746
subst 10744 148 10017 10745 10747
spec 3143 5 3145
subst 10741 10742 10018 10748 10749
refl 10701
law 10751
subst 10740 10699 10018 10750 10752
subst 10705 10706 10664 10738 10753
* 3140 25
+ 10702 3141
= 10755 10756
* 17 225
* 10758 8
* 10758 5
* 10758 1
+ 10760 10761
= 10759 10762
all 10763
spec 74 1034 1387
spec 10764 5 10765
spec 10757 10019 10766
subst 10698 10701 10664 10754 10767
refl 10695
law 10769
subst 10697 10689 10664 10768 10770
+ 1 10692
= 10693 10772
refl 10690
law 10774
subst 10773 10408 10398 10413 10775
subst 10694 10695 10665 10771 10776
* 10515 1
+ 59 3141
= 10778 10779
spec 79 1034 9483
spec 10780 10080 10781
subst 10663 10690 10665 10777 10782
subst 10663 10665 10520 10688 10783
refl 10660
law 10785
subst 10662 10654 10520 10784 10786
+ 1 10657
= 10658 10788
= 10656 1
* 51 10019
+ 343 10791
* 51 2575
+ 1935 10793
= 10794 1
+ 5 10791
+ 17 10793
= 10797 25
spec 56 10019 1387
refl 10796
law 10800
subst 10798 10791 10019 10799 10801
+ 1 10793
= 10794 10803
spec 56 5 1387
refl 10792
law 10806
subst 10804 343 5 10805 10807
subst 10795 10796 10080 10802 10808
* 51 25
+ 1935 55
= 10810 10811
spec 1960 5 1961
spec 10812 10019 10813
subst 10790 10792 10080 10809 10814
refl 10655
law 10816
subst 10789 10653 10080 10815 10817
subst 10659 10660 10521 10787 10818
* 10516 1
+ 55 10778
= 10820 10821
spec 1979 10512 1980
spec 10822 10080 10823
subst 10518 10655 10521 10819 10824
subst 10518 10521 10443 10652 10825
* 10513 638
* 10516 10013
= 10828 10820
refl 10827
law 10830
subst 10829 638 10080 10421 10831
* 1 10013
= 10014 10833
= 770 1
+ 10512 51
+ 10515 51
= 10837 1
+ 51 1034
+ 1 10839
spec 4982 1034 4984
+ 1034 51
+ 1 10842
+ 3140 51
+ 5 10844
= 10845 8
+ 3140 1
+ 1 3140
= 10847 10848
spec 15 1034 1387
spec 10849 51 10850
refl 10843
law 10852
subst 10846 10842 10839 10851 10853
+ 10515 1
+ 5 10847
= 10855 10856
spec 22 1034 5033
spec 10857 51 10858
subst 10838 10843 10840 10854 10859
subst 10838 10840 10513 10841 10860
s 10512
= 1 10837
+ 10512 0
s 10864
+ 10515 0
s 10866
= 10867 193
add0 10512
law 10869
refl 10865
law 10871
subst 10868 10864 10512 10870 10872
addS 10512 0
law 10874
subst 10838 10865 10862 10873 10875
refl 10836
law 10877
subst 10863 10836 10862 10876 10878
= 770 193
= 231 1
* 1890 1
* 3251 5
= 10883 1
+ 55 469
+ 343 3122
= 10886 1
+ 1 469
+ 5 3122
= 10889 8
refl 10888
law 10891
subst 10890 469 1034 3151 10892
+ 1 3122
= 10886 10894
refl 10885
law 10896
subst 10895 55 1 2611 10897
subst 10887 10888 10512 10893 10898
* 3251 1
+ 55 3127
= 10900 10901
spec 1979 112 1980
spec 10902 1 10903
subst 10884 10885 10512 10899 10904
= 231 64
refl 251
law 10907
subst 10906 246 1890 10391 10908
subst 10881 10882 10512 10905 10909
refl 637
law 10911
subst 10880 251 10512 10910 10912
subst 10835 10862 10836 10879 10913
subst 10835 10836 10513 10861 10914
refl 639
law 10916
subst 10834 637 10513 10915 10917
subst 10511 10827 10514 10832 10918
subst 10511 10514 10443 10826 10919
refl 640
law 10921
subst 10510 639 10443 10920 10922
subst 10016 10444 10028 10509 10923
subst 10016 10028 644 10439 10924
gen 10925
gen 10926
gen 10927
gen 10928
mp 649 10012 10929
intro 10930
imp 618 8756
all 10932
imp 10933 89
all 10934
imp 10935 89
imp 204 10936
all 10937
spec 10937 1 1387
mp 92 10939 6219
intro 10940
imp 263 8756
all 10942
imp 10943 89
all 10944
imp 10945 89
imp 219 10946
imp 10937 10947
all 10948
= 7 0
imp 10950 89
all 10951
imp 10952 89
imp 10953 627
all 10954
imp 10955 89
all 10956
imp 10957 89
imp 97 10958
ind 10937
* 6 112
s 10961
* 10962 1
* 279 0
s 10964
= 10963 10965
imp 10966 89
all 10967
imp 10968 89
imp 10953 10969
all 10970
spec 10956 0 1387
spec 181 1 1387
imp 97 186
imp 361 10974
= 386 17
imp 10976 89
all 10977
imp 10978 89
imp 108 4255
imp 10979 10980
all 10981
spec 125 193 1387
spec 10982 0 10983
spec 10975 1 10984
mp 10953 10985 1387
mp 97 10986 6227
mp 180 10973 10987
intro 10988
dne 10989
intro 10990
gen 10991
mp 10971 10972 10992
intro 10993
intro 10994
mp 10959 10960 10995
spec 8688 5 8689
mp 102 10997 8691
mp 219 10998 1387
mp 204 1387 10999
= 7 223
imp 11001 89
all 11002
imp 11003 89
* 8166 17
s 11005
= 8766 11006
imp 11007 89
all 11008
imp 11009 89
imp 11004 11010
all 11011
imp 11012 89
all 11013
imp 11014 89
* 579 5
= 11016 8984
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
* 693 5
= 11023 8996
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 8747 11030
imp 8922 11031
imp 8164 11032
imp 8157 11033
imp 7715 8214
imp 460 11035
all 11036
* 789 5
s 9022
= 11038 11039
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 219 11046
imp 8295 11047
imp 11037 11048
imp 8210 11049
all 11050
= 447 698
imp 11052 89
all 11053
imp 11054 89
= 59 794
imp 11056 89
all 11057
imp 11058 89
imp 563 11059
imp 460 11060
all 11061
* 822 5
* 7408 1
s 11064
= 11063 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 219 11072
imp 574 11073
imp 11062 11074
imp 11055 11075
all 11076
all 11077
spec 595 112 1387
spec 11078 17 11079
spec 11051 17 11080
spec 11034 5 11081
mp 559 11082 1387
mp 570 11083 1387
spec 92 17 1387
mp 6206 11084 11085
mp 844 11086 1387
= 7 226
imp 11088 89
all 11089
imp 11090 89
* 9127 17
s 11092
= 9159 11093
imp 11094 89
all 11095
imp 11096 89
imp 11091 11097
all 11098
imp 11099 89
all 11100
imp 11101 89
= 7 893
imp 11103 89
all 11104
imp 11105 89
* 8438 1
* 8469 17
s 11108
= 11107 11109
imp 11110 89
all 11111
imp 11112 89
imp 11106 11113
all 11114
imp 11115 89
all 11116
imp 11117 89
* 127 11093
+ 11119 17
* 9127 11120
s 11121
= 9159 11122
imp 11123 89
all 11124
imp 11125 89
imp 11091 11126
all 11127
* 17 8984
+ 11129 1
spec 11116 11130 1387
* 822 1
= 11132 5
imp 11133 89
all 11134
imp 11135 89
s 9236
* 8820 11137
* 112 11137
+ 11139 5
* 8166 11140
s 11141
= 1 11122
* 9127 1
s 11144
* 127 11145
+ 11146 1
* 9127 11147
s 11148
* 9129 11145
= 11149 11150
* 8469 1
s 11152
* 5 11153
+ 11154 1
* 8469 11155
s 11156
* 8469 5
s 11158
* 11159 11153
= 11157 11160
all 11161
spec 606 8166 1387
spec 11162 112 11163
spec 11151 5 11164
refl 11142
law 11166
subst 11143 11142 11138 11165 11167
= 1 127
imp 11169 89
* 9129 11093
= 9159 11171
imp 11172 89
all 11173
imp 11174 89
* 8469 225
s 11176
= 11132 11177
imp 11178 89
all 11179
imp 11180 89
* 11177 5
= 11132 11182
imp 11183 89
all 11184
imp 11185 89
imp 11181 11186
= 9079 17
imp 11188 89
all 11189
imp 11190 89
= 9079 69
imp 11192 89
all 11193
imp 11194 89
imp 11191 11195
all 11196
* 193 362
s 11198
spec 480 11199 1387
spec 11197 8820 11200
spec 11187 11137 11201
= 7 225
imp 11203 89
all 11204
imp 11205 89
= 11107 11177
imp 11207 89
all 11208
imp 11209 89
imp 9156 11210
spec 11211 1 1387
spec 210 1 1387
spec 209 127 11213
spec 483 1 1387
spec 482 127 11215
mp 11091 11216 1387
mp 7559 11214 11217
mp 11170 11218 1387
mp 11206 11212 11219
mp 9163 11202 11220
mp 11175 1387 11221
intro 11222
* 8469 112
s 11224
* 11177 11225
= 11107 11226
imp 11227 89
all 11228
imp 11229 89
subst 1390 1 127 1387 1468
* 893 794
s 11232
* 11233 1
= 11234 5
imp 11235 89
all 11236
imp 11237 89
* 11137 8820
= 1 11171
* 9129 1
* 1 9129
= 11241 11242
spec 66 8820 1387
spec 11243 11137 11244
refl 11138
law 11246
subst 11240 11138 11239 11245 11247
* 7378 1
= 11249 11093
imp 11250 89
all 11251
imp 11252 89
= 11234 11225
imp 11254 89
all 11255
imp 11256 89
* 11225 5
= 11234 11258
imp 11259 89
all 11260
imp 11261 89
imp 11257 11262
* 1622 827
s 11264
* 11265 1
= 11266 17
imp 11267 89
all 11268
imp 11269 89
= 11266 69
imp 11271 89
all 11272
imp 11273 89
imp 11270 11274
all 11275
spec 480 7349 1387
spec 11276 11137 11277
spec 11263 8820 11278
* 7349 17
= 11280 11137
spec 11251 17 1387
mp 11281 11282 1387
intro 11283
mp 11253 11279 11284
subst 11238 11239 11138 11248 11285
subst 11230 127 1 11231 11286
mp 11175 1387 11287
intro 11288
mp 11170 11223 11289
intro 11290
dne 11291
subst 11136 11138 11142 11168 11292
intro 11293
gen 11294
mp 11128 11131 11295
intro 11296
mp 11118 1387 11297
intro 11298
gen 11299
mp 11019 1387 11300
intro 11301
dne 11302
mp 11102 1387 11303
intro 11304
gen 11305
mp 11022 11087 11306
intro 11307
dne 11308
mp 11015 1387 11309
intro 11310
gen 11311
mp 10935 11000 11312
intro 11313
dne 11314
intro 11315
intro 11316
gen 11317
mp 10949 10996 11318
mp 10938 10941 11319
intro 11320
intro 11321
gen 11322
gen 11323
mp 636 10931 11324
intro 11325
s 148
* 17 11327
+ 11328 5
* 112 11329
s 11330
= 11331 1
* 5 1279
* 1 11333
+ 6282 10040
+ 11334 11335
+ 51 11336
s 548
* 11338 11327
= 1 11339
= 11339 1
+ 51 10040
+ 51 6282
* 11342 11343
+ 51 10019
+ 51 10017
* 11345 11346
= 11347 1
+ 11334 10040
+ 11343 11349
* 5 10021
+ 11351 10019
+ 11346 11352
= 11353 1
+ 6282 11349
+ 51 11355
+ 10017 11352
+ 51 11357
= 11358 447
+ 11351 1
+ 10017 11360
+ 10017 1
+ 11351 11362
= 11361 11363
+ 6451 8
+ 6451 1
+ 5 11366
= 11365 11367
all 11368
spec 34 6282 1387
spec 11369 11334 11370
spec 11364 10040 11371
refl 11356
law 11373
subst 11359 11355 11336 11372 11374
+ 11346 1
+ 51 11362
= 11376 11377
spec 1920 6282 1921
spec 11378 11349 11379
subst 11354 11356 11337 11375 11380
* 51 11343
* 10040 11343
+ 11382 11383
* 51 11346
* 10019 11346
+ 11385 11386
= 11387 1
+ 11343 11383
+ 11346 11386
= 11390 11376
= 11386 1
+ 10040 11334
+ 10019 1
+ 1 10019
= 11394 11395
spec 15 10040 1387
spec 11396 11334 11397
* 10040 6282
+ 10321 11399
* 10019 51
* 10019 10017
+ 11401 11402
= 11403 1
+ 10040 11399
+ 10019 11402
= 11406 11394
= 11402 1
* 1 1279
* 5 11409
* 5 1195
* 17 11411
= 11412 1
* 64 1279
spec 10330 1279 10331
* 59 1279
* 69 1195
* 1 1195
= 11417 11418
= 70 6282
spec 66 5 1387
spec 11420 1 11421
refl 11416
law 11423
subst 11419 59 64 11422 11424
= 1 11417
* 148 1
* 112 59
= 11427 11428
all 11429
spec 86 5 1387
spec 11430 1 11431
spec 84 1279 11432
subst 11426 11416 11410 11433 11424
subst 11413 11416 11414 11425 11434
subst 11413 11414 11334 11415 11435
* 17 6282
* 5 11437
* 112 10017
* 17 11439
= 11440 70
= 11439 1
* 6282 17
* 10017 1
* 5 469
= 11444 11445
spec 85 17 3144
spec 11446 17 11447
* 70 17
* 148 112
= 11450 1034
= 469 1034
spec 66 17 1387
spec 11452 1 11453
refl 11449
law 11455
subst 11451 70 6282 11454 11456
= 1 11450
spec 10260 1 10261
spec 11429 17 11459
subst 11458 11449 11437 11460 11456
subst 11442 11449 11443 11457 11461
subst 11442 11443 11409 11448 11462
refl 11438
law 11464
subst 11441 11437 11409 11463 11465
* 17 469
= 10348 11467
spec 11430 17 11431
spec 11468 6282 11469
subst 11408 11438 11410 11466 11470
subst 11408 11410 11334 11436 11471
refl 11405
law 11473
subst 11407 11399 11334 11472 11474
+ 1 11402
= 11403 11476
spec 53 10040 1387
refl 11400
law 11479
subst 11477 10321 10040 11478 11480
subst 11404 11405 11393 11475 11481
* 10019 447
+ 11401 10348
= 11483 11484
* 2575 8
* 2575 5
+ 11487 10257
= 11486 11488
all 11489
spec 74 10040 1387
spec 11490 51 11491
spec 11485 6282 11492
subst 11392 11400 11393 11482 11493
subst 11392 11393 11349 11398 11494
refl 11389
law 11496
subst 11391 11383 11349 11495 11497
+ 1 11386
= 11387 11499
= 11385 1
* 51 6282
+ 1934 11502
* 51 10017
+ 1934 11504
= 11505 1
+ 51 11502
+ 51 11504
= 11508 447
spec 56 6282 1387
refl 11507
law 11511
subst 11509 11502 6282 11510 11512
+ 1 11504
= 11505 11514
refl 11503
law 11516
subst 11515 1934 51 1949 11517
subst 11506 11507 11343 11513 11518
spec 1956 6282 1962
subst 11501 11503 11343 11519 11520
refl 11384
law 11522
subst 11500 11382 11343 11521 11523
subst 11388 11389 11350 11498 11524
* 11345 1
+ 55 10348
= 11526 11527
spec 1979 10040 1980
spec 11528 11343 11529
subst 11348 11384 11350 11525 11530
subst 11348 11350 11337 11381 11531
* 11342 597
* 11345 11327
= 11534 11526
= 11327 1
+ 6282 51
+ 1 10017
= 11362 11538
spec 15 6282 1387
spec 11539 51 11540
s 6282
+ 10017 51
= 1 11543
= 11543 1
+ 6282 0
s 11546
+ 10017 0
s 11548
= 11549 193
add0 6282
law 11551
refl 11547
law 11553
subst 11550 11546 6282 11552 11554
addS 6282 0
law 11556
subst 11545 11547 11542 11555 11557
refl 11537
law 11559
subst 11544 11537 11542 11558 11560
= 11327 193
refl 597
law 11563
subst 11562 70 6282 11454 11564
subst 11536 11542 11537 11561 11565
subst 11536 11537 11343 11541 11566
refl 11533
law 11568
subst 11535 597 11343 11567 11569
* 1 11327
= 11339 11571
= 11338 1
+ 10040 51
spec 11396 51 11397
s 10040
+ 10019 51
= 1 11577
= 11577 1
+ 10040 0
s 11580
+ 10019 0
s 11582
= 11583 193
add0 10040
law 11585
refl 11581
law 11587
subst 11584 11580 10040 11586 11588
addS 10040 0
law 11590
subst 11579 11581 11576 11589 11591
refl 11574
law 11593
subst 11578 11574 11576 11592 11594
= 11338 193
spec 11452 5 11453
refl 602
law 11598
subst 11596 69 10040 11597 11599
subst 11573 11576 11574 11595 11600
subst 11573 11574 11342 11575 11601
refl 603
law 11603
subst 11572 602 11342 11602 11604
subst 11341 11533 11344 11570 11605
subst 11341 11344 11337 11532 11606
subst 11340 603 11337 11607 11604
+ 11336 51
+ 10017 10019
+ 11351 11610
+ 11611 51
= 11612 1
+ 51 11335
+ 11334 11614
+ 11351 447
+ 51 11360
= 11616 11617
* 17 10043
+ 11619 8
+ 11619 1
+ 5 11621
= 11620 11622
all 11623
spec 34 11334 1387
spec 11624 51 11625
spec 11618 11335 11626
+ 11335 51
+ 11334 11628
+ 11610 51
+ 11351 11630
= 11631 11360
= 11630 1
+ 6282 11342
+ 10017 447
= 11635 11377
spec 11369 51 11370
spec 11636 10040 11637
+ 6282 11574
+ 10017 11577
= 11640 11362
refl 11639
law 11642
subst 11641 11574 11342 11575 11643
+ 11610 1
+ 10017 11394
= 11645 11646
+ 6451 5
+ 11648 1
= 11649 11365
all 11650
spec 23 6282 1387
spec 11651 10040 11652
spec 11647 51 11653
subst 11633 11639 11634 11644 11654
subst 11633 11634 11614 11638 11655
refl 11629
law 11657
subst 11632 11628 11614 11656 11658
+ 11611 1
+ 11351 11645
= 11660 11661
+ 11619 5
+ 11663 1
= 11664 11620
all 11665
spec 23 11334 1387
spec 11666 11335 11667
spec 11662 51 11668
subst 11613 11629 11615 11659 11669
subst 11613 11615 11337 11627 11670
s 11336
= 1 11612
+ 11336 0
s 11674
+ 11611 0
s 11676
= 11677 193
add0 11336
law 11679
refl 11675
law 11681
subst 11678 11674 11336 11680 11682
addS 11336 0
law 11684
subst 11613 11675 11672 11683 11685
refl 11609
law 11687
subst 11673 11609 11672 11686 11688
= 11331 193
= 11330 1
* 1 10040
+ 11692 5
+ 1 11693
* 17 11694
* 5 10019
+ 11696 17
+ 5 11697
* 112 11698
= 11699 1
* 17 11693
+ 70 11701
* 112 11697
+ 148 11703
= 11704 1
+ 6282 11701
+ 10017 11703
= 11707 11362
= 11703 1
* 17 11692
+ 11710 69
* 112 11696
+ 11712 548
= 11713 1
+ 11334 69
+ 11351 548
= 11716 11360
refl 11715
law 11718
subst 11717 69 10040 11597 11719
+ 1 548
= 11713 11721
= 11712 1
* 17 10040
* 1 11724
* 5 10710
= 11726 59
= 10710 1
* 10040 17
spec 11468 17 11469
* 69 17
= 10716 1034
refl 11731
law 11733
subst 11732 69 10040 11597 11734
= 1 10716
* 548 1
* 112 70
= 11737 11738
spec 10260 5 10261
spec 11739 17 11740
subst 11736 11731 11724 11741 11734
subst 11728 11731 11729 11735 11742
subst 11728 11729 11333 11730 11743
refl 11725
law 11745
subst 11727 11724 11333 11744 11746
* 6282 10040
spec 11446 10040 11447
* 70 10040
* 148 10019
= 11751 10020
refl 11750
law 11753
subst 11752 70 6282 11454 11754
= 1 11751
spec 11429 10040 11459
subst 11756 11750 11710 11757 11754
subst 11723 11750 11748 11755 11758
subst 11723 11748 11725 11749 11759
subst 11723 11725 11334 11747 11760
refl 11711
law 11762
subst 11722 11710 11334 11761 11763
subst 11714 11715 11349 11720 11764
+ 11696 1
* 112 11766
+ 11712 469
= 11767 11768
spec 10230 11692 10231
spec 11769 5 11770
subst 11709 11711 11349 11765 11771
refl 11706
law 11773
subst 11708 11701 11349 11772 11774
+ 1 11703
= 11704 11776
refl 11702
law 11778
subst 11777 70 6282 11454 11779
subst 11705 11706 11355 11775 11780
spec 10230 1 10231
spec 9426 11693 11782
subst 11700 11702 11355 11781 11783
subst 11700 11355 11336 11372 11784
= 11330 469
= 11329 1
+ 11693 1
+ 11697 5
= 11789 1
+ 11692 13
+ 11696 8
+ 5 11766
= 11792 11793
* 17 2575
+ 11795 8
+ 11795 1
+ 5 11797
= 11796 11798
all 11799
spec 34 11692 1387
spec 11800 1 11801
spec 11794 5 11802
+ 11692 8
+ 11696 18
= 11805 11766
refl 11804
law 11807
subst 11806 8 13 9605 11808
+ 11697 1
+ 11696 25
= 11810 11811
+ 11795 5
+ 11813 1
= 11814 11796
all 11815
spec 23 11692 1387
spec 11816 5 11817
spec 11812 1 11818
subst 11790 11804 11791 11809 11819
subst 11790 11791 11694 11803 11820
= 11329 13
= 11328 1
* 5 11343
* 17 11346
= 11825 1
+ 5 11692
spec 8725 11692 8726
* 5 6282
+ 5249 11829
* 17 10017
+ 6139 11831
= 11832 1
+ 5 11829
+ 17 11831
= 11835 25
= 11831 1
* 64 17
spec 10330 17 10331
* 59 17
* 69 112
= 11841 1034
refl 11840
law 11843
subst 11842 59 64 11422 11844
= 1 11841
spec 84 17 11432
subst 11846 11840 11829 11847 11844
subst 11837 11840 11838 11845 11848
subst 11837 11838 11692 11839 11849
refl 11834
law 11851
subst 11836 11829 11692 11850 11852
+ 1 11831
= 11832 11854
refl 11830
law 11856
subst 11855 5249 5 2812 11857
subst 11833 11834 11827 11853 11858
spec 9442 6282 9443
subst 11826 11830 11827 11859 11860
subst 11826 11827 11693 11828 11861
= 11328 70
refl 598
law 11864
subst 11863 597 11343 11567 11865
subst 11823 11824 11693 11862 11866
refl 599
law 11868
subst 11822 598 11693 11867 11869
subst 11787 11788 11694 11821 11870
refl 600
law 11872
subst 11786 599 11694 11871 11873
subst 11691 11695 11336 11785 11874
refl 601
law 11876
subst 11690 600 11336 11875 11877
subst 11332 11672 11609 11689 11878
subst 11332 11609 11337 11671 11879
subst 11332 11337 603 11608 11880
gen 11881
gen 11882
gen 11883
mp 607 11326 11884
intro 11885
* 6716 5
* 7349 1
s 11888
= 11887 11889
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
= 58 225
imp 11897 89
all 11898
spec 8163 193 1387
spec 451 1 1387
mp 451 11900 11901
= 113 127
imp 11903 89
all 11904
imp 11905 89
imp 740 186
imp 8014 11907
spec 10982 17 10983
spec 11908 112 11909
+ 193 5
= 11911 17
spec 616 5 1387
+ 6 17
= 11914 1
+ 51 13
+ 168 5
= 1 11917
= 11917 1
+ 1888 5
= 11920 1
+ 51 18
= 11922 447
refl 1918
law 11924
subst 11923 8 13 9605 11925
+ 1888 1
+ 51 25
= 11927 11928
spec 1920 5 1921
spec 11929 1 11930
subst 11921 1918 11916 11926 11931
= 11917 13
= 168 1
spec 8725 51 8726
= 1 1989
= 1989 1
= 1998 193
add0 5
law 11939
refl 5304
law 11941
subst 11938 5303 5 11940 11942
addS 5 0
law 11944
subst 11937 5304 6 11943 11945
refl 5298
law 11947
subst 11936 5298 6 11946 11948
subst 11934 5298 1916 11935 11949
refl 7
law 11951
subst 11933 6 1916 11950 11952
subst 11919 1917 11916 11932 11953
subst 11918 7 11916 11954 11952
+ 447 5
spec 1919 5 5236
= 11914 42
refl 11911
law 11959
subst 11958 193 447 5317 11960
subst 11915 11956 11916 11957 11961
subst 11915 11916 7 11955 11962
subst 11915 7 17 1387 11963
mp 11912 11913 11964
intro 11965
mp 618 11910 11966
mp 11906 11967 1387
mp 8747 11902 11968
* 8316 5
s 11249
= 11970 11971
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
* 6716 1
* 6715 6715
* 6715 11980
s 11981
= 11979 11982
imp 11983 89
all 11984
= 447 6715
imp 11986 89
all 11987
imp 11988 89
spec 546 575 1387
= 447 231
imp 11991 89
all 11992
imp 11993 89
imp 460 11994
imp 8930 11995
spec 467 168 1387
spec 11996 225 11997
mp 8926 11998 8961
mp 8210 11999 1387
mp 11989 11990 12000
* 226 794
s 12002
* 12003 5
s 11234
= 12004 12005
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
* 223 17
* 223 8315
* 12013 12014
+ 12015 5
* 8316 12016
= 12017 11971
imp 12018 89
all 12019
imp 12020 89
* 246 6715
* 1411 12022
+ 12023 1
spec 12010 12024 1387
* 6716 12024
* 7349 12023
s 12027
= 12026 12028
spec 12019 12023 1387
= 12017 1
* 6716 12023
+ 12032 11979
* 8316 12015
+ 12034 11970
= 12035 1
+ 12032 11982
* 8315 8315
* 8315 12038
s 12039
+ 12034 12040
= 12041 1
* 692 12023
s 12043
+ 12032 12044
* 7287 12015
s 12046
+ 12034 12047
= 12048 1
+ 6716 692
* 12050 12023
s 12051
+ 8316 7287
* 12053 12015
s 12054
* 1 12015
s 12056
= 12055 12057
= 1 7378
= 7378 1
+ 246 168
* 12061 362
s 12062
+ 223 246
* 12064 698
s 12065
= 12066 1
+ 6715 692
s 12068
= 1 12053
+ 8316 1
+ 8315 1
s 12072
= 12071 12073
spec 11 6715 1387
spec 12074 692 12075
refl 12050
law 12077
subst 12070 12050 12069 12076 12078
= 12066 193
* 12064 1
+ 234 251
= 12081 12082
+ 226 5
* 12084 1
* 226 1
+ 12086 59
= 12085 12087
all 12088
spec 80 246 1387
spec 12089 168 12090
spec 12083 362 12091
refl 12063
law 12093
subst 12080 12062 12068 12092 12094
subst 12067 12069 12050 12079 12095
s 3031
= 7378 12097
+ 246 17
s 12099
= 1 12064
addS 246 17
law 12102
refl 12061
law 12104
subst 12101 12061 12100 12103 12105
= 226 193
+ 223 112
= 1 12108
refl 12099
law 12110
subst 12109 12099 127 1387 12111
refl 223
law 12113
subst 12107 127 12099 12112 12114
subst 9574 12100 12061 12106 12115
refl 7349
law 12117
subst 12098 223 12061 12116 12118
subst 12060 12063 12050 12096 12119
subst 12059 7349 12050 12120 12118
refl 12052
law 12122
subst 12058 12050 7349 12121 12123
+ 12032 12043
s 12125
+ 12034 12046
s 12127
= 12128 193
= 1 12054
* 12053 1
* 8316 1
* 7287 1
+ 12132 12133
= 12131 12134
+ 12003 5
* 12136 1
* 12003 1
+ 12138 59
= 12137 12139
all 12140
spec 80 6716 1387
spec 12141 692 12142
spec 12135 12023 12143
refl 12051
law 12145
subst 12130 12051 12125 12144 12146
refl 12126
law 12148
subst 12129 12125 12051 12147 12149
addS 12032 12043
law 12151
subst 12049 12126 12052 12150 12152
subst 12049 12052 12028 12124 12153
+ 12034 193
= 12041 12155
= 1 12046
= 12046 1
* 168 1411
* 362 12022
* 12159 12160
* 698 12014
* 1 12162
= 12163 12039
* 246 12013
= 1 12165
= 12165 1
* 168 5
* 246 12168
* 246 17
* 223 12170
= 12171 234
refl 12169
law 12173
subst 12172 12168 362 1387 12174
+ 11696 10017
+ 10040 12176
+ 5 12177
= 1 12171
= 12171 1
+ 5 10040
* 1890 12181
* 3251 10023
= 12183 1
+ 12181 12176
+ 10023 1
+ 17 11394
= 12186 12187
spec 9318 10040 9319
spec 12188 12176 12189
* 51 12181
* 112 12181
+ 12191 12192
* 51 10023
* 127 10023
+ 12194 12195
= 12196 1
+ 12181 12192
+ 10023 12195
= 12199 12186
= 12195 1
+ 10017 11696
+ 1 6451
= 11366 12203
spec 15 10017 1387
spec 12204 11696 12205
* 112 10040
+ 148 12207
* 127 10019
+ 146 12209
= 12210 1
+ 10017 12207
+ 6451 12209
= 12213 11366
= 12209 1
* 5 548
* 17 2166
= 12217 70
refl 12216
law 12219
subst 12218 548 10019 10417 12220
* 10017 17
* 6451 1
* 17 3127
= 12223 12224
spec 11430 112 11431
spec 12225 17 12226
* 148 17
* 146 112
= 12229 1034
refl 12228
law 12231
subst 12230 148 10017 10745 12232
= 1 12229
* 146 1
* 127 70
= 12235 12236
spec 3163 5 3164
spec 12237 17 12238
subst 12234 12228 12207 12239 12232
subst 12215 12228 12222 12233 12240
subst 12215 12222 12216 12227 12241
subst 12215 12216 11696 12221 12242
refl 12212
law 12244
subst 12214 12207 11696 12243 12245
+ 1 12209
= 12210 12247
refl 12208
law 12249
subst 12248 148 10017 10745 12250
subst 12211 12212 12202 12246 12251
* 127 25
+ 146 3127
= 12253 12254
* 225 8
+ 3159 9566
= 12256 12257
all 12258
spec 74 112 1387
spec 12259 5 12260
spec 12255 10040 12261
subst 12201 12208 12202 12252 12262
subst 12201 12202 12176 12206 12263
refl 12198
law 12265
subst 12200 12192 12176 12264 12266
+ 1 12195
= 12196 12268
= 12194 1
* 51 10040
+ 343 12271
+ 1935 10791
= 12273 1
+ 5 12271
+ 17 10791
= 12276 25
spec 56 10040 1387
refl 12275
law 12279
subst 12277 12271 10040 12278 12280
+ 1 10791
= 12273 12282
refl 12272
law 12284
subst 12283 343 5 10805 12285
subst 12274 12275 12181 12281 12286
spec 10812 10040 10813
subst 12270 12272 12181 12287 12288
refl 12193
law 12290
subst 12269 12191 12181 12289 12291
subst 12197 12198 12185 12267 12292
spec 10902 12181 10903
subst 12184 12193 12185 12293 12294
subst 12184 12185 12178 12190 12295
* 1890 12168
* 3251 12170
= 12298 10900
= 12170 1
* 1888 5
* 1890 17
= 12302 1
+ 343 69
+ 1935 548
= 12305 1
+ 5 69
+ 17 548
= 12308 25
refl 12307
law 12310
subst 12309 69 10040 11597 12311
= 12305 11721
refl 12304
law 12314
subst 12313 343 5 10805 12315
subst 12306 12307 12181 12312 12316
= 10882 10885
spec 1979 17 1980
spec 12318 5 12319
subst 12303 12304 12181 12317 12320
= 12170 6282
refl 12168
law 12323
subst 12322 168 1888 2013 12324
subst 12300 12301 12181 12321 12325
refl 12297
law 12327
subst 12299 12168 12181 12326 12328
* 1 12170
= 12171 12330
subst 12331 246 1890 10391 12174
subst 12180 12297 12182 12329 12332
subst 12180 12182 12178 12296 12333
subst 12179 12169 12178 12334 12174
+ 5 10017
* 1888 12336
+ 17 6451
* 1890 12338
= 12339 1
+ 10040 11696
+ 12336 12341
+ 10019 11795
+ 12338 12343
= 12344 1
+ 10017 12341
+ 5 12346
+ 6451 12343
+ 17 12348
= 12349 25
= 12348 1
+ 10040 12202
+ 6451 11795
+ 10019 12353
= 12354 11394
refl 12352
law 12356
subst 12355 12202 12176 12206 12357
+ 6451 11394
+ 10019 11366
= 12359 12360
+ 901 8
+ 901 1
+ 5 12363
= 12362 12364
all 12365
spec 34 10017 1387
spec 12366 10040 12367
spec 12361 11696 12368
subst 12351 12352 12177 12358 12369
refl 12347
law 12371
subst 12350 12346 12177 12370 12372
+ 12338 1
+ 17 11366
= 12374 12375
spec 9318 10017 9319
spec 12376 12341 12377
subst 12345 12347 12178 12373 12378
* 51 12336
* 17 12336
+ 12380 12381
* 51 12338
* 112 12338
+ 12383 12384
= 12385 1
+ 12336 12381
+ 12338 12384
= 12388 12374
= 12384 1
+ 69 11831
* 112 6451
+ 548 12392
= 12393 1
+ 10040 11831
+ 10019 12392
= 12396 11394
= 12392 1
* 10040 112
spec 11468 112 11469
* 548 127
= 12401 3148
refl 11841
law 12403
subst 12402 69 10040 11597 12404
= 1 12401
spec 11739 112 11740
subst 12406 11841 11831 12407 12404
subst 12398 11841 12399 12405 12408
subst 12398 12399 11696 12400 12409
refl 12395
law 12411
subst 12397 11831 11696 12410 12412
+ 1 12392
= 12393 12414
refl 12391
law 12416
subst 12415 69 10040 11597 12417
subst 12394 12395 12341 12413 12418
* 112 25
+ 548 469
= 12420 12421
spec 10230 5 10231
spec 12422 10017 12423
subst 12390 12391 12341 12419 12424
refl 12387
law 12426
subst 12389 12381 12341 12425 12427
+ 1 12384
= 12385 12429
= 12383 1
+ 343 11504
* 51 6451
+ 1935 12433
= 12434 1
+ 5 11504
+ 17 12433
= 12437 25
spec 56 10017 1387
refl 12436
law 12440
subst 12438 11504 10017 12439 12441
+ 1 12433
= 12434 12443
refl 12432
law 12445
subst 12444 343 5 10805 12446
subst 12435 12436 12336 12442 12447
spec 10812 10017 10813
subst 12431 12432 12336 12448 12449
refl 12382
law 12451
subst 12430 12380 12336 12450 12452
subst 12386 12387 12342 12428 12453
spec 12318 12336 12319
subst 12340 12382 12342 12454 12455
subst 12340 12342 12178 12379 12456
* 1888 1411
* 1890 12013
= 12459 10882
= 12013 1
* 1890 5
* 3251 17
= 12463 1
+ 343 148
+ 1935 146
= 12466 1
+ 5 148
+ 17 146
= 12469 25
refl 12468
law 12471
subst 12470 148 10017 10745 12472
+ 1 146
= 12466 12474
refl 12465
law 12476
subst 12475 343 5 10805 12477
subst 12467 12468 12336 12473 12478
spec 10902 5 10903
subst 12464 12465 12336 12479 12480
= 12013 6282
refl 1411
law 12483
subst 12482 246 1890 10391 12484
subst 12461 12462 12336 12481 12485
refl 12458
law 12487
subst 12460 1411 12336 12486 12488
* 1 12013
= 12165 12490
refl 12159
law 12492
subst 12491 168 1888 2013 12493
subst 12167 12458 12337 12489 12494
subst 12167 12337 12178 12457 12495
subst 12167 12178 12169 12335 12496
subst 12167 12169 6715 12175 12497
subst 12166 12159 6715 12498 12493
* 8315 1
= 12500 12039
= 1 12162
= 12162 1
* 362 246
* 12504 6715
* 698 223
* 12506 8315
* 1 8315
= 12507 12508
* 698 1
= 12510 3031
spec 66 362 1387
spec 12511 246 12512
refl 12505
law 12514
subst 12509 12504 6715 12513 12515
= 1 12507
* 12506 1
* 698 234
= 12518 12519
* 794 5
* 12521 1
* 794 59
= 12522 12523
all 12524
spec 86 362 1387
spec 12525 246 12526
spec 12520 6715 12527
subst 12517 12505 12160 12528 12515
subst 12503 12505 11980 12516 12529
refl 12160
law 12531
subst 12502 12160 11980 12530 12532
refl 11981
law 12534
subst 12501 11980 12160 12533 12535
subst 12164 6715 12159 12499 12536
* 12013 1
* 7287 12538
* 12165 12510
= 12539 12540
* 7333 59
* 794 1
* 231 12543
= 12542 12544
all 12545
* 4057 59
* 1007 70
= 12547 12548
all 12549
all 12550
spec 554 168 1387
spec 12551 362 12552
spec 12546 1411 12553
spec 12541 12022 12554
subst 12158 12161 11981 12537 12555
refl 12043
law 12557
subst 12157 12043 11981 12556 12558
refl 12037
law 12560
subst 12156 11981 12043 12559 12561
subst 12042 12045 12028 12154 12562
+ 12034 1
= 12035 12564
refl 12033
law 12566
subst 12565 11979 11982 1387 12567
subst 12036 12037 12028 12563 12568
+ 12015 1
* 8316 12570
+ 12034 12132
= 12571 12572
* 12003 8
+ 12004 12138
= 12574 12575
all 12576
spec 74 6716 1387
spec 12577 12023 12578
spec 12573 1 12579
subst 12031 12033 12028 12569 12580
mp 12029 12030 12581
intro 12582
mp 12021 12025 12583
intro 12584
mp 12012 1387 12585
intro 12586
gen 12587
mp 11985 12001 12588
intro 12589
dne 12590
mp 11978 1387 12591
intro 12592
gen 12593
mp 11899 11969 12594
intro 12595
dne 12596
mp 11896 1387 12597
intro 12598
gen 12599
mp 218 1387 12600
intro 12601
dne 12602
intro 12603
intro 12604
intro 12605
intro 12606
gen 12607
gen 12608
gen 12609
gen 12610
mp 596 11886 12611
intro 12612
* 2166 69
= 12614 1
* 112 83
* 112 69
* 127 12617
= 12618 1
* 112 10329
* 146 148
= 1 12621
spec 12237 70 12238
refl 550
law 12624
subst 12622 550 12620 12623 12625
= 12618 3127
= 12617 1
* 17 148
= 1 12629
= 12629 1
= 12629 70
refl 10329
law 12633
subst 12632 70 6282 11454 12634
subst 12631 11829 11692 11850 12635
subst 12630 10329 11692 12636 12634
* 17 64
= 12207 1
* 1 69
= 12216 59
refl 12640
law 12642
subst 12641 69 10040 11597 12643
* 6282 5
spec 11446 5 11447
* 70 5
= 12228 6282
refl 12647
law 12649
subst 12648 70 6282 11454 12650
= 1 12228
spec 11429 5 11459
subst 12652 12647 12638 12653 12650
subst 12639 12647 12645 12651 12654
subst 12639 12645 12640 12646 12655
subst 12639 12640 11692 12644 12656
= 12617 469
refl 83
law 12659
subst 12658 59 64 11422 12660
subst 12628 12638 11692 12657 12661
subst 12628 11692 10329 12637 12662
refl 12616
law 12664
subst 12627 83 10329 12663 12665
subst 12619 12620 550 12626 12666
spec 10725 59 10726
subst 12615 12616 550 12667 12668
gen 12669
gen 12670
gen 12671
gen 12672
mp 555 12613 12673
intro 12674
spec 537 1 1387
mp 460 12676 1387
* 168 1
* 17 1279
s 12679
= 12678 12680
imp 12681 89
all 12682
imp 12683 89
s 59
* 6 12685
= 12686 541
spec 12682 12685 1387
s 64
* 193 12689
* 1 4552
s 12691
= 12690 12692
subst 3129 5 193 1387 3131
* 6 5
s 12695
* 6964 12696
= 12697 1
+ 4552 12691
+ 4552 12699
+ 4552 12700
+ 1 12701
+ 1 12702
+ 1 12703
+ 51 12704
+ 51 12705
* 193 4566
s 12707
* 6 946
s 12709
= 1 12710
= 12710 1
+ 12705 51
+ 539 540
+ 539 12714
+ 539 12715
+ 5 12716
+ 5 12717
+ 5 12718
+ 51 12719
+ 12720 51
= 12721 1
+ 12704 51
+ 51 12723
+ 12719 51
+ 51 12725
= 12726 447
= 12725 1
+ 51 12703
+ 1 12729
spec 4982 12703 4984
+ 12703 51
+ 1 12732
+ 12718 51
+ 5 12734
= 12735 8
= 12734 1
+ 51 12702
+ 1 12738
spec 4982 12702 4984
+ 12702 51
+ 1 12741
+ 12717 51
+ 5 12743
= 12744 8
= 12743 1
+ 51 12701
+ 1 12747
spec 4982 12701 4984
+ 12701 51
+ 1 12750
+ 12716 51
+ 5 12752
= 12753 8
= 12752 1
+ 51 12700
+ 4552 12756
spec 4862 12700 4863
+ 12700 51
+ 4552 12759
+ 12715 51
+ 539 12761
= 12762 4650
= 12761 1
+ 51 12699
+ 4552 12765
spec 4862 12699 4863
+ 12699 51
+ 4552 12768
+ 12714 51
+ 539 12770
= 12771 4650
= 12770 1
+ 51 12691
+ 4552 12774
spec 4862 12691 4863
+ 12691 51
+ 4552 12777
+ 540 51
+ 539 12779
= 12780 4650
+ 540 1
+ 1 540
= 12782 12783
spec 15 12691 1387
spec 12784 51 12785
refl 12778
law 12787
subst 12781 12777 12774 12786 12788
+ 12714 1
+ 539 12782
= 12790 12791
spec 4727 12691 4728
spec 12792 51 12793
subst 12773 12778 12775 12789 12794
subst 12773 12775 12765 12776 12795
refl 12769
law 12797
subst 12772 12768 12765 12796 12798
+ 12715 1
+ 539 12790
= 12800 12801
spec 4727 12699 4728
spec 12802 51 12803
subst 12764 12769 12766 12799 12804
subst 12764 12766 12756 12767 12805
refl 12760
law 12807
subst 12763 12759 12756 12806 12808
+ 12716 1
+ 539 12800
= 12810 12811
spec 4727 12700 4728
spec 12812 51 12813
subst 12755 12760 12757 12809 12814
subst 12755 12757 12747 12758 12815
refl 12751
law 12817
subst 12754 12750 12747 12816 12818
+ 12717 1
+ 5 12810
= 12820 12821
spec 22 12701 5033
spec 12822 51 12823
subst 12746 12751 12748 12819 12824
subst 12746 12748 12738 12749 12825
refl 12742
law 12827
subst 12745 12741 12738 12826 12828
+ 12718 1
+ 5 12820
= 12830 12831
spec 22 12702 5033
spec 12832 51 12833
subst 12737 12742 12739 12829 12834
subst 12737 12739 12729 12740 12835
refl 12733
law 12837
subst 12736 12732 12729 12836 12838
+ 12719 1
+ 5 12830
= 12840 12841
spec 22 12703 5033
spec 12842 51 12843
subst 12728 12733 12730 12839 12844
subst 12728 12730 12705 12731 12845
refl 12724
law 12847
subst 12727 12723 12705 12846 12848
+ 12720 1
+ 51 12840
= 12850 12851
spec 1920 12704 1921
spec 12852 51 12853
subst 12722 12724 12706 12849 12854
s 12705
= 1 12721
+ 12705 0
s 12858
+ 12720 0
s 12860
= 12861 193
add0 12705
law 12863
refl 12859
law 12865
subst 12862 12858 12705 12864 12866
addS 12705 0
law 12868
subst 12722 12859 12856 12867 12869
refl 12713
law 12871
subst 12857 12713 12856 12870 12872
= 12710 193
= 12709 1
* 447 5088
* 1916 5090
= 12877 1
+ 1 12700
+ 5088 12879
+ 5 12715
+ 5090 12881
= 12882 1
+ 4622 12879
+ 51 12884
+ 4627 12881
+ 51 12886
= 12887 447
= 12886 1
+ 4621 12879
+ 1 12890
+ 4626 12881
+ 5 12892
= 12893 8
= 12892 1
+ 4552 12879
+ 1 12896
+ 539 12881
+ 5 12898
= 12899 8
spec 4652 12700 4659
refl 12897
law 12902
subst 12900 12896 12702 12901 12903
spec 5126 12879 5127
subst 12895 12897 12703 12904 12905
refl 12891
law 12907
subst 12894 12890 12703 12906 12908
spec 5136 12879 5137
subst 12889 12891 12704 12909 12910
refl 12885
law 12912
subst 12888 12884 12704 12911 12913
spec 5146 12879 5147
subst 12883 12885 12705 12914 12915
* 1 5088
+ 5150 12917
* 5 5090
+ 5152 12919
= 12920 1
+ 5088 12917
+ 5090 12919
= 12923 5144
= 12919 1
* 1 4622
+ 52 12926
* 5 4627
+ 5249 12928
= 12929 1
+ 1 12926
+ 5 12928
= 12932 8
= 12928 1
* 1 4621
+ 4552 12935
* 5 4626
+ 539 12937
= 12938 4650
* 5 8
+ 539 59
= 12940 12941
spec 73 1 5259
spec 12942 4552 12943
refl 12936
law 12945
subst 12939 12935 12699 12944 12946
spec 12942 4621 12943
subst 12934 12936 12700 12947 12948
refl 12931
law 12950
subst 12933 12926 12700 12949 12951
+ 1 12928
= 12929 12953
refl 12927
law 12955
subst 12954 52 1 5252 12956
subst 12930 12931 12879 12952 12957
spec 5258 4622 5260
subst 12925 12927 12879 12958 12959
refl 12922
law 12961
subst 12924 12917 12879 12960 12962
+ 1 12919
= 12920 12964
refl 12918
law 12966
subst 12965 5150 5088 5215 12967
subst 12921 12922 12880 12963 12968
spec 1978 5088 5288
subst 12878 12918 12880 12969 12970
subst 12878 12880 12705 12916 12971
* 447 4566
* 1916 946
= 12974 1976
refl 12973
law 12976
subst 12975 4566 5088 5327 12977
= 12709 5331
refl 12707
law 12980
subst 12979 193 447 5317 12981
subst 12875 12973 12876 12978 12982
subst 12875 12876 12705 12972 12983
refl 12708
law 12985
subst 12874 12707 12705 12984 12986
subst 12712 12856 12713 12873 12987
subst 12712 12713 12706 12855 12988
subst 12711 12708 12706 12989 12986
+ 51 4621
* 2354 12991
+ 51 1916
+ 51 4626
* 12993 12994
= 12995 1
+ 1 12879
+ 51 12997
+ 12991 12998
+ 5 12881
+ 51 13000
+ 12994 13001
= 13002 1
+ 4621 12998
+ 51 13004
+ 4626 13001
+ 51 13006
= 13007 447
= 13006 1
+ 4552 12998
+ 1 13010
+ 539 13001
+ 5 13012
= 13013 8
= 13012 1
+ 4552 12997
+ 51 13016
+ 539 13000
+ 51 13018
= 13019 447
= 13018 1
spec 4652 12879 4659
subst 13021 12897 12703 12904 13022
refl 13017
law 13024
subst 13020 13016 12703 13023 13025
spec 4862 12997 4863
subst 13015 13017 12729 13026 13027
refl 13011
law 13029
subst 13014 13010 12729 13028 13030
spec 5126 12998 5127
subst 13009 13011 12730 13031 13032
subst 13009 12730 12705 12731 13033
refl 13005
law 13035
subst 13008 13004 12705 13034 13036
+ 12994 1
+ 51 5125
= 13038 13039
spec 1920 4621 1921
spec 13040 12998 13041
subst 13003 13005 12706 13037 13042
* 51 12991
* 447 12991
+ 13044 13045
* 51 12994
* 1916 12994
+ 13047 13048
= 13049 1
+ 12991 13045
+ 12994 13048
= 13052 13038
= 13048 1
+ 1 12699
+ 12991 13055
+ 5 12714
+ 12994 13057
= 13058 1
+ 4621 13055
+ 51 13060
+ 4626 13057
+ 51 13062
= 13063 447
= 13062 1
+ 4552 13055
+ 1 13066
+ 539 13057
+ 5 13068
= 13069 8
spec 4652 12699 4659
refl 13067
law 13072
subst 13070 13066 12879 13071 13073
spec 5126 13055 5127
subst 13065 13067 12997 13074 13075
refl 13061
law 13077
subst 13064 13060 12997 13076 13078
spec 13040 13055 13041
subst 13059 13061 12998 13079 13080
* 1 12991
+ 13044 13082
* 5 12994
+ 13047 13084
= 13085 1
+ 12991 13082
+ 12994 13084
= 13088 13038
= 13084 1
+ 52 12935
+ 5249 12937
= 13092 1
+ 1 12935
+ 5 12937
= 13095 8
refl 13094
law 13097
subst 13096 12935 12699 12944 13098
+ 1 12937
= 13092 13100
refl 13091
law 13102
subst 13101 52 1 5252 13103
subst 13093 13094 13055 13099 13104
spec 5258 4621 5260
subst 13090 13091 13055 13105 13106
refl 13087
law 13108
subst 13089 13082 13055 13107 13109
+ 1 13084
= 13085 13111
= 13047 1
+ 1934 5168
+ 1934 5170
= 13115 1
+ 51 5168
+ 51 5170
= 13118 447
refl 13117
law 13120
subst 13119 5168 4621 5193 13121
= 13115 5197
refl 13114
law 13124
subst 13123 1934 51 1949 13125
subst 13116 13117 12991 13122 13126
spec 1956 4621 1962
subst 13113 13114 12991 13127 13128
refl 13083
law 13130
subst 13112 13044 12991 13129 13131
subst 13086 13087 13056 13110 13132
spec 1978 12991 5288
subst 13054 13083 13056 13133 13134
subst 13054 13056 12998 13081 13135
refl 13051
law 13137
subst 13053 13045 12998 13136 13138
+ 1 13048
= 13049 13140
refl 13046
law 13142
subst 13141 13044 12991 13129 13143
subst 13050 13051 12999 13139 13144
* 12993 1
+ 55 1976
= 13146 13147
spec 1979 447 1980
spec 13148 12991 13149
subst 12996 13046 12999 13145 13150
subst 12996 12999 12706 13043 13151
* 193 1
s 13153
* 2354 13154
* 12993 12696
= 13156 13146
= 12696 1
+ 4621 51
+ 4626 51
= 13160 1
+ 1 4840
spec 4982 4552 4984
+ 1 4887
+ 5 4889
= 13165 8
refl 13164
law 13167
subst 13166 4887 4840 4892 13168
spec 5126 51 5127
subst 13161 13164 13162 13169 13170
subst 13161 13162 12991 13163 13171
s 4621
= 1 13160
+ 4621 0
s 13175
+ 4626 0
s 13177
= 13178 193
add0 4621
law 13180
refl 13176
law 13182
subst 13179 13175 4621 13181 13183
addS 4621 0
law 13185
subst 13161 13176 13173 13184 13186
refl 13159
law 13188
subst 13174 13159 13173 13187 13189
= 12696 193
= 12695 1
* 447 1
* 1916 5
= 13194 1
+ 55 4552
+ 343 539
= 13197 4699
refl 13196
law 13199
subst 13198 55 1 2611 13200
spec 1978 1 5288
subst 13195 13196 4621 13201 13202
= 12695 64
refl 13153
law 13205
subst 13204 193 447 5317 13206
subst 13192 13193 4621 13203 13207
refl 13154
law 13209
subst 13191 13153 4621 13208 13210
subst 13158 13173 13159 13190 13211
subst 13158 13159 12991 13172 13212
refl 13155
law 13214
subst 13157 13154 12991 13213 13215
* 1 12696
= 12697 13217
s 193
= 6964 1
+ 447 51
+ 1916 51
= 13222 1
+ 51 1472
+ 51 5298
= 13225 447
refl 13224
law 13227
subst 13226 1472 447 5297 13228
spec 1919 51 5236
subst 13223 13224 2354 13229 13230
s 447
= 1 13222
+ 447 0
s 13234
+ 1916 0
s 13236
= 13237 193
add0 447
law 13239
refl 13235
law 13241
subst 13238 13234 447 13240 13242
addS 447 0
law 13244
subst 13223 13235 13232 13243 13245
refl 13221
law 13247
subst 13233 13221 13232 13246 13248
= 6964 193
refl 13219
law 13251
subst 13250 193 447 5317 13252
subst 13220 13232 13221 13249 13253
subst 13220 13221 2354 13231 13254
* 13219 13154
refl 13256
law 13257
subst 13218 13219 2354 13255 13258
subst 12698 13155 12992 13216 13259
subst 12698 12992 12706 13152 13260
subst 12698 12706 12708 12990 13261
subst 12693 193 5 12694 13262
mp 12687 12688 13263
intro 13264
mp 12684 1387 13265
intro 13266
gen 13267
mp 196 12677 13268
intro 13269
dne 13270
intro 13271
gen 13272
mp 547 12675 13273
intro 13274
spec 198 1 1387
imp 460 6222
spec 189 0 1387
spec 13277 1 13278
mp 460 13279 1387
mp 6221 13280 6251
intro 13281
mp 192 13276 13282
intro 13283
gen 13284
mp 538 13275 13285
intro 13286
imp 301 89
all 13288
+ 650 5
= 13290 17
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 325 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
* 193 5
spec 524 13301 1387
spec 13300 17 13302
imp 333 89
all 13304
imp 13305 89
spec 13304 1 1387
= 13290 225
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 325 13312
imp 13313 89
imp 13314 333
* 576 1
+ 13316 5
= 13317 362
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 6416 13322
imp 13323 89
imp 13324 6425
all 13325
= 294 698
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
imp 283 13331
imp 13332 89
= 698 285
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
imp 283 13338
imp 13339 89
imp 13333 13340
all 13341
all 13342
spec 529 112 1387
spec 13343 17 13344
spec 13326 5 13345
spec 13315 1 13346
mp 301 13347 1387
mp 292 13307 13348
intro 13349
mp 13306 1387 13350
intro 13351
gen 13352
mp 13289 13303 13353
intro 13354
dne 13355
gen 13356
gen 13357
gen 13358
mp 536 13287 13359
intro 13360
mp 283 1387 1387
intro 13362
intro 13363
mp 300 1387 13364
intro 13365
dne 13366
mp 283 1387 13367
mp 298 1387 1387
intro 13369
intro 13370
mp 300 1387 13371
intro 13372
dne 13373
spec 316 1 1387
= 225 1
+ 8806 17
= 13377 42
= 650 313
spec 66 279 1387
spec 13379 1 13380
refl 294
law 13382
subst 13378 293 284 13381 13383
= 1 13377
subst 13385 294 127 1387 13383
subst 13376 294 285 13384 13386
mp 286 13375 13387
intro 13388
mp 318 1387 13389
intro 13390
gen 13391
mp 297 13374 13392
intro 13393
dne 13394
mp 289 13368 13395
intro 13396
intro 13397
gen 13398
gen 13399
gen 13400
gen 13401
mp 530 13361 13402
intro 13403
= 264 168
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 263 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 523 13414
all 13415
= 7 168
imp 13417 89
all 13418
imp 13419 89
+ 12678 5
= 13421 0
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13420 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
ind 523
+ 58 0
= 13433 0
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 451 13438
imp 13439 89
spec 13429 0 1387
mp 451 1387 11901
* 193 0
+ 13443 0
= 13444 0
spec 13435 0 1387
* 6 0
+ 13447 0
= 13448 1
mul0 193
law 13450
add0 13443
law 13452
subst 13449 13443 0 13451 13453
mp 13445 13446 13454
intro 13455
mp 13437 13442 13456
intro 13457
mp 13440 13441 13458
intro 13459
mp 13431 13432 13460
+ 234 5
= 13462 246
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 11004 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
mp 517 1387 1387
intro 13473
intro 13474
mp 519 1387 13475
intro 13476
dne 13477
+ 12086 5
= 13479 223
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 11091 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
= 6 246
imp 13490 89
= 6654 223
imp 13492 89
all 13493
imp 13494 89
+ 234 168
= 13496 246
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 13495 13501
imp 13502 89
spec 13487 6 1387
imp 11934 89
= 6659 5
imp 13506 89
all 13507
imp 13508 89
imp 13505 13509
imp 4255 13510
spec 210 6 1387
spec 13511 246 13512
mp 8031 13513 1387
mp 13491 13514 1387
mp 13495 1387 13515
+ 251 6
= 13517 168
spec 13498 1 1387
+ 231 168
= 13520 1
s 264
+ 231 17
s 13523
= 13524 193
refl 13522
law 13526
subst 13525 264 17 1387 13527
addS 251 5
law 13529
subst 13521 13522 168 13528 13530
mp 13518 13519 13531
intro 13532
mp 13500 13516 13533
intro 13534
mp 13503 13504 13535
intro 13536
mp 13489 1387 13537
intro 13538
+ 234 0
= 13540 246
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 8930 13545
imp 13546 89
spec 13487 0 1387
spec 451 112 1387
mp 8930 1387 13549
* 246 193
+ 13551 0
= 13552 168
spec 13542 193 1387
* 223 6
+ 13555 0
= 13556 1
+ 251 246
+ 231 223
= 13559 1
+ 64 1
+ 64 168
= 13561 13562
= 1 223
= 1 168
refl 6
law 13566
subst 13565 6 246 1387 13567
refl 246
law 13569
subst 13564 246 6 13568 13570
+ 58 6
refl 13572
law 13573
subst 13563 6 246 13571 13574
subst 13560 13517 168 13531 13575
mulS 246 1
law 13577
add0 13551
law 13579
subst 13557 13551 13558 13578 13580
subst 13557 13558 168 13576 13581
mp 13553 13554 13582
intro 13583
mp 13544 13550 13584
intro 13585
mp 13547 13548 13586
intro 13587
mp 13489 1387 13588
intro 13589
mp 13491 13539 13590
intro 13591
dne 13592
mp 13489 1387 13593
intro 13594
gen 13595
mp 516 13478 13596
intro 13597
dne 13598
intro 13599
mp 263 1387 1387
intro 13601
intro 13602
mp 519 1387 13603
intro 13604
dne 13605
mp 263 13600 13606
mp 13472 1387 13607
intro 13608
gen 13609
mp 522 1387 13610
intro 13611
dne 13612
intro 13613
gen 13614
mp 13416 13461 13615
gen 13616
mp 525 13404 13617
intro 13618
= 8 246
imp 13620 89
all 13621
imp 13622 89
imp 13623 499
imp 460 13624
all 13625
imp 13626 503
imp 13627 89
imp 13628 89
imp 460 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
imp 511 13634
all 13635
= 8 0
imp 13637 89
all 13638
imp 13639 89
imp 13640 499
imp 460 13641
all 13642
imp 13643 200
imp 13644 89
imp 13645 89
imp 460 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
ind 511
= 59 168
imp 13653 89
all 13654
imp 13655 89
imp 13640 13656
imp 460 13657
all 13658
imp 102 89
imp 13659 13660
imp 13661 89
imp 13662 89
imp 451 13663
imp 13664 89
spec 13649 193 1387
= 447 0
imp 13667 89
all 13668
imp 13669 89
spec 181 0 1387
imp 108 460
imp 456 13672
all 13673
spec 125 51 1387
spec 13674 1 13675
spec 13673 0 13676
mp 460 13677 1387
mp 13640 13678 1387
mp 13670 13671 13679
intro 13680
dne 13681
intro 13682
intro 13683
gen 13684
mp 13659 1387 13685
mp 102 13686 8691
intro 13687
mp 13662 13442 13688
intro 13689
mp 13665 13666 13690
intro 13691
mp 13651 13652 13692
= 8 223
imp 13694 89
all 13695
imp 13696 89
imp 13697 499
imp 460 13698
all 13699
imp 740 89
imp 13700 13701
imp 13702 89
imp 13703 89
imp 460 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
* 5 168
= 447 13710
imp 13711 89
all 13712
imp 13713 89
* 17 246
= 59 13715
imp 13716 89
all 13717
imp 13718 89
imp 13623 13719
imp 460 13720
all 13721
= 113 13710
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
imp 13722 13727
imp 13728 89
imp 13729 89
imp 13714 13730
imp 13731 89
spec 13707 5321 1387
= 447 168
imp 13734 89
all 13735
imp 13736 89
spec 467 1 1387
spec 466 6 13738
mp 460 13739 1387
spec 451 5 1387
mp 13737 13740 13741
mp 13714 1387 13742
imp 13565 89
= 70 112
imp 13745 89
all 13746
imp 13747 89
= 70 148
imp 13749 89
all 13750
imp 13751 89
imp 13748 13752
spec 480 1 1387
spec 479 5 13754
spec 13753 168 13755
imp 563 611
imp 460 13757
spec 13758 1 1387
mp 460 13759 1387
spec 482 17 11215
spec 209 168 11213
mp 13623 13762 1387
mp 13744 13763 1387
mp 263 13761 13764
mp 495 13760 13765
mp 499 13756 13766
mp 13719 1387 13767
intro 13768
= 64 13710
spec 13717 5 1387
= 6282 13715
subst 1390 1 168 1387 1468
= 251 2017
spec 66 168 1387
spec 13774 5 13775
subst 13772 168 1 13773 13776
mp 13770 13771 13777
intro 13778
mp 13719 1387 13779
intro 13780
mp 13744 13769 13781
intro 13782
dne 13783
intro 13784
intro 13785
gen 13786
mp 13722 1387 13787
= 8 13710
imp 13789 89
all 13790
imp 13791 89
spec 7824 1 7825
spec 8871 5321 13793
mp 121 13794 1387
spec 490 1 1387
spec 489 6 13796
mp 13737 13797 13741
mp 13792 13795 13798
mp 13726 13788 13799
intro 13800
mp 13729 13743 13801
intro 13802
mp 13732 13733 13803
intro 13804
intro 13805
mp 121 1387 1387
intro 13807
intro 13808
mp 504 1387 13809
intro 13810
dne 13811
mp 121 13806 13812
intro 13813
mp 502 1387 1387
intro 13815
intro 13816
mp 504 1387 13817
intro 13818
dne 13819
mp 502 13814 13820
intro 13821
mp 505 1387 1387
intro 13823
intro 13824
mp 507 1387 13825
intro 13826
dne 13827
mp 505 13822 13828
intro 13829
mp 507 1387 7992
intro 13831
dne 13832
mp 460 13830 13833
intro 13834
mp 508 13835 1387
mp 13709 1387 13836
intro 13837
gen 13838
mp 510 1387 13839
intro 13840
dne 13841
intro 13842
gen 13843
mp 13636 13693 13844
gen 13845
mp 513 13619 13846
intro 13847
= 113 6177
imp 13849 89
all 13850
imp 13851 89
imp 6186 121
imp 13852 13853
spec 8872 5249 8873
spec 13854 59 13855
= 5 5249
imp 3615 121
spec 110 5 1387
spec 13858 5249 13859
= 1 6139
refl 5249
law 13862
subst 13861 5249 5 2812 13863
mp 13857 13860 13864
mp 6143 13856 13865
= 6178 148
imp 13867 89
all 13868
imp 13869 89
imp 460 13870
imp 6206 13871
= 147 3122
imp 13873 89
all 13874
imp 13875 89
imp 108 13876
imp 8922 13877
all 13878
= 3221 112
imp 13880 89
all 13881
imp 13882 89
* 225 17
+ 13884 1
= 13885 148
imp 13886 89
all 13887
imp 13888 89
imp 108 13889
imp 13883 13890
all 13891
all 13892
spec 157 5 1387
spec 13893 5 13894
spec 13879 51 13895
spec 13872 1 13896
mp 6196 13897 8025
mp 460 13898 1387
mp 6200 13866 13899
intro 13900
gen 13901
gen 13902
mp 491 13848 13903
intro 13904
+ 1989 1
= 13906 5298
imp 13907 89
all 13908
imp 13909 89
= 2057 18
imp 13911 89
all 13912
imp 13913 89
imp 13914 8869
all 13915
spec 166 5 1387
spec 13916 1 13917
spec 164 51 13918
= 169 5298
imp 13920 89
all 13921
imp 13922 89
= 13906 168
imp 13924 89
all 13925
imp 13926 89
+ 1994 1
= 13928 246
imp 13929 89
all 13930
imp 13931 89
= 13928 5
imp 13933 89
all 13934
imp 13935 89
imp 4255 13936
imp 13932 13937
+ 3254 1
= 13939 17
imp 13940 89
all 13941
imp 13942 89
= 13939 5
imp 13944 89
all 13945
imp 13946 89
imp 108 13947
imp 13943 13948
all 13949
spec 125 5298 1387
spec 13950 6 13951
spec 13938 1472 13952
= 5298 6
imp 11937 13936
spec 110 5298 1387
spec 13955 6 13956
subst 13565 6 1916 11950 13567
subst 11937 1916 6 13958 11935
mp 13954 13957 13959
mp 13927 13953 13960
= 7 5298
imp 13962 89
all 13963
imp 13964 89
= 386 168
imp 13966 89
all 13967
imp 13968 89
imp 186 4255
imp 13969 13970
spec 4268 193 4269
spec 13971 1472 13972
mp 173 13973 1387
= 193 1472
imp 5295 186
spec 110 193 1387
spec 13976 1472 13977
subst 5299 1472 447 5297 5315
subst 5295 447 1472 13979 5317
mp 13975 13978 13980
mp 13965 13974 13981
mp 13923 13961 13982
mp 13910 13919 13983
intro 13984
gen 13985
gen 13986
mp 484 13905 13987
intro 13988
= 3127 548
imp 13990 89
all 13991
imp 13992 89
* 112 64
= 13994 69
spec 13991 64 1387
* 127 10040
= 13997 1
* 469 5
* 3122 17
= 14000 6282
refl 13999
law 14002
subst 14001 469 17 1387 14003
= 1 14000
spec 3158 5 3165
subst 14005 13999 13994 14006 14003
subst 13998 13999 69 14004 14007
mp 13995 13996 14008
intro 14009
mp 13993 1387 14010
intro 14011
gen 14012
mp 472 1387 14013
intro 14014
dne 14015
intro 14016
gen 14017
gen 14018
gen 14019
mp 481 13989 14020
intro 14021
+ 1934 1
= 14023 69
imp 14024 89
all 14025
imp 14026 89
= 447 1934
imp 14028 89
all 14029
imp 14030 89
= 14023 5
imp 14032 89
all 14033
imp 14034 89
imp 14035 460
imp 14031 14036
spec 13674 1934 13675
spec 14037 59 14038
= 51 1934
= 51 1
imp 14041 460
spec 110 51 1387
spec 14042 1934 14043
= 1 1934
refl 1934
law 14046
subst 14045 1934 51 1949 14047
mp 14040 14044 14048
mp 14031 14039 14049
= 14023 148
imp 14051 89
all 14052
imp 14053 89
imp 460 14054
imp 673 14055
= 8941 3122
imp 14057 89
all 14058
imp 14059 89
imp 108 14060
imp 559 14061
all 14062
spec 8956 5 8957
spec 14063 51 14064
spec 14056 1 14065
mp 456 14066 1387
mp 460 14067 1387
mp 14027 14050 14068
intro 14069
intro 14070
gen 14071
gen 14072
mp 468 14022 14073
intro 14074
imp 97 451
spec 175 0 1387
spec 14076 1 14077
mp 97 14078 6227
gen 14079
mp 452 14075 14080
intro 14081
= 51 350
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 348 14087
imp 14088 89
= 51 285
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 283 14094
imp 14095 89
s 3140
+ 14097 1
= 14098 368
imp 14099 89
all 14100
imp 14101 89
+ 373 3140
= 51 14103
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 14102 14108
imp 14109 89
imp 14096 14110
imp 361 14111
all 14112
all 14113
imp 14089 89
imp 14114 14115
imp 14116 89
imp 14117 89
imp 14089 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
spec 443 51 1387
s 1934
= 342 14125
imp 14126 89
all 14127
imp 14128 89
* 1 14125
+ 14130 51
= 51 14131
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
imp 14129 14136
imp 14137 89
* 168 51
s 14139
= 7 14140
imp 14141 89
all 14142
imp 14143 89
* 1 14140
+ 14145 5
= 51 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14144 14151
imp 14152 89
s 10017
+ 14154 1
* 366 51
s 14156
= 14155 14157
imp 14158 89
all 14159
imp 14160 89
* 1 14157
+ 14162 10017
= 51 14163
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14161 14168
imp 14169 89
imp 14153 14170
imp 361 14171
all 14172
all 14173
imp 14138 89
imp 14174 14175
imp 14176 89
imp 14177 89
imp 14138 14178
imp 14179 89
spec 14121 51 1387
+ 341 0
= 14182 14125
spec 14127 0 1387
= 14182 1
= 1 14125
= 14125 1
= 14125 193
refl 14125
law 14189
subst 14188 1934 51 1949 14190
subst 14187 341 1439 1460 14191
subst 14186 14125 1439 14192 14190
= 14182 5301
refl 14182
law 14195
subst 14194 341 1439 1460 14196
subst 14185 2388 1439 2392 14197
subst 14185 1439 14125 14193 14198
mp 14183 14184 14199
intro 14200
mp 14129 1387 14201
* 0 14125
+ 14203 51
= 51 14204
spec 14133 0 1387
= 1 14204
= 14204 1
= 14204 1472
= 14203 1
* 0 1439
spec 49 1439 1387
= 14203 48
refl 14203
law 14214
subst 14213 14125 1439 14192 14215
subst 14210 14211 0 14212 14216
refl 14204
law 14218
subst 14209 14203 0 14217 14219
subst 14208 1470 51 1471 14220
subst 14207 14204 51 14221 14219
mp 14205 14206 14222
intro 14223
mp 14135 14202 14224
intro 14225
mp 14138 1387 14226
mp 14174 1387 8087
mp 14138 14228 14226
intro 14229
mp 14177 14227 14230
intro 14231
mp 14180 14181 14232
intro 14233
mp 14123 14124 14234
intro 14235
gen 14236
mp 446 14082 14237
intro 14238
= 5 51
= 17 51
= 224 4143
imp 14242 89
all 14243
imp 14244 89
+ 4148 127
= 112 14246
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
imp 14245 14251
imp 14252 89
= 112 1
imp 6628 14254
imp 14253 14255
= 169 6580
imp 14257 89
all 14258
imp 14259 89
+ 6585 17
= 127 14261
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 14260 14266
imp 14267 89
= 7 6580
imp 14269 89
all 14270
imp 14271 89
+ 6585 5
= 127 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14272 14278
imp 14279 89
imp 14280 104
imp 14268 14281
all 14282
= 362 314
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
imp 312 14288
imp 14289 89
= 362 326
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
imp 325 14295
imp 14296 89
imp 14297 104
imp 14290 14298
all 14299
all 14300
all 14301
spec 339 5 1387
spec 14302 1 14303
spec 337 0 14304
spec 14283 17 14305
spec 14256 51 14306
mp 398 14307 1387
mp 357 14308 1387
intro 14309
mp 398 1387 1387
intro 14311
intro 14312
mp 400 1387 14313
intro 14314
dne 14315
mp 398 14310 14316
intro 14317
mp 385 1387 1387
intro 14319
intro 14320
mp 400 1387 14321
intro 14322
dne 14323
mp 385 14318 14324
intro 14325
mp 401 1387 1387
intro 14327
intro 14328
mp 403 1387 14329
intro 14330
dne 14331
mp 401 14326 14332
intro 14333
mp 403 1387 4501
intro 14335
dne 14336
mp 357 14334 14337
intro 14338
mp 404 14339 1387
mp 14241 1387 14340
intro 14341
gen 14342
mp 406 1387 14343
intro 14344
dne 14345
mp 14240 1387 14346
intro 14347
gen 14348
mp 409 1387 14349
intro 14350
dne 14351
intro 14352
gen 14353
gen 14354
mp 414 14239 14355
intro 14356
+ 650 17
= 14358 225
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 312 14363
imp 14364 89
+ 8983 112
= 14366 362
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
imp 8787 14371
imp 14372 89
= 7 8131
imp 14374 89
all 14375
imp 14376 89
+ 8983 5
= 14378 362
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
imp 14377 14383
imp 14384 89
imp 14385 3615
imp 14373 14386
+ 8995 17
= 14388 698
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 8170 14393
imp 14394 89
= 7 8166
imp 14396 89
all 14397
imp 14398 89
+ 8995 5
= 14400 698
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 14399 14405
imp 14406 89
imp 14407 104
imp 14395 14408
all 14409
= 252 794
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 250 14415
imp 14416 89
= 264 794
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 263 14422
imp 14423 89
imp 14424 104
imp 14417 14425
all 14426
all 14427
spec 276 127 1387
spec 14428 278 14429
spec 14410 5 14430
spec 14387 1 14431
+ 8136 5
= 362 14433
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 14377 14438
imp 14439 89
imp 14440 14385
+ 9017 5
= 14442 698
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
imp 697 14447
imp 14448 89
imp 707 14449
all 14450
= 794 285
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
imp 283 14456
imp 14457 89
= 294 794
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 283 14463
imp 14464 89
imp 14458 14465
all 14466
all 14467
spec 305 127 1387
spec 14468 112 14469
spec 14451 17 14470
spec 14441 5 14471
mp 321 14472 1387
mp 14365 14432 14473
spec 14441 1 14471
mp 333 14475 1387
mp 13314 14474 14476
intro 14477
intro 14478
gen 14479
gen 14480
gen 14481
gen 14482
gen 14483
mp 340 14357 14484
intro 14485
mp 291 1387 13364
intro 14487
dne 14488
mp 283 1387 14489
spec 14360 1 1387
= 13377 1
subst 14492 285 127 8724 13384
mp 295 14491 14493
intro 14494
mp 14362 1387 14495
intro 14496
gen 14497
mp 288 8714 14498
intro 14499
dne 14500
mp 298 14490 14501
intro 14502
intro 14503
gen 14504
gen 14505
gen 14506
gen 14507
mp 306 14486 14508
intro 14509
imp 236 89
all 14511
= 232 13523
= 9364 1990
= 127 112
imp 14514 14515
= 3222 13
= 225 5
imp 14517 14518
all 14519
spec 46 112 1387
spec 14520 17 14521
spec 14516 231 14522
+ 4057 127
= 14524 1
= 362 1
+ 12086 112
+ 4057 112
= 14527 14528
imp 495 3615
imp 121 14530
spec 214 5 1387
spec 14531 1 14532
= 386 226
imp 14534 89
all 14535
imp 14536 89
= 224 893
imp 14538 89
all 14539
imp 14540 89
+ 1007 112
= 14542 362
+ 12086 127
= 14544 362
imp 14545 204
imp 14543 14546
imp 14541 14547
= 2820 1622
imp 14549 89
all 14550
imp 14551 89
+ 2950 127
= 14553 698
* 893 1
+ 14555 225
= 14556 698
imp 14557 204
imp 14554 14558
imp 14552 14559
all 14560
= 4422 1687
imp 14562 89
all 14563
imp 14564 89
+ 3691 225
= 14566 794
* 1622 1
+ 14568 17
= 14569 794
imp 14570 204
imp 14567 14571
imp 14565 14572
all 14573
all 14574
= 224 1755
imp 14576 89
all 14577
imp 14578 89
+ 3835 112
= 14580 827
* 1687 1
+ 14582 17
= 14583 827
imp 14584 204
imp 14581 14585
imp 14579 14586
all 14587
all 14588
all 14589
= 232 2274
= 235 2274
imp 14592 204
imp 14591 14593
imp 230 14594
all 14595
all 14596
all 14597
all 14598
spec 244 225 1387
spec 14599 127 14600
spec 14590 17 14601
spec 14575 112 14602
spec 14561 1 14603
spec 14548 5 14604
mp 14537 14605 1387
mp 236 14606 1387
mp 233 14607 1387
mp 108 14533 14608
= 2820 893
imp 14610 89
all 14611
imp 14612 89
= 14524 362
= 14527 362
imp 14615 495
imp 14614 14616
imp 14613 14617
= 4422 1622
imp 14619 89
all 14620
imp 14621 89
+ 2950 225
= 14623 698
+ 14555 127
= 14625 698
imp 14626 204
imp 14624 14627
imp 14622 14628
all 14629
= 7012 1687
imp 14631 89
all 14632
imp 14633 89
+ 3691 362
= 14635 794
imp 14636 14571
imp 14634 14637
all 14638
all 14639
spec 14590 112 14601
spec 14640 17 14641
spec 14630 5 14642
spec 14618 1 14643
mp 230 14644 1387
mp 233 14645 1387
mp 236 14646 1387
mp 204 14609 14647
subst 3129 5 1 14648 3131
subst 1390 1 5 14649 1468
refl 13523
law 14651
subst 14529 5 1 14650 14652
= 1 14542
refl 235
law 14655
subst 14654 235 225 1387 14656
subst 14526 235 13523 14653 14657
subst 14525 225 13523 14658 1387
mp 14513 14523 14659
mp 3871 1387 14660
intro 14661
gen 14662
mp 14512 1387 14663
intro 14664
dne 14665
mp 37 1387 14666
intro 14667
gen 14668
mp 255 1387 14669
intro 14670
dne 14671
intro 14672
mp 268 1387 1387
intro 14674
intro 14675
mp 270 1387 14676
intro 14677
dne 14678
mp 268 14673 14679
intro 14680
mp 270 1387 13603
intro 14682
dne 14683
mp 263 14681 14684
intro 14685
mp 271 14686 1387
intro 14687
mp 256 1387 1387
intro 14689
intro 14690
mp 258 1387 14691
intro 14692
dne 14693
mp 256 14688 14694
intro 14695
mp 250 1387 1387
intro 14697
intro 14698
mp 258 1387 14699
intro 14700
dne 14701
mp 250 14696 14702
intro 14703
mp 259 14704 1387
intro 14705
intro 14706
gen 14707
gen 14708
gen 14709
gen 14710
mp 277 14510 14711
intro 14712
s 14524
+ 14714 1
= 14715 14524
imp 14716 89
all 14717
imp 14718 89
spec 181 232 1387
+ 14542 1
= 14721 14524
imp 14722 89
all 14723
imp 14724 89
= 14715 14542
imp 14726 89
all 14727
imp 14728 89
+ 4427 225
s 14730
+ 14731 1
* 893 17
+ 14733 127
= 14732 14734
imp 14735 89
all 14736
imp 14737 89
+ 14734 1
= 14739 5
imp 14740 89
all 14741
imp 14742 89
= 14732 5
imp 14744 89
all 14745
imp 14746 89
imp 14743 14747
imp 14738 14748
* 1622 127
+ 14750 362
s 14751
+ 14752 1
= 14753 17
imp 14754 89
all 14755
imp 14756 89
= 14753 5
imp 14758 89
all 14759
imp 14760 89
imp 108 14761
imp 14757 14762
all 14763
s 232
spec 125 14765 1387
spec 14764 235 14766
spec 14749 232 14767
+ 4057 226
+ 14769 1
= 14770 14542
imp 14771 89
all 14772
imp 14773 89
= 14715 14769
imp 14775 89
all 14776
imp 14777 89
+ 4427 893
= 14732 14779
imp 14780 89
all 14781
imp 14782 89
+ 14779 1
= 14784 5
imp 14785 89
all 14786
imp 14787 89
imp 14788 14747
imp 14783 14789
spec 14764 13559 14766
spec 14790 235 14791
+ 4057 223
+ 14793 1
= 14794 14769
imp 14795 89
all 14796
imp 14797 89
= 14715 14793
imp 14799 89
all 14800
imp 14801 89
+ 4427 226
= 14732 14803
imp 14804 89
all 14805
imp 14806 89
+ 14803 1
= 14808 5
imp 14809 89
all 14810
imp 14811 89
imp 14812 14747
imp 14807 14813
+ 231 246
spec 14764 14815 14766
spec 14814 13559 14816
= 14765 14815
= 14714 1
imp 14819 14747
spec 110 14765 1387
spec 14820 14815 14821
= 1 14793
addS 231 112
law 14824
refl 14815
law 14826
subst 14823 14815 14765 14825 14827
mp 14818 14822 14828
mp 14802 14817 14829
+ 4057 1
= 14831 4057
imp 14832 89
all 14833
imp 14834 89
+ 4427 1
= 14836 4427
imp 14837 89
all 14838
imp 14839 89
= 2820 5
imp 14841 89
all 14842
imp 14843 89
+ 4427 5
= 14808 14845
imp 14846 89
all 14847
imp 14848 89
imp 14844 14849
imp 14840 14850
+ 14750 1
= 14852 14750
imp 14853 89
all 14854
imp 14855 89
+ 14750 17
+ 14857 1
+ 14750 5
= 14858 14859
imp 14860 89
all 14861
imp 14862 89
imp 108 14863
imp 14856 14864
all 14865
+ 7126 1
= 14867 112
imp 14868 89
all 14869
imp 14870 89
+ 7126 17
+ 14872 1
= 14873 135
imp 14874 89
all 14875
imp 14876 89
imp 108 14877
imp 14871 14878
all 14879
all 14880
spec 144 231 1387
spec 14881 231 14882
spec 14866 246 14883
spec 14851 223 14884
spec 92 231 1387
mp 14835 14885 14886
mp 230 14887 1387
mp 14798 14830 14888
mp 14778 14792 14889
+ 1007 1
= 14891 14542
imp 14892 89
all 14893
imp 14894 89
= 14770 1007
imp 14896 89
all 14897
imp 14898 89
= 14784 14733
imp 14900 89
all 14901
imp 14902 89
+ 14733 1
= 14904 5
imp 14905 89
all 14906
imp 14907 89
imp 14908 14788
imp 14903 14909
+ 14750 1622
+ 14911 1
= 14912 17
imp 14913 89
all 14914
imp 14915 89
= 14912 5
imp 14917 89
all 14918
imp 14919 89
imp 108 14920
imp 14916 14921
all 14922
spec 125 13559 1387
spec 14923 234 14924
spec 14910 235 14925
* 226 168
+ 14927 1
= 14928 1007
imp 14929 89
all 14930
imp 14931 89
= 14770 14927
imp 14933 89
all 14934
imp 14935 89
* 893 246
= 14784 14937
imp 14938 89
all 14939
imp 14940 89
+ 14937 1
= 14942 5
imp 14943 89
all 14944
imp 14945 89
imp 14946 14788
imp 14941 14947
spec 14923 13555 14924
spec 14948 234 14949
= 13559 13555
= 14769 1
imp 14952 14788
spec 110 13559 1387
spec 14953 13555 14954
= 1 14927
mulS 223 5
law 14957
refl 13555
law 14959
subst 14956 13555 13559 14958 14960
mp 14951 14955 14961
mp 14936 14950 14962
= 14942 2950
imp 14964 89
all 14965
imp 14966 89
imp 4255 14967
imp 4426 14968
= 7012 1622
imp 14970 89
all 14971
imp 14972 89
* 1622 17
+ 14974 1
= 14975 3691
imp 14976 89
all 14977
imp 14978 89
imp 108 14979
imp 14973 14980
all 14981
= 7025 112
imp 14983 89
all 14984
imp 14985 89
* 1687 17
+ 14987 1
= 14988 148
imp 14989 89
all 14990
imp 14991 89
imp 108 14992
imp 14986 14993
all 14994
all 14995
spec 157 223 1387
spec 14996 223 14997
spec 14982 6 14998
spec 14969 1 14999
mp 4421 15000 4460
mp 186 15001 1387
mp 14932 14963 15002
mp 14899 14926 15003
= 235 235
spec 14893 17 1387
mp 15005 15006 14656
intro 15007
mp 14895 15004 15008
mp 14774 14890 15009
mp 14729 14768 15010
= 235 232
= 14542 1
imp 15013 14743
spec 110 235 1387
spec 15014 232 15015
= 1 14524
refl 232
law 15018
subst 15017 232 225 1387 15019
subst 15013 225 232 15020 1387
mp 15012 15016 15021
mp 14725 15011 15022
mp 14719 14720 15023
intro 15024
imp 204 89
spec 221 1 1387
spec 220 5 15027
mp 15026 15028 1387
mp 186 15025 15029
intro 15030
dne 15031
intro 15032
intro 15033
intro 15034
gen 15035
gen 15036
gen 15037
gen 15038
gen 15039
gen 15040
mp 245 14713 15041
intro 15042
imp 1390 89
spec 209 5 11213
imp 503 495
spec 206 5 1387
spec 15046 1 15047
mp 200 15048 1387
mp 204 15045 15049
spec 13858 1 13859
subst 1390 1 5 1387 1468
mp 104 15051 15052
mp 108 1387 15053
intro 15054
mp 15044 15050 15055
intro 15056
gen 15057
gen 15058
mp 222 15043 15059
intro 15060
spec 4268 1 4269
spec 10981 5 15062
spec 6945 1 6946
mp 108 15064 1387
mp 187 15065 1387
mp 186 15063 15066
mp 204 15067 1387
mp 8068 8069 15068
intro 15069
dne 15070
intro 15071
intro 15072
gen 15073
gen 15074
mp 215 15061 15075
intro 15076
mp 192 13276 1387
= 224 112
imp 15079 89
all 15080
imp 15081 89
spec 15080 1 1387
+ 223 5
= 15084 1
= 1 133
refl 135
law 15087
subst 15086 135 17 1387 15088
subst 3875 17 135 15089 3883
= 15084 128
+ 51 1990
+ 112 193
+ 127 6
= 1 15094
= 15094 1
+ 127 1916
= 15097 1
+ 51 2056
= 15099 447
spec 9793 1 9794
refl 1902
law 15102
subst 15100 113 1990 15101 15103
+ 127 447
+ 51 128
= 15105 15106
spec 9805 51 9806
spec 15107 1 15108
subst 15098 1902 15092 15104 15109
= 15094 128
refl 15093
law 15112
subst 15111 193 447 5317 15113
subst 15096 1901 15092 15110 15114
subst 15095 15093 15092 15115 15113
+ 3251 5
= 15117 1
+ 3251 1
= 15119 15106
spec 1920 112 1921
spec 15120 1 15121
subst 15118 1902 15092 15104 15122
= 15084 13
refl 386
law 15125
subst 15124 246 1890 10391 15126
subst 15085 1914 15092 15123 15127
subst 15085 15092 15093 15116 15128
subst 15091 193 5 12694 15129
subst 15085 135 17 15090 15130
mp 10976 15083 15131
intro 15132
mp 15082 1387 15133
intro 15134
gen 15135
mp 196 15078 15136
intro 15137
dne 15138
mp 10979 1387 15139
intro 15140
= 112 113
subst 15142 0 1 6251 2848
subst 14254 25 5 1387 15143
mp 37 1387 15144
intro 15145
dne 15146
mp 10979 1387 15147
intro 15148
mp 192 15141 15149
intro 15150
dne 15151
mp 10979 1387 15152
intro 15153
gen 15154
mp 107 1387 15155
intro 15156
dne 15157
intro 15158
intro 15159
gen 15160
gen 15161
mp 211 15077 15162
intro 15163
imp 186 89
= 8 168
imp 15166 89
all 15167
imp 15168 89
imp 15165 15169
all 15170
imp 206 15171
all 15172
imp 97 89
imp 15174 13640
all 15175
ind 206
mp 97 1387 6227
intro 15178
dne 15179
intro 15180
gen 15181
mp 15176 15177 15182
= 25 246
imp 15184 89
all 15185
imp 15186 89
spec 175 1 1387
spec 174 17 15188
imp 13701 563
spec 15190 1 1387
= 224 6
imp 15192 89
all 15193
imp 15194 89
imp 740 15195
spec 175 17 1387
spec 15196 1 15197
mp 121 15198 1387
subst 4265 193 5 12694 15199
mp 10979 1387 15200
intro 15201
mp 503 15191 15202
mp 495 15189 15203
subst 13697 193 5 12694 15204
mp 15187 1387 15205
intro 15206
gen 15207
mp 196 15078 15208
intro 15209
dne 15210
mp 15169 1387 15211
intro 15212
spec 97 6 1387
subst 13623 0 1 6251 15214
mp 15169 1387 15215
intro 15216
mp 192 15213 15217
intro 15218
dne 15219
intro 15220
gen 15221
intro 15222
gen 15223
mp 15173 15183 15224
mp 207 15164 15225
intro 15226
= 193 0
imp 15228 89
= 6 193
imp 15230 89
all 15231
imp 15232 89
imp 15229 15233
imp 198 15234
all 15235
= 0 0
imp 15237 89
= 0 193
imp 15239 89
all 15240
imp 15241 89
imp 15238 15242
ind 198
mp 15237 1387 6230
intro 15245
dne 15246
intro 15247
mp 15243 15244 15248
= 193 193
spec 15231 1 1387
refl 193
law 15252
mp 15250 15251 15253
intro 15254
intro 15255
intro 15256
gen 15257
mp 15236 15249 15258
mp 199 15227 15259
intro 15260
mp 186 15063 1387
spec 109 5 6155
subst 3129 5 1 1387 3131
mp 1390 15263 15264
mp 204 15262 15265
mp 8068 8069 15266
intro 15267
intro 15268
gen 15269
gen 15270
mp 190 15261 15271
intro 15272
nz 1
law 15274
+ 5 193
= 15276 5303
+ 1 6
= 15278 5301
= 6 0
imp 15279 15280
+ 1 168
= 15282 13
= 168 5
imp 15283 15284
all 15285
spec 46 193 1387
spec 15286 0 15287
spec 15281 5 15288
+ 17 6
= 15290 1
= 1 1997
refl 5303
law 15293
subst 15292 5303 5 11940 15294
subst 11919 5 5303 15295 1387
+ 17 1916
= 15297 1
+ 17 447
= 15299 11928
spec 9647 51 9648
spec 15300 1 15301
subst 15298 1918 11916 11926 15302
= 15290 25
refl 15276
law 15305
subst 15304 193 447 5317 15306
subst 15291 4981 11916 15303 15307
subst 15291 11916 7 11955 15308
subst 15291 7 5303 15296 15309
mp 15277 15289 15310
mp 15228 15275 15311
mp 89 1387 15312
intro 15313
gen 15314
mp 179 1387 15315
intro 15316
dne 15317
intro 15318
gen 15319
mp 182 15273 15320
intro 15321
spec 13967 1 1387
+ 246 5
= 15324 193
= 1 135
refl 25
law 15327
subst 15326 25 5 1387 15328
subst 3129 5 25 15329 3131
= 15324 1
+ 51 42
s 25
s 135
= 1 15334
= 15334 1
+ 42 51
+ 5 112
+ 15338 51
= 15339 1
+ 1 1888
spec 4982 17 4984
+ 1 1989
+ 5 1994
= 15344 8
refl 15343
law 15346
subst 15345 1989 1888 1993 15347
+ 15338 1
= 15349 9645
spec 22 17 5033
spec 15350 51 15351
subst 15340 15343 15341 15348 15352
subst 15340 15341 15332 15342 15353
s 42
= 1 15339
+ 42 0
s 15357
+ 15338 0
s 15359
= 15360 193
add0 42
law 15362
refl 15358
law 15364
subst 15361 15357 42 15363 15365
addS 42 0
law 15367
subst 15340 15358 15355 15366 15368
refl 15337
law 15370
subst 15356 15337 15355 15369 15371
= 15334 193
spec 1991 1 1992
refl 15333
law 15375
subst 15373 25 42 15374 15376
subst 15336 15355 15337 15372 15377
subst 15336 15337 15332 15354 15378
subst 15335 15333 15332 15379 15376
+ 1890 5
= 15381 1
+ 51 135
= 15383 447
refl 11928
law 15385
subst 15384 25 42 15374 15386
spec 1915 1 1922
subst 15382 11928 15332 15387 15388
= 15324 13
refl 169
law 15391
subst 15390 168 1888 2013 15392
subst 15331 11927 15332 15389 15393
subst 15331 15332 15333 15380 15394
subst 15325 25 5 15330 15395
mp 170 15323 15396
intro 15397
mp 13969 1387 15398
intro 15399
gen 15400
mp 107 1387 15401
intro 15402
dne 15403
intro 15404
gen 15405
gen 15406
mp 176 15322 15407
intro 15408
spec 130 1 1387
+ 113 5
= 15411 18
= 2057 113
= 2056 112
imp 15413 15414
= 7503 8
= 7502 5
imp 15416 15417
all 15418
spec 40 113 1387
spec 15419 17 15420
spec 15415 5 15421
+ 2056 17
= 15423 1
+ 1 15338
+ 133 5
= 1 15426
= 15426 1
+ 3210 5
= 15429 1
+ 5 1990
spec 32 112 9663
+ 17 2056
= 15433 25
refl 9645
law 15435
subst 15434 113 1990 15101 15436
+ 3210 1
+ 17 128
= 15438 15439
spec 9318 112 9319
spec 15440 1 15441
subst 15430 9645 15431 15437 15442
subst 15430 15431 15425 15432 15443
= 15426 13
spec 9793 5 9794
refl 159
law 15447
subst 15445 135 15338 15446 15448
subst 15428 15349 15425 15444 15449
subst 15427 159 15425 15450 15448
+ 1990 5
+ 5 127
+ 15453 17
= 15454 1
+ 1 135
+ 5 133
= 15457 8
refl 15456
law 15459
subst 15458 135 15338 15446 15460
+ 15453 1
= 15462 1905
spec 22 112 5033
spec 15463 5 15464
subst 15455 15456 15425 15461 15465
= 15423 42
refl 15411
law 15468
subst 15467 113 1990 15101 15469
subst 15424 15452 15425 15466 15470
subst 15424 15425 159 15451 15471
subst 15424 159 18 1387 15472
mp 15412 15422 15473
mp 114 15410 15474
intro 15475
mp 132 1387 15476
intro 15477
gen 15478
mp 162 1387 15479
intro 15480
dne 15481
intro 15482
gen 15483
gen 15484
gen 15485
mp 167 15409 15486
intro 15487
+ 1114 1
= 15489 146
imp 15490 89
all 15491
imp 15492 89
+ 3053 1
= 15494 1114
imp 15495 89
all 15496
imp 15497 89
+ 10017 3127
+ 1114 15499
= 15500 146
spec 15496 15499 1387
+ 6451 64
+ 3053 15503
= 15504 1034
= 1 9205
refl 655
law 15507
subst 15506 655 127 1387 15508
subst 8721 127 655 15509 8723
* 9205 5
+ 6451 15511
+ 3053 15512
* 9205 1
= 15513 15514
= 1 2056
refl 113
law 15517
subst 15516 113 17 1387 15518
subst 3875 17 113 15519 3883
= 15513 1
+ 10017 901
+ 2884 15522
+ 64 15523
* 655 113
* 9205 2056
= 1 15526
= 15526 1
+ 5 225
* 15529 1990
+ 17 362
* 15531 15453
= 15532 1
+ 64 10017
+ 2884 901
+ 15534 15535
+ 10040 6451
+ 363 6359
+ 15537 15538
= 15539 1
+ 10017 15535
+ 64 15541
+ 6451 15538
+ 10040 15543
= 15544 10056
+ 6451 9288
+ 363 11366
= 15546 15547
spec 12366 2884 12367
spec 15548 901 15549
refl 15542
law 15551
subst 15545 15541 15523 15550 15552
+ 15537 1
+ 10040 11366
= 15554 15555
spec 10165 10017 10166
spec 15556 15535 15557
subst 15540 15542 15524 15553 15558
* 5 1990
* 225 1990
+ 15560 15561
* 17 15453
* 362 15453
+ 15563 15564
= 15565 1
+ 15534 15561
+ 15537 15564
= 15568 15554
= 15564 1
+ 9566 1114
+ 9870 3053
= 15572 1
+ 2884 1114
+ 363 3053
= 15575 9288
spec 9877 112 9878
refl 15574
law 15578
subst 15576 1114 901 15577 15579
+ 1 3053
= 15572 15581
refl 15571
law 15583
subst 15582 9566 2884 9879 15584
subst 15573 15574 15535 15580 15585
* 362 8
+ 9870 9876
= 15587 15588
* 698 8
* 698 5
+ 15591 12510
= 15590 15592
all 15593
spec 74 225 1387
spec 15594 1 15595
spec 15589 112 15596
subst 15570 15571 15535 15586 15597
refl 15567
law 15599
subst 15569 15561 15535 15598 15600
+ 1 15564
= 15565 15602
= 15563 1
+ 59 10017
+ 69 6451
= 15606 12203
refl 15605
law 15608
subst 15607 59 64 11422 15609
spec 9427 1 9428
spec 72 112 15611
subst 15604 15605 15534 15610 15612
refl 15562
law 15614
subst 15603 15560 15534 15613 15615
subst 15566 15567 15536 15601 15616
* 15531 1
+ 70 9876
= 15618 15619
* 135 1
+ 469 59
= 15621 15622
all 15623
spec 80 5 1387
spec 15624 225 15625
spec 15620 1990 15626
subst 15533 15562 15536 15617 15627
subst 15533 15536 15524 15559 15628
* 15529 113
* 15531 2056
= 15631 15618
refl 15630
law 15633
subst 15632 113 1990 15101 15634
* 1 2056
= 15526 15636
spec 9513 5 9514
refl 15525
law 15639
subst 15637 655 15529 15638 15640
subst 15528 15630 15530 15635 15641
subst 15528 15530 15524 15629 15642
subst 15527 15525 15524 15643 15640
+ 2884 10017
+ 64 15645
+ 901 15646
+ 363 6451
+ 10040 15648
+ 6359 15649
= 15650 1
+ 901 15645
+ 64 15652
+ 6359 15648
+ 10040 15654
= 15655 10056
= 15654 1
+ 901 10017
+ 2884 15658
+ 6359 6451
+ 363 15660
= 15661 9288
+ 6359 1
+ 1 6359
= 15663 15664
spec 15 901 1387
spec 15665 10017 15666
refl 15659
law 15668
subst 15662 15658 15522 15667 15669
+ 6359 9288
+ 363 15663
= 15671 15672
+ 6386 8
+ 6386 1
+ 5 15675
= 15674 15676
all 15677
spec 34 901 1387
spec 15678 2884 15679
spec 15673 10017 15680
subst 15657 15659 15523 15670 15681
refl 15653
law 15683
subst 15656 15652 15523 15682 15684
+ 6359 10056
+ 10040 15663
= 15686 15687
spec 15678 64 15679
spec 15688 15645 15689
subst 15651 15653 15524 15685 15690
* 655 1
+ 10017 15692
+ 901 15693
+ 6359 15512
= 15695 15663
= 15512 1
+ 64 2884
+ 10017 15698
+ 10040 363
+ 6451 15700
= 15701 1
+ 10017 2884
+ 64 15703
+ 6451 363
+ 10040 15705
= 15706 10056
spec 12204 2884 12205
refl 15704
law 15709
subst 15707 15703 15645 15708 15710
+ 6451 10056
= 15712 15555
spec 12366 64 12367
spec 15713 2884 15714
subst 15702 15704 15646 15711 15715
= 15512 11366
= 15511 1
* 15529 1
* 15531 5
= 15720 1
+ 59 9566
+ 69 9870
= 15723 1
+ 64 9566
+ 10040 9870
= 15726 10056
refl 15725
law 15728
subst 15727 9566 2884 9879 15729
= 15723 9883
refl 15722
law 15732
subst 15731 59 64 11422 15733
subst 15724 15725 15698 15730 15734
spec 15620 1 15626
subst 15721 15722 15698 15735 15736
= 15511 64
refl 15692
law 15739
subst 15738 655 15529 15638 15740
subst 15718 15719 15698 15737 15741
refl 15693
law 15743
subst 15717 15692 15698 15742 15744
subst 15697 15699 15646 15716 15745
refl 15694
law 15747
subst 15696 15693 15646 15746 15748
+ 1 15512
= 15513 15750
+ 1114 15693
refl 15752
law 15753
subst 15751 1114 901 15577 15754
subst 15521 15694 15647 15749 15755
subst 15521 15647 15524 15691 15756
subst 15521 15524 15525 15644 15757
subst 15515 113 17 15520 15758
subst 15505 655 127 15510 15759
mp 15501 15502 15760
intro 15761
mp 15498 1387 15762
intro 15763
gen 15764
mp 116 1387 15765
intro 15766
dne 15767
mp 15493 1387 15768
intro 15769
gen 15770
mp 131 1387 15771
intro 15772
dne 15773
intro 15774
intro 15775
gen 15776
gen 15777
gen 15778
gen 15779
mp 158 15488 15780
intro 15781
+ 3207 1
= 15783 133
imp 15784 89
all 15785
imp 15786 89
+ 1117 1
= 15788 3207
imp 15789 89
all 15790
imp 15791 89
+ 3207 8
= 15793 133
spec 15790 8 1387
+ 1117 18
= 15796 1990
+ 9205 1
= 15796 15798
= 15796 1
+ 5 3248
+ 1 15801
+ 655 113
+ 9205 2056
= 1 15804
= 15804 1
+ 15529 1990
+ 15531 15453
= 15808 1
+ 1 3248
+ 5 15810
spec 32 3248 9663
+ 225 1990
+ 5 15813
+ 362 15453
+ 17 15815
= 15816 25
= 15815 1
+ 1 3207
+ 5 1117
= 15820 8
spec 9513 112 9514
refl 15819
law 15823
subst 15821 3207 3248 15822 15824
+ 698 8
+ 5 4238
= 15826 15827
all 15828
spec 34 225 1387
spec 15829 1 15830
spec 3235 112 15831
subst 15818 15819 15810 15825 15832
refl 15814
law 15834
subst 15817 15813 15810 15833 15835
+ 15531 1
+ 17 3233
= 15837 15838
spec 9318 225 9319
spec 15839 1990 15840
subst 15809 15814 15811 15836 15841
subst 15809 15811 15802 15812 15842
+ 15529 113
+ 15531 2056
= 15845 15837
refl 15844
law 15847
subst 15846 113 1990 15101 15848
+ 1 2056
= 15804 15850
refl 15803
law 15852
subst 15851 655 15529 15638 15853
subst 15806 15844 15807 15849 15854
subst 15806 15807 15802 15843 15855
subst 15805 15803 15802 15856 15853
+ 3248 13
+ 127 362
+ 15859 9370
= 15860 1
+ 1 15529
+ 112 15862
+ 5 15531
+ 127 15864
= 15865 1
+ 112 15529
+ 1 15867
+ 127 15531
+ 5 15869
= 15870 8
+ 127 25
= 15872 15439
spec 9805 5 9806
spec 15873 225 15874
refl 15868
law 15876
subst 15871 15867 15801 15875 15877
spec 1906 15529 9813
subst 15866 15868 15802 15878 15879
+ 225 13
+ 112 15881
+ 362 9370
+ 127 15883
= 15884 128
= 15883 1
+ 1 655
+ 5 9205
= 15888 8
refl 15887
law 15890
subst 15889 655 15529 15638 15891
spec 3235 5 15831
subst 15886 15887 15862 15892 15893
refl 15882
law 15895
subst 15885 15881 15862 15894 15896
+ 15859 1
+ 127 3233
= 15898 15899
+ 655 1
= 15901 9802
all 15902
spec 23 112 1387
spec 15903 225 15904
spec 15900 13 15905
subst 15861 15882 15863 15897 15906
subst 15861 15863 15802 15880 15907
+ 3248 8
+ 15859 18
= 15910 15898
refl 15909
law 15912
subst 15911 8 13 9605 15913
+ 1 18
= 15796 15915
refl 15793
law 15917
subst 15916 3207 3248 15822 15918
subst 15800 15909 15858 15914 15919
subst 15800 15858 15802 15908 15920
subst 15800 15802 15803 15857 15921
subst 15799 113 17 15520 15922
subst 15797 655 127 15510 15923
mp 15794 15795 15924
intro 15925
mp 15792 1387 15926
intro 15927
gen 15928
mp 116 1387 15929
intro 15930
dne 15931
mp 15787 1387 15932
intro 15933
gen 15934
mp 131 1387 15935
intro 15936
dne 15937
intro 15938
intro 15939
gen 15940
gen 15941
gen 15942
gen 15943
mp 145 15782 15944
intro 15945
= 1904 17
spec 13881 8 1387
+ 225 18
= 15949 1
= 15949 13
= 1 7502
subst 15952 2056 112 1387 7640
refl 112
law 15954
subst 11169 112 2056 15953 15955
+ 1 15453
+ 7502 5
= 1 15958
= 15958 1
+ 7828 5
= 15961 1
+ 5 9364
spec 32 127 9663
+ 17 655
= 15965 25
spec 3223 1 3224
refl 1905
law 15968
subst 15966 128 9364 15967 15969
+ 7828 1
+ 17 3221
= 15971 15972
spec 9318 127 9319
spec 15973 1 15974
subst 15962 1905 15963 15970 15975
subst 15962 15963 15957 15964 15976
= 15958 13
spec 3223 5 3224
refl 2057
law 15980
subst 15978 2056 15453 15979 15981
subst 15960 15462 15957 15977 15982
subst 15959 2057 15957 15983 15981
+ 127 13
+ 225 9370
= 15986 1
+ 5 7502
= 15988 8
refl 15850
law 15990
subst 15989 2056 15453 15979 15991
spec 3236 1 3237
spec 9804 5 15993
subst 15987 15850 15957 15992 15994
= 15949 3221
refl 1904
law 15997
subst 15996 8 13 9605 15998
subst 15950 15985 15957 15995 15999
subst 15950 15957 2057 15984 16000
subst 15951 2056 112 15956 16001
subst 15950 113 17 15520 16002
mp 15947 15948 16003
intro 16004
mp 13883 1387 16005
intro 16006
gen 16007
mp 116 1387 16008
intro 16009
dne 16010
mp 8869 1387 16011
intro 16012
gen 16013
mp 116 1387 16014
intro 16015
dne 16016
intro 16017
intro 16018
gen 16019
gen 16020
gen 16021
mp 126 15946 16022
intro 16023
= 5303 1
spec 106 0 1387
= 1997 1
subst 16027 5 1 1387 11940
mp 16025 16026 16028
intro 16029
intro 16030
gen 16031
gen 16032
mp 111 16024 16033
intro 16034
= 1472 193
spec 100 51 1387
= 1 6
subst 16038 193 447 5317 15253
subst 5300 447 193 16039 5297
mp 16036 16037 16040
intro 16041
gen 16042
mp 103 16035 16043
intro 16044
spec 95 1 1387
spec 3 1 1387
mp 3 16046 16047
intro 16048
gen 16049
mp 98 16045 16050
intro 16051
= 5301 1
spec 90 0 1387
mp 16053 16054 5307
intro 16055
gen 16056
mp 93 16052 16057
intro 16058
* 69 193
* 5 193
* 17 16061
= 16060 16062
imp 84 16063
all 16064
* 59 0
* 5 1443
= 16066 16067
ind 84
* 69 0
= 16070 1
* 5 0
* 17 0
= 16073 70
= 1 16072
mul0 1
law 16076
refl 1443
law 16078
subst 16075 1443 0 16077 16079
refl 16072
law 16081
subst 16074 0 1443 16080 16082
= 1 16073
mul0 5
law 16085
subst 16084 16072 0 16086 16082
subst 6221 16072 16067 16083 16087
mul0 59
law 16089
subst 16071 0 16067 16088 16090
mp 16068 16069 16091
* 548 6
= 16093 1
+ 82 69
* 548 5
+ 16096 548
= 16097 1
+ 83 69
+ 12617 548
= 16100 1
+ 59 5
* 17 16102
+ 69 17
* 112 16104
= 16105 469
* 17 6
= 1 16107
mulS 5 1
law 16109
refl 16061
law 16111
subst 16108 16061 16102 16110 16112
refl 16103
law 16114
subst 16106 16102 16061 16113 16115
= 1 16105
+ 69 1
* 112 16118
+ 12617 469
= 16119 16120
spec 10230 59 10231
spec 16121 5 16122
subst 16117 16103 16099 16123 16115
subst 16101 16103 16062 16116 16124
= 16097 11721
refl 16095
law 16127
subst 16126 82 83 1387 16128
subst 16098 16099 16062 16125 16129
mulS 69 1
law 16131
subst 16094 16095 16062 16130 16132
intro 16133
gen 16134
mp 16065 16092 16135
gen 16136
gen 16137
mp 87 16059 16138
intro 16139
+ 112 17
* 16141 5
= 16142 1
* 1 18
* 5 16141
= 16145 1
+ 6282 64
+ 10017 10040
= 16148 1
+ 70 64
+ 148 10040
+ 148 1
= 16151 16152
spec 66 1 1387
spec 65 5 16154
refl 16150
law 16156
subst 16153 64 59 16155 16157
+ 1 10040
= 16148 16159
spec 65 17 16154
refl 16147
law 16162
subst 16160 6282 70 16161 16163
subst 16149 16150 77 16158 16164
* 5 113
+ 10017 59
= 16166 16167
spec 73 17 5259
spec 16168 5 16169
subst 16146 16147 77 16165 16170
* 16141 1
* 1 16141
= 16172 16173
spec 66 18 1387
spec 16174 1 16175
subst 16143 16144 77 16171 16176
gen 16177
gen 16178
gen 16179
mp 81 16140 16180
intro 16181
* 17 15276
* 17 193
+ 69 16184
= 16183 16185
imp 72 16186
all 16187
* 5 5301
+ 59 16072
= 16189 16190
ind 72
* 17 5303
= 16193 1
= 69 1
+ 59 0
+ 69 0
= 16197 16118
refl 16196
law 16199
subst 16198 0 16072 16087 16200
= 1 16197
add0 59
law 16203
subst 16202 16196 59 16204 16200
subst 16195 16196 16190 16201 16205
= 16193 70
refl 16189
law 16208
subst 16207 5301 1 5307 16209
subst 16194 59 16190 16206 16210
mp 16191 16192 16211
* 112 15290
= 16213 1
* 17 9
s 18
* 112 16216
= 16217 1
+ 68 17
* 112 18
+ 16220 112
= 16221 1
+ 71 17
+ 548 148
+ 16224 112
= 16225 1
+ 70 17
+ 69 16227
+ 148 112
+ 548 16229
= 16230 6207
* 112 6
= 1 16232
mulS 17 1
law 16234
refl 16184
law 16236
subst 16233 16184 16227 16235 16237
refl 16228
law 16239
subst 16231 16227 16184 16238 16240
+ 16224 1
+ 548 16152
= 16242 16243
+ 2166 5
+ 16245 1
+ 2166 8
= 16246 16247
all 16248
spec 23 69 1387
spec 16249 70 16250
spec 16244 17 16251
subst 16226 16228 16185 16241 16252
= 16221 1990
refl 16219
law 16255
subst 16254 68 71 1387 16256
subst 16222 16223 16185 16253 16257
mulS 17 8
law 16259
subst 16218 16219 16185 16258 16260
= 16213 469
addS 5 1
law 16263
refl 16183
law 16265
subst 16262 15276 9 16264 16266
subst 16214 16215 16185 16261 16267
intro 16268
gen 16269
mp 16188 16212 16270
gen 16271
gen 16272
mp 75 16182 16273
intro 16274
= 16061 13301
imp 65 16276
all 16277
= 1443 48
ind 65
= 16072 1
* 0 5
= 1 16282
spec 49 1 1387
refl 48
law 16285
subst 16283 48 0 16284 16286
subst 16281 0 48 16287 16077
mp 16279 16280 16288
= 16107 1
= 16104 1
+ 64 5
* 6 17
= 1 16293
spec 62 1 1387
spec 61 5 16295
refl 13301
law 16297
subst 16294 13301 16292 16296 16298
= 16104 42
refl 16102
law 16301
subst 16300 59 64 1387 16302
subst 16291 16292 13301 16299 16303
subst 16290 16102 13301 16304 16110
intro 16305
gen 16306
mp 16278 16289 16307
gen 16308
mp 67 16275 16309
intro 16310
* 6 193
+ 16061 193
= 16312 16313
imp 61 16314
all 16315
+ 1443 0
= 13443 16317
ind 61
= 13447 1
+ 16072 0
= 1 16321
add0 1443
law 16323
refl 16317
law 16325
subst 16322 16317 1443 16324 16326
subst 6221 1443 16317 16327 16080
subst 16320 0 16317 16328 13451
mp 16318 16319 16329
* 168 6
= 16331 1
+ 12168 168
= 16333 1
+ 60 6
+ 69 5
+ 16336 168
= 16337 1
+ 60 5
s 16339
+ 16336 17
s 16341
= 16342 1
+ 16102 1
s 16344
+ 16104 5
s 16346
= 16347 1
+ 16102 193
+ 16104 6
= 16350 15278
refl 16349
law 16352
subst 16351 16102 16061 16113 16353
= 1 16350
addS 16102 1
law 16356
subst 16355 16349 16345 16357 16353
subst 16348 16349 16313 16354 16358
= 16342 193
+ 16336 1
+ 16118 5
= 16361 16362
+ 638 1
+ 6207 5
= 16364 16365
all 16366
spec 29 59 1387
spec 16367 1 16368
spec 16363 5 16369
refl 16340
law 16371
subst 16360 16339 16344 16370 16372
subst 16343 16345 16313 16359 16373
addS 60 5
law 16375
subst 16338 16340 16313 16374 16376
= 16333 15282
subst 16378 58 60 1387 13574
subst 16334 16335 16313 16377 16379
mulS 6 1
law 16381
subst 16332 13572 16313 16380 16382
intro 16383
gen 16384
mp 16316 16330 16385
gen 16386
mp 63 16311 16387
intro 16388
* 51 193
= 16390 193
imp 56 16391
all 16392
* 51 0
= 16394 0
ind 56
mul0 51
law 16397
mp 16395 16396 16398
* 51 6
= 16400 1
+ 55 51
+ 343 51
= 16403 1
+ 55 0
s 16405
+ 343 0
s 16407
= 16408 1
s 55
= 344 193
refl 16410
law 16412
subst 16411 55 1 1387 16413
= 16408 193
add0 55
law 16416
refl 16406
law 16418
subst 16415 16405 55 16417 16419
subst 16409 16410 193 16414 16420
addS 55 0
law 16422
subst 16404 16406 193 16421 16423
mulS 51 1
law 16425
subst 16401 16402 193 16424 16426
intro 16427
gen 16428
mp 16393 16399 16429
mp 57 16389 16430
intro 16431
= 5249 1
+ 1443 1
+ 16072 5
= 16435 1
= 16435 13
refl 16434
law 16438
subst 16437 1443 0 16077 16439
subst 16436 2 1 16047 16440
mulS 1 0
law 16442
subst 16433 16434 1 16441 16443
gen 16444
mp 54 16432 16445
intro 16446
* 0 193
= 16448 0
imp 49 16449
all 16450
= 1374 0
ind 49
mp 16452 16453 1479
* 0 6
= 16455 1
+ 48 0
+ 16282 0
= 16458 1
add0 48
law 16460
subst 16459 48 0 1387 16461
mulS 0 1
law 16463
subst 16456 16457 0 16462 16464
intro 16465
gen 16466
mp 16451 16454 16467
mp 50 16447 16468
intro 16469
= 113 25
imp 16471 3871
= 128 8
= 127 5
imp 16473 16474
all 16475
spec 40 17 1387
spec 16476 5 16477
spec 16472 1 16478
= 135 1
= 15338 1
spec 14 5 5296
subst 16481 13 8 16482 1387
subst 16480 42 8 16483 15374
mp 36 16479 16484
intro 16485
gen 16486
gen 16487
gen 16488
mp 47 16470 16489
intro 16490
+ 17 193
= 16492 15276
imp 16493 37
imp 38 16494
all 16495
= 5303 5301
imp 16497 104
ind 38
subst 16027 5301 1 5307 1387
subst 3615 5303 1 16500 15295
intro 16501
mp 16498 16499 16502
= 15333 9
inj 25 8
law 16505
+ 112 6
= 16507 1
subst 16508 15276 9 16264 1387
= 1 16507
addS 17 1
law 16511
refl 16492
law 16513
subst 16510 16492 15333 16512 16514
subst 15336 16492 9 16509 16515
mp 16504 16506 16516
mp 36 1387 16517
intro 16518
intro 16519
gen 16520
mp 16496 16503 16521
gen 16522
gen 16523
mp 41 16491 16524
intro 16525
+ 112 18
= 16527 1
+ 16141 5
= 16529 1
+ 9370 1
+ 17 112
+ 16532 1
= 16533 10083
spec 9318 17 9319
spec 16534 1 16535
= 16529 13
spec 1991 5 1992
refl 19
law 16539
subst 16537 18 9370 16538 16540
subst 16530 16531 31 16536 16541
= 1 16529
+ 16141 1
= 16544 10082
spec 2059 5 2060
spec 16545 1 16546
subst 16543 19 20 16547 16540
subst 16528 19 31 16542 16548
gen 16549
gen 16550
gen 16551
mp 35 16526 16552
intro 16553
+ 17 13
+ 135 17
= 1 16556
spec 2059 1 2060
spec 9317 5 16558
refl 26
law 16560
subst 16557 26 16555 16559 16561
= 16527 113
refl 20
law 16564
subst 16563 8 13 9605 16565
subst 16528 16555 26 16562 16566
subst 16530 20 26 16567 16547
gen 16568
gen 16569
gen 16570
mp 30 16554 16571
intro 16572
+ 18 193
+ 17 15276
= 16574 16575
imp 21 16576
all 16577
+ 8 0
+ 5 5301
= 16579 16580
ind 21
+ 18 0
= 16583 1
= 18 25
= 1 5303
refl 5301
law 16587
subst 16586 5301 1 5307 16588
refl 8
law 16590
subst 16585 1 5301 16589 16591
add0 8
law 16593
subst 16584 8 16580 16592 16594
mp 16581 16582 16595
+ 16141 6
= 16597 1
s 19
s 16529
= 16600 1
s 20
s 16527
= 16603 1
+ 17 9
+ 112 16216
= 16606 113
= 1 15290
subst 16608 15276 9 16264 15306
refl 16605
law 16610
subst 16607 9 15276 16609 16611
= 1 16606
addS 17 8
law 16614
subst 16613 16605 16602 16615 16611
subst 16604 16605 16575 16612 16616
= 16600 193
refl 16599
law 16619
subst 16618 19 20 1387 16620
subst 16601 16602 16575 16617 16621
addS 18 1
law 16623
subst 16598 16599 16575 16622 16624
intro 16625
gen 16626
mp 16578 16596 16627
gen 16628
gen 16629
mp 24 16573 16630
intro 16631
= 15276 11911
imp 14 16633
all 16634
= 5301 2
ind 14
+ 0 5
= 1 16638
refl 2
law 16640
subst 16639 2 1 16047 16641
subst 16025 1 2 16642 5307
mp 16636 16637 16643
= 16216 1
s 13
= 1 11914
spec 11 1 1387
spec 10 5 16648
subst 16647 11911 16646 16649 11960
= 16216 193
refl 9
law 16652
subst 16651 8 13 1387 16653
subst 16645 16646 11911 16650 16654
subst 15291 9 11911 16655 16264
intro 16656
gen 16657
mp 16635 16644 16658
gen 16659
mp 16 16632 16660
intro 16661
+ 6 193
s 15276
= 16663 16664
imp 10 16665
all 16666
+ 193 0
= 16668 5302
ind 10
+ 6 0
= 16671 1
subst 15230 1 5301 16589 15253
add0 193
law 16674
subst 16672 193 5302 16673 16675
mp 16669 16670 16676
+ 168 6
= 16678 1
s 7
s 11917
= 16681 1
s 9
s 16216
= 16684 193
refl 16683
law 16686
subst 16685 9 15276 16609 16687
= 16681 193
refl 16680
law 16690
subst 16689 7 9 1387 16691
subst 16682 16683 16664 16688 16692
addS 6 1
law 16694
subst 16679 16680 16664 16693 16695
intro 16696
gen 16697
mp 16667 16677 16698
gen 16699
mp 12 16662 16700
intro 16701
+ 0 193
= 16703 193
imp 3 16704
all 16705
+ 0 0
= 16707 0
ind 3
add0 0
law 16710
mp 16708 16709 16711
+ 0 6
= 16713 1
s 2
s 16638
= 16716 193
refl 16715
law 16718
subst 16717 2 1 1387 16719
addS 0 1
law 16721
subst 16714 16715 193 16720 16722
intro 16723
gen 16724
mp 16706 16712 16725
mp 4 16702 16726"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * (n0 * n0)) + (Nat.succ 0)) + n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n3))) + n1)))))))) → (∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * (n0 * n0)) + (Nat.succ 0)) + n2) = n1))))) :=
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
