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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 10 0
v n1
= 12 0
imp 11 13
s 12
+ 15 2
v n4
= 16 17
imp 18 6
all 19
imp 20 6
* 4 10
+ 22 2
= 23 17
imp 24 6
imp 21 25
imp 26 6
imp 27 6
all 28
imp 29 6
imp 9 30
imp 31 6
imp 14 32
imp 33 6
= 2 4
imp 11 35
= 16 4
imp 37 6
all 38
imp 39 6
* 4 2
+ 41 12
= 42 17
imp 43 6
all 44
imp 45 6
imp 46 6
imp 40 47
imp 48 6
imp 9 49
imp 50 6
imp 36 51
imp 52 6
* 10 12
+ 54 2
= 55 4
imp 56 6
imp 40 57
imp 58 6
imp 53 59
imp 34 60
imp 9 61
all 62
all 63
all 64
all 65"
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
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 107
+ 239 1
= 240 218
imp 241 89
all 242
imp 243 89
* 122 107
+ 245 17
= 246 218
imp 247 89
imp 244 248
imp 249 89
= 7 218
imp 251 89
all 252
imp 253 89
* 122 5
+ 255 1
= 256 218
imp 257 89
imp 254 258
imp 259 89
= 107 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 260 265
imp 250 266
all 267
all 268
all 269
all 270
all 271
all 272
= 7 122
imp 274 89
all 275
imp 276 89
* 107 17
+ 278 1
= 279 122
imp 280 89
imp 277 281
imp 282 89
imp 283 89
all 284
= 202 107
imp 286 89
all 287
imp 288 89
= 17 0
= 5 0
imp 290 291
imp 285 89
imp 289 293
imp 294 89
imp 292 295
hyp
mp 294 297 297
intro 298
intro 299
mp 296 297 300
intro 301
dne 302
mp 289 303 297
= 155 122
imp 305 89
all 306
imp 307 89
+ 278 5
= 309 122
imp 310 89
imp 308 311
imp 312 89
* 122 1
+ 314 17
= 315 218
imp 316 89
all 317
imp 318 89
imp 319 89
imp 308 320
imp 321 89
imp 244 317
imp 323 89
v n6
= 7 325
imp 326 89
all 327
imp 328 89
* 218 122
+ 330 1
= 331 325
imp 332 89
imp 329 333
imp 334 89
= 107 1
= 5 17
imp 337 89
imp 336 338
= 155 218
imp 340 89
all 341
imp 342 89
+ 245 5
= 344 218
imp 345 89
imp 343 346
imp 347 89
= 240 325
imp 349 89
all 350
imp 351 89
+ 330 17
= 353 325
imp 354 89
imp 352 355
imp 356 89
* 218 5
+ 358 1
= 359 325
imp 360 89
imp 329 361
imp 362 89
= 122 5
imp 364 263
imp 365 89
imp 363 366
imp 357 367
v n7
= 217 369
imp 370 89
all 371
imp 372 89
* 325 218
+ 374 107
= 375 369
imp 376 89
imp 373 377
imp 378 89
= 7 369
imp 380 89
all 381
imp 382 89
* 325 5
+ 384 1
= 385 369
imp 386 89
imp 383 387
imp 388 89
= 218 5
imp 336 89
imp 390 391
imp 392 89
imp 389 393
imp 379 394
all 395
v n8
= 240 397
imp 398 89
all 399
imp 400 89
* 369 325
+ 402 17
= 403 397
imp 404 89
imp 401 405
imp 406 89
= 7 397
imp 408 89
all 409
imp 410 89
* 369 5
+ 412 1
= 413 397
imp 414 89
imp 411 415
imp 416 89
= 325 5
imp 418 263
imp 419 89
imp 417 420
imp 407 421
all 422
all 423
v n9
= 240 425
imp 426 89
all 427
imp 428 89
* 397 107
+ 430 17
= 431 425
imp 432 89
imp 429 433
imp 434 89
= 7 425
imp 436 89
all 437
imp 438 89
* 397 5
+ 440 1
= 441 425
imp 442 89
imp 439 443
imp 444 89
imp 445 265
imp 435 446
all 447
all 448
all 449
v n10
= 246 451
imp 452 89
imp 244 453
imp 454 89
= 256 451
imp 456 89
imp 254 457
imp 458 89
imp 459 265
imp 455 460
all 461
all 462
all 463
all 464
spec 272 218 297
spec 465 122 466
spec 450 107 467
spec 424 5 468
spec 396 1 469
spec 368 17 470
mp 348 471 297
mp 324 472 297
mp 337 297 297
intro 474
intro 475
mp 339 473 476
intro 477
dne 478
subst 335 5 17 479 297
intro 480
mp 244 297 297
mp 316 482 297
intro 483
mp 324 481 484
mp 250 297 485
intro 486
gen 487
mp 318 297 488
intro 489
dne 490
intro 491
mp 319 297 297
intro 493
intro 494
mp 321 297 495
intro 496
dne 497
mp 319 492 498
intro 499
mp 308 297 297
intro 501
intro 502
mp 321 297 503
intro 504
dne 505
mp 308 500 506
intro 507
= 202 122
imp 509 89
all 510
imp 511 89
= 107 0
= 5 122
imp 513 514
imp 512 322
imp 516 89
imp 515 517
mp 516 297 297
intro 519
intro 520
mp 518 297 521
intro 522
dne 523
mp 512 524 297
mp 322 508 525
intro 526
mp 280 297 297
intro 528
intro 529
mp 282 297 530
intro 531
dne 532
mp 280 527 533
intro 534
mp 277 297 297
intro 536
intro 537
mp 282 297 538
intro 539
dne 540
mp 277 535 541
intro 542
mp 283 543 297
mp 313 297 544
intro 545
gen 546
mp 285 304 547
intro 548
dne 549
intro 550
intro 551
intro 552
gen 553
gen 554
gen 555
gen 556
intro 557
= 218 179
imp 559 89
all 560
= 202 218
imp 562 89
all 563
imp 564 89
spec 207 122 297
= 202 239
imp 567 89
all 568
imp 569 89
= 202 216
imp 571 89
all 572
imp 573 89
= 217 5
imp 575 89
all 576
imp 577 89
imp 578 206
imp 574 579
= 202 17
imp 581 89
all 582
imp 583 89
imp 103 206
imp 584 585
all 586
spec 120 51 297
spec 587 154 588
spec 580 122 589
= 2 107
imp 591 89
all 592
imp 593 89
= 202 6
imp 595 89
all 596
imp 597 89
imp 97 598
spec 161 0 297
spec 599 17 600
spec 97 17 297
mp 594 601 602
mp 570 590 603
intro 482
intro 605
mp 249 297 606
intro 607
dne 608
mp 244 604 609
mp 565 566 610
= 122 17
imp 261 89
imp 612 613
imp 614 89
= 217 6
imp 616 89
all 617
imp 618 89
* 179 122
+ 620 107
= 621 325
imp 622 89
imp 619 623
imp 624 89
* 179 17
+ 626 5
= 627 325
imp 628 89
imp 159 629
imp 630 89
= 108 218
imp 632 89
all 633
imp 634 89
+ 218 1
= 636 107
imp 637 89
all 638
imp 639 89
+ 325 1
= 641 5
imp 642 89
all 643
imp 644 89
= 8 325
imp 646 89
all 647
imp 648 89
= 218 1
imp 649 650
imp 645 651
spec 200 122 297
spec 652 17 653
= 240 154
imp 655 89
all 656
imp 657 89
* 6 107
+ 659 17
= 660 369
+ 58 122
= 662 369
= 8 122
imp 664 89
all 665
imp 666 89
imp 663 667
imp 661 668
imp 658 669
= 217 239
imp 671 89
all 672
imp 673 89
* 154 5
+ 675 107
= 676 397
* 154 1
+ 678 218
= 679 397
imp 680 190
imp 677 681
imp 674 682
all 683
+ 219 1
= 685 216
imp 686 89
all 687
imp 688 89
* 239 5
+ 690 122
= 691 425
* 239 1
+ 693 17
= 694 425
imp 695 190
imp 692 696
imp 689 697
all 698
all 699
= 225 451
= 228 451
imp 702 190
imp 701 703
imp 223 704
all 705
all 706
all 707
v n11
= 225 709
= 228 709
imp 711 190
imp 710 712
imp 223 713
all 714
all 715
all 716
all 717
spec 237 325 297
spec 718 1 719
spec 708 5 720
spec 700 107 721
spec 684 17 722
spec 670 122 723
mp 159 724 297
mp 628 725 297
mp 622 726 297
mp 640 654 727
= 685 154
imp 729 89
all 730
imp 731 89
* 6 218
+ 733 122
= 734 369
+ 58 17
= 736 369
imp 737 649
imp 735 738
imp 732 739
s 325
+ 741 1
= 742 239
imp 743 89
all 744
imp 745 89
+ 675 218
= 747 397
+ 678 107
= 749 397
imp 750 190
imp 748 751
imp 746 752
all 753
s 369
+ 755 1
= 756 216
imp 757 89
all 758
imp 759 89
+ 690 325
= 761 425
imp 762 696
imp 760 763
all 764
all 765
spec 708 107 720
spec 766 5 767
spec 754 122 768
spec 740 17 769
mp 619 770 297
mp 622 771 297
mp 628 772 297
mp 635 728 773
mp 612 297 774
+ 620 5
= 621 776
+ 1 122
= 778 42
imp 779 612
+ 1 218
= 781 13
imp 782 390
all 783
spec 46 107 297
spec 784 5 785
spec 780 620 786
= 734 1
= 369 1
= 660 736
= 1 218
refl 122
law 792
subst 791 122 17 774 793
refl 627
law 795
subst 790 17 122 794 796
= 1 660
subst 798 627 325 297 796
subst 789 627 776 797 799
subst 788 325 776 800 297
mp 777 787 801
mp 261 775 802
intro 803
intro 804
mp 628 297 297
intro 806
intro 807
mp 630 297 808
intro 809
dne 810
mp 628 805 811
intro 812
mp 159 297 297
intro 814
intro 815
mp 630 297 816
intro 817
dne 818
mp 159 813 819
intro 820
= 240 5
imp 822 89
all 823
imp 824 89
* 1 107
+ 826 17
= 827 369
imp 828 89
imp 825 829
imp 830 89
subst 831 218 179 297 297
mp 631 821 832
intro 833
mp 622 297 297
intro 835
intro 836
mp 624 297 837
intro 838
dne 839
mp 622 834 840
intro 841
mp 619 297 297
intro 843
intro 844
mp 624 297 845
intro 846
dne 847
mp 619 842 848
intro 849
= 685 5
imp 851 89
all 852
imp 853 89
* 1 218
+ 855 122
= 856 369
imp 857 89
imp 854 858
imp 859 89
subst 860 218 179 297 297
mp 625 850 861
mp 615 297 862
intro 863
gen 864
mp 561 611 865
intro 866
dne 867
intro 868
intro 869
gen 870
gen 871
gen 872
gen 873
gen 874
gen 875
mp 273 558 876
intro 877
* 219 17
+ 879 122
s 880
+ 881 1
= 882 880
imp 883 89
all 884
imp 885 89
spec 167 225 297
* 219 5
+ 888 107
+ 889 1
= 890 880
imp 891 89
all 892
imp 893 89
= 882 889
imp 895 89
all 896
imp 897 89
* 741 107
+ 899 218
s 900
+ 901 1
* 741 17
+ 903 122
= 902 904
imp 905 89
all 906
imp 907 89
+ 904 1
= 909 5
imp 910 89
all 911
imp 912 89
= 902 5
imp 914 89
all 915
imp 916 89
imp 913 917
imp 908 918
* 755 122
+ 920 325
s 921
+ 922 1
= 923 17
imp 924 89
all 925
imp 926 89
= 923 5
imp 928 89
all 929
imp 930 89
imp 103 931
imp 927 932
all 933
s 225
spec 120 935 297
spec 934 228 936
spec 919 225 937
+ 879 219
+ 939 1
= 940 889
imp 941 89
all 942
imp 943 89
= 882 939
imp 945 89
all 946
imp 947 89
+ 899 741
= 902 949
imp 950 89
all 951
imp 952 89
+ 949 1
= 954 5
imp 955 89
all 956
imp 957 89
imp 958 917
imp 953 959
+ 224 216
spec 934 961 936
spec 960 228 962
+ 879 216
+ 964 1
= 965 939
imp 966 89
all 967
imp 968 89
= 882 964
imp 970 89
all 971
imp 972 89
+ 899 219
= 902 974
imp 975 89
all 976
imp 977 89
+ 974 1
= 979 5
imp 980 89
all 981
imp 982 89
imp 983 917
imp 978 984
+ 224 239
spec 934 986 936
spec 985 961 987
= 935 986
= 881 1
imp 990 917
spec 105 935 297
spec 991 986 992
= 1 964
addS 224 107
law 995
refl 986
law 997
subst 994 986 935 996 998
mp 989 993 999
mp 973 988 1000
+ 879 1
= 1002 879
imp 1003 89
all 1004
imp 1005 89
+ 899 1
= 1007 899
imp 1008 89
all 1009
imp 1010 89
+ 899 5
= 979 1012
imp 1013 89
all 1014
imp 1015 89
imp 854 1016
imp 1011 1017
+ 920 1
= 1019 920
imp 1020 89
all 1021
imp 1022 89
+ 920 17
+ 1024 1
+ 920 5
= 1025 1026
imp 1027 89
all 1028
imp 1029 89
imp 103 1030
imp 1023 1031
all 1032
s 397
* 1034 218
+ 1035 1
= 1036 107
imp 1037 89
all 1038
imp 1039 89
+ 1035 17
+ 1041 1
= 1042 130
imp 1043 89
all 1044
imp 1045 89
imp 103 1046
imp 1040 1047
all 1048
all 1049
spec 139 224 297
spec 1050 224 1051
spec 1033 239 1052
spec 1018 216 1053
spec 92 224 297
mp 1006 1054 1055
mp 223 1056 297
mp 969 1001 1057
mp 948 963 1058
+ 888 1
= 1060 889
imp 1061 89
all 1062
imp 1063 89
= 940 888
imp 1065 89
all 1066
imp 1067 89
= 954 903
imp 1069 89
all 1070
imp 1071 89
+ 903 1
= 1073 5
imp 1074 89
all 1075
imp 1076 89
imp 1077 958
imp 1072 1078
+ 920 755
+ 1080 1
= 1081 17
imp 1082 89
all 1083
imp 1084 89
= 1081 5
imp 1086 89
all 1087
imp 1088 89
imp 103 1089
imp 1085 1090
all 1091
spec 120 961 297
spec 1092 227 1093
spec 1079 228 1094
* 219 154
+ 1096 1
= 1097 888
imp 1098 89
all 1099
imp 1100 89
= 940 1096
imp 1102 89
all 1103
imp 1104 89
* 741 239
= 954 1106
imp 1107 89
all 1108
imp 1109 89
+ 1106 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 958
imp 1110 1116
* 216 6
spec 1092 1118 1093
spec 1117 227 1119
= 961 1118
= 939 1
imp 1122 958
spec 105 961 297
spec 1123 1118 1124
= 1 1096
mulS 216 5
law 1127
refl 1118
law 1129
subst 1126 1118 961 1128 1130
mp 1121 1125 1131
mp 1105 1120 1132
= 685 219
imp 1134 89
all 1135
imp 1136 89
= 742 741
imp 1138 89
all 1139
imp 1140 89
* 741 5
= 1111 1142
imp 1143 89
all 1144
imp 1145 89
imp 825 1146
imp 1141 1147
= 756 755
imp 1149 89
all 1150
imp 1151 89
* 755 17
+ 1153 1
* 755 5
= 1154 1155
imp 1156 89
all 1157
imp 1158 89
imp 103 1159
imp 1152 1160
all 1161
+ 1034 1
= 1163 107
imp 1164 89
all 1165
imp 1166 89
* 1034 17
+ 1168 1
= 1169 143
imp 1170 89
all 1171
imp 1172 89
imp 103 1173
imp 1167 1174
all 1175
all 1176
spec 152 216 297
spec 1177 216 1178
spec 1162 6 1179
spec 1148 1 1180
spec 92 216 297
mp 1137 1181 1182
mp 172 1183 297
mp 1101 1133 1184
mp 1068 1095 1185
= 228 228
spec 1062 17 297
refl 228
law 1189
mp 1187 1188 1190
intro 1191
mp 1064 1186 1192
mp 944 1059 1193
mp 898 938 1194
= 228 225
= 889 1
imp 1197 913
spec 105 228 297
spec 1198 225 1199
= 1 880
refl 225
law 1202
subst 1201 225 218 297 1203
subst 1197 218 225 1204 297
mp 1196 1200 1205
mp 894 1195 1206
mp 886 887 1207
intro 1208
imp 190 89
spec 214 1 297
spec 213 5 1211
mp 1210 1212 297
mp 172 1209 1213
intro 1214
dne 1215
intro 1216
intro 1217
intro 1218
gen 1219
gen 1220
gen 1221
gen 1222
gen 1223
gen 1224
mp 238 878 1225
intro 1226
= 1 5
imp 1228 89
spec 196 1 297
spec 195 5 1230
imp 116 89
= 8 107
imp 1233 89
all 1234
imp 1235 89
imp 1232 1236
spec 192 5 297
spec 1237 1 1238
mp 186 1239 297
mp 190 1231 1240
imp 262 116
spec 105 5 297
spec 1242 1 1243
refl 1
law 1245
subst 1228 1 5 297 1246
mp 99 1244 1247
mp 103 297 1248
intro 1249
mp 1229 1241 1250
intro 1251
gen 1252
gen 1253
mp 215 1227 1254
intro 1255
spec 184 1 297
= 0 1
imp 1258 89
imp 206 1259
spec 175 0 297
spec 1260 1 1261
mp 206 1262 297
subst 1228 1 0 297 1246
mp 1258 1263 1264
intro 1265
mp 178 1257 1266
intro 1267
gen 1268
mp 208 1256 1269
intro 1270
= 155 17
imp 1272 89
all 1273
imp 1274 89
spec 167 5 297
= 240 17
imp 1277 89
all 1278
imp 1279 89
imp 103 825
imp 1280 1281
= 217 17
imp 1283 89
all 1284
imp 1285 89
imp 103 578
imp 1286 1287
all 1288
spec 120 6 297
spec 1289 1 1290
spec 1282 5 1291
imp 263 825
imp 116 1293
spec 196 5 297
spec 1294 1 1295
mp 103 1296 297
mp 173 1297 297
mp 172 1292 1298
mp 190 1299 297
mp 1275 1276 1300
intro 1301
dne 1302
intro 1303
intro 1304
gen 1305
gen 1306
mp 201 1271 1307
intro 1308
mp 178 1257 297
= 217 107
imp 1311 89
all 1312
imp 1313 89
spec 1312 1 297
+ 216 5
= 1316 1
= 1 107
= 1 128
refl 130
law 1320
subst 1319 130 17 297 1321
refl 17
law 1323
subst 1318 17 130 1322 1324
= 1316 123
= 1 17
refl 5
law 1328
subst 1327 5 179 297 1329
+ 1 107
+ 51 1331
+ 107 179
+ 122 6
= 1 1334
= 1334 1
+ 107 202
+ 51 5
+ 122 1338
= 1339 1
+ 51 108
+ 122 5
+ 51 1342
= 1343 202
= 123 778
spec 15 107 297
spec 1345 1 1346
refl 1341
law 1348
subst 1344 108 1331 1347 1349
+ 122 202
+ 51 123
= 1351 1352
+ 218 8
+ 5 636
= 1354 1355
all 1356
spec 34 107 297
spec 1357 51 1358
spec 1353 1 1359
subst 1340 1341 1332 1350 1360
= 1334 123
= 6 1
+ 1 51
spec 15 1 297
spec 14 51 1365
+ 5 51
= 1 1367
= 1367 1
+ 1 0
s 1370
+ 5 0
s 1372
= 1373 179
add0 1
law 1375
refl 1371
law 1377
subst 1374 1370 1 1376 1378
addS 1 0
law 1380
subst 1369 1371 179 1379 1381
refl 1364
law 1383
subst 1368 1364 179 1382 1384
subst 1363 1364 202 1366 1385
refl 1333
law 1387
subst 1362 179 202 1386 1388
subst 1336 1337 1332 1361 1389
subst 1335 1333 1332 1390 1388
+ 51 107
+ 1392 1
+ 51 122
+ 1394 5
= 1395 1
+ 1394 1
= 1397 1352
+ 1338 1
+ 51 8
= 1399 1400
all 1401
spec 23 51 297
spec 1402 107 1403
spec 1398 1 1404
subst 1396 1341 1332 1350 1405
= 1316 13
= 216 1
+ 107 51
spec 1345 51 1346
+ 122 51
= 1 1411
= 1411 1
+ 107 0
s 1414
+ 122 0
s 1416
= 1417 179
add0 107
law 1419
refl 1415
law 1421
subst 1418 1414 107 1420 1422
addS 107 0
law 1424
subst 1413 1415 239 1423 1425
refl 1409
law 1427
subst 1412 1409 239 1426 1428
subst 1408 1409 1392 1410 1429
refl 240
law 1431
subst 1407 239 1392 1430 1432
subst 1317 1393 1332 1406 1433
subst 1317 1332 1333 1391 1434
subst 1326 179 5 1330 1435
subst 1317 130 17 1325 1436
mp 1277 1315 1437
intro 1438
mp 1314 297 1439
intro 1440
gen 1441
mp 182 1310 1442
intro 1443
dne 1444
mp 1280 297 1445
intro 1446
= 107 108
= 1 1414
+ 17 0
add0 17
law 1451
refl 1450
law 1453
subst 1449 1450 17 1452 1454
subst 1448 0 1 1264 1455
subst 336 25 5 297 1456
mp 37 297 1457
intro 1458
dne 1459
mp 1280 297 1460
intro 1461
mp 178 1447 1462
intro 1463
dne 1464
mp 1280 297 1465
intro 1466
gen 1467
mp 102 297 1468
intro 1469
dne 1470
intro 1471
intro 1472
gen 1473
gen 1474
mp 197 1309 1475
intro 1476
imp 172 89
= 8 154
imp 1479 89
all 1480
imp 1481 89
imp 1478 1482
all 1483
imp 192 1484
all 1485
imp 97 89
= 8 0
imp 1488 89
all 1489
imp 1490 89
imp 1487 1491
all 1492
ind 192
spec 97 1 297
mp 97 297 1495
intro 1496
dne 1497
intro 1498
gen 1499
mp 1493 1494 1500
= 25 239
imp 1502 89
all 1503
imp 1504 89
= 8 216
imp 1506 89
all 1507
imp 1508 89
spec 161 1 297
spec 160 17 1510
= 123 5
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1516 667
spec 1517 1 297
imp 1515 619
spec 161 17 297
spec 1519 1 1520
mp 116 1521 297
subst 578 179 5 1330 1522
mp 1280 297 1523
intro 1524
mp 1232 1518 1525
mp 1236 1511 1526
subst 1509 179 5 1330 1527
mp 1505 297 1528
intro 1529
gen 1530
mp 182 1310 1531
intro 1532
dne 1533
mp 1482 297 1534
intro 1535
= 8 239
imp 1537 89
all 1538
imp 1539 89
spec 97 6 297
subst 1540 0 1 1264 1541
mp 1482 297 1542
intro 1543
mp 178 1536 1544
intro 1545
dne 1546
intro 1547
gen 1548
intro 1549
gen 1550
mp 1486 1501 1551
mp 193 1477 1552
intro 1553
= 179 0
imp 1555 89
= 6 179
imp 1557 89
all 1558
imp 1559 89
imp 1556 1560
imp 184 1561
all 1562
= 0 0
imp 1564 89
= 0 179
imp 1566 89
all 1567
imp 1568 89
imp 1565 1569
ind 184
refl 0
law 1572
mp 1564 297 1573
intro 1574
dne 1575
intro 1576
mp 1570 1571 1577
= 179 179
spec 1558 1 297
refl 179
law 1581
mp 1579 1580 1582
intro 1583
intro 1584
intro 1585
gen 1586
mp 1563 1578 1587
mp 185 1554 1588
intro 1589
mp 172 1292 297
spec 105 1 297
spec 104 5 1592
subst 1327 5 1 297 1329
mp 1228 1593 1594
mp 190 1591 1595
mp 1275 1276 1596
intro 1597
intro 1598
gen 1599
gen 1600
mp 176 1590 1601
intro 1602
nz 1
law 1604
+ 5 179
= 1606 1372
+ 1 6
= 1608 1370
= 6 0
imp 1609 1610
+ 1 154
= 1612 13
= 154 5
imp 1613 1614
all 1615
spec 46 179 297
spec 1616 0 1617
spec 1611 5 1618
+ 17 6
= 1620 1
+ 154 5
= 1622 1
= 1 1450
add0 5
law 1625
refl 1372
law 1627
subst 1624 1372 5 1626 1628
subst 1623 5 1372 1629 297
+ 51 13
= 1 1622
+ 51 17
+ 1633 5
= 1634 1
+ 51 18
= 1636 202
= 25 42
spec 15 5 297
spec 1638 1 1639
refl 1400
law 1641
subst 1637 8 13 1640 1642
+ 1633 1
+ 51 25
= 1644 1645
spec 1402 5 1403
spec 1646 1 1647
subst 1635 1400 1631 1643 1648
= 1622 13
= 154 1
spec 1638 51 1639
+ 17 51
= 1 1653
= 1653 1
s 1450
= 1656 179
refl 1373
law 1658
subst 1657 1372 5 1626 1659
addS 5 0
law 1661
subst 1655 1373 6 1660 1662
refl 1367
law 1664
subst 1654 1367 6 1663 1665
subst 1651 1367 1338 1652 1666
refl 7
law 1668
subst 1650 6 1338 1667 1669
subst 1623 1399 1631 1649 1670
subst 1632 7 1631 1671 1669
+ 5 202
+ 17 1338
= 1674 1
+ 17 202
= 1676 1645
+ 107 8
+ 5 108
= 1678 1679
all 1680
spec 34 5 297
spec 1681 51 1682
spec 1677 1 1683
subst 1675 1400 1631 1643 1684
= 1620 25
refl 1606
law 1687
subst 1686 179 202 1386 1688
subst 1621 1673 1631 1685 1689
subst 1621 1631 7 1672 1690
subst 1621 7 1372 1630 1691
mp 1607 1619 1692
mp 1555 1605 1693
mp 89 297 1694
intro 1695
gen 1696
mp 165 297 1697
intro 1698
dne 1699
intro 1700
gen 1701
mp 168 1603 1702
intro 1703
spec 656 1 297
+ 239 5
= 1706 179
= 1 130
refl 25
law 1709
subst 1708 25 5 297 1710
subst 1327 5 25 1711 1329
= 1706 1
+ 51 42
s 25
s 130
= 1 1716
= 1716 1
+ 42 51
+ 5 107
+ 1720 51
= 1721 1
+ 1 1633
= 1673 1400
spec 34 1 297
spec 33 51 1725
spec 1724 17 1726
+ 1 1653
+ 5 1409
= 1729 8
= 108 1331
spec 15 17 297
spec 1731 51 1732
refl 1728
law 1734
subst 1730 1653 1633 1733 1735
+ 1720 1
= 1737 1679
spec 23 1 297
spec 22 17 1739
spec 1738 51 1740
subst 1722 1728 1723 1736 1741
subst 1722 1723 1714 1727 1742
s 42
= 1 1721
+ 42 0
s 1746
+ 1720 0
s 1748
= 1749 179
add0 42
law 1751
refl 1747
law 1753
subst 1750 1746 42 1752 1754
addS 42 0
law 1756
subst 1722 1747 1744 1755 1757
refl 1719
law 1759
subst 1745 1719 1744 1758 1760
= 1716 179
spec 1731 1 1732
refl 1715
law 1764
subst 1762 25 42 1763 1765
subst 1718 1744 1719 1761 1766
subst 1718 1719 1714 1743 1767
subst 1717 1715 1714 1768 1765
+ 1392 5
= 1770 1
+ 51 130
= 1772 202
refl 1645
law 1774
subst 1773 25 42 1763 1775
= 1393 1341
spec 1402 17 1403
spec 1777 1 1778
subst 1771 1645 1714 1776 1779
= 1706 13
= 239 1
= 1 1409
= 1409 1
= 1415 179
refl 1656
law 1786
subst 1785 1450 17 1452 1787
addS 17 0
law 1789
subst 1784 1656 154 1788 1790
refl 1653
law 1792
subst 1783 1653 154 1791 1793
subst 1782 1653 1633 1733 1794
refl 155
law 1796
subst 1781 154 1633 1795 1797
subst 1713 1644 1714 1780 1798
subst 1713 1714 1715 1769 1799
subst 1707 25 5 1712 1800
mp 156 1705 1801
intro 1802
mp 658 297 1803
intro 1804
gen 1805
mp 102 297 1806
intro 1807
dne 1808
intro 1809
gen 1810
gen 1811
mp 162 1704 1812
intro 1813
* 218 107
+ 1815 1
= 1816 141
imp 1817 89
all 1818
imp 1819 89
* 325 122
+ 1821 1
= 1822 1815
imp 1823 89
all 1824
imp 1825 89
* 5 107
+ 1827 314
+ 1815 1828
= 1829 141
spec 1824 1828 297
* 17 122
+ 1832 64
+ 1821 1833
= 1834 826
+ 218 5
+ 325 17
= 1 1837
refl 1836
law 1839
subst 1838 1836 122 297 1840
subst 791 122 1836 1841 793
* 1837 5
+ 1832 1843
+ 1821 1844
* 1837 1
= 1845 1846
= 1 1342
refl 108
law 1849
subst 1848 108 17 297 1850
subst 1318 17 108 1851 1324
= 1845 1
* 107 218
+ 1827 1854
+ 855 1855
+ 64 1856
* 1836 108
* 1837 1342
= 1 1859
= 1859 1
+ 5 218
* 1862 1331
+ 17 325
+ 5 122
* 1864 1865
= 1866 1
+ 64 1827
+ 855 1854
+ 1868 1869
* 5 17
+ 1871 1832
* 5 325
* 122 325
+ 1873 1874
+ 1872 1875
= 1876 1
+ 1827 1869
+ 64 1878
+ 1832 1875
+ 1871 1880
+ 1871 1
= 1881 1882
+ 1873 1
+ 1832 1884
+ 1832 1
+ 1873 1886
= 1885 1887
+ 1854 8
+ 1854 1
+ 5 1890
= 1889 1891
all 1892
spec 34 1827 297
spec 1893 855 1894
spec 1888 1854 1895
refl 1879
law 1897
subst 1883 1878 1856 1896 1898
+ 1872 1
+ 1871 1886
= 1900 1901
* 17 107
+ 1903 5
+ 1904 1
+ 1903 8
= 1905 1906
all 1907
spec 23 64 297
spec 1908 1827 1909
spec 1902 1869 1910
subst 1877 1879 1857 1899 1911
* 5 1331
* 218 1331
+ 1913 1914
* 17 1865
* 325 1865
+ 1916 1917
= 1918 1
+ 1868 1914
+ 1872 1917
= 1921 1900
= 1917 1
* 218 1
+ 1924 1815
+ 384 1821
= 1926 1
+ 855 1815
+ 1873 1821
= 1929 1884
* 325 1
* 1 325
= 1931 1932
spec 66 218 297
spec 1933 107 1934
refl 1928
law 1936
subst 1930 1815 1854 1935 1937
+ 1 1821
= 1926 1939
spec 1933 1 1934
refl 1925
law 1942
subst 1940 1924 855 1941 1943
subst 1927 1928 1869 1938 1944
* 325 8
+ 384 1931
= 1946 1947
* 369 8
* 369 1
+ 412 1950
= 1949 1951
all 1952
spec 74 218 297
spec 1953 1 1954
spec 1948 107 1955
subst 1923 1925 1869 1945 1956
refl 1920
law 1958
subst 1922 1914 1869 1957 1959
+ 1 1917
= 1918 1961
= 1916 1
+ 59 1827
+ 69 1832
+ 1 1832
= 1965 1966
* 1 17
= 70 1968
spec 66 5 297
spec 1969 1 1970
refl 1964
law 1972
subst 1967 59 64 1971 1973
* 107 8
* 107 1
+ 143 1976
= 1975 1977
all 1978
spec 74 5 297
spec 1979 1 1980
spec 72 107 1981
subst 1963 1964 1868 1974 1982
refl 1915
law 1984
subst 1962 1913 1868 1983 1985
subst 1919 1920 1870 1960 1986
* 1864 1
+ 70 1931
= 1988 1989
* 130 1
+ 1976 59
= 1991 1992
all 1993
spec 80 5 297
spec 1994 218 1995
spec 1990 1331 1996
subst 1867 1915 1870 1987 1997
subst 1867 1870 1857 1912 1998
* 1862 108
* 1864 1342
= 2001 1988
refl 2000
law 2003
subst 2002 108 1331 1347 2004
* 1 1342
= 1859 2006
+ 1 325
= 641 2008
spec 15 218 297
spec 2009 5 2010
refl 1858
law 2012
subst 2007 1836 1862 2011 2013
subst 1861 2000 1863 2005 2014
subst 1861 1863 1857 1999 2015
subst 1860 1858 1857 2016 2013
+ 855 1827
+ 64 2018
+ 1854 2019
+ 1873 1832
+ 1871 2021
+ 1874 2022
= 2023 1
+ 1854 2018
+ 64 2025
+ 1874 2021
+ 1871 2027
= 2028 1882
= 2027 1
+ 1854 1827
+ 855 2031
+ 1874 1832
+ 1873 2033
= 2034 1884
+ 1874 1
+ 1 1874
= 2036 2037
spec 15 1854 297
spec 2038 1827 2039
refl 2032
law 2041
subst 2035 2031 1855 2040 2042
+ 1874 1884
+ 1873 2036
= 2044 2045
* 218 369
+ 2047 8
+ 2047 1
+ 5 2049
= 2048 2050
all 2051
spec 34 1854 297
spec 2052 855 2053
spec 2046 1827 2054
subst 2030 2032 1856 2043 2055
refl 2026
law 2057
subst 2029 2025 1856 2056 2058
+ 1874 1882
+ 1871 2036
= 2060 2061
spec 2052 64 2053
spec 2062 2018 2063
subst 2024 2026 1857 2059 2064
* 1836 1
+ 1827 2066
+ 1854 2067
+ 1874 1844
= 2069 2036
= 1844 1
+ 64 855
+ 1827 2072
+ 1871 1873
+ 1832 2074
= 2075 1
+ 1827 855
+ 64 2077
+ 1832 1873
+ 1871 2079
= 2080 1882
= 1886 1966
spec 15 1827 297
spec 2082 855 2083
refl 2078
law 2085
subst 2081 2077 2018 2084 2086
+ 1832 1882
= 2088 1901
spec 1893 64 1894
spec 2089 855 2090
subst 2076 2078 2019 2087 2091
= 1844 1886
= 1843 1
* 1862 1
* 1864 5
= 2096 1
+ 59 1924
+ 69 384
= 2099 1
+ 64 1924
+ 1871 384
= 2102 1882
refl 2101
law 2104
subst 2103 1924 855 1941 2105
+ 1 384
= 2099 2107
refl 2098
law 2109
subst 2108 59 64 1971 2110
subst 2100 2101 2072 2106 2111
spec 1990 1 1996
subst 2097 2098 2072 2112 2113
= 1843 64
refl 2066
law 2116
subst 2115 1836 1862 2011 2117
subst 2094 2095 2072 2114 2118
refl 2067
law 2120
subst 2093 2066 2072 2119 2121
subst 2071 2073 2019 2092 2122
refl 2068
law 2124
subst 2070 2067 2019 2123 2125
+ 1 1844
= 1845 2127
+ 1815 2067
refl 2129
law 2130
subst 2128 1815 1854 1935 2131
subst 1853 2068 2020 2126 2132
subst 1853 2020 1857 2065 2133
subst 1853 1857 1858 2017 2134
subst 1847 108 17 1852 2135
subst 1835 1836 122 1842 2136
mp 1830 1831 2137
intro 2138
mp 1826 297 2139
intro 2140
gen 2141
mp 111 297 2142
intro 2143
dne 2144
mp 1820 297 2145
intro 2146
gen 2147
mp 126 297 2148
intro 2149
dne 2150
intro 2151
intro 2152
gen 2153
gen 2154
gen 2155
gen 2156
mp 153 1814 2157
intro 2158
+ 218 107
+ 2160 1
= 2161 128
imp 2162 89
all 2163
imp 2164 89
+ 325 122
+ 2166 1
= 2167 2160
imp 2168 89
all 2169
imp 2170 89
+ 2160 8
= 2172 128
spec 2169 8 297
+ 2166 18
= 2175 1331
+ 1837 1
= 2175 2177
= 2175 1
+ 107 218
+ 5 2180
+ 1 2181
+ 1836 108
+ 1837 1342
= 1 2184
= 2184 1
+ 1862 1331
+ 1864 1865
= 2188 1
+ 1 2180
+ 5 2190
spec 1681 1 1682
spec 32 2180 2192
+ 218 1331
+ 5 2194
+ 325 1865
+ 17 2196
= 2197 25
= 2196 1
+ 1 2160
+ 5 2166
= 2201 8
spec 2009 107 2010
refl 2200
law 2204
subst 2202 2160 2180 2203 2205
+ 325 8
+ 5 641
= 2207 2208
+ 369 8
+ 369 1
+ 5 2211
= 2210 2212
all 2213
spec 34 218 297
spec 2214 1 2215
spec 2209 107 2216
subst 2199 2200 2190 2206 2217
refl 2195
law 2219
subst 2198 2194 2190 2218 2220
+ 1864 1
+ 17 641
= 2222 2223
+ 130 1
= 2225 1678
all 2226
spec 23 5 297
spec 2227 218 2228
spec 2224 1331 2229
subst 2189 2195 2191 2221 2230
subst 2189 2191 2182 2193 2231
+ 1862 108
+ 1864 1342
= 2234 2222
refl 2233
law 2236
subst 2235 108 1331 1347 2237
+ 1 1342
= 2184 2239
refl 2183
law 2241
subst 2240 1836 1862 2011 2242
subst 2186 2233 2187 2238 2243
subst 2186 2187 2182 2232 2244
subst 2185 2183 2182 2245 2242
+ 2180 13
+ 122 325
+ 5 17
+ 2248 2249
= 2250 1
+ 1 1862
+ 107 2252
+ 5 1864
+ 122 2254
= 2255 1
+ 107 1862
+ 1 2257
+ 122 1864
+ 5 2259
= 2260 8
+ 122 25
+ 17 123
= 2262 2263
spec 1357 5 1358
spec 2264 218 2265
refl 2258
law 2267
subst 2261 2257 2181 2266 2268
+ 122 8
+ 5 123
= 2270 2271
spec 1357 1 1358
spec 2272 1862 2273
subst 2256 2258 2182 2269 2274
+ 218 13
+ 107 2276
+ 325 2249
+ 122 2278
= 2279 123
= 2278 1
+ 1 1836
+ 5 1837
= 2283 8
refl 2282
law 2285
subst 2284 1836 1862 2011 2286
spec 2209 5 2216
subst 2281 2282 2252 2287 2288
refl 2277
law 2290
subst 2280 2276 2252 2289 2291
+ 2248 1
+ 122 641
= 2293 2294
+ 1836 1
= 2296 1354
all 2297
spec 23 107 297
spec 2298 218 2299
spec 2295 13 2300
subst 2251 2277 2253 2292 2301
subst 2251 2253 2182 2275 2302
+ 2180 8
+ 2248 18
= 2305 2293
refl 2304
law 2307
subst 2306 8 13 1640 2308
+ 1 18
= 2175 2310
refl 2172
law 2312
subst 2311 2160 2180 2203 2313
subst 2179 2304 2247 2309 2314
subst 2179 2247 2182 2303 2315
subst 2179 2182 2183 2246 2316
subst 2178 108 17 1852 2317
subst 2176 1836 122 1842 2318
mp 2173 2174 2319
intro 2320
mp 2171 297 2321
intro 2322
gen 2323
mp 111 297 2324
intro 2325
dne 2326
mp 2165 297 2327
intro 2328
gen 2329
mp 126 297 2330
intro 2331
dne 2332
intro 2333
intro 2334
gen 2335
gen 2336
gen 2337
gen 2338
mp 140 2159 2339
intro 2340
= 123 17
imp 2342 89
all 2343
imp 2344 89
= 2270 17
spec 638 8 297
+ 218 18
= 2348 1
= 2348 13
= 1 122
+ 218 17
= 1 2352
refl 1342
law 2354
subst 2353 1342 107 297 2355
refl 107
law 2357
subst 2351 107 1342 2356 2358
+ 1 1865
+ 1342 1
+ 2352 5
= 1 2362
= 2362 1
+ 1865 1
+ 17 218
+ 2366 5
= 2367 1
+ 5 778
spec 32 122 2192
+ 17 1836
= 2371 25
= 636 781
spec 15 122 297
spec 2373 1 2374
refl 2271
law 2376
subst 2372 123 778 2375 2377
+ 2366 1
+ 17 636
= 2379 2380
spec 2227 122 2228
spec 2381 1 2382
subst 2368 2271 2369 2378 2383
subst 2368 2369 2360 2370 2384
= 2362 13
spec 2373 5 2374
refl 2361
law 2388
subst 2386 1342 1865 2387 2389
subst 2364 2365 2360 2385 2390
subst 2363 2361 2360 2391 2389
+ 122 13
+ 218 2249
= 2394 1
+ 5 2352
= 2396 8
refl 2239
law 2398
subst 2397 1342 1865 2387 2399
all 2209
spec 34 122 297
spec 2401 1 2402
spec 1356 5 2403
subst 2395 2239 2360 2400 2404
= 2348 636
refl 2270
law 2407
subst 2406 8 13 1640 2408
subst 2349 2393 2360 2405 2409
subst 2349 2360 2361 2392 2410
subst 2350 1342 107 2359 2411
subst 2349 108 17 1852 2412
mp 2346 2347 2413
intro 2414
mp 640 297 2415
intro 2416
gen 2417
mp 111 297 2418
intro 2419
dne 2420
mp 2345 297 2421
intro 2422
gen 2423
mp 111 297 2424
intro 2425
dne 2426
intro 2427
intro 2428
gen 2429
gen 2430
gen 2431
mp 121 2341 2432
intro 2433
= 1372 1
spec 101 0 297
= 1450 1
subst 2437 5 1 297 1626
mp 2435 2436 2438
intro 2439
intro 2440
gen 2441
gen 2442
mp 106 2434 2443
intro 2444
spec 95 1 297
spec 3 1 297
mp 3 2446 2447
intro 2448
gen 2449
mp 98 2445 2450
intro 2451
= 1370 1
spec 90 0 297
mp 2453 2454 1376
intro 2455
gen 2456
mp 93 2452 2457
intro 2458
* 69 179
* 5 179
* 17 2461
= 2460 2462
imp 84 2463
all 2464
* 59 0
* 1 0
* 5 2467
= 2466 2468
ind 84
* 69 0
= 2471 1
* 5 0
* 17 0
= 2474 70
= 1 2473
mul0 1
law 2477
refl 2467
law 2479
subst 2476 2467 0 2478 2480
refl 2473
law 2482
subst 2475 0 2467 2481 2483
= 1 2474
mul0 5
law 2486
subst 2485 2473 0 2487 2483
subst 1258 2473 2468 2484 2488
mul0 59
law 2490
subst 2472 0 2468 2489 2491
mp 2469 2470 2492
* 278 6
= 2494 1
+ 82 69
* 278 5
+ 2497 278
= 2498 1
+ 83 69
* 107 69
+ 2501 278
= 2502 1
+ 59 5
* 17 2504
+ 69 17
* 107 2506
= 2507 1976
* 17 6
= 1 2509
mulS 5 1
law 2511
refl 2461
law 2513
subst 2510 2461 2504 2512 2514
refl 2505
law 2516
subst 2508 2504 2461 2515 2517
= 1 2507
+ 69 1
* 107 2520
+ 2501 1976
= 2521 2522
* 122 8
+ 255 314
= 2524 2525
all 2526
spec 74 17 297
spec 2527 59 2528
spec 2523 5 2529
subst 2519 2505 2500 2530 2517
subst 2503 2505 2462 2518 2531
+ 1 278
= 2498 2533
refl 2496
law 2535
subst 2534 82 83 297 2536
subst 2499 2500 2462 2532 2537
mulS 69 1
law 2539
subst 2495 2496 2462 2538 2540
intro 2541
gen 2542
mp 2465 2493 2543
gen 2544
gen 2545
mp 87 2459 2546
intro 2547
+ 107 17
* 2549 5
= 2550 1
* 1 18
* 5 2549
= 2553 1
+ 1968 64
+ 1827 1871
= 2556 1
+ 70 64
+ 143 1871
+ 143 1
= 2559 2560
spec 66 1 297
spec 65 5 2562
refl 2558
law 2564
subst 2561 64 59 2563 2565
+ 1 1871
= 2556 2567
spec 65 17 2562
refl 2555
law 2570
subst 2568 1968 70 2569 2571
subst 2557 2558 77 2566 2572
* 5 108
+ 1827 59
= 2574 2575
spec 74 1 297
spec 73 17 2577
spec 2576 5 2578
subst 2554 2555 77 2573 2579
* 2549 1
* 1 2549
= 2581 2582
spec 66 18 297
spec 2583 1 2584
subst 2551 2552 77 2580 2585
gen 2586
gen 2587
gen 2588
mp 81 2548 2589
intro 2590
* 17 1606
* 17 179
+ 69 2593
= 2592 2594
imp 72 2595
all 2596
* 5 1370
+ 59 2473
= 2598 2599
ind 72
* 17 1372
= 2602 1
= 69 1
+ 59 0
+ 69 0
= 2606 2520
refl 2605
law 2608
subst 2607 0 2473 2488 2609
= 1 2606
add0 59
law 2612
subst 2611 2605 59 2613 2609
subst 2604 2605 2599 2610 2614
= 2602 70
refl 2598
law 2617
subst 2616 1370 1 1376 2618
subst 2603 59 2599 2615 2619
mp 2600 2601 2620
* 107 1620
= 2622 1
* 17 9
s 18
* 107 2625
= 2626 1
+ 68 17
* 107 18
+ 2629 107
= 2630 1
+ 71 17
+ 278 143
+ 2633 107
= 2634 1
+ 70 17
+ 69 2636
+ 143 107
+ 278 2638
= 2639 279
* 107 6
= 1 2641
mulS 17 1
law 2643
refl 2593
law 2645
subst 2642 2593 2636 2644 2646
refl 2637
law 2648
subst 2640 2636 2593 2647 2649
+ 2633 1
+ 278 2560
= 2651 2652
+ 344 1
+ 245 8
= 2654 2655
all 2656
spec 23 69 297
spec 2657 70 2658
spec 2653 17 2659
subst 2635 2637 2594 2650 2660
= 2630 1331
refl 2628
law 2663
subst 2662 68 71 297 2664
subst 2631 2632 2594 2661 2665
mulS 17 8
law 2667
subst 2627 2628 2594 2666 2668
= 2622 1976
addS 5 1
law 2671
refl 2592
law 2673
subst 2670 1606 9 2672 2674
subst 2623 2624 2594 2669 2675
intro 2676
gen 2677
mp 2597 2621 2678
gen 2679
gen 2680
mp 75 2591 2681
intro 2682
* 179 5
= 2461 2684
imp 65 2685
all 2686
= 2467 48
ind 65
= 2473 1
* 0 5
= 1 2691
spec 49 1 297
refl 48
law 2694
subst 2692 48 0 2693 2695
subst 2690 0 48 2696 2478
mp 2688 2689 2697
= 2509 1
= 2506 1
+ 64 5
* 6 17
= 1 2702
spec 62 1 297
spec 61 5 2704
refl 2684
law 2706
subst 2703 2684 2701 2705 2707
= 2506 42
refl 2504
law 2710
subst 2709 59 64 297 2711
subst 2700 2701 2684 2708 2712
subst 2699 2504 2684 2713 2512
intro 2714
gen 2715
mp 2687 2698 2716
gen 2717
mp 67 2683 2718
intro 2719
* 6 179
+ 2461 179
= 2721 2722
imp 61 2723
all 2724
* 179 0
+ 2467 0
= 2726 2727
ind 61
* 6 0
= 2730 1
+ 2473 0
= 1 2732
add0 2467
law 2734
refl 2727
law 2736
subst 2733 2727 2467 2735 2737
subst 1258 2467 2727 2738 2481
mul0 179
law 2740
subst 2731 0 2727 2739 2741
mp 2728 2729 2742
* 154 6
= 2744 1
+ 58 6
+ 675 154
= 2747 1
+ 60 6
+ 69 5
+ 2750 154
= 2751 1
+ 60 5
s 2753
+ 2750 17
s 2755
= 2756 1
+ 2504 1
s 2758
+ 2506 5
s 2760
= 2761 1
+ 2504 179
+ 2506 6
= 2764 1608
refl 2763
law 2766
subst 2765 2504 2461 2515 2767
= 1 2764
addS 2504 1
law 2770
subst 2769 2763 2759 2771 2767
subst 2762 2763 2722 2768 2772
= 2756 179
+ 2750 1
+ 2520 5
= 2775 2776
+ 309 1
+ 279 5
= 2778 2779
all 2780
spec 29 59 297
spec 2781 1 2782
spec 2777 5 2783
refl 2754
law 2785
subst 2774 2753 2758 2784 2786
subst 2757 2759 2722 2773 2787
addS 60 5
law 2789
subst 2752 2754 2722 2788 2790
= 2747 1612
refl 2746
law 2793
subst 2792 58 60 297 2794
subst 2748 2749 2722 2791 2795
mulS 6 1
law 2797
subst 2745 2746 2722 2796 2798
intro 2799
gen 2800
mp 2725 2743 2801
gen 2802
mp 63 2720 2803
intro 2804
* 51 179
= 2806 179
imp 56 2807
all 2808
* 51 0
= 2810 0
ind 56
mul0 51
law 2813
mp 2811 2812 2814
* 51 6
= 2816 1
+ 55 51
* 51 5
+ 2819 51
= 2820 1
+ 55 0
s 2822
+ 2819 0
s 2824
= 2825 1
s 55
s 2819
= 2828 179
refl 2827
law 2830
subst 2829 55 1 297 2831
= 2825 179
add0 55
law 2834
refl 2823
law 2836
subst 2833 2822 55 2835 2837
subst 2826 2827 179 2832 2838
addS 55 0
law 2840
subst 2821 2823 179 2839 2841
mulS 51 1
law 2843
subst 2817 2818 179 2842 2844
intro 2845
gen 2846
mp 2809 2815 2847
mp 57 2805 2848
intro 2849
* 5 51
= 2851 1
+ 2467 1
+ 2473 5
= 2854 1
= 2854 13
refl 2853
law 2857
subst 2856 2467 0 2478 2858
subst 2855 2 1 2447 2859
mulS 1 0
law 2861
subst 2852 2853 1 2860 2862
gen 2863
mp 54 2850 2864
intro 2865
* 0 179
= 2867 0
imp 49 2868
all 2869
* 0 0
= 2871 0
ind 49
mul0 0
law 2874
mp 2872 2873 2875
* 0 6
= 2877 1
+ 48 0
+ 2691 0
= 2880 1
add0 48
law 2882
subst 2881 48 0 297 2883
mulS 0 1
law 2885
subst 2878 2879 0 2884 2886
intro 2887
gen 2888
mp 2870 2876 2889
mp 50 2866 2890
intro 2891
= 108 25
= 107 17
imp 2893 2894
= 123 8
imp 2896 364
all 2897
spec 40 17 297
spec 2898 5 2899
spec 2895 1 2900
= 130 1
= 1720 1
spec 14 5 1365
subst 2903 13 8 2904 297
subst 2902 42 8 2905 1763
mp 36 2901 2906
intro 2907
gen 2908
gen 2909
gen 2910
mp 47 2892 2911
intro 2912
+ 17 179
= 2914 1606
imp 2915 37
imp 38 2916
all 2917
= 1372 1370
imp 2919 99
ind 38
subst 2437 1370 1 1376 297
subst 262 1372 1 2922 1629
intro 2923
mp 2920 2921 2924
= 1715 9
inj 25 8
law 2927
+ 107 6
= 2929 1
subst 2930 1606 9 2672 297
= 1 2929
addS 17 1
law 2933
refl 2914
law 2935
subst 2932 2914 1715 2934 2936
subst 1718 2914 9 2931 2937
mp 2926 2928 2938
mp 36 297 2939
intro 2940
intro 2941
gen 2942
mp 2918 2925 2943
gen 2944
gen 2945
mp 41 2913 2946
intro 2947
+ 107 18
= 2949 1
+ 2549 5
= 2951 1
+ 2249 1
+ 17 107
+ 2954 1
+ 17 108
= 2955 2956
spec 2227 17 2228
spec 2957 1 2958
= 2951 13
spec 1731 5 1732
refl 19
law 2962
subst 2960 18 2249 2961 2963
subst 2952 2953 31 2959 2964
= 1 2951
+ 2549 1
+ 107 25
= 2967 2968
= 2361 2270
all 2970
spec 23 17 297
spec 2971 5 2972
spec 2969 1 2973
subst 2966 19 20 2974 2963
subst 2950 19 31 2965 2975
gen 2976
gen 2977
gen 2978
mp 35 2948 2979
intro 2980
+ 17 13
+ 130 17
= 1 2983
spec 2971 1 2972
spec 2226 5 2985
refl 26
law 2987
subst 2984 26 2982 2986 2988
= 2949 108
refl 20
law 2991
subst 2990 8 13 1640 2992
subst 2950 2982 26 2989 2993
subst 2952 20 26 2994 2974
gen 2995
gen 2996
gen 2997
mp 30 2981 2998
intro 2999
+ 18 179
+ 17 1606
= 3001 3002
imp 21 3003
all 3004
+ 8 0
+ 5 1370
= 3006 3007
ind 21
+ 18 0
= 3010 1
= 18 25
= 1 1372
refl 1370
law 3014
subst 3013 1370 1 1376 3015
refl 8
law 3017
subst 3012 1 1370 3016 3018
add0 8
law 3020
subst 3011 8 3007 3019 3021
mp 3008 3009 3022
+ 2549 6
= 3024 1
s 19
s 2951
= 3027 1
s 20
s 2949
= 3030 1
+ 17 9
+ 107 2625
= 3033 108
= 1 1620
subst 3035 1606 9 2672 1688
refl 3032
law 3037
subst 3034 9 1606 3036 3038
= 1 3033
addS 17 8
law 3041
subst 3040 3032 3029 3042 3038
subst 3031 3032 3002 3039 3043
= 3027 179
refl 3026
law 3046
subst 3045 19 20 297 3047
subst 3028 3029 3002 3044 3048
addS 18 1
law 3050
subst 3025 3026 3002 3049 3051
intro 3052
gen 3053
mp 3005 3023 3054
gen 3055
gen 3056
mp 24 3000 3057
intro 3058
+ 179 5
= 1606 3060
imp 14 3061
all 3062
= 1370 2
ind 14
+ 0 5
= 1 3066
refl 2
law 3068
subst 3067 2 1 2447 3069
subst 2435 1 2 3070 1376
mp 3064 3065 3071
= 2625 1
s 13
+ 6 17
= 1 3075
spec 11 1 297
spec 10 5 3077
refl 3060
law 3079
subst 3076 3060 3074 3078 3080
= 2625 179
refl 9
law 3083
subst 3082 8 13 297 3084
subst 3073 3074 3060 3081 3085
subst 1621 9 3060 3086 2672
intro 3087
gen 3088
mp 3063 3072 3089
gen 3090
mp 16 3059 3091
intro 3092
+ 6 179
s 1606
= 3094 3095
imp 10 3096
all 3097
+ 179 0
= 3099 1371
ind 10
+ 6 0
= 3102 1
subst 1557 1 1370 3016 1582
add0 179
law 3105
subst 3103 179 1371 3104 3106
mp 3100 3101 3107
+ 154 6
= 3109 1
s 7
s 1622
= 3112 1
s 9
s 2625
= 3115 179
refl 3114
law 3117
subst 3116 9 1606 3036 3118
= 3112 179
refl 3111
law 3121
subst 3120 7 9 297 3122
subst 3113 3114 3095 3119 3123
addS 6 1
law 3125
subst 3110 3111 3095 3124 3126
intro 3127
gen 3128
mp 3098 3108 3129
gen 3130
mp 12 3093 3131
intro 3132
+ 0 179
= 3134 179
imp 3 3135
all 3136
+ 0 0
= 3138 0
ind 3
add0 0
law 3141
mp 3139 3140 3142
+ 0 6
= 3144 1
s 2
s 3066
= 3147 179
refl 3146
law 3149
subst 3148 2 1 297 3150
addS 0 1
law 3152
subst 3145 3146 179 3151 3153
intro 3154
gen 3155
mp 3137 3143 3156
mp 4 3133 3157"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → ((((n1 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n0))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))))))) :=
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
