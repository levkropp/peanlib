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
  peanis_table% "v n2
z
= 0 1
v n1
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n3
= 8 9
bot
imp 10 11
all 12
imp 13 11
s 3
+ 15 7
v n4
= 16 17
imp 18 11
all 19
imp 20 11
* 9 0
+ 22 7
= 23 17
imp 24 11
imp 21 25
imp 26 11
imp 27 11
all 28
imp 29 11
imp 14 30
imp 31 11
imp 5 32
imp 33 11
= 7 1
imp 2 35
* 9 3
+ 37 7
= 38 17
imp 39 11
imp 21 40
imp 41 11
imp 42 11
all 43
imp 44 11
imp 14 45
imp 46 11
imp 36 47
imp 48 11
= 3 7
imp 49 50
imp 34 51
all 52
all 53
all 54
all 55"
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
= 17 0
imp 274 89
hyp
= 7 122
imp 277 89
all 278
imp 279 89
* 107 17
+ 281 1
= 282 122
imp 283 89
imp 280 284
imp 285 89
imp 286 89
all 287
= 202 107
imp 289 89
all 290
imp 291 89
= 5 0
imp 274 293
imp 288 89
imp 292 295
imp 296 89
imp 294 297
mp 296 276 276
intro 299
intro 300
mp 298 276 301
intro 302
dne 303
= 0 17
imp 305 89
= 2 107
imp 307 89
all 308
imp 309 89
= 0 1
imp 311 89
imp 312 206
imp 97 313
spec 196 0 276
spec 314 17 315
spec 97 17 276
mp 310 316 317
refl 0
law 319
subst 177 0 17 276 320
mp 274 276 321
intro 322
mp 306 318 323
mp 292 304 324
= 142 218
imp 326 89
imp 254 327
imp 328 89
imp 329 89
all 330
= 202 122
imp 332 89
all 333
imp 334 89
= 107 0
imp 336 293
imp 331 89
imp 335 338
imp 339 89
imp 337 340
mp 339 276 276
intro 342
intro 343
mp 341 276 344
intro 345
dne 346
= 0 107
imp 348 89
= 2 122
imp 350 89
all 351
imp 352 89
spec 314 107 315
spec 97 107 276
mp 353 354 355
subst 177 0 107 276 320
mp 336 276 357
intro 358
mp 349 356 359
mp 335 347 360
= 107 17
imp 362 173
= 155 218
imp 364 89
all 365
imp 366 89
+ 245 5
= 368 218
imp 369 89
imp 367 370
imp 371 89
v n6
= 240 373
imp 374 89
all 375
imp 376 89
* 218 122
+ 378 17
= 379 373
imp 380 89
imp 377 381
imp 382 89
= 7 373
imp 384 89
all 385
imp 386 89
* 218 107
+ 388 1
= 389 373
imp 390 89
imp 387 391
imp 392 89
= 122 107
imp 394 263
imp 395 89
imp 393 396
imp 383 397
v n7
= 217 399
imp 400 89
all 401
imp 402 89
* 373 218
+ 404 107
= 405 399
imp 406 89
imp 403 407
imp 408 89
= 7 399
imp 410 89
all 411
imp 412 89
* 373 5
+ 414 1
= 415 399
imp 416 89
imp 413 417
imp 418 89
= 218 5
= 107 1
imp 421 89
imp 420 422
imp 423 89
imp 419 424
imp 409 425
all 426
v n8
= 240 428
imp 429 89
all 430
imp 431 89
* 399 373
+ 433 17
= 434 428
imp 435 89
imp 432 436
imp 437 89
= 7 428
imp 439 89
all 440
imp 441 89
* 399 5
+ 443 1
= 444 428
imp 445 89
imp 442 446
imp 447 89
= 373 5
imp 449 263
imp 450 89
imp 448 451
imp 438 452
all 453
all 454
v n9
= 240 456
imp 457 89
all 458
imp 459 89
* 428 107
+ 461 17
= 462 456
imp 463 89
imp 460 464
imp 465 89
= 7 456
imp 467 89
all 468
imp 469 89
* 428 5
+ 471 1
= 472 456
imp 473 89
imp 470 474
imp 475 89
imp 476 265
imp 466 477
all 478
all 479
all 480
v n10
= 246 482
imp 483 89
imp 244 484
imp 485 89
= 256 482
imp 487 89
imp 254 488
imp 489 89
imp 490 265
imp 486 491
all 492
all 493
all 494
all 495
spec 272 218 276
spec 496 122 497
spec 481 107 498
spec 455 5 499
spec 427 17 500
spec 398 1 501
mp 372 502 276
mp 329 503 276
mp 362 276 276
intro 505
intro 506
mp 363 504 507
intro 508
dne 509
intro 510
mp 326 276 276
intro 512
intro 513
mp 328 276 514
intro 515
dne 516
mp 326 511 517
intro 518
mp 254 276 276
intro 520
intro 521
mp 328 276 522
intro 523
dne 524
mp 254 519 525
intro 526
mp 329 527 276
mp 362 276 528
intro 529
gen 530
mp 331 361 531
intro 532
dne 533
intro 534
mp 283 276 276
intro 536
intro 537
mp 285 276 538
intro 539
dne 540
mp 283 535 541
intro 542
mp 280 276 276
intro 544
intro 545
mp 285 276 546
intro 547
dne 548
mp 280 543 549
intro 550
mp 286 551 276
mp 37 276 552
intro 553
gen 554
mp 288 325 555
intro 556
dne 557
mp 99 276 558
intro 559
= 1 5
imp 274 177
+ 143 1
= 563 122
imp 564 89
imp 280 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 292 570
imp 571 89
imp 562 572
mp 562 276 276
intro 574
intro 575
mp 573 276 576
intro 577
dne 578
mp 274 579 276
refl 1
law 581
subst 561 1 0 580 582
mp 294 276 276
intro 584
intro 585
mp 298 276 586
intro 587
dne 588
mp 274 589 276
subst 262 0 1 583 590
mp 99 276 591
intro 592
mp 275 560 593
intro 594
dne 595
intro 596
intro 597
gen 598
gen 599
gen 600
gen 601
intro 602
= 218 179
imp 604 89
all 605
= 202 218
imp 607 89
all 608
imp 609 89
spec 207 122 276
= 202 239
imp 612 89
all 613
imp 614 89
= 202 216
imp 616 89
all 617
imp 618 89
= 217 5
imp 620 89
all 621
imp 622 89
imp 623 206
imp 619 624
= 202 17
imp 626 89
all 627
imp 628 89
imp 103 206
imp 629 630
all 631
spec 120 51 276
spec 632 154 633
spec 625 122 634
= 202 6
imp 636 89
all 637
imp 638 89
imp 97 639
spec 161 0 276
spec 640 17 641
mp 310 642 317
mp 615 635 643
mp 244 276 276
intro 645
intro 646
mp 249 276 647
intro 648
dne 649
mp 244 644 650
mp 610 611 651
= 122 17
imp 261 89
imp 653 654
imp 655 89
= 217 6
imp 657 89
all 658
imp 659 89
* 179 122
+ 661 107
= 662 373
imp 663 89
imp 660 664
imp 665 89
* 179 17
+ 667 5
= 668 373
imp 669 89
imp 159 670
imp 671 89
= 108 218
imp 673 89
all 674
imp 675 89
+ 218 1
= 677 107
imp 678 89
all 679
imp 680 89
+ 373 1
= 682 5
imp 683 89
all 684
imp 685 89
= 8 373
imp 687 89
all 688
imp 689 89
= 218 1
imp 690 691
imp 686 692
spec 200 122 276
spec 693 17 694
= 240 154
imp 696 89
all 697
imp 698 89
* 6 107
+ 700 17
= 701 399
+ 58 122
= 703 399
= 8 122
imp 705 89
all 706
imp 707 89
imp 704 708
imp 702 709
imp 699 710
= 217 239
imp 712 89
all 713
imp 714 89
* 154 5
+ 716 107
= 717 428
* 154 1
+ 719 218
= 720 428
imp 721 190
imp 718 722
imp 715 723
all 724
+ 219 1
= 726 216
imp 727 89
all 728
imp 729 89
* 239 5
+ 731 122
= 732 456
* 239 1
+ 734 17
= 735 456
imp 736 190
imp 733 737
imp 730 738
all 739
all 740
= 225 482
= 228 482
imp 743 190
imp 742 744
imp 223 745
all 746
all 747
all 748
v n11
= 225 750
= 228 750
imp 752 190
imp 751 753
imp 223 754
all 755
all 756
all 757
all 758
spec 237 373 276
spec 759 1 760
spec 749 5 761
spec 741 107 762
spec 725 17 763
spec 711 122 764
mp 159 765 276
mp 669 766 276
mp 663 767 276
mp 681 695 768
= 726 154
imp 770 89
all 771
imp 772 89
* 6 218
+ 774 122
= 775 399
+ 58 17
= 777 399
imp 778 690
imp 776 779
imp 773 780
s 373
+ 782 1
= 783 239
imp 784 89
all 785
imp 786 89
+ 716 218
= 788 428
+ 719 107
= 790 428
imp 791 190
imp 789 792
imp 787 793
all 794
s 399
+ 796 1
= 797 216
imp 798 89
all 799
imp 800 89
+ 731 373
= 802 456
imp 803 737
imp 801 804
all 805
all 806
spec 749 107 761
spec 807 5 808
spec 795 122 809
spec 781 17 810
mp 660 811 276
mp 663 812 276
mp 669 813 276
mp 676 769 814
mp 653 276 815
+ 661 5
= 662 817
+ 1 122
= 819 42
imp 820 653
+ 1 218
= 822 13
imp 823 420
all 824
spec 46 107 276
spec 825 5 826
spec 821 661 827
= 775 1
= 399 1
= 701 777
= 1 218
refl 122
law 833
subst 832 122 17 815 834
refl 668
law 836
subst 831 17 122 835 837
= 1 701
subst 839 668 373 276 837
subst 830 668 817 838 840
subst 829 373 817 841 276
mp 818 828 842
mp 261 816 843
intro 844
intro 845
mp 669 276 276
intro 847
intro 848
mp 671 276 849
intro 850
dne 851
mp 669 846 852
intro 853
mp 159 276 276
intro 855
intro 856
mp 671 276 857
intro 858
dne 859
mp 159 854 860
intro 861
= 240 5
imp 863 89
all 864
imp 865 89
* 1 107
+ 867 17
= 868 399
imp 869 89
imp 866 870
imp 871 89
subst 872 218 179 276 276
mp 672 862 873
intro 874
mp 663 276 276
intro 876
intro 877
mp 665 276 878
intro 879
dne 880
mp 663 875 881
intro 882
mp 660 276 276
intro 884
intro 885
mp 665 276 886
intro 887
dne 888
mp 660 883 889
intro 890
= 726 5
imp 892 89
all 893
imp 894 89
* 1 218
+ 896 122
= 897 399
imp 898 89
imp 895 899
imp 900 89
subst 901 218 179 276 276
mp 666 891 902
mp 656 276 903
intro 904
gen 905
mp 606 652 906
intro 907
dne 908
intro 909
intro 910
gen 911
gen 912
gen 913
gen 914
gen 915
gen 916
mp 273 603 917
intro 918
* 219 17
+ 920 122
s 921
+ 922 1
= 923 921
imp 924 89
all 925
imp 926 89
spec 167 225 276
* 219 5
+ 929 107
+ 930 1
= 931 921
imp 932 89
all 933
imp 934 89
= 923 930
imp 936 89
all 937
imp 938 89
* 782 107
+ 940 218
s 941
+ 942 1
* 782 17
+ 944 122
= 943 945
imp 946 89
all 947
imp 948 89
+ 945 1
= 950 5
imp 951 89
all 952
imp 953 89
= 943 5
imp 955 89
all 956
imp 957 89
imp 954 958
imp 949 959
* 796 122
+ 961 373
s 962
+ 963 1
= 964 17
imp 965 89
all 966
imp 967 89
= 964 5
imp 969 89
all 970
imp 971 89
imp 103 972
imp 968 973
all 974
s 225
spec 120 976 276
spec 975 228 977
spec 960 225 978
+ 920 219
+ 980 1
= 981 930
imp 982 89
all 983
imp 984 89
= 923 980
imp 986 89
all 987
imp 988 89
+ 940 782
= 943 990
imp 991 89
all 992
imp 993 89
+ 990 1
= 995 5
imp 996 89
all 997
imp 998 89
imp 999 958
imp 994 1000
+ 224 216
spec 975 1002 977
spec 1001 228 1003
+ 920 216
+ 1005 1
= 1006 980
imp 1007 89
all 1008
imp 1009 89
= 923 1005
imp 1011 89
all 1012
imp 1013 89
+ 940 219
= 943 1015
imp 1016 89
all 1017
imp 1018 89
+ 1015 1
= 1020 5
imp 1021 89
all 1022
imp 1023 89
imp 1024 958
imp 1019 1025
+ 224 239
spec 975 1027 977
spec 1026 1002 1028
= 976 1027
= 922 1
imp 1031 958
spec 105 976 276
spec 1032 1027 1033
= 1 1005
addS 224 107
law 1036
refl 1027
law 1038
subst 1035 1027 976 1037 1039
mp 1030 1034 1040
mp 1014 1029 1041
+ 920 1
= 1043 920
imp 1044 89
all 1045
imp 1046 89
+ 940 1
= 1048 940
imp 1049 89
all 1050
imp 1051 89
+ 940 5
= 1020 1053
imp 1054 89
all 1055
imp 1056 89
imp 895 1057
imp 1052 1058
+ 961 1
= 1060 961
imp 1061 89
all 1062
imp 1063 89
+ 961 17
+ 1065 1
+ 961 5
= 1066 1067
imp 1068 89
all 1069
imp 1070 89
imp 103 1071
imp 1064 1072
all 1073
s 428
* 1075 218
+ 1076 1
= 1077 107
imp 1078 89
all 1079
imp 1080 89
+ 1076 17
+ 1082 1
= 1083 130
imp 1084 89
all 1085
imp 1086 89
imp 103 1087
imp 1081 1088
all 1089
all 1090
spec 139 224 276
spec 1091 224 1092
spec 1074 239 1093
spec 1059 216 1094
spec 92 224 276
mp 1047 1095 1096
mp 223 1097 276
mp 1010 1042 1098
mp 989 1004 1099
+ 929 1
= 1101 930
imp 1102 89
all 1103
imp 1104 89
= 981 929
imp 1106 89
all 1107
imp 1108 89
= 995 944
imp 1110 89
all 1111
imp 1112 89
+ 944 1
= 1114 5
imp 1115 89
all 1116
imp 1117 89
imp 1118 999
imp 1113 1119
+ 961 796
+ 1121 1
= 1122 17
imp 1123 89
all 1124
imp 1125 89
= 1122 5
imp 1127 89
all 1128
imp 1129 89
imp 103 1130
imp 1126 1131
all 1132
spec 120 1002 276
spec 1133 227 1134
spec 1120 228 1135
* 219 154
+ 1137 1
= 1138 929
imp 1139 89
all 1140
imp 1141 89
= 981 1137
imp 1143 89
all 1144
imp 1145 89
* 782 239
= 995 1147
imp 1148 89
all 1149
imp 1150 89
+ 1147 1
= 1152 5
imp 1153 89
all 1154
imp 1155 89
imp 1156 999
imp 1151 1157
* 216 6
spec 1133 1159 1134
spec 1158 227 1160
= 1002 1159
= 980 1
imp 1163 999
spec 105 1002 276
spec 1164 1159 1165
= 1 1137
mulS 216 5
law 1168
refl 1159
law 1170
subst 1167 1159 1002 1169 1171
mp 1162 1166 1172
mp 1146 1161 1173
= 726 219
imp 1175 89
all 1176
imp 1177 89
= 783 782
imp 1179 89
all 1180
imp 1181 89
* 782 5
= 1152 1183
imp 1184 89
all 1185
imp 1186 89
imp 866 1187
imp 1182 1188
= 797 796
imp 1190 89
all 1191
imp 1192 89
* 796 17
+ 1194 1
* 796 5
= 1195 1196
imp 1197 89
all 1198
imp 1199 89
imp 103 1200
imp 1193 1201
all 1202
+ 1075 1
= 1204 107
imp 1205 89
all 1206
imp 1207 89
* 1075 17
+ 1209 1
= 1210 143
imp 1211 89
all 1212
imp 1213 89
imp 103 1214
imp 1208 1215
all 1216
all 1217
spec 152 216 276
spec 1218 216 1219
spec 1203 6 1220
spec 1189 1 1221
spec 92 216 276
mp 1178 1222 1223
mp 172 1224 276
mp 1142 1174 1225
mp 1109 1136 1226
= 228 228
spec 1103 17 276
refl 228
law 1230
mp 1228 1229 1231
intro 1232
mp 1105 1227 1233
mp 985 1100 1234
mp 939 979 1235
= 228 225
= 930 1
imp 1238 954
spec 105 228 276
spec 1239 225 1240
= 1 921
refl 225
law 1243
subst 1242 225 218 276 1244
subst 1238 218 225 1245 276
mp 1237 1241 1246
mp 935 1236 1247
mp 927 928 1248
intro 1249
imp 190 89
spec 214 1 276
spec 213 5 1252
mp 1251 1253 276
mp 172 1250 1254
intro 1255
dne 1256
intro 1257
intro 1258
intro 1259
gen 1260
gen 1261
gen 1262
gen 1263
gen 1264
gen 1265
mp 238 919 1266
intro 1267
imp 561 89
spec 196 1 276
spec 195 5 1270
imp 116 89
= 8 107
imp 1273 89
all 1274
imp 1275 89
imp 1272 1276
spec 192 5 276
spec 1277 1 1278
mp 186 1279 276
mp 190 1271 1280
imp 262 116
spec 105 5 276
spec 1282 1 1283
subst 561 1 5 276 582
mp 99 1284 1285
mp 103 276 1286
intro 1287
mp 1269 1281 1288
intro 1289
gen 1290
gen 1291
mp 215 1268 1292
intro 1293
spec 184 1 276
imp 206 312
spec 175 0 276
spec 1296 1 1297
mp 206 1298 276
subst 561 1 0 276 582
mp 311 1299 1300
intro 1301
mp 178 1295 1302
intro 1303
gen 1304
mp 208 1294 1305
intro 1306
= 155 17
imp 1308 89
all 1309
imp 1310 89
spec 167 5 276
= 240 17
imp 1313 89
all 1314
imp 1315 89
imp 103 866
imp 1316 1317
= 217 17
imp 1319 89
all 1320
imp 1321 89
imp 103 623
imp 1322 1323
all 1324
spec 120 6 276
spec 1325 1 1326
spec 1318 5 1327
imp 263 866
imp 116 1329
spec 196 5 276
spec 1330 1 1331
mp 103 1332 276
mp 173 1333 276
mp 172 1328 1334
mp 190 1335 276
mp 1311 1312 1336
intro 1337
dne 1338
intro 1339
intro 1340
gen 1341
gen 1342
mp 201 1307 1343
intro 1344
mp 178 1295 276
= 217 107
imp 1347 89
all 1348
imp 1349 89
spec 1348 1 276
+ 216 5
= 1352 1
= 1 107
= 1 128
refl 130
law 1356
subst 1355 130 17 276 1357
refl 17
law 1359
subst 1354 17 130 1358 1360
= 1352 123
= 1 17
refl 5
law 1364
subst 1363 5 179 276 1365
+ 1 107
+ 51 1367
+ 107 179
+ 122 6
= 1 1370
= 1370 1
+ 107 202
+ 51 5
+ 122 1374
= 1375 1
+ 51 108
+ 122 5
+ 51 1378
= 1379 202
= 123 819
spec 15 107 276
spec 1381 1 1382
refl 1377
law 1384
subst 1380 108 1367 1383 1385
+ 122 202
+ 51 123
= 1387 1388
+ 218 8
+ 5 677
= 1390 1391
all 1392
spec 34 107 276
spec 1393 51 1394
spec 1389 1 1395
subst 1376 1377 1368 1386 1396
= 1370 123
= 6 1
+ 1 51
spec 15 1 276
spec 14 51 1401
+ 5 51
= 1 1403
= 1403 1
+ 1 0
s 1406
+ 5 0
s 1408
= 1409 179
add0 1
law 1411
refl 1407
law 1413
subst 1410 1406 1 1412 1414
addS 1 0
law 1416
subst 1405 1407 179 1415 1417
refl 1400
law 1419
subst 1404 1400 179 1418 1420
subst 1399 1400 202 1402 1421
refl 1369
law 1423
subst 1398 179 202 1422 1424
subst 1372 1373 1368 1397 1425
subst 1371 1369 1368 1426 1424
+ 51 107
+ 1428 1
+ 51 122
+ 1430 5
= 1431 1
+ 1430 1
= 1433 1388
+ 1374 1
+ 51 8
= 1435 1436
all 1437
spec 23 51 276
spec 1438 107 1439
spec 1434 1 1440
subst 1432 1377 1368 1386 1441
= 1352 13
= 216 1
+ 107 51
spec 1381 51 1382
+ 122 51
= 1 1447
= 1447 1
+ 107 0
s 1450
+ 122 0
s 1452
= 1453 179
add0 107
law 1455
refl 1451
law 1457
subst 1454 1450 107 1456 1458
addS 107 0
law 1460
subst 1449 1451 239 1459 1461
refl 1445
law 1463
subst 1448 1445 239 1462 1464
subst 1444 1445 1428 1446 1465
refl 240
law 1467
subst 1443 239 1428 1466 1468
subst 1353 1429 1368 1442 1469
subst 1353 1368 1369 1427 1470
subst 1362 179 5 1366 1471
subst 1353 130 17 1361 1472
mp 1313 1351 1473
intro 1474
mp 1350 276 1475
intro 1476
gen 1477
mp 182 1346 1478
intro 1479
dne 1480
mp 1316 276 1481
intro 1482
= 107 108
= 1 1450
+ 17 0
add0 17
law 1487
refl 1486
law 1489
subst 1485 1486 17 1488 1490
subst 1484 0 1 1300 1491
subst 421 25 5 276 1492
mp 37 276 1493
intro 1494
dne 1495
mp 1316 276 1496
intro 1497
mp 178 1483 1498
intro 1499
dne 1500
mp 1316 276 1501
intro 1502
gen 1503
mp 102 276 1504
intro 1505
dne 1506
intro 1507
intro 1508
gen 1509
gen 1510
mp 197 1345 1511
intro 1512
imp 172 89
= 8 154
imp 1515 89
all 1516
imp 1517 89
imp 1514 1518
all 1519
imp 192 1520
all 1521
imp 97 89
= 8 0
imp 1524 89
all 1525
imp 1526 89
imp 1523 1527
all 1528
ind 192
spec 97 1 276
mp 97 276 1531
intro 1532
dne 1533
intro 1534
gen 1535
mp 1529 1530 1536
= 25 239
imp 1538 89
all 1539
imp 1540 89
= 8 216
imp 1542 89
all 1543
imp 1544 89
spec 161 1 276
spec 160 17 1546
= 123 5
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1552 708
spec 1553 1 276
imp 1551 660
spec 161 17 276
spec 1555 1 1556
mp 116 1557 276
subst 623 179 5 1366 1558
mp 1316 276 1559
intro 1560
mp 1272 1554 1561
mp 1276 1547 1562
subst 1545 179 5 1366 1563
mp 1541 276 1564
intro 1565
gen 1566
mp 182 1346 1567
intro 1568
dne 1569
mp 1518 276 1570
intro 1571
= 8 239
imp 1573 89
all 1574
imp 1575 89
spec 97 6 276
subst 1576 0 1 1300 1577
mp 1518 276 1578
intro 1579
mp 178 1572 1580
intro 1581
dne 1582
intro 1583
gen 1584
intro 1585
gen 1586
mp 1522 1537 1587
mp 193 1513 1588
intro 1589
= 179 0
imp 1591 89
= 6 179
imp 1593 89
all 1594
imp 1595 89
imp 1592 1596
imp 184 1597
all 1598
= 0 0
imp 1600 89
= 0 179
imp 1602 89
all 1603
imp 1604 89
imp 1601 1605
ind 184
mp 1600 276 320
intro 1608
dne 1609
intro 1610
mp 1606 1607 1611
= 179 179
spec 1594 1 276
refl 179
law 1615
mp 1613 1614 1616
intro 1617
intro 1618
intro 1619
gen 1620
mp 1599 1612 1621
mp 185 1590 1622
intro 1623
mp 172 1328 276
spec 105 1 276
spec 104 5 1626
subst 1363 5 1 276 1365
mp 561 1627 1628
mp 190 1625 1629
mp 1311 1312 1630
intro 1631
intro 1632
gen 1633
gen 1634
mp 176 1624 1635
intro 1636
nz 1
law 1638
+ 5 179
= 1640 1408
+ 1 6
= 1642 1406
= 6 0
imp 1643 1644
+ 1 154
= 1646 13
= 154 5
imp 1647 1648
all 1649
spec 46 179 276
spec 1650 0 1651
spec 1645 5 1652
+ 17 6
= 1654 1
+ 154 5
= 1656 1
= 1 1486
add0 5
law 1659
refl 1408
law 1661
subst 1658 1408 5 1660 1662
subst 1657 5 1408 1663 276
+ 51 13
= 1 1656
+ 51 17
+ 1667 5
= 1668 1
+ 51 18
= 1670 202
= 25 42
spec 15 5 276
spec 1672 1 1673
refl 1436
law 1675
subst 1671 8 13 1674 1676
+ 1667 1
+ 51 25
= 1678 1679
spec 1438 5 1439
spec 1680 1 1681
subst 1669 1436 1665 1677 1682
= 1656 13
= 154 1
spec 1672 51 1673
+ 17 51
= 1 1687
= 1687 1
s 1486
= 1690 179
refl 1409
law 1692
subst 1691 1408 5 1660 1693
addS 5 0
law 1695
subst 1689 1409 6 1694 1696
refl 1403
law 1698
subst 1688 1403 6 1697 1699
subst 1685 1403 1374 1686 1700
refl 7
law 1702
subst 1684 6 1374 1701 1703
subst 1657 1435 1665 1683 1704
subst 1666 7 1665 1705 1703
+ 5 202
+ 17 1374
= 1708 1
+ 17 202
= 1710 1679
+ 107 8
+ 5 108
= 1712 1713
all 1714
spec 34 5 276
spec 1715 51 1716
spec 1711 1 1717
subst 1709 1436 1665 1677 1718
= 1654 25
refl 1640
law 1721
subst 1720 179 202 1422 1722
subst 1655 1707 1665 1719 1723
subst 1655 1665 7 1706 1724
subst 1655 7 1408 1664 1725
mp 1641 1653 1726
mp 1591 1639 1727
mp 89 276 1728
intro 1729
gen 1730
mp 165 276 1731
intro 1732
dne 1733
intro 1734
gen 1735
mp 168 1637 1736
intro 1737
spec 697 1 276
+ 239 5
= 1740 179
= 1 130
refl 25
law 1743
subst 1742 25 5 276 1744
subst 1363 5 25 1745 1365
= 1740 1
+ 51 42
s 25
s 130
= 1 1750
= 1750 1
+ 42 51
+ 5 107
+ 1754 51
= 1755 1
+ 1 1667
= 1707 1436
spec 34 1 276
spec 33 51 1759
spec 1758 17 1760
+ 1 1687
+ 5 1445
= 1763 8
= 108 1367
spec 15 17 276
spec 1765 51 1766
refl 1762
law 1768
subst 1764 1687 1667 1767 1769
+ 1754 1
= 1771 1713
spec 23 1 276
spec 22 17 1773
spec 1772 51 1774
subst 1756 1762 1757 1770 1775
subst 1756 1757 1748 1761 1776
s 42
= 1 1755
+ 42 0
s 1780
+ 1754 0
s 1782
= 1783 179
add0 42
law 1785
refl 1781
law 1787
subst 1784 1780 42 1786 1788
addS 42 0
law 1790
subst 1756 1781 1778 1789 1791
refl 1753
law 1793
subst 1779 1753 1778 1792 1794
= 1750 179
spec 1765 1 1766
refl 1749
law 1798
subst 1796 25 42 1797 1799
subst 1752 1778 1753 1795 1800
subst 1752 1753 1748 1777 1801
subst 1751 1749 1748 1802 1799
+ 1428 5
= 1804 1
+ 51 130
= 1806 202
refl 1679
law 1808
subst 1807 25 42 1797 1809
= 1429 1377
spec 1438 17 1439
spec 1811 1 1812
subst 1805 1679 1748 1810 1813
= 1740 13
= 239 1
= 1 1445
= 1445 1
= 1451 179
refl 1690
law 1820
subst 1819 1486 17 1488 1821
addS 17 0
law 1823
subst 1818 1690 154 1822 1824
refl 1687
law 1826
subst 1817 1687 154 1825 1827
subst 1816 1687 1667 1767 1828
refl 155
law 1830
subst 1815 154 1667 1829 1831
subst 1747 1678 1748 1814 1832
subst 1747 1748 1749 1803 1833
subst 1741 25 5 1746 1834
mp 156 1739 1835
intro 1836
mp 699 276 1837
intro 1838
gen 1839
mp 102 276 1840
intro 1841
dne 1842
intro 1843
gen 1844
gen 1845
mp 162 1738 1846
intro 1847
= 389 141
imp 1849 89
all 1850
imp 1851 89
* 373 122
+ 1853 1
= 1854 388
imp 1855 89
all 1856
imp 1857 89
* 5 107
* 122 1
+ 1859 1860
+ 388 1861
= 1862 141
spec 1856 1861 276
* 17 122
+ 1865 64
+ 1853 1866
= 1867 867
+ 218 5
+ 373 17
= 1 1870
refl 1869
law 1872
subst 1871 1869 122 276 1873
subst 832 122 1869 1874 834
* 1870 5
+ 1865 1876
+ 1853 1877
* 1870 1
= 1878 1879
= 1 1378
refl 108
law 1882
subst 1881 108 17 276 1883
subst 1354 17 108 1884 1360
= 1878 1
* 107 218
+ 1859 1887
+ 896 1888
+ 64 1889
* 1869 108
* 1870 1378
= 1 1892
= 1892 1
+ 5 218
* 1895 1367
+ 17 373
+ 5 122
* 1897 1898
= 1899 1
+ 64 1859
+ 896 1887
+ 1901 1902
* 5 17
+ 1904 1865
* 5 373
* 122 373
+ 1906 1907
+ 1905 1908
= 1909 1
+ 1859 1902
+ 64 1911
+ 1865 1908
+ 1904 1913
+ 1904 1
= 1914 1915
+ 1906 1
+ 1865 1917
+ 1865 1
+ 1906 1919
= 1918 1920
+ 1887 8
+ 1887 1
+ 5 1923
= 1922 1924
all 1925
spec 34 1859 276
spec 1926 896 1927
spec 1921 1887 1928
refl 1912
law 1930
subst 1916 1911 1889 1929 1931
+ 1905 1
+ 1904 1919
= 1933 1934
* 17 107
+ 1936 5
+ 1937 1
+ 1936 8
= 1938 1939
all 1940
spec 23 64 276
spec 1941 1859 1942
spec 1935 1902 1943
subst 1910 1912 1890 1932 1944
* 5 1367
* 218 1367
+ 1946 1947
* 17 1898
* 373 1898
+ 1949 1950
= 1951 1
+ 1901 1947
+ 1905 1950
= 1954 1933
= 1950 1
* 218 1
+ 1957 388
+ 414 1853
= 1959 1
+ 896 388
+ 1906 1853
= 1962 1917
* 373 1
* 1 373
= 1964 1965
spec 66 218 276
spec 1966 107 1967
refl 1961
law 1969
subst 1963 388 1887 1968 1970
+ 1 1853
= 1959 1972
spec 1966 1 1967
refl 1958
law 1975
subst 1973 1957 896 1974 1976
subst 1960 1961 1902 1971 1977
* 373 8
+ 414 1964
= 1979 1980
* 399 8
* 399 1
+ 443 1983
= 1982 1984
all 1985
spec 74 218 276
spec 1986 1 1987
spec 1981 107 1988
subst 1956 1958 1902 1978 1989
refl 1953
law 1991
subst 1955 1947 1902 1990 1992
+ 1 1950
= 1951 1994
= 1949 1
+ 59 1859
+ 69 1865
+ 1 1865
= 1998 1999
* 1 17
= 70 2001
spec 66 5 276
spec 2002 1 2003
refl 1997
law 2005
subst 2000 59 64 2004 2006
* 107 8
* 107 1
+ 143 2009
= 2008 2010
all 2011
spec 74 5 276
spec 2012 1 2013
spec 72 107 2014
subst 1996 1997 1901 2007 2015
refl 1948
law 2017
subst 1995 1946 1901 2016 2018
subst 1952 1953 1903 1993 2019
* 1897 1
+ 70 1964
= 2021 2022
* 130 1
+ 2009 59
= 2024 2025
all 2026
spec 80 5 276
spec 2027 218 2028
spec 2023 1367 2029
subst 1900 1948 1903 2020 2030
subst 1900 1903 1890 1945 2031
* 1895 108
* 1897 1378
= 2034 2021
refl 2033
law 2036
subst 2035 108 1367 1383 2037
* 1 1378
= 1892 2039
+ 1 373
= 682 2041
spec 15 218 276
spec 2042 5 2043
refl 1891
law 2045
subst 2040 1869 1895 2044 2046
subst 1894 2033 1896 2038 2047
subst 1894 1896 1890 2032 2048
subst 1893 1891 1890 2049 2046
+ 896 1859
+ 64 2051
+ 1887 2052
+ 1906 1865
+ 1904 2054
+ 1907 2055
= 2056 1
+ 1887 2051
+ 64 2058
+ 1907 2054
+ 1904 2060
= 2061 1915
= 2060 1
+ 1887 1859
+ 896 2064
+ 1907 1865
+ 1906 2066
= 2067 1917
+ 1907 1
+ 1 1907
= 2069 2070
spec 15 1887 276
spec 2071 1859 2072
refl 2065
law 2074
subst 2068 2064 1888 2073 2075
+ 1907 1917
+ 1906 2069
= 2077 2078
* 218 399
+ 2080 8
+ 2080 1
+ 5 2082
= 2081 2083
all 2084
spec 34 1887 276
spec 2085 896 2086
spec 2079 1859 2087
subst 2063 2065 1889 2076 2088
refl 2059
law 2090
subst 2062 2058 1889 2089 2091
+ 1907 1915
+ 1904 2069
= 2093 2094
spec 2085 64 2086
spec 2095 2051 2096
subst 2057 2059 1890 2092 2097
* 1869 1
+ 1859 2099
+ 1887 2100
+ 1907 1877
= 2102 2069
= 1877 1
+ 64 896
+ 1859 2105
+ 1904 1906
+ 1865 2107
= 2108 1
+ 1859 896
+ 64 2110
+ 1865 1906
+ 1904 2112
= 2113 1915
= 1919 1999
spec 15 1859 276
spec 2115 896 2116
refl 2111
law 2118
subst 2114 2110 2051 2117 2119
+ 1865 1915
= 2121 1934
spec 1926 64 1927
spec 2122 896 2123
subst 2109 2111 2052 2120 2124
= 1877 1919
= 1876 1
* 1895 1
* 1897 5
= 2129 1
+ 59 1957
+ 69 414
= 2132 1
+ 64 1957
+ 1904 414
= 2135 1915
refl 2134
law 2137
subst 2136 1957 896 1974 2138
+ 1 414
= 2132 2140
refl 2131
law 2142
subst 2141 59 64 2004 2143
subst 2133 2134 2105 2139 2144
spec 2023 1 2029
subst 2130 2131 2105 2145 2146
= 1876 64
refl 2099
law 2149
subst 2148 1869 1895 2044 2150
subst 2127 2128 2105 2147 2151
refl 2100
law 2153
subst 2126 2099 2105 2152 2154
subst 2104 2106 2052 2125 2155
refl 2101
law 2157
subst 2103 2100 2052 2156 2158
+ 1 1877
= 1878 2160
+ 388 2100
refl 2162
law 2163
subst 2161 388 1887 1968 2164
subst 1886 2101 2053 2159 2165
subst 1886 2053 1890 2098 2166
subst 1886 1890 1891 2050 2167
subst 1880 108 17 1885 2168
subst 1868 1869 122 1875 2169
mp 1863 1864 2170
intro 2171
mp 1858 276 2172
intro 2173
gen 2174
mp 111 276 2175
intro 2176
dne 2177
mp 1852 276 2178
intro 2179
gen 2180
mp 126 276 2181
intro 2182
dne 2183
intro 2184
intro 2185
gen 2186
gen 2187
gen 2188
gen 2189
mp 153 1848 2190
intro 2191
+ 218 107
+ 2193 1
= 2194 128
imp 2195 89
all 2196
imp 2197 89
+ 373 122
+ 2199 1
= 2200 2193
imp 2201 89
all 2202
imp 2203 89
+ 2193 8
= 2205 128
spec 2202 8 276
+ 2199 18
= 2208 1367
+ 1870 1
= 2208 2210
= 2208 1
+ 107 218
+ 5 2213
+ 1 2214
+ 1869 108
+ 1870 1378
= 1 2217
= 2217 1
+ 1895 1367
+ 1897 1898
= 2221 1
+ 1 2213
+ 5 2223
spec 1715 1 1716
spec 32 2213 2225
+ 218 1367
+ 5 2227
+ 373 1898
+ 17 2229
= 2230 25
= 2229 1
+ 1 2193
+ 5 2199
= 2234 8
spec 2042 107 2043
refl 2233
law 2237
subst 2235 2193 2213 2236 2238
+ 373 8
+ 5 682
= 2240 2241
+ 399 8
+ 399 1
+ 5 2244
= 2243 2245
all 2246
spec 34 218 276
spec 2247 1 2248
spec 2242 107 2249
subst 2232 2233 2223 2239 2250
refl 2228
law 2252
subst 2231 2227 2223 2251 2253
+ 1897 1
+ 17 682
= 2255 2256
+ 130 1
= 2258 1712
all 2259
spec 23 5 276
spec 2260 218 2261
spec 2257 1367 2262
subst 2222 2228 2224 2254 2263
subst 2222 2224 2215 2226 2264
+ 1895 108
+ 1897 1378
= 2267 2255
refl 2266
law 2269
subst 2268 108 1367 1383 2270
+ 1 1378
= 2217 2272
refl 2216
law 2274
subst 2273 1869 1895 2044 2275
subst 2219 2266 2220 2271 2276
subst 2219 2220 2215 2265 2277
subst 2218 2216 2215 2278 2275
+ 2213 13
+ 122 373
+ 5 17
+ 2281 2282
= 2283 1
+ 1 1895
+ 107 2285
+ 5 1897
+ 122 2287
= 2288 1
+ 107 1895
+ 1 2290
+ 122 1897
+ 5 2292
= 2293 8
+ 122 25
+ 17 123
= 2295 2296
spec 1393 5 1394
spec 2297 218 2298
refl 2291
law 2300
subst 2294 2290 2214 2299 2301
+ 122 8
+ 5 123
= 2303 2304
spec 1393 1 1394
spec 2305 1895 2306
subst 2289 2291 2215 2302 2307
+ 218 13
+ 107 2309
+ 373 2282
+ 122 2311
= 2312 123
= 2311 1
+ 1 1869
+ 5 1870
= 2316 8
refl 2315
law 2318
subst 2317 1869 1895 2044 2319
spec 2242 5 2249
subst 2314 2315 2285 2320 2321
refl 2310
law 2323
subst 2313 2309 2285 2322 2324
+ 2281 1
+ 122 682
= 2326 2327
+ 1869 1
= 2329 1390
all 2330
spec 23 107 276
spec 2331 218 2332
spec 2328 13 2333
subst 2284 2310 2286 2325 2334
subst 2284 2286 2215 2308 2335
+ 2213 8
+ 2281 18
= 2338 2326
refl 2337
law 2340
subst 2339 8 13 1674 2341
+ 1 18
= 2208 2343
refl 2205
law 2345
subst 2344 2193 2213 2236 2346
subst 2212 2337 2280 2342 2347
subst 2212 2280 2215 2336 2348
subst 2212 2215 2216 2279 2349
subst 2211 108 17 1885 2350
subst 2209 1869 122 1875 2351
mp 2206 2207 2352
intro 2353
mp 2204 276 2354
intro 2355
gen 2356
mp 111 276 2357
intro 2358
dne 2359
mp 2198 276 2360
intro 2361
gen 2362
mp 126 276 2363
intro 2364
dne 2365
intro 2366
intro 2367
gen 2368
gen 2369
gen 2370
gen 2371
mp 140 2192 2372
intro 2373
= 123 17
imp 2375 89
all 2376
imp 2377 89
= 2303 17
spec 679 8 276
+ 218 18
= 2381 1
= 2381 13
= 1 122
+ 218 17
= 1 2385
refl 1378
law 2387
subst 2386 1378 107 276 2388
refl 107
law 2390
subst 2384 107 1378 2389 2391
+ 1 1898
+ 1378 1
+ 2385 5
= 1 2395
= 2395 1
+ 1898 1
+ 17 218
+ 2399 5
= 2400 1
+ 5 819
spec 32 122 2225
+ 17 1869
= 2404 25
= 677 822
spec 15 122 276
spec 2406 1 2407
refl 2304
law 2409
subst 2405 123 819 2408 2410
+ 2399 1
+ 17 677
= 2412 2413
spec 2260 122 2261
spec 2414 1 2415
subst 2401 2304 2402 2411 2416
subst 2401 2402 2393 2403 2417
= 2395 13
spec 2406 5 2407
refl 2394
law 2421
subst 2419 1378 1898 2420 2422
subst 2397 2398 2393 2418 2423
subst 2396 2394 2393 2424 2422
+ 122 13
+ 218 2282
= 2427 1
+ 5 2385
= 2429 8
refl 2272
law 2431
subst 2430 1378 1898 2420 2432
all 2242
spec 34 122 276
spec 2434 1 2435
spec 1392 5 2436
subst 2428 2272 2393 2433 2437
= 2381 677
refl 2303
law 2440
subst 2439 8 13 1674 2441
subst 2382 2426 2393 2438 2442
subst 2382 2393 2394 2425 2443
subst 2383 1378 107 2392 2444
subst 2382 108 17 1885 2445
mp 2379 2380 2446
intro 2447
mp 681 276 2448
intro 2449
gen 2450
mp 111 276 2451
intro 2452
dne 2453
mp 2378 276 2454
intro 2455
gen 2456
mp 111 276 2457
intro 2458
dne 2459
intro 2460
intro 2461
gen 2462
gen 2463
gen 2464
mp 121 2374 2465
intro 2466
= 1408 1
spec 101 0 276
= 1486 1
subst 2470 5 1 276 1660
mp 2468 2469 2471
intro 2472
intro 2473
gen 2474
gen 2475
mp 106 2467 2476
intro 2477
spec 95 1 276
spec 3 1 276
mp 3 2479 2480
intro 2481
gen 2482
mp 98 2478 2483
intro 2484
= 1406 1
spec 90 0 276
mp 2486 2487 1412
intro 2488
gen 2489
mp 93 2485 2490
intro 2491
* 69 179
* 5 179
* 17 2494
= 2493 2495
imp 84 2496
all 2497
* 59 0
* 1 0
* 5 2500
= 2499 2501
ind 84
* 69 0
= 2504 1
* 5 0
* 17 0
= 2507 70
= 1 2506
mul0 1
law 2510
refl 2500
law 2512
subst 2509 2500 0 2511 2513
refl 2506
law 2515
subst 2508 0 2500 2514 2516
= 1 2507
mul0 5
law 2519
subst 2518 2506 0 2520 2516
subst 311 2506 2501 2517 2521
mul0 59
law 2523
subst 2505 0 2501 2522 2524
mp 2502 2503 2525
* 281 6
= 2527 1
+ 82 69
* 281 5
+ 2530 281
= 2531 1
+ 83 69
* 107 69
+ 2534 281
= 2535 1
+ 59 5
* 17 2537
+ 69 17
* 107 2539
= 2540 2009
* 17 6
= 1 2542
mulS 5 1
law 2544
refl 2494
law 2546
subst 2543 2494 2537 2545 2547
refl 2538
law 2549
subst 2541 2537 2494 2548 2550
= 1 2540
+ 69 1
* 107 2553
+ 2534 2009
= 2554 2555
* 122 8
+ 255 1860
= 2557 2558
all 2559
spec 74 17 276
spec 2560 59 2561
spec 2556 5 2562
subst 2552 2538 2533 2563 2550
subst 2536 2538 2495 2551 2564
+ 1 281
= 2531 2566
refl 2529
law 2568
subst 2567 82 83 276 2569
subst 2532 2533 2495 2565 2570
mulS 69 1
law 2572
subst 2528 2529 2495 2571 2573
intro 2574
gen 2575
mp 2498 2526 2576
gen 2577
gen 2578
mp 87 2492 2579
intro 2580
+ 107 17
* 2582 5
= 2583 1
* 1 18
* 5 2582
= 2586 1
+ 2001 64
+ 1859 1904
= 2589 1
+ 70 64
+ 143 1904
= 2592 563
spec 66 1 276
spec 65 5 2594
refl 2591
law 2596
subst 2593 64 59 2595 2597
+ 1 1904
= 2589 2599
spec 65 17 2594
refl 2588
law 2602
subst 2600 2001 70 2601 2603
subst 2590 2591 77 2598 2604
* 5 108
+ 1859 59
= 2606 2607
spec 74 1 276
spec 73 17 2609
spec 2608 5 2610
subst 2587 2588 77 2605 2611
* 2582 1
* 1 2582
= 2613 2614
spec 66 18 276
spec 2615 1 2616
subst 2584 2585 77 2612 2617
gen 2618
gen 2619
gen 2620
mp 81 2581 2621
intro 2622
* 17 1640
* 17 179
+ 69 2625
= 2624 2626
imp 72 2627
all 2628
* 5 1406
+ 59 2506
= 2630 2631
ind 72
* 17 1408
= 2634 1
= 69 1
+ 59 0
+ 69 0
= 2638 2553
refl 2637
law 2640
subst 2639 0 2506 2521 2641
= 1 2638
add0 59
law 2644
subst 2643 2637 59 2645 2641
subst 2636 2637 2631 2642 2646
= 2634 70
refl 2630
law 2649
subst 2648 1406 1 1412 2650
subst 2635 59 2631 2647 2651
mp 2632 2633 2652
* 107 1654
= 2654 1
* 17 9
s 18
* 107 2657
= 2658 1
+ 68 17
* 107 18
+ 2661 107
= 2662 1
+ 71 17
+ 281 143
+ 2665 107
= 2666 1
+ 70 17
+ 69 2668
+ 143 107
+ 281 2670
= 2671 282
* 107 6
= 1 2673
mulS 17 1
law 2675
refl 2625
law 2677
subst 2674 2625 2668 2676 2678
refl 2669
law 2680
subst 2672 2668 2625 2679 2681
+ 2665 1
+ 281 563
= 2683 2684
+ 368 1
+ 245 8
= 2686 2687
all 2688
spec 23 69 276
spec 2689 70 2690
spec 2685 17 2691
subst 2667 2669 2626 2682 2692
= 2662 1367
refl 2660
law 2695
subst 2694 68 71 276 2696
subst 2663 2664 2626 2693 2697
mulS 17 8
law 2699
subst 2659 2660 2626 2698 2700
= 2654 2009
addS 5 1
law 2703
refl 2624
law 2705
subst 2702 1640 9 2704 2706
subst 2655 2656 2626 2701 2707
intro 2708
gen 2709
mp 2629 2653 2710
gen 2711
gen 2712
mp 75 2623 2713
intro 2714
* 179 5
= 2494 2716
imp 65 2717
all 2718
= 2500 48
ind 65
= 2506 1
* 0 5
= 1 2723
spec 49 1 276
refl 48
law 2726
subst 2724 48 0 2725 2727
subst 2722 0 48 2728 2511
mp 2720 2721 2729
= 2542 1
= 2539 1
+ 64 5
* 6 17
= 1 2734
spec 62 1 276
spec 61 5 2736
refl 2716
law 2738
subst 2735 2716 2733 2737 2739
= 2539 42
refl 2537
law 2742
subst 2741 59 64 276 2743
subst 2732 2733 2716 2740 2744
subst 2731 2537 2716 2745 2545
intro 2746
gen 2747
mp 2719 2730 2748
gen 2749
mp 67 2715 2750
intro 2751
* 6 179
+ 2494 179
= 2753 2754
imp 61 2755
all 2756
* 179 0
+ 2500 0
= 2758 2759
ind 61
* 6 0
= 2762 1
+ 2506 0
= 1 2764
add0 2500
law 2766
refl 2759
law 2768
subst 2765 2759 2500 2767 2769
subst 311 2500 2759 2770 2514
mul0 179
law 2772
subst 2763 0 2759 2771 2773
mp 2760 2761 2774
* 154 6
= 2776 1
+ 58 6
+ 716 154
= 2779 1
+ 60 6
+ 69 5
+ 2782 154
= 2783 1
+ 60 5
s 2785
+ 2782 17
s 2787
= 2788 1
+ 2537 1
s 2790
+ 2539 5
s 2792
= 2793 1
+ 2537 179
+ 2539 6
= 2796 1642
refl 2795
law 2798
subst 2797 2537 2494 2548 2799
= 1 2796
addS 2537 1
law 2802
subst 2801 2795 2791 2803 2799
subst 2794 2795 2754 2800 2804
= 2788 179
+ 2782 1
+ 2553 5
= 2807 2808
+ 281 5
+ 2810 1
+ 282 5
= 2811 2812
all 2813
spec 29 59 276
spec 2814 1 2815
spec 2809 5 2816
refl 2786
law 2818
subst 2806 2785 2790 2817 2819
subst 2789 2791 2754 2805 2820
addS 60 5
law 2822
subst 2784 2786 2754 2821 2823
= 2779 1646
refl 2778
law 2826
subst 2825 58 60 276 2827
subst 2780 2781 2754 2824 2828
mulS 6 1
law 2830
subst 2777 2778 2754 2829 2831
intro 2832
gen 2833
mp 2757 2775 2834
gen 2835
mp 63 2752 2836
intro 2837
* 51 179
= 2839 179
imp 56 2840
all 2841
* 51 0
= 2843 0
ind 56
mul0 51
law 2846
mp 2844 2845 2847
* 51 6
= 2849 1
+ 55 51
* 51 5
+ 2852 51
= 2853 1
+ 55 0
s 2855
+ 2852 0
s 2857
= 2858 1
s 55
s 2852
= 2861 179
refl 2860
law 2863
subst 2862 55 1 276 2864
= 2858 179
add0 55
law 2867
refl 2856
law 2869
subst 2866 2855 55 2868 2870
subst 2859 2860 179 2865 2871
addS 55 0
law 2873
subst 2854 2856 179 2872 2874
mulS 51 1
law 2876
subst 2850 2851 179 2875 2877
intro 2878
gen 2879
mp 2842 2848 2880
mp 57 2838 2881
intro 2882
* 5 51
= 2884 1
+ 2500 1
+ 2506 5
= 2887 1
= 2887 13
refl 2886
law 2890
subst 2889 2500 0 2511 2891
subst 2888 2 1 2480 2892
mulS 1 0
law 2894
subst 2885 2886 1 2893 2895
gen 2896
mp 54 2883 2897
intro 2898
* 0 179
= 2900 0
imp 49 2901
all 2902
* 0 0
= 2904 0
ind 49
mul0 0
law 2907
mp 2905 2906 2908
* 0 6
= 2910 1
+ 48 0
+ 2723 0
= 2913 1
add0 48
law 2915
subst 2914 48 0 276 2916
mulS 0 1
law 2918
subst 2911 2912 0 2917 2919
intro 2920
gen 2921
mp 2903 2909 2922
mp 50 2899 2923
intro 2924
= 108 25
imp 2926 362
= 123 8
= 122 5
imp 2928 2929
all 2930
spec 40 17 276
spec 2931 5 2932
spec 2927 1 2933
= 130 1
= 1754 1
spec 14 5 1401
subst 2936 13 8 2937 276
subst 2935 42 8 2938 1797
mp 36 2934 2939
intro 2940
gen 2941
gen 2942
gen 2943
mp 47 2925 2944
intro 2945
+ 17 179
= 2947 1640
imp 2948 37
imp 38 2949
all 2950
= 1408 1406
imp 2952 99
ind 38
subst 2470 1406 1 1412 276
subst 262 1408 1 2955 1663
intro 2956
mp 2953 2954 2957
= 1749 9
inj 25 8
law 2960
+ 107 6
= 2962 1
subst 2963 1640 9 2704 276
= 1 2962
addS 17 1
law 2966
refl 2947
law 2968
subst 2965 2947 1749 2967 2969
subst 1752 2947 9 2964 2970
mp 2959 2961 2971
mp 36 276 2972
intro 2973
intro 2974
gen 2975
mp 2951 2958 2976
gen 2977
gen 2978
mp 41 2946 2979
intro 2980
+ 107 18
= 2982 1
+ 2582 5
= 2984 1
+ 2282 1
+ 17 107
+ 2987 1
+ 17 108
= 2988 2989
spec 2260 17 2261
spec 2990 1 2991
= 2984 13
spec 1765 5 1766
refl 19
law 2995
subst 2993 18 2282 2994 2996
subst 2985 2986 31 2992 2997
= 1 2984
+ 2582 1
+ 107 25
= 3000 3001
= 2394 2303
all 3003
spec 23 17 276
spec 3004 5 3005
spec 3002 1 3006
subst 2999 19 20 3007 2996
subst 2983 19 31 2998 3008
gen 3009
gen 3010
gen 3011
mp 35 2981 3012
intro 3013
+ 17 13
+ 130 17
= 1 3016
spec 3004 1 3005
spec 2259 5 3018
refl 26
law 3020
subst 3017 26 3015 3019 3021
= 2982 108
refl 20
law 3024
subst 3023 8 13 1674 3025
subst 2983 3015 26 3022 3026
subst 2985 20 26 3027 3007
gen 3028
gen 3029
gen 3030
mp 30 3014 3031
intro 3032
+ 18 179
+ 17 1640
= 3034 3035
imp 21 3036
all 3037
+ 8 0
+ 5 1406
= 3039 3040
ind 21
+ 18 0
= 3043 1
= 18 25
= 1 1408
refl 1406
law 3047
subst 3046 1406 1 1412 3048
refl 8
law 3050
subst 3045 1 1406 3049 3051
add0 8
law 3053
subst 3044 8 3040 3052 3054
mp 3041 3042 3055
+ 2582 6
= 3057 1
s 19
s 2984
= 3060 1
s 20
s 2982
= 3063 1
+ 17 9
+ 107 2657
= 3066 108
= 1 1654
subst 3068 1640 9 2704 1722
refl 3065
law 3070
subst 3067 9 1640 3069 3071
= 1 3066
addS 17 8
law 3074
subst 3073 3065 3062 3075 3071
subst 3064 3065 3035 3072 3076
= 3060 179
refl 3059
law 3079
subst 3078 19 20 276 3080
subst 3061 3062 3035 3077 3081
addS 18 1
law 3083
subst 3058 3059 3035 3082 3084
intro 3085
gen 3086
mp 3038 3056 3087
gen 3088
gen 3089
mp 24 3033 3090
intro 3091
+ 179 5
= 1640 3093
imp 14 3094
all 3095
= 1406 2
ind 14
+ 0 5
= 1 3099
refl 2
law 3101
subst 3100 2 1 2480 3102
subst 2468 1 2 3103 1412
mp 3097 3098 3104
= 2657 1
s 13
+ 6 17
= 1 3108
spec 11 1 276
spec 10 5 3110
refl 3093
law 3112
subst 3109 3093 3107 3111 3113
= 2657 179
refl 9
law 3116
subst 3115 8 13 276 3117
subst 3106 3107 3093 3114 3118
subst 1655 9 3093 3119 2704
intro 3120
gen 3121
mp 3096 3105 3122
gen 3123
mp 16 3092 3124
intro 3125
+ 6 179
s 1640
= 3127 3128
imp 10 3129
all 3130
+ 179 0
= 3132 1407
ind 10
+ 6 0
= 3135 1
subst 1593 1 1406 3049 1616
add0 179
law 3138
subst 3136 179 1407 3137 3139
mp 3133 3134 3140
+ 154 6
= 3142 1
s 7
s 1656
= 3145 1
s 9
s 2657
= 3148 179
refl 3147
law 3150
subst 3149 9 1640 3069 3151
= 3145 179
refl 3144
law 3154
subst 3153 7 9 276 3155
subst 3146 3147 3128 3152 3156
addS 6 1
law 3158
subst 3143 3144 3128 3157 3159
intro 3160
gen 3161
mp 3131 3141 3162
gen 3163
mp 12 3126 3164
intro 3165
+ 0 179
= 3167 179
imp 3 3168
all 3169
+ 0 0
= 3171 0
ind 3
add0 0
law 3174
mp 3172 3173 3175
+ 0 6
= 3177 1
s 2
s 3099
= 3180 179
refl 3179
law 3182
subst 3181 2 1 276 3183
addS 0 1
law 3185
subst 3178 3179 179 3184 3186
intro 3187
gen 3188
mp 3170 3176 3189
mp 4 3166 3190"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n3) + n4) = n0))))) → (n2 = n3))))))) :=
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
