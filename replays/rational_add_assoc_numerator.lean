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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n5
v n1
* 0 1
v n4
v n2
* 3 4
+ 2 5
v n0
* 6 7
v n3
* 4 1
* 9 10
+ 8 11
* 1 7
* 0 13
* 3 7
* 9 1
+ 15 16
* 17 4
+ 14 18
= 12 19
all 20
all 21
all 22
all 23
all 24
all 25"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
* 17 8
* 17 5
* 17 1
+ 45 46
= 44 47
all 48
all 49
all 50
* 18 1
+ 46 35
= 52 53
all 54
all 55
all 56
* 45 1
* 17 35
= 58 59
all 60
all 61
all 62
v n6
* 64 17
v n5
v n3
* 66 67
+ 65 68
* 69 5
v n4
* 67 17
* 71 72
+ 70 73
= 74 1
* 5 66
* 1 76
* 17 71
* 1 78
* 17 67
* 5 80
+ 79 81
+ 77 82
* 66 35
* 71 1
* 67 5
+ 85 86
* 87 17
+ 84 88
* 64 45
* 66 5
* 71 17
+ 91 92
* 93 67
+ 90 94
= 1 95
= 95 1
+ 77 88
* 17 64
* 5 99
+ 100 94
+ 100 1
= 101 102
= 94 1
* 1 71
* 5 67
+ 105 106
* 107 17
+ 76 78
* 109 67
= 110 1
* 105 17
* 106 17
+ 112 113
* 76 67
* 78 67
+ 115 116
= 117 1
+ 79 113
* 67 66
* 5 120
+ 121 116
+ 121 1
= 122 123
= 116 1
* 5 72
* 71 67
* 17 127
= 128 46
= 85 105
hyp
spec 42 67 131
spec 130 17 132
refl 126
law 134
subst 129 72 80 133 135
* 78 1
* 17 85
= 137 138
* 86 1
* 67 35
= 140 141
all 142
spec 62 5 131
spec 143 67 144
spec 139 17 145
subst 125 126 81 136 146
refl 119
law 148
subst 124 113 81 147 149
+ 1 116
= 117 151
= 115 1
* 1 92
* 5 68
= 155 35
* 66 1
* 1 66
= 157 158
spec 42 71 131
spec 159 17 160
refl 154
law 162
subst 156 92 78 161 163
* 76 1
* 5 157
= 165 166
spec 62 1 131
spec 61 71 168
spec 167 17 169
subst 153 154 79 164 170
refl 114
law 172
subst 152 112 79 171 173
subst 118 119 82 150 174
* 109 1
+ 165 137
= 176 177
+ 99 5
* 179 1
* 99 1
+ 181 35
= 180 182
all 183
spec 56 105 131
spec 184 106 185
spec 178 17 186
subst 111 114 82 175 187
* 1 67
= 94 189
= 93 1
+ 105 86
+ 76 92
+ 76 1
= 193 194
spec 130 5 132
refl 192
law 197
subst 195 86 106 196 198
+ 1 92
= 93 200
spec 159 1 160
refl 87
law 203
subst 201 85 105 202 204
subst 191 192 107 199 205
refl 88
law 207
subst 190 87 107 206 208
subst 104 108 82 188 209
refl 98
law 211
subst 103 88 82 210 212
+ 1 94
= 95 214
= 90 1
* 66 40
* 5 17
* 64 218
= 219 1
* 1 91
* 5 65
= 222 35
* 64 1
* 1 64
= 224 225
spec 42 66 131
spec 226 5 227
refl 221
law 229
subst 223 91 76 228 230
* 158 5
* 5 64
* 233 1
* 5 224
= 234 235
spec 61 66 168
spec 236 5 237
* 157 5
* 64 5
* 240 17
* 1 17
= 241 242
spec 226 1 227
refl 239
law 245
subst 243 157 158 244 246
= 1 241
* 240 1
* 64 35
= 249 250
v n7
* 252 5
* 253 1
* 252 35
= 254 255
all 256
spec 62 66 131
spec 257 1 258
spec 251 5 259
subst 248 239 217 260 246
subst 220 239 232 247 261
subst 220 232 221 238 262
subst 220 221 77 231 263
= 90 224
= 46 242
spec 42 5 131
spec 266 1 267
refl 84
law 269
subst 265 35 40 268 270
subst 216 217 77 264 271
refl 89
law 273
subst 215 84 77 272 274
subst 97 98 83 213 275
subst 96 89 83 276 274
+ 77 79
+ 278 81
+ 100 121
+ 280 1
+ 100 123
= 281 282
* 67 252
* 17 284
+ 285 5
+ 286 1
+ 285 8
= 287 288
all 289
spec 23 77 131
spec 290 79 291
spec 283 81 292
* 67 45
+ 278 294
+ 280 73
= 296 281
= 73 1
* 67 218
* 71 80
= 300 1
* 86 17
* 92 67
= 303 189
refl 302
law 305
subst 304 86 106 196 306
= 1 303
* 92 1
* 71 46
= 309 310
* 91 1
= 312 84
all 313
spec 62 67 131
spec 314 5 315
spec 311 17 316
subst 308 302 299 317 306
subst 301 302 113 307 318
subst 301 113 126 146 319
subst 301 126 81 136 320
= 73 85
* 67 1
= 323 189
spec 42 17 131
spec 324 5 325
refl 294
law 327
subst 322 45 218 326 328
subst 298 299 81 321 329
refl 295
law 331
subst 297 294 81 330 332
+ 1 73
= 74 334
* 93 1
= 70 1
+ 99 120
* 338 5
= 339 1
* 99 5
* 120 5
+ 341 342
= 343 1
+ 77 137
+ 100 342
= 346 102
= 342 1
* 17 105
* 67 76
= 350 1
* 242 71
* 106 1
* 5 323
= 353 354
spec 61 17 168
spec 355 71 356
* 46 71
* 86 66
= 359 158
spec 324 1 325
refl 358
law 362
subst 360 46 242 361 363
= 1 359
* 71 5
* 366 1
* 71 35
= 367 368
all 369
spec 62 17 131
spec 370 1 371
spec 142 71 372
subst 365 358 349 373 363
subst 351 358 352 364 374
subst 351 352 79 357 375
* 67 91
= 377 323
refl 138
law 379
subst 378 85 105 202 380
* 120 1
* 67 157
= 382 383
spec 370 71 371
spec 384 1 385
subst 348 138 349 381 386
subst 348 349 79 376 387
refl 345
law 389
subst 347 137 79 388 390
+ 1 342
= 343 392
= 341 1
* 5 158
* 17 233
= 396 1
* 40 66
* 218 1
* 5 46
= 399 400
spec 61 5 168
spec 401 66 402
* 35 66
* 45 64
= 405 225
refl 404
law 407
subst 406 35 40 268 408
= 1 405
spec 143 1 144
spec 60 66 411
subst 410 404 395 412 408
subst 397 404 398 409 413
subst 397 398 77 403 414
* 17 240
= 416 46
refl 166
law 418
subst 417 157 158 244 419
* 17 224
= 181 421
spec 143 66 144
spec 422 1 423
subst 394 166 395 420 424
subst 394 395 77 415 425
refl 177
law 427
subst 393 165 77 426 428
subst 344 345 278 391 429
* 338 1
+ 181 382
= 431 432
+ 284 5
* 434 1
* 284 1
+ 436 35
= 435 437
all 438
spec 56 76 131
spec 439 78 440
spec 433 1 441
subst 340 177 278 430 442
= 70 40
= 69 1
+ 99 68
+ 99 1
= 446 447
refl 193
law 449
subst 448 92 78 161 450
+ 1 68
= 69 452
refl 93
law 454
subst 453 91 76 228 455
subst 445 193 109 451 456
refl 336
law 458
subst 444 93 109 457 459
subst 337 176 278 443 460
+ 336 294
refl 462
law 463
subst 335 336 278 461 464
subst 75 295 279 333 465
subst 75 279 83 293 466
subst 75 83 89 277 467
gen 468
gen 469
gen 470
gen 471
gen 472
gen 473
intro 474
s 1
* 45 476
* 5 476
* 17 478
= 477 479
imp 60 480
all 481
* 35 0
* 1 0
* 5 484
= 483 485
ind 60
* 45 0
= 488 1
= 0 1
* 5 0
* 17 0
= 492 46
= 1 491
mul0 1
law 495
refl 484
law 497
subst 494 484 0 496 498
refl 491
law 500
subst 493 0 484 499 501
= 1 492
mul0 5
law 504
subst 503 491 0 505 501
subst 490 491 485 502 506
mul0 35
law 508
subst 489 0 485 507 509
mp 486 487 510
* 72 6
= 512 1
+ 58 45
* 72 5
+ 515 72
= 516 1
+ 59 45
+ 294 72
= 519 1
+ 35 5
* 17 521
+ 45 17
* 67 523
= 524 323
* 17 6
= 1 526
mulS 5 1
law 528
refl 478
law 530
subst 527 478 521 529 531
refl 522
law 533
subst 525 521 478 532 534
= 1 524
+ 45 1
* 67 537
+ 294 323
= 538 539
* 71 8
+ 366 85
= 541 542
all 543
spec 50 17 131
spec 544 35 545
spec 540 5 546
subst 536 522 518 547 534
subst 520 522 479 535 548
+ 1 72
= 516 550
refl 514
law 552
subst 551 58 59 131 553
subst 517 518 479 549 554
mulS 45 1
law 556
subst 513 514 479 555 557
intro 558
gen 559
mp 482 511 560
gen 561
gen 562
mp 63 475 563
intro 564
+ 67 17
* 566 5
= 567 1
* 1 18
* 5 566
= 570 1
+ 242 40
+ 106 218
= 573 1
+ 46 40
+ 86 218
+ 86 1
= 576 577
spec 42 1 131
spec 41 5 579
refl 575
law 581
subst 578 40 35 580 582
+ 1 218
= 573 584
spec 41 17 579
refl 572
law 587
subst 585 242 46 586 588
subst 574 575 53 583 589
+ 67 1
* 5 591
+ 106 35
= 592 593
spec 50 1 131
spec 49 17 595
spec 594 5 596
subst 571 572 53 590 597
* 566 1
* 1 566
= 599 600
spec 42 18 131
spec 601 1 602
subst 568 569 53 598 603
gen 604
gen 605
gen 606
mp 57 565 607
intro 608
+ 5 476
* 17 610
* 17 476
+ 45 612
= 611 613
imp 48 614
all 615
+ 1 0
* 5 617
+ 35 491
= 618 619
ind 48
+ 5 0
* 17 622
= 623 1
= 45 1
+ 35 0
+ 45 0
= 627 537
refl 626
law 629
subst 628 0 491 506 630
= 1 627
add0 35
law 633
subst 632 626 35 634 630
subst 625 626 619 631 635
= 623 46
add0 1
law 638
refl 618
law 640
subst 637 617 1 639 641
subst 624 35 619 636 642
mp 620 621 643
+ 17 6
* 67 645
= 646 1
* 17 9
s 18
* 67 649
= 650 1
+ 44 17
* 67 18
+ 653 67
= 654 1
+ 47 17
+ 72 86
+ 657 67
= 658 1
+ 46 17
+ 45 660
+ 86 67
+ 72 662
+ 72 1
= 663 664
* 67 6
= 1 666
mulS 17 1
law 668
refl 612
law 670
subst 667 612 660 669 671
refl 661
law 673
subst 665 660 612 672 674
+ 657 1
+ 72 577
= 676 677
+ 127 5
+ 679 1
+ 127 8
= 680 681
all 682
spec 23 45 131
spec 683 46 684
spec 678 17 685
subst 659 661 613 675 686
+ 1 67
= 654 688
refl 652
law 690
subst 689 44 47 131 691
subst 655 656 613 687 692
mulS 17 8
law 694
subst 651 652 613 693 695
= 646 323
addS 5 1
law 698
refl 611
law 700
subst 697 610 9 699 701
subst 647 648 613 696 702
intro 703
gen 704
mp 616 644 705
gen 706
gen 707
mp 51 609 708
intro 709
* 476 5
= 478 711
imp 41 712
all 713
= 484 31
ind 41
= 491 1
* 0 5
= 1 718
spec 32 1 131
refl 31
law 721
subst 719 31 0 720 722
subst 717 0 31 723 496
mp 715 716 724
= 526 1
= 523 1
+ 40 5
* 6 17
= 1 729
spec 38 1 131
spec 37 5 731
refl 711
law 733
subst 730 711 728 732 734
+ 1 17
= 523 736
refl 521
law 738
subst 737 35 40 131 739
subst 727 728 711 735 740
subst 726 521 711 741 529
intro 742
gen 743
mp 714 725 744
gen 745
mp 43 710 746
intro 747
* 6 476
+ 478 476
= 749 750
imp 37 751
all 752
* 476 0
+ 484 0
= 754 755
ind 37
* 6 0
= 758 1
+ 491 0
= 1 760
add0 484
law 762
refl 755
law 764
subst 761 755 484 763 765
subst 490 484 755 766 499
mul0 476
law 768
subst 759 0 755 767 769
mp 756 757 770
s 17
* 772 6
= 773 1
+ 34 6
* 772 5
+ 776 772
= 777 1
+ 36 6
+ 45 5
+ 780 772
= 781 1
+ 36 5
s 783
+ 780 17
s 785
= 786 1
+ 521 1
s 788
+ 523 5
s 790
= 791 1
+ 521 476
+ 523 6
+ 1 6
= 794 795
refl 793
law 797
subst 796 521 478 532 798
= 1 794
addS 521 1
law 801
subst 800 793 789 802 798
subst 792 793 750 799 803
= 786 476
+ 780 1
+ 537 5
= 806 807
+ 72 5
+ 809 1
+ 664 5
= 810 811
all 812
spec 29 35 131
spec 813 1 814
spec 808 5 815
refl 784
law 817
subst 805 783 788 816 818
subst 787 789 750 804 819
addS 36 5
law 821
subst 782 784 750 820 822
+ 1 772
= 777 824
refl 775
law 826
subst 825 34 36 131 827
subst 778 779 750 823 828
mulS 6 1
law 830
subst 774 775 750 829 831
intro 832
gen 833
mp 753 771 834
gen 835
mp 39 748 836
intro 837
* 0 476
= 839 0
imp 32 840
all 841
* 0 0
= 843 0
ind 32
mul0 0
law 846
mp 844 845 847
* 0 6
= 849 1
+ 31 0
+ 718 0
= 852 1
add0 31
law 854
subst 853 31 0 131 855
mulS 0 1
law 857
subst 850 851 0 856 858
intro 859
gen 860
mp 842 848 861
mp 33 838 862
intro 863
+ 566 5
= 865 1
+ 67 18
= 867 1
+ 17 13
+ 67 5
+ 870 17
= 1 871
+ 870 1
+ 67 8
= 873 874
+ 71 5
+ 876 1
+ 71 8
= 877 878
all 879
spec 23 17 131
spec 880 1 881
spec 875 5 882
refl 26
law 884
subst 872 26 869 883 885
= 867 591
= 25 736
spec 15 5 131
spec 888 1 889
refl 20
law 891
subst 887 8 13 890 892
subst 868 869 26 886 893
+ 566 1
+ 67 25
= 895 896
spec 880 5 881
spec 897 1 898
subst 866 20 26 894 899
gen 900
gen 901
gen 902
mp 30 864 903
intro 904
+ 18 476
+ 17 610
= 906 907
imp 21 908
all 909
+ 8 0
+ 5 617
= 911 912
ind 21
+ 18 0
= 915 1
= 18 25
= 1 622
refl 617
law 919
subst 918 617 1 639 920
refl 8
law 922
subst 917 1 617 921 923
add0 8
law 925
subst 916 8 912 924 926
mp 913 914 927
+ 566 6
= 929 1
s 19
s 865
= 932 1
s 20
s 867
= 935 1
+ 17 9
+ 67 649
= 938 591
= 1 645
refl 610
law 941
subst 940 610 9 699 942
refl 937
law 944
subst 939 9 610 943 945
= 1 938
addS 17 8
law 948
subst 947 937 934 949 945
subst 936 937 907 946 950
= 932 476
refl 931
law 953
subst 952 19 20 131 954
subst 933 934 907 951 955
addS 18 1
law 957
subst 930 931 907 956 958
intro 959
gen 960
mp 910 928 961
gen 962
gen 963
mp 24 905 964
intro 965
+ 476 5
= 610 967
imp 14 968
all 969
= 617 2
ind 14
= 622 1
+ 0 5
= 1 974
spec 3 1 131
refl 2
law 977
subst 975 2 1 976 978
subst 973 1 2 979 639
mp 971 972 980
= 645 1
= 649 1
s 13
+ 6 17
= 1 985
spec 11 1 131
spec 10 5 987
refl 967
law 989
subst 986 967 984 988 990
= 649 476
refl 9
law 993
subst 992 8 13 131 994
subst 983 984 967 991 995
subst 982 9 967 996 699
intro 997
gen 998
mp 970 981 999
gen 1000
mp 16 966 1001
intro 1002
+ 6 476
s 610
= 1004 1005
imp 10 1006
all 1007
+ 476 0
s 617
= 1009 1010
ind 10
+ 6 0
= 1013 1
= 6 476
refl 476
law 1016
subst 1015 1 617 921 1017
add0 476
law 1019
subst 1014 476 1010 1018 1020
mp 1011 1012 1021
+ 772 6
= 1023 1
s 7
+ 772 5
s 1026
= 1027 1
s 9
s 649
= 1030 476
refl 1029
law 1032
subst 1031 9 610 943 1033
= 1027 476
refl 1025
law 1036
subst 1035 7 9 131 1037
subst 1028 1029 1005 1034 1038
addS 6 1
law 1040
subst 1024 1025 1005 1039 1041
intro 1042
gen 1043
mp 1008 1022 1044
gen 1045
mp 12 1003 1046
intro 1047
+ 0 476
= 1049 476
imp 3 1050
all 1051
+ 0 0
= 1053 0
ind 3
add0 0
law 1056
mp 1054 1055 1057
+ 0 6
= 1059 1
s 2
s 974
= 1062 476
refl 1061
law 1064
subst 1063 2 1 131 1065
addS 0 1
law 1067
subst 1060 1061 476 1066 1068
intro 1069
gen 1070
mp 1052 1058 1071
mp 4 1048 1072"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n4) + (n1 * n3)) * n5) + (n2 * (n3 * n4))) = ((n0 * (n4 * n5)) + (((n1 * n5) + (n2 * n4)) * n3))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n4) + (n1 * n3)) * n5) + (n2 * (n3 * n4))) = ((n0 * (n4 * n5)) + (((n1 * n5) + (n2 * n4)) * n3))))))))) :=
  exportedNegative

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
