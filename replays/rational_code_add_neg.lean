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
  peanis_table% "v n2
v n0
s 1
* 0 2
v n1
* 4 2
+ 3 5
z
s 7
* 6 8
* 2 2
* 7 10
+ 9 11
+ 5 3
* 13 8
+ 14 11
= 12 15
all 16
all 17
all 18"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
v n3
* 70 6
* 17 6
+ 71 72
* 73 39
* 6 6
* 0 75
+ 74 76
= 77 1
* 1 17
+ 5 17
+ 79 80
+ 52 81
s 1
* 5 83
* 17 83
+ 84 85
* 86 39
* 83 83
* 0 88
+ 87 89
+ 72 71
* 91 39
+ 92 76
= 1 93
= 93 1
+ 82 0
add0 82
law 97
+ 82 89
* 5 17
* 5 70
+ 17 70
+ 101 102
+ 100 103
+ 104 76
+ 104 1
= 105 106
= 76 1
* 1 1
+ 1 109
+ 1 110
+ 39 111
* 0 112
hyp
spec 37 112 114
= 76 36
= 75 1
+ 39 1
* 118 118
+ 39 5
* 120 120
= 121 1
+ 118 110
+ 120 1
+ 39 8
= 124 125
all 126
spec 23 39 114
spec 127 1 128
spec 126 110 129
* 39 118
* 1 118
+ 131 132
* 39 120
* 5 120
+ 134 135
= 136 1
+ 118 132
+ 120 135
= 139 124
= 135 1
+ 40 109
* 5 39
* 5 5
+ 143 144
+ 1 144
= 145 146
spec 41 1 114
refl 142
law 149
subst 147 40 1 148 150
* 5 118
+ 143 47
= 152 153
spec 62 1 114
spec 61 39 155
spec 154 1 156
subst 141 142 110 151 157
refl 138
law 159
subst 140 132 110 158 160
+ 1 135
= 136 162
= 134 1
* 39 39
+ 165 43
* 39 5
+ 165 167
= 168 1
+ 39 43
+ 39 167
= 171 118
spec 44 1 114
refl 170
law 174
subst 172 43 1 173 175
+ 1 167
= 168 177
spec 44 39 114
refl 166
law 180
subst 178 165 39 179 181
subst 169 170 118 176 182
= 131 166
* 39 8
+ 167 43
= 185 186
all 187
spec 62 39 114
spec 188 39 189
spec 184 1 190
subst 164 166 118 183 191
refl 133
law 193
subst 163 131 118 192 194
subst 137 138 123 161 195
* 120 1
+ 43 47
= 197 198
all 199
spec 68 39 114
spec 200 1 201
spec 199 118 202
subst 122 133 123 196 203
subst 122 123 112 130 204
* 118 83
* 120 6
= 207 197
= 6 1
+ 1 39
spec 15 1 114
spec 14 39 211
+ 5 39
= 1 213
= 213 1
+ 1 0
s 216
+ 5 0
s 218
= 219 83
add0 1
law 221
refl 217
law 223
subst 220 216 1 222 224
addS 1 0
law 226
subst 215 217 83 225 227
refl 210
law 229
subst 214 210 83 228 230
subst 209 210 118 212 231
refl 206
law 233
subst 208 83 118 232 234
* 1 6
= 75 236
refl 88
law 238
subst 237 83 118 232 239
subst 117 206 119 235 240
subst 117 119 112 205 241
refl 89
law 243
subst 116 88 112 242 244
subst 108 113 0 115 245
refl 99
law 247
subst 107 89 0 246 248
+ 1 76
= 93 250
= 92 1
* 82 39
* 104 39
= 254 1
* 52 39
* 81 39
+ 256 257
* 100 39
* 103 39
+ 259 260
= 261 1
+ 52 257
+ 100 260
+ 100 1
= 264 265
= 260 1
* 79 39
* 80 39
+ 268 269
* 101 39
* 102 39
+ 271 272
= 273 1
+ 79 269
+ 101 272
+ 101 1
= 276 277
= 272 1
* 17 39
+ 143 280
* 70 39
+ 280 282
= 283 1
+ 5 280
+ 17 282
= 286 25
spec 41 17 114
refl 285
law 289
subst 287 280 17 288 290
+ 1 282
= 283 292
spec 41 5 114
refl 281
law 295
subst 293 143 5 294 296
subst 284 285 80 291 297
* 102 1
* 70 1
+ 58 300
= 299 301
+ 70 5
* 303 1
+ 300 47
= 304 305
all 306
spec 68 5 114
spec 307 17 308
spec 302 39 309
subst 279 281 80 298 310
refl 275
law 312
subst 278 269 80 311 313
+ 1 272
= 273 315
spec 41 79 114
refl 270
law 318
subst 316 268 79 317 319
subst 274 275 81 314 320
* 103 1
* 101 1
+ 323 299
= 322 324
v n4
* 17 326
+ 327 5
* 328 1
* 327 1
+ 330 47
= 329 331
all 332
spec 68 79 114
spec 333 80 334
spec 325 39 335
subst 267 270 81 321 336
refl 263
law 338
subst 266 257 81 337 339
+ 1 260
= 261 341
spec 41 52 114
refl 258
law 344
subst 342 256 52 343 345
subst 262 263 82 340 346
* 104 1
* 100 1
+ 349 322
= 348 350
* 17 70
+ 352 5
* 353 1
* 352 1
+ 355 47
= 354 356
all 357
spec 68 52 114
spec 358 81 359
spec 351 39 360
subst 255 258 82 347 361
= 92 40
= 91 1
+ 52 5
+ 79 17
+ 365 366
+ 100 17
+ 101 70
+ 368 369
= 370 1
+ 5 366
+ 52 372
+ 17 369
+ 100 374
= 375 265
+ 17 277
+ 101 25
= 377 378
+ 70 8
+ 70 1
+ 5 381
= 380 382
all 383
spec 34 5 114
spec 384 79 385
spec 379 17 386
refl 373
law 388
subst 376 372 81 387 389
+ 368 1
+ 100 25
= 391 392
+ 353 1
+ 352 8
= 394 395
all 396
spec 23 52 114
spec 397 5 398
spec 393 366 399
subst 371 373 82 390 400
+ 365 85
+ 368 71
= 403 391
= 71 1
* 17 118
* 70 120
= 407 1
+ 17 79
+ 1 70
= 381 410
spec 15 17 114
spec 411 79 412
+ 280 58
* 70 5
+ 282 415
= 416 1
+ 17 58
+ 70 415
= 419 381
* 1 70
= 300 421
spec 54 17 114
spec 422 1 423
refl 418
law 425
subst 420 58 79 424 426
+ 1 415
= 416 428
refl 414
law 430
subst 429 280 17 288 431
subst 417 418 409 427 432
* 70 118
+ 282 300
= 434 435
* 326 8
* 326 5
* 326 1
+ 438 439
= 437 440
all 441
spec 62 17 114
spec 442 39 443
spec 436 1 444
subst 408 414 409 433 445
subst 408 409 366 413 446
= 71 300
refl 85
law 449
subst 448 83 118 232 450
subst 405 406 366 447 451
refl 402
law 453
subst 404 85 366 452 454
+ 1 71
= 91 456
= 72 1
* 17 120
= 459 1
+ 5 52
+ 1 17
= 25 462
spec 15 5 114
spec 463 52 464
+ 280 57
= 466 1
+ 5 47
+ 17 57
= 469 25
= 58 79
spec 54 5 114
spec 471 1 472
refl 468
law 474
subst 470 47 52 473 475
+ 1 57
= 466 477
refl 153
law 479
subst 478 143 5 294 480
subst 467 468 461 476 481
= 406 414
* 70 8
+ 415 300
= 484 485
all 486
spec 62 5 114
spec 487 39 488
spec 483 1 489
subst 460 153 461 482 490
subst 460 461 365 465 491
= 72 58
refl 84
law 494
subst 493 83 118 232 495
subst 458 152 365 492 496
refl 86
law 498
subst 457 84 365 497 499
subst 364 402 367 455 500
subst 364 367 82 401 501
refl 87
law 503
subst 363 86 82 502 504
subst 252 253 82 362 505
refl 90
law 507
subst 251 87 82 506 508
subst 95 99 96 249 509
subst 95 96 82 98 510
subst 94 90 82 511 508
= 77 250
+ 85 84
* 514 39
= 74 1
= 74 40
= 73 1
+ 366 365
+ 369 368
= 520 1
+ 52 80
+ 79 522
+ 101 265
+ 100 277
= 524 525
+ 327 8
+ 327 1
+ 5 528
= 527 529
all 530
spec 34 79 114
spec 531 52 532
spec 526 80 533
+ 17 365
+ 79 535
+ 70 368
+ 101 537
= 538 277
= 537 1
+ 52 18
+ 70 17
+ 100 542
= 543 265
spec 411 5 412
refl 541
law 546
subst 544 18 80 545 547
+ 70 265
+ 100 381
= 549 550
+ 326 8
+ 326 1
+ 5 553
= 552 554
all 555
spec 34 17 114
spec 556 52 557
spec 551 5 558
subst 540 541 522 548 559
refl 536
law 561
subst 539 535 522 560 562
+ 369 1
+ 101 381
= 564 565
+ 328 1
= 567 527
all 568
spec 23 79 114
spec 569 17 570
spec 566 365 571
subst 521 536 523 563 572
subst 521 523 82 534 573
+ 366 84
+ 369 72
= 576 564
refl 575
law 578
subst 577 84 365 497 579
+ 1 72
= 73 581
refl 514
law 583
subst 582 85 366 452 584
subst 518 575 519 580 585
subst 518 519 82 574 586
refl 515
law 588
subst 517 514 82 587 589
subst 516 253 82 362 590
+ 515 89
refl 592
law 593
subst 513 515 82 591 594
subst 78 99 96 249 595
subst 78 96 82 98 596
subst 78 82 90 512 597
gen 598
gen 599
gen 600
intro 601
* 542 5
= 603 1
* 1 18
* 5 542
= 606 1
+ 79 52
+ 101 100
= 609 1
+ 58 52
+ 415 100
+ 415 1
= 612 613
spec 54 1 114
spec 53 5 615
refl 611
law 617
subst 614 52 47 616 618
+ 1 100
= 609 620
spec 53 17 615
refl 608
law 623
subst 621 79 58 622 624
subst 610 611 65 619 625
* 5 381
+ 101 47
= 627 628
spec 61 17 155
spec 629 5 630
subst 607 608 65 626 631
* 542 1
* 1 542
= 633 634
spec 54 18 114
spec 635 1 636
subst 604 605 65 632 637
gen 638
gen 639
gen 640
mp 69 602 641
intro 642
+ 5 83
* 17 644
+ 57 85
= 645 646
imp 60 647
all 648
* 5 216
* 5 0
+ 47 651
= 650 652
ind 60
* 17 218
= 655 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 659 660
* 17 0
= 1 662
mul0 5
law 664
refl 651
law 666
subst 663 651 0 665 667
refl 658
law 669
subst 661 0 651 668 670
= 1 659
add0 47
law 673
subst 672 658 47 674 670
subst 657 658 652 671 675
= 655 58
refl 650
law 678
subst 677 216 1 222 679
subst 656 47 652 676 680
mp 653 654 681
+ 17 6
* 70 683
= 684 1
* 17 9
s 18
* 70 687
= 688 1
+ 56 17
* 70 18
+ 691 70
= 692 1
+ 59 17
* 70 17
+ 695 415
+ 696 70
= 697 1
+ 58 17
+ 57 699
+ 415 70
+ 695 701
+ 695 1
= 702 703
= 1 71
mulS 17 1
law 706
subst 705 85 699 707 450
refl 700
law 709
subst 704 699 85 708 710
+ 696 1
+ 695 613
= 712 713
* 326 70
+ 715 5
+ 716 1
+ 715 8
= 717 718
all 719
spec 23 57 114
spec 720 58 721
spec 714 17 722
subst 698 700 646 711 723
= 692 410
refl 690
law 726
subst 725 56 59 114 727
subst 693 694 646 724 728
mulS 17 8
law 730
subst 689 690 646 729 731
= 684 300
addS 5 1
law 734
refl 645
law 736
subst 733 644 9 735 737
subst 685 686 646 732 738
intro 739
gen 740
mp 649 682 741
gen 742
gen 743
mp 63 643 744
intro 745
* 83 5
= 84 747
imp 53 748
all 749
* 1 0
= 751 36
ind 53
= 651 1
* 0 5
= 1 755
spec 37 1 114
refl 36
law 758
subst 756 36 0 757 759
mul0 1
law 761
subst 754 0 36 760 762
mp 752 753 763
+ 47 5
+ 57 17
= 766 1
* 6 17
= 1 768
spec 50 1 114
spec 49 5 770
refl 747
law 772
subst 769 747 365 771 773
= 766 462
refl 765
law 776
subst 775 47 52 114 777
subst 767 365 747 774 778
mulS 5 1
law 780
subst 458 765 747 779 781
intro 782
gen 783
mp 750 764 784
gen 785
mp 55 746 786
intro 787
* 6 83
+ 84 83
= 789 790
imp 49 791
all 792
* 83 0
+ 751 0
= 794 795
ind 49
* 6 0
= 798 1
= 0 1
+ 651 0
= 1 801
add0 751
law 803
refl 795
law 805
subst 802 795 751 804 806
= 1 651
refl 751
law 809
subst 808 751 0 762 810
subst 800 751 795 807 811
mul0 83
law 813
subst 799 0 795 812 814
mp 796 797 815
s 17
* 817 6
= 818 1
+ 46 6
* 817 5
+ 821 817
= 822 1
+ 48 6
+ 57 5
+ 825 817
= 826 1
+ 48 5
s 828
+ 825 17
s 830
= 831 1
+ 765 1
s 833
+ 766 5
s 835
= 836 1
+ 765 83
+ 766 6
+ 1 6
= 839 840
= 1 72
subst 842 84 765 781 495
refl 838
law 844
subst 841 765 84 843 845
= 1 839
addS 765 1
law 848
subst 847 838 834 849 845
subst 837 838 790 846 850
= 831 83
+ 825 1
+ 660 5
= 853 854
+ 695 5
+ 856 1
+ 703 5
= 857 858
all 859
spec 29 47 114
spec 860 1 861
spec 855 5 862
refl 829
law 864
subst 852 828 833 863 865
subst 832 834 790 851 866
addS 48 5
law 868
subst 827 829 790 867 869
+ 1 817
= 822 871
refl 820
law 873
subst 872 46 48 114 874
subst 823 824 790 870 875
mulS 6 1
law 877
subst 819 820 790 876 878
intro 879
gen 880
mp 793 816 881
gen 882
mp 51 788 883
intro 884
* 39 83
= 886 83
imp 44 887
all 888
* 39 0
= 890 0
ind 44
mul0 39
law 893
mp 891 892 894
* 39 6
= 896 1
+ 43 39
+ 167 39
= 899 1
+ 43 0
s 901
+ 167 0
s 903
= 904 1
s 43
s 167
= 907 83
refl 906
law 909
subst 908 43 1 114 910
= 904 83
add0 43
law 913
refl 902
law 915
subst 912 901 43 914 916
subst 905 906 83 911 917
addS 43 0
law 919
subst 900 902 83 918 920
mulS 39 1
law 922
subst 897 898 83 921 923
intro 924
gen 925
mp 889 895 926
mp 45 885 927
intro 928
= 143 1
+ 751 1
+ 651 5
= 932 1
spec 3 1 114
= 932 13
refl 931
law 936
subst 935 751 0 762 937
subst 933 2 1 934 938
mulS 1 0
law 940
subst 930 931 1 939 941
gen 942
mp 42 929 943
intro 944
* 0 83
= 946 0
imp 37 947
all 948
* 0 0
= 950 0
ind 37
mul0 0
law 953
mp 951 952 954
* 0 6
= 956 1
+ 36 0
+ 755 0
= 959 1
add0 36
law 961
subst 960 36 0 114 962
mulS 0 1
law 964
subst 957 958 0 963 965
intro 966
gen 967
mp 949 955 968
mp 38 945 969
intro 970
+ 70 18
= 972 1
+ 542 5
= 974 1
+ 80 1
+ 102 1
+ 17 381
= 977 978
+ 303 1
= 980 380
all 981
spec 23 5 114
spec 982 17 983
spec 979 1 984
= 974 13
refl 19
law 987
subst 986 18 80 545 988
subst 975 976 31 985 989
= 1 974
+ 542 1
+ 70 25
= 992 993
+ 326 5
+ 995 1
= 996 552
all 997
spec 23 17 114
spec 998 5 999
spec 994 1 1000
subst 991 19 20 1001 988
subst 973 19 31 990 1002
gen 1003
gen 1004
gen 1005
mp 35 971 1006
intro 1007
+ 17 13
+ 303 17
= 1 1010
spec 998 1 999
spec 981 5 1012
refl 26
law 1014
subst 1011 26 1009 1013 1015
= 972 381
spec 463 1 464
refl 20
law 1019
subst 1017 8 13 1018 1020
subst 973 1009 26 1016 1021
subst 975 20 26 1022 1001
gen 1023
gen 1024
gen 1025
mp 30 1008 1026
intro 1027
+ 18 83
+ 17 644
= 1029 1030
imp 21 1031
all 1032
+ 8 0
+ 5 216
= 1034 1035
ind 21
+ 18 0
= 1038 1
= 18 25
= 1 218
refl 216
law 1042
subst 1041 216 1 222 1043
refl 8
law 1045
subst 1040 1 216 1044 1046
add0 8
law 1048
subst 1039 8 1035 1047 1049
mp 1036 1037 1050
+ 542 6
= 1052 1
s 19
s 974
= 1055 1
s 20
s 972
= 1058 1
+ 17 9
+ 70 687
= 1061 381
= 1 683
refl 644
law 1064
subst 1063 644 9 735 1065
refl 1060
law 1067
subst 1062 9 644 1066 1068
= 1 1061
addS 17 8
law 1071
subst 1070 1060 1057 1072 1068
subst 1059 1060 1030 1069 1073
= 1055 83
refl 1054
law 1076
subst 1075 19 20 114 1077
subst 1056 1057 1030 1074 1078
addS 18 1
law 1080
subst 1053 1054 1030 1079 1081
intro 1082
gen 1083
mp 1033 1051 1084
gen 1085
gen 1086
mp 24 1028 1087
intro 1088
+ 83 5
= 644 1090
imp 14 1091
all 1092
= 216 2
ind 14
= 218 1
+ 0 5
= 1 1097
refl 2
law 1099
subst 1098 2 1 934 1100
subst 1096 1 2 1101 222
mp 1094 1095 1102
= 683 1
= 687 1
s 13
+ 6 17
= 1 1107
spec 11 1 114
spec 10 5 1109
refl 1090
law 1111
subst 1108 1090 1106 1110 1112
= 687 83
refl 9
law 1115
subst 1114 8 13 114 1116
subst 1105 1106 1090 1113 1117
subst 1104 9 1090 1118 735
intro 1119
gen 1120
mp 1093 1103 1121
gen 1122
mp 16 1089 1123
intro 1124
+ 6 83
s 644
= 1126 1127
imp 10 1128
all 1129
+ 83 0
= 1131 217
ind 10
+ 6 0
= 1134 1
= 6 83
refl 83
law 1137
subst 1136 1 216 1044 1138
add0 83
law 1140
subst 1135 83 217 1139 1141
mp 1132 1133 1142
+ 817 6
= 1144 1
s 7
+ 817 5
s 1147
= 1148 1
s 9
s 687
= 1151 83
refl 1150
law 1153
subst 1152 9 644 1066 1154
= 1148 83
refl 1146
law 1157
subst 1156 7 9 114 1158
subst 1149 1150 1127 1155 1159
addS 6 1
law 1161
subst 1145 1146 1127 1160 1162
intro 1163
gen 1164
mp 1130 1143 1165
gen 1166
mp 12 1125 1167
intro 1168
+ 0 83
= 1170 83
imp 3 1171
all 1172
+ 0 0
= 1174 0
ind 3
add0 0
law 1177
mp 1175 1176 1178
+ 0 6
= 1180 1
s 2
s 1097
= 1183 83
refl 1182
law 1185
subst 1184 2 1 114 1186
addS 0 1
law 1188
subst 1181 1182 83 1187 1189
intro 1190
gen 1191
mp 1173 1179 1192
mp 4 1169 1193"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 * (Nat.succ n2)) + (n1 * (Nat.succ n2))) * (Nat.succ 0)) + (0 * ((Nat.succ n2) * (Nat.succ n2)))) = ((((n1 * (Nat.succ n2)) + (n0 * (Nat.succ n2))) * (Nat.succ 0)) + (0 * ((Nat.succ n2) * (Nat.succ n2)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 * (Nat.succ n2)) + (n1 * (Nat.succ n2))) * (Nat.succ 0)) + (0 * ((Nat.succ n2) * (Nat.succ n2)))) = ((((n1 * (Nat.succ n2)) + (n0 * (Nat.succ n2))) * (Nat.succ 0)) + (0 * ((Nat.succ n2) * (Nat.succ n2)))))))) :=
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
