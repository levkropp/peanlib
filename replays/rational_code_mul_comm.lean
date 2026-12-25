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
v n2
* 0 1
v n4
v n1
* 3 4
+ 2 5
v n0
s 7
v n3
s 9
* 8 10
* 6 11
* 4 0
* 1 3
+ 13 14
* 10 8
* 15 16
+ 12 17
* 3 1
* 0 4
+ 19 20
* 21 11
* 1 0
* 4 3
+ 23 24
* 25 16
+ 22 26
= 18 27
all 28
all 29
all 30
all 31
all 32
all 33"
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
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n6
v n3
* 76 77
v n5
* 79 17
+ 78 80
v n4
s 82
* 6 83
* 81 84
* 17 76
* 77 79
+ 86 87
* 83 6
* 88 89
+ 85 90
= 91 1
* 77 82
* 5 93
* 1 94
* 5 87
* 1 96
* 5 82
* 1 98
* 5 79
* 1 100
* 17 93
* 1 102
* 17 87
* 1 104
* 17 82
* 1 106
* 17 79
* 1 108
+ 106 108
+ 104 110
+ 102 111
+ 100 112
+ 98 113
+ 96 114
+ 94 115
+ 109 116
+ 107 117
+ 105 118
+ 103 119
+ 101 120
+ 99 121
+ 97 122
+ 95 123
* 82 17
* 79 5
+ 125 126
s 1
s 77
* 128 129
* 127 130
+ 108 98
* 129 128
* 132 133
+ 131 134
* 79 77
* 76 17
+ 136 137
* 138 84
* 77 76
+ 140 108
* 141 89
+ 139 142
= 1 143
= 143 1
+ 102 106
+ 100 146
+ 96 147
+ 107 148
+ 103 149
+ 101 150
+ 97 151
+ 104 108
+ 98 153
+ 94 154
+ 109 155
+ 105 156
+ 99 157
+ 95 158
+ 152 159
* 82 76
* 17 161
* 5 162
* 5 86
* 82 79
* 77 165
* 5 166
+ 166 87
+ 86 168
+ 162 169
+ 96 170
+ 167 171
+ 164 172
+ 163 173
* 17 165
* 5 175
* 5 108
* 77 161
* 5 178
* 5 140
+ 178 140
+ 108 181
+ 175 182
+ 180 183
+ 179 184
+ 177 185
+ 176 186
+ 174 187
= 188 1
+ 95 122
+ 97 190
+ 176 1
+ 163 192
+ 163 1
+ 176 194
= 193 195
v n7
* 79 197
* 77 198
* 17 199
+ 200 8
+ 200 1
+ 5 202
= 201 203
all 204
hyp
spec 34 97 206
spec 205 95 207
spec 196 122 208
+ 151 159
+ 97 210
+ 173 187
+ 163 212
= 213 194
= 212 1
+ 99 120
+ 95 216
+ 101 217
+ 87 140
+ 178 219
+ 166 220
+ 86 221
+ 108 222
+ 162 223
+ 175 224
+ 180 225
+ 96 226
+ 179 227
+ 167 228
+ 177 229
+ 176 230
+ 164 231
= 232 1
+ 101 216
+ 95 234
+ 164 230
+ 176 236
= 237 192
+ 177 1
+ 164 239
+ 164 1
+ 177 241
= 240 242
* 77 197
* 17 244
+ 245 8
+ 245 1
+ 5 247
= 246 248
all 249
spec 34 101 206
spec 250 99 251
spec 243 120 252
refl 235
law 254
subst 238 234 122 253 255
+ 164 192
+ 176 241
= 257 258
spec 250 95 251
spec 259 216 260
subst 233 235 190 256 261
+ 150 159
+ 101 263
+ 172 187
+ 164 265
= 266 241
= 265 1
+ 99 119
+ 95 269
+ 103 270
+ 177 228
+ 176 272
+ 167 273
= 274 1
+ 103 269
+ 95 276
+ 167 272
+ 176 278
= 279 192
+ 167 239
+ 167 1
+ 177 282
= 281 283
* 79 76
* 82 285
* 17 286
+ 287 8
+ 287 1
+ 5 289
= 288 290
all 291
spec 34 103 206
spec 292 99 293
spec 284 119 294
refl 277
law 296
subst 280 276 216 295 297
+ 167 192
+ 176 282
= 299 300
spec 292 95 293
spec 301 269 302
subst 275 277 217 298 303
+ 149 159
+ 103 305
+ 171 187
+ 167 307
= 308 282
= 307 1
+ 105 117
+ 99 311
+ 95 312
+ 107 313
+ 179 226
+ 177 315
+ 176 316
+ 96 317
= 318 1
+ 107 312
+ 95 320
+ 96 316
+ 176 322
= 323 192
= 322 1
+ 107 311
+ 99 326
+ 96 315
+ 177 328
= 329 239
+ 179 1
+ 96 331
+ 96 1
+ 179 333
= 332 334
+ 162 8
+ 162 1
+ 5 337
= 336 338
all 339
spec 34 107 206
spec 340 105 341
spec 335 117 342
refl 327
law 344
subst 330 326 119 343 345
+ 96 239
+ 177 333
= 347 348
spec 340 99 341
spec 349 311 350
subst 325 327 269 346 351
refl 321
law 353
subst 324 320 269 352 354
+ 96 192
+ 176 333
= 356 357
spec 340 95 341
spec 358 312 359
subst 319 321 270 355 360
+ 148 159
+ 107 362
+ 170 187
+ 96 364
= 365 333
= 364 1
+ 94 114
+ 109 368
+ 105 369
+ 99 370
+ 95 371
+ 96 372
+ 175 223
+ 180 374
+ 179 375
+ 177 376
+ 176 377
+ 162 378
= 379 1
+ 96 371
+ 95 381
+ 162 377
+ 176 383
= 384 192
= 383 1
+ 96 370
+ 99 387
+ 162 376
+ 177 389
= 390 239
= 389 1
+ 96 369
+ 105 393
+ 162 375
+ 179 395
= 396 331
= 395 1
+ 96 368
+ 109 399
+ 162 374
+ 180 401
+ 180 1
= 402 403
+ 175 1
+ 162 405
+ 175 337
= 406 407
+ 199 8
+ 199 1
+ 5 410
= 409 411
all 412
spec 34 96 206
spec 413 94 414
spec 408 114 415
refl 400
law 417
subst 404 399 116 416 418
+ 162 403
+ 180 337
= 420 421
spec 413 109 414
spec 422 368 423
subst 398 400 117 419 424
refl 394
law 426
subst 397 393 117 425 427
+ 162 331
+ 179 337
= 429 430
spec 413 105 414
spec 431 369 432
subst 392 394 311 428 433
refl 388
law 435
subst 391 387 311 434 436
+ 162 239
+ 177 337
= 438 439
spec 413 99 414
spec 440 370 441
subst 386 388 312 437 442
refl 382
law 444
subst 385 381 312 443 445
+ 162 192
+ 176 337
= 447 448
spec 413 95 414
spec 449 371 450
subst 380 382 313 446 451
+ 147 159
+ 96 453
+ 169 187
+ 162 455
= 456 337
= 455 1
+ 98 112
+ 94 459
+ 109 460
+ 105 461
+ 99 462
+ 95 463
+ 100 464
+ 108 221
+ 175 466
+ 180 467
+ 179 468
+ 177 469
+ 176 470
+ 86 471
= 472 1
+ 100 463
+ 95 474
+ 86 470
+ 176 476
= 477 192
= 476 1
+ 100 462
+ 99 480
+ 86 469
+ 177 482
= 483 239
= 482 1
+ 100 461
+ 105 486
+ 86 468
+ 179 488
= 489 331
= 488 1
+ 100 460
+ 109 492
+ 86 467
+ 180 494
= 495 403
= 494 1
+ 100 459
+ 94 498
+ 86 466
+ 175 500
= 501 405
+ 108 1
+ 86 503
+ 86 1
+ 108 505
= 504 506
+ 244 8
+ 244 1
+ 5 509
= 508 510
all 511
spec 34 100 206
spec 512 98 513
spec 507 112 514
refl 499
law 516
subst 502 498 114 515 517
+ 86 405
+ 175 505
= 519 520
spec 512 94 513
spec 521 459 522
subst 497 499 368 518 523
refl 493
law 525
subst 496 492 368 524 526
+ 86 403
+ 180 505
= 528 529
spec 512 109 513
spec 530 460 531
subst 491 493 369 527 532
refl 487
law 534
subst 490 486 369 533 535
+ 86 331
+ 179 505
= 537 538
spec 512 105 513
spec 539 461 540
subst 485 487 370 536 541
refl 481
law 543
subst 484 480 370 542 544
+ 86 239
+ 177 505
= 546 547
spec 512 99 513
spec 548 462 549
subst 479 481 371 545 550
refl 475
law 552
subst 478 474 371 551 553
+ 86 192
+ 176 505
= 555 556
spec 512 95 513
spec 557 463 558
subst 473 475 372 554 559
+ 146 159
+ 100 561
+ 168 187
+ 86 563
= 564 505
= 563 1
+ 98 111
+ 94 567
+ 109 568
+ 105 569
+ 99 570
+ 95 571
+ 102 572
+ 108 220
+ 175 574
+ 180 575
+ 179 576
+ 177 577
+ 176 578
+ 166 579
= 580 1
+ 102 571
+ 95 582
+ 166 578
+ 176 584
= 585 192
= 584 1
+ 102 570
+ 99 588
+ 166 577
+ 177 590
= 591 239
= 590 1
+ 102 569
+ 105 594
+ 166 576
+ 179 596
= 597 331
= 596 1
+ 102 568
+ 109 600
+ 166 575
+ 180 602
= 603 403
= 602 1
+ 102 567
+ 94 606
+ 166 574
+ 175 608
= 609 405
+ 166 503
+ 166 1
+ 108 612
= 611 613
+ 286 8
+ 286 1
+ 5 616
= 615 617
all 618
spec 34 102 206
spec 619 98 620
spec 614 111 621
refl 607
law 623
subst 610 606 459 622 624
+ 166 405
+ 175 612
= 626 627
spec 619 94 620
spec 628 567 629
subst 605 607 460 625 630
refl 601
law 632
subst 604 600 460 631 633
+ 166 403
+ 180 612
= 635 636
spec 619 109 620
spec 637 568 638
subst 599 601 461 634 639
refl 595
law 641
subst 598 594 461 640 642
+ 166 331
+ 179 612
= 644 645
spec 619 105 620
spec 646 569 647
subst 593 595 462 643 648
refl 589
law 650
subst 592 588 462 649 651
+ 166 239
+ 177 612
= 653 654
spec 619 99 620
spec 655 570 656
subst 587 589 463 652 657
refl 583
law 659
subst 586 582 463 658 660
+ 166 192
+ 176 612
= 662 663
spec 619 95 620
spec 664 571 665
subst 581 583 464 661 666
+ 106 159
+ 102 668
+ 87 187
+ 166 670
= 671 612
= 670 1
+ 106 158
+ 95 674
+ 87 186
+ 176 676
= 677 192
= 676 1
+ 106 157
+ 99 680
+ 87 185
+ 177 682
= 683 239
= 682 1
+ 106 156
+ 105 686
+ 87 184
+ 179 688
= 689 331
= 688 1
+ 106 155
+ 109 692
+ 87 183
+ 180 694
= 695 403
= 694 1
+ 106 154
+ 94 698
+ 87 182
+ 175 700
= 701 405
= 700 1
+ 106 153
+ 98 704
+ 87 181
+ 108 706
= 707 503
+ 178 1
+ 87 709
+ 87 1
+ 178 711
= 710 712
+ 161 8
+ 161 1
+ 5 715
= 714 716
all 717
spec 34 106 206
spec 718 104 719
spec 713 108 720
refl 705
law 722
subst 708 704 111 721 723
+ 87 503
+ 108 711
= 725 726
spec 718 98 719
spec 727 153 728
subst 703 705 567 724 729
refl 699
law 731
subst 702 698 567 730 732
+ 87 405
+ 175 711
= 734 735
spec 718 94 719
spec 736 154 737
subst 697 699 568 733 738
refl 693
law 740
subst 696 692 568 739 741
+ 87 403
+ 180 711
= 743 744
spec 718 109 719
spec 745 155 746
subst 691 693 569 742 747
refl 687
law 749
subst 690 686 569 748 750
+ 87 331
+ 179 711
= 752 753
spec 718 105 719
spec 754 156 755
subst 685 687 570 751 756
refl 681
law 758
subst 684 680 570 757 759
+ 87 239
+ 177 711
= 761 762
spec 718 99 719
spec 763 157 764
subst 679 681 571 760 765
refl 675
law 767
subst 678 674 571 766 768
+ 87 192
+ 176 711
= 770 771
spec 718 95 719
spec 772 158 773
subst 673 675 572 769 774
refl 669
law 776
subst 672 668 572 775 777
+ 168 1
+ 166 711
= 779 780
+ 286 5
+ 782 1
= 783 615
all 784
spec 23 102 206
spec 785 106 786
spec 781 159 787
subst 566 669 573 778 788
subst 566 573 464 667 789
refl 562
law 791
subst 565 561 464 790 792
+ 169 1
+ 86 779
= 794 795
+ 244 5
+ 797 1
= 798 508
all 799
spec 23 100 206
spec 800 146 801
spec 796 159 802
subst 458 562 465 793 803
subst 458 465 372 560 804
refl 454
law 806
subst 457 453 372 805 807
+ 170 1
+ 162 794
= 809 810
+ 199 5
+ 812 1
= 813 409
all 814
spec 23 96 206
spec 815 147 816
spec 811 159 817
subst 367 454 373 808 818
subst 367 373 313 452 819
refl 363
law 821
subst 366 362 313 820 822
+ 171 1
+ 96 809
= 824 825
+ 162 5
+ 827 1
= 828 336
all 829
spec 23 107 206
spec 830 148 831
spec 826 159 832
subst 310 363 314 823 833
subst 310 314 270 361 834
refl 306
law 836
subst 309 305 270 835 837
+ 172 1
+ 167 824
= 839 840
+ 287 5
+ 842 1
= 843 288
all 844
spec 23 103 206
spec 845 149 846
spec 841 159 847
subst 268 306 271 838 848
subst 268 271 217 304 849
refl 264
law 851
subst 267 263 217 850 852
+ 173 1
+ 164 839
= 854 855
+ 245 5
+ 857 1
= 858 246
all 859
spec 23 101 206
spec 860 150 861
spec 856 159 862
subst 215 264 218 853 863
subst 215 218 190 262 864
refl 211
law 866
subst 214 210 190 865 867
+ 174 1
+ 163 854
= 869 870
+ 200 5
+ 872 1
= 873 201
all 874
spec 23 97 206
spec 875 151 876
spec 871 159 877
subst 189 211 191 868 878
subst 189 191 124 209 879
+ 152 134
+ 174 142
= 882 869
= 142 1
+ 98 108
* 1 77
+ 886 77
+ 1 887
+ 39 888
* 885 889
+ 108 140
+ 98 82
+ 5 892
+ 39 893
* 891 894
= 895 1
+ 94 98
+ 99 897
+ 95 898
+ 109 153
+ 105 900
+ 899 901
+ 175 108
+ 177 903
+ 176 904
+ 180 181
+ 179 906
+ 905 907
= 908 1
+ 898 901
+ 95 910
+ 904 907
+ 176 912
= 913 192
= 912 1
+ 897 901
+ 99 916
+ 903 907
+ 177 918
= 919 239
= 918 1
+ 109 154
+ 105 922
+ 94 923
+ 180 182
+ 179 925
+ 175 926
= 927 1
+ 94 922
+ 105 929
+ 175 925
+ 179 931
= 932 331
+ 175 403
+ 180 405
= 934 935
* 77 285
+ 937 8
+ 937 1
+ 5 939
= 938 940
all 941
spec 34 94 206
spec 942 109 943
spec 936 154 944
refl 930
law 946
subst 933 929 156 945 947
+ 175 331
+ 179 405
= 949 950
spec 942 105 943
spec 951 922 952
subst 928 930 157 948 953
+ 98 901
+ 94 955
+ 108 907
+ 175 957
= 958 405
= 957 1
+ 98 900
+ 105 961
+ 108 906
+ 179 963
= 964 331
+ 108 403
+ 180 503
= 966 967
+ 140 8
+ 140 1
+ 5 970
= 969 971
all 972
spec 34 98 206
spec 973 109 974
spec 968 153 975
refl 962
law 977
subst 965 961 922 976 978
+ 108 331
+ 179 503
= 980 981
spec 973 105 974
spec 982 900 983
subst 960 962 923 979 984
refl 956
law 986
subst 959 955 923 985 987
+ 903 1
+ 175 503
= 989 990
+ 937 5
+ 992 1
= 993 938
all 994
spec 23 94 206
spec 995 98 996
spec 991 901 997
subst 921 956 924 988 998
subst 921 924 157 954 999
refl 917
law 1001
subst 920 916 157 1000 1002
+ 904 1
+ 177 989
= 1004 1005
* 17 140
+ 1007 5
+ 1008 1
+ 1007 8
= 1009 1010
all 1011
spec 23 99 206
spec 1012 897 1013
spec 1006 901 1014
subst 915 917 158 1003 1015
refl 911
law 1017
subst 914 910 158 1016 1018
+ 905 1
+ 176 1004
= 1020 1021
* 17 937
+ 1023 5
+ 1024 1
+ 1023 8
= 1025 1026
all 1027
spec 23 95 206
spec 1028 898 1029
spec 1022 901 1030
subst 909 911 159 1019 1031
* 98 889
* 108 889
+ 1033 1034
* 108 894
* 140 894
+ 1036 1037
= 1038 1
+ 899 1034
+ 905 1037
= 1041 1020
= 1037 1
+ 109 104
+ 105 1044
+ 108 1045
+ 180 178
+ 179 1047
+ 140 1048
= 1049 1
+ 108 1044
+ 105 1051
+ 140 1047
+ 179 1053
= 1054 331
= 1053 1
+ 108 104
+ 109 1057
+ 140 178
+ 180 1059
= 1060 403
+ 1 140
= 970 1062
spec 15 108 206
spec 1063 104 1064
refl 1058
law 1066
subst 1061 1057 153 1065 1067
+ 140 403
+ 180 970
= 1069 1070
* 82 197
+ 1072 8
+ 1072 1
+ 5 1074
= 1073 1075
all 1076
spec 34 108 206
spec 1077 109 1078
spec 1071 104 1079
subst 1056 1058 900 1068 1080
refl 1052
law 1082
subst 1055 1051 900 1081 1083
+ 140 331
+ 179 970
= 1085 1086
spec 1077 105 1078
spec 1087 1044 1088
subst 1050 1052 901 1084 1089
* 108 39
* 108 888
+ 1091 1092
* 140 39
* 140 893
+ 1094 1095
= 1096 1
+ 108 1092
+ 140 1095
= 1099 970
= 1095 1
+ 105 104
+ 109 1102
+ 180 331
+ 179 403
= 1104 1105
* 17 1072
+ 1107 8
+ 1107 1
+ 5 1109
= 1108 1110
all 1111
spec 34 109 206
spec 1112 105 1113
spec 1106 104 1114
* 108 1
* 108 887
+ 1116 1117
* 140 5
* 140 892
+ 1119 1120
= 1121 1
+ 109 1117
+ 180 1120
= 1124 403
= 1120 1
* 108 886
* 108 77
+ 1127 1128
* 140 98
* 140 82
+ 1130 1131
= 1132 1
+ 105 1128
+ 179 1131
= 1135 331
= 1131 1
* 17 136
* 76 82
* 77 1139
* 77 1
= 1140 1141
* 76 1
* 1 76
= 1143 1144
spec 54 79 206
spec 1145 77 1146
refl 1138
law 1148
subst 1142 136 87 1147 1149
* 140 1
* 77 1143
= 1151 1152
* 82 5
* 1154 1
* 82 47
= 1155 1156
all 1157
spec 74 17 206
spec 1158 79 1159
spec 1153 77 1160
subst 1137 1138 104 1150 1161
refl 1134
law 1163
subst 1136 1128 104 1162 1164
+ 1 1131
= 1132 1166
= 1130 1
* 1 87
* 17 1169
* 5 161
* 77 1171
= 1172 1
* 1 17
* 1174 87
* 5 77
* 1176 1
* 5 1141
= 1177 1178
spec 74 1 206
spec 73 17 1180
spec 1179 87 1181
* 58 87
* 77 5
* 1184 161
* 1 161
= 1185 1186
= 1141 886
spec 54 17 206
spec 1188 1 1189
refl 1183
law 1191
subst 1187 58 1174 1190 1192
= 1 1185
* 1184 1
* 77 47
= 1195 1196
spec 1158 1 1159
spec 1197 87 1198
subst 1194 1183 1170 1199 1192
subst 1173 1183 1175 1193 1200
subst 1173 1175 105 1182 1201
* 79 886
* 17 1203
* 76 98
* 77 1205
= 1206 1141
= 1205 1
* 1 136
* 5 1139
= 1210 47
refl 1209
law 1212
subst 1211 136 87 1147 1213
* 1 79
* 1215 77
* 5 76
* 1217 1
* 5 1143
= 1218 1219
spec 73 79 1180
spec 1220 77 1221
* 79 1
* 1223 77
* 76 5
* 1225 82
* 1 82
= 1226 1227
spec 1145 1 1146
refl 1224
law 1230
subst 1228 1223 1215 1229 1231
= 1 1226
* 1225 1
* 76 47
= 1234 1235
* 197 5
* 1237 1
* 197 47
= 1238 1239
all 1240
spec 74 79 206
spec 1241 1 1242
spec 1236 77 1243
subst 1233 1224 1203 1244 1231
subst 1208 1224 1216 1232 1245
subst 1208 1216 1209 1222 1246
subst 1208 1209 1169 1214 1247
refl 1204
law 1249
subst 1207 1203 1169 1248 1250
spec 1153 886 1160
subst 1168 1204 1170 1251 1252
subst 1168 1170 105 1202 1253
refl 1129
law 1255
subst 1167 1127 105 1254 1256
subst 1133 1134 1102 1165 1257
+ 98 1
* 140 1259
+ 1130 1151
= 1260 1261
* 1072 8
* 1072 5
* 1072 1
+ 1264 1265
= 1263 1266
all 1267
spec 62 108 206
spec 1268 886 1269
spec 1262 77 1270
subst 1126 1129 1102 1258 1271
refl 1123
law 1273
subst 1125 1117 1102 1272 1274
+ 1 1120
= 1121 1276
= 1119 1
* 17 1215
* 77 1217
= 1280 1
* 1174 79
spec 1179 79 1181
* 58 79
* 1184 76
= 1285 1144
refl 1284
law 1287
subst 1286 58 1174 1190 1288
= 1 1285
spec 1197 79 1198
subst 1290 1284 1279 1291 1288
subst 1281 1284 1282 1289 1292
subst 1281 1282 109 1283 1293
* 17 1223
* 77 1225
= 1296 1141
refl 1295
law 1298
subst 1297 1223 1215 1229 1299
spec 1153 1 1160
subst 1278 1295 1279 1300 1301
subst 1278 1279 109 1294 1302
refl 1118
law 1304
subst 1277 1116 109 1303 1305
subst 1122 1123 1103 1275 1306
* 140 8
+ 1119 1151
= 1308 1309
spec 1268 1 1269
spec 1310 887 1311
subst 1101 1118 1103 1307 1312
subst 1101 1103 1045 1115 1313
refl 1098
law 1315
subst 1100 1092 1045 1314 1316
+ 1 1095
= 1096 1318
spec 41 108 206
refl 1093
law 1321
subst 1319 1091 108 1320 1322
subst 1097 1098 1046 1317 1323
+ 39 1
* 140 1325
+ 1094 1151
= 1326 1327
spec 1268 39 1269
spec 1328 888 1329
subst 1043 1093 1046 1324 1330
subst 1043 1046 901 1090 1331
refl 1040
law 1333
subst 1042 1034 901 1332 1334
+ 1 1037
= 1038 1336
= 1036 1
+ 99 94
+ 95 1339
+ 98 1340
+ 177 175
+ 176 1342
+ 108 1343
= 1344 1
+ 98 1339
+ 95 1346
+ 108 1342
+ 176 1348
= 1349 192
= 1348 1
+ 98 94
+ 99 1352
+ 108 175
+ 177 1354
= 1355 239
+ 1 108
= 503 1357
spec 15 98 206
spec 1358 94 1359
refl 1353
law 1361
subst 1356 1352 897 1360 1362
+ 108 239
+ 177 503
= 1364 1365
spec 973 99 974
spec 1366 94 1367
subst 1351 1353 898 1363 1368
refl 1347
law 1370
subst 1350 1346 898 1369 1371
+ 108 192
+ 176 503
= 1373 1374
spec 973 95 974
spec 1375 1339 1376
subst 1345 1347 899 1372 1377
* 98 39
* 98 888
+ 1379 1380
* 108 893
+ 1091 1382
= 1383 1
+ 98 1380
+ 108 1382
= 1386 503
= 1382 1
+ 95 94
+ 99 1389
+ 177 192
+ 176 239
= 1391 1392
+ 1007 1
+ 5 1394
= 1010 1395
all 1396
spec 34 99 206
spec 1397 95 1398
spec 1393 94 1399
* 98 1
* 98 887
+ 1401 1402
* 108 5
* 108 892
+ 1404 1405
= 1406 1
+ 99 1402
+ 177 1405
= 1409 239
= 1405 1
* 98 886
* 98 77
+ 1412 1413
* 108 98
* 108 82
+ 1415 1416
= 1417 1
+ 95 1413
+ 176 1416
= 1420 192
= 1416 1
* 82 77
* 5 1423
* 79 82
* 17 1425
= 1426 58
= 1223 1215
spec 54 82 206
spec 1428 77 1429
refl 1424
law 1431
subst 1427 1423 93 1430 1432
= 1116 1295
all 1197
spec 74 5 206
spec 1435 82 1436
spec 1434 77 1437
subst 1422 1424 94 1433 1438
refl 1419
law 1440
subst 1421 1413 94 1439 1441
+ 1 1416
= 1417 1443
= 1415 1
* 1 93
* 5 1446
* 5 165
* 17 1448
= 1449 1
* 52 93
* 5 17
* 1452 1
* 5 58
= 1453 1454
spec 73 5 1180
spec 1455 93 1456
* 47 93
* 57 165
* 1 165
= 1459 1460
= 58 1174
spec 54 5 206
spec 1462 1 1463
refl 1458
law 1465
subst 1461 47 52 1464 1466
= 1 1459
spec 1435 1 1436
spec 72 93 1469
subst 1468 1458 1447 1470 1466
subst 1450 1458 1451 1467 1471
subst 1450 1451 95 1457 1472
* 82 886
* 5 1474
* 79 98
* 17 1476
= 1477 58
= 1476 1
* 1 1423
* 5 1425
= 1481 47
refl 1480
law 1483
subst 1482 1423 93 1430 1484
* 1227 77
* 100 1
* 5 1223
= 1487 1488
spec 73 82 1180
spec 1489 77 1490
* 82 1
* 1492 77
* 126 82
= 1494 1227
spec 1428 1 1429
refl 1493
law 1497
subst 1495 1492 1227 1496 1498
= 1 1494
* 126 1
* 79 47
= 1501 1502
all 1236
spec 74 82 206
spec 1504 1 1505
spec 1503 77 1506
subst 1500 1493 1474 1507 1498
subst 1479 1493 1486 1499 1508
subst 1479 1486 1480 1491 1509
subst 1479 1480 1446 1485 1510
refl 1475
law 1512
subst 1478 1474 1446 1511 1513
spec 1434 886 1437
subst 1445 1475 1447 1514 1515
subst 1445 1447 95 1473 1516
refl 1414
law 1518
subst 1444 1412 95 1517 1519
subst 1418 1419 1389 1442 1520
* 108 1259
+ 1415 1116
= 1522 1523
all 1310
spec 62 98 206
spec 1525 886 1526
spec 1524 77 1527
subst 1411 1414 1389 1521 1528
refl 1408
law 1530
subst 1410 1402 1389 1529 1531
+ 1 1405
= 1406 1533
= 1404 1
* 5 1227
* 17 100
= 1537 1
* 52 82
spec 1455 82 1456
* 47 82
* 57 79
= 1542 1215
refl 1541
law 1544
subst 1543 47 52 1464 1545
= 1 1542
spec 72 82 1469
subst 1547 1541 1536 1548 1545
subst 1538 1541 1539 1546 1549
subst 1538 1539 99 1540 1550
* 5 1492
* 17 126
= 1553 58
refl 1552
law 1555
subst 1554 1492 1227 1496 1556
spec 1434 1 1437
subst 1535 1552 1536 1557 1558
subst 1535 1536 99 1551 1559
refl 1403
law 1561
subst 1534 1401 99 1560 1562
subst 1407 1408 1390 1532 1563
* 108 8
+ 1404 1116
= 1565 1566
spec 1525 1 1526
spec 1567 887 1568
subst 1388 1403 1390 1564 1569
subst 1388 1390 1340 1400 1570
refl 1385
law 1572
subst 1387 1380 1340 1571 1573
+ 1 1382
= 1383 1575
spec 41 98 206
refl 1381
law 1578
subst 1576 1379 98 1577 1579
subst 1384 1385 1341 1574 1580
* 108 1325
+ 1091 1116
= 1582 1583
spec 1525 39 1526
spec 1584 888 1585
subst 1338 1381 1341 1581 1586
subst 1338 1341 899 1378 1587
refl 1035
law 1589
subst 1337 1033 899 1588 1590
subst 1039 1040 902 1335 1591
* 891 1
+ 1116 1151
= 1593 1594
+ 140 5
* 1596 1
+ 1151 47
= 1597 1598
all 1599
spec 68 98 206
spec 1600 108 1601
spec 1595 889 1602
subst 896 1035 902 1592 1603
subst 896 902 159 1032 1604
* 885 133
* 891 89
= 1607 1593
= 89 1
+ 39 77
* 1610 1325
+ 39 82
+ 39 5
* 1612 1613
= 1614 1
+ 1325 887
+ 1613 1
+ 39 8
= 1617 1618
all 1619
spec 23 39 206
spec 1620 1 1621
spec 1619 887 1622
* 39 1325
* 77 1325
+ 1624 1625
* 39 1613
* 82 1613
+ 1627 1628
= 1629 1
+ 1325 1625
+ 1613 1628
= 1632 1617
= 1628 1
+ 77 886
+ 82 1
+ 1 82
= 1636 1637
spec 15 77 206
spec 1638 886 1639
* 77 39
+ 1641 1141
* 82 39
+ 1643 1154
= 1644 1
+ 77 1141
+ 82 1154
= 1647 1636
= 1492 1227
spec 54 77 206
spec 1649 1 1650
refl 1646
law 1652
subst 1648 1141 886 1651 1653
+ 1 1154
= 1644 1655
spec 41 77 206
refl 1642
law 1658
subst 1656 1641 77 1657 1659
subst 1645 1646 1635 1654 1660
* 82 1325
+ 1643 1492
= 1662 1663
* 79 8
+ 126 1223
= 1665 1666
all 1667
spec 62 77 206
spec 1668 39 1669
spec 1664 1 1670
subst 1634 1642 1635 1661 1671
subst 1634 1635 887 1640 1672
refl 1631
law 1674
subst 1633 1625 887 1673 1675
+ 1 1628
= 1629 1677
= 1627 1
* 39 39
+ 1680 43
* 39 5
+ 1680 1682
= 1683 1
+ 39 43
+ 39 1682
= 1686 1325
spec 44 1 206
refl 1685
law 1689
subst 1687 43 1 1688 1690
+ 1 1682
= 1683 1692
spec 44 39 206
refl 1681
law 1695
subst 1693 1680 39 1694 1696
subst 1684 1685 1325 1691 1697
= 1624 1681
* 39 8
+ 1682 43
= 1700 1701
all 1702
spec 62 39 206
spec 1703 39 1704
spec 1699 1 1705
subst 1679 1681 1325 1698 1706
refl 1626
law 1708
subst 1678 1624 1325 1707 1709
subst 1630 1631 1616 1676 1710
* 1612 1
+ 43 1492
= 1712 1713
* 1613 1
+ 43 47
= 1715 1716
all 1717
spec 68 39 206
spec 1718 77 1719
spec 1714 1325 1720
subst 1615 1626 1616 1711 1721
subst 1615 1616 889 1623 1722
* 1610 128
* 1612 6
= 1725 1712
= 6 1
+ 1 39
spec 15 1 206
spec 14 39 1729
+ 5 39
= 1 1731
= 1731 1
+ 1 0
s 1734
+ 5 0
s 1736
= 1737 128
add0 1
law 1739
refl 1735
law 1741
subst 1738 1734 1 1740 1742
addS 1 0
law 1744
subst 1733 1735 128 1743 1745
refl 1728
law 1747
subst 1732 1728 128 1746 1748
subst 1727 1728 1325 1730 1749
refl 1724
law 1751
subst 1726 128 1325 1750 1752
* 1 6
= 89 1754
= 83 1
+ 77 39
spec 1638 39 1639
+ 82 39
= 1 1759
= 1759 1
+ 77 0
s 1762
+ 82 0
s 1764
= 1765 128
add0 77
law 1767
refl 1763
law 1769
subst 1766 1762 77 1768 1770
addS 77 0
law 1772
subst 1761 1763 129 1771 1773
refl 1757
law 1775
subst 1760 1757 129 1774 1776
subst 1756 1757 1610 1758 1777
refl 133
law 1779
subst 1755 129 1610 1778 1780
subst 1609 1724 1611 1753 1781
subst 1609 1611 889 1723 1782
refl 1606
law 1784
subst 1608 133 889 1783 1785
* 1 89
= 142 1787
spec 1063 98 1064
refl 134
law 1790
subst 1788 132 885 1789 1791
subst 884 1606 890 1786 1792
subst 884 890 159 1605 1793
refl 881
law 1795
subst 883 134 159 1794 1796
+ 1 142
= 143 1798
= 139 1
+ 100 106
* 1801 889
* 88 894
= 1803 1
+ 96 100
+ 101 1805
+ 97 1806
+ 107 146
+ 103 1808
+ 1807 1809
+ 162 86
+ 164 1811
+ 163 1812
+ 96 168
+ 167 1814
+ 1813 1815
= 1816 1
+ 1806 1809
+ 97 1818
+ 1812 1815
+ 163 1820
= 1821 194
= 1820 1
+ 1805 1809
+ 101 1824
+ 1811 1815
+ 164 1826
= 1827 241
= 1826 1
+ 107 147
+ 103 1830
+ 96 1831
+ 96 169
+ 167 1833
+ 162 1834
= 1835 1
+ 96 1830
+ 103 1837
+ 162 1833
+ 167 1839
= 1840 282
+ 162 333
+ 96 337
= 1842 1843
spec 413 107 414
spec 1844 147 1845
refl 1838
law 1847
subst 1841 1837 149 1846 1848
+ 162 282
+ 167 337
= 1850 1851
spec 413 103 414
spec 1852 1830 1853
subst 1836 1838 150 1849 1854
+ 100 1809
+ 96 1856
+ 86 1815
+ 162 1858
= 1859 337
= 1858 1
+ 100 1808
+ 103 1862
+ 86 1814
+ 167 1864
= 1865 282
+ 86 333
+ 96 505
= 1867 1868
spec 512 107 513
spec 1869 146 1870
refl 1863
law 1872
subst 1866 1862 1830 1871 1873
+ 86 282
+ 167 505
= 1875 1876
spec 512 103 513
spec 1877 1808 1878
subst 1861 1863 1831 1874 1879
refl 1857
law 1881
subst 1860 1856 1831 1880 1882
+ 1811 1
+ 162 505
= 1884 1885
spec 815 100 816
spec 1886 1809 1887
subst 1829 1857 1832 1883 1888
subst 1829 1832 150 1855 1889
refl 1825
law 1891
subst 1828 1824 150 1890 1892
+ 1812 1
+ 164 1884
= 1894 1895
spec 860 1805 861
spec 1896 1809 1897
subst 1823 1825 151 1893 1898
refl 1819
law 1900
subst 1822 1818 151 1899 1901
+ 1813 1
+ 163 1894
= 1903 1904
spec 875 1806 876
spec 1905 1809 1906
subst 1817 1819 152 1902 1907
* 100 889
* 106 889
+ 1909 1910
* 86 894
* 87 894
+ 1912 1913
= 1914 1
+ 1807 1910
+ 1813 1913
= 1917 1903
= 1913 1
+ 107 102
+ 103 1920
+ 106 1921
+ 96 166
+ 167 1923
+ 87 1924
= 1925 1
+ 106 1920
+ 103 1927
+ 87 1923
+ 167 1929
= 1930 282
= 1929 1
+ 106 102
+ 107 1933
+ 87 166
+ 96 1935
= 1936 333
+ 1 87
= 711 1938
spec 15 106 206
spec 1939 102 1940
refl 1934
law 1942
subst 1937 1933 146 1941 1943
+ 87 333
+ 96 711
= 1945 1946
spec 718 107 719
spec 1947 102 1948
subst 1932 1934 1808 1944 1949
refl 1928
law 1951
subst 1931 1927 1808 1950 1952
+ 87 282
+ 167 711
= 1954 1955
spec 718 103 719
spec 1956 1920 1957
subst 1926 1928 1809 1953 1958
* 106 39
* 106 888
+ 1960 1961
* 87 39
* 87 893
+ 1963 1964
= 1965 1
+ 106 1961
+ 87 1964
= 1968 711
= 1964 1
+ 103 102
+ 107 1971
+ 96 282
+ 167 333
= 1973 1974
spec 340 103 341
spec 1975 102 1976
* 106 1
* 106 887
+ 1978 1979
* 87 5
* 87 892
+ 1981 1982
= 1983 1
+ 107 1979
+ 96 1982
= 1986 333
= 1982 1
* 106 886
* 106 77
+ 1989 1990
* 87 98
* 87 82
+ 1992 1993
= 1994 1
+ 103 1990
+ 167 1993
= 1997 282
= 1993 1
* 17 1423
* 77 1425
= 2001 1141
refl 2000
law 2003
subst 2002 1423 93 1430 2004
* 87 1
* 77 1223
= 2006 2007
spec 1158 82 1159
spec 2008 77 2009
subst 1999 2000 102 2005 2010
refl 1996
law 2012
subst 1998 1990 102 2011 2013
+ 1 1993
= 1994 2015
= 1992 1
* 17 1446
* 77 1448
= 2019 1
* 1174 93
spec 1179 93 1181
* 58 93
* 1184 165
= 2024 1460
refl 2023
law 2026
subst 2025 58 1174 1190 2027
= 1 2024
spec 1197 93 1198
subst 2029 2023 2018 2030 2027
subst 2020 2023 2021 2028 2031
subst 2020 2021 103 2022 2032
* 17 1474
* 77 1476
= 2035 1141
refl 2034
law 2037
subst 2036 1474 1446 1511 2038
spec 2008 886 2009
subst 2017 2034 2018 2039 2040
subst 2017 2018 103 2033 2041
refl 1991
law 2043
subst 2016 1989 103 2042 2044
subst 1995 1996 1971 2014 2045
* 87 1259
+ 1992 2006
= 2047 2048
* 161 8
* 161 5
* 161 1
+ 2051 2052
= 2050 2053
all 2054
spec 62 106 206
spec 2055 886 2056
spec 2049 77 2057
subst 1988 1991 1971 2046 2058
refl 1985
law 2060
subst 1987 1979 1971 2059 2061
+ 1 1982
= 1983 2063
= 1981 1
* 17 1227
* 77 100
= 2067 1
* 1174 82
spec 1179 82 1181
* 58 82
* 1184 79
= 2072 1215
refl 2071
law 2074
subst 2073 58 1174 1190 2075
= 1 2072
spec 1197 82 1198
subst 2077 2071 2066 2078 2075
subst 2068 2071 2069 2076 2079
subst 2068 2069 107 2070 2080
* 17 1492
* 77 126
= 2083 1141
refl 2082
law 2085
subst 2084 1492 1227 1496 2086
spec 2008 1 2009
subst 2065 2082 2066 2087 2088
subst 2065 2066 107 2081 2089
refl 1980
law 2091
subst 2064 1978 107 2090 2092
subst 1984 1985 1972 2062 2093
* 87 8
+ 1981 2006
= 2095 2096
spec 2055 1 2056
spec 2097 887 2098
subst 1970 1980 1972 2094 2099
subst 1970 1972 1921 1977 2100
refl 1967
law 2102
subst 1969 1961 1921 2101 2103
+ 1 1964
= 1965 2105
spec 41 106 206
refl 1962
law 2108
subst 2106 1960 106 2107 2109
subst 1966 1967 1922 2104 2110
* 87 1325
+ 1963 2006
= 2112 2113
spec 2055 39 2056
spec 2114 888 2115
subst 1919 1962 1922 2111 2116
subst 1919 1922 1809 1959 2117
refl 1916
law 2119
subst 1918 1910 1809 2118 2120
+ 1 1913
= 1914 2122
= 1912 1
+ 101 96
+ 97 2125
+ 100 2126
+ 164 162
+ 163 2128
+ 86 2129
= 2130 1
+ 100 2125
+ 97 2132
+ 86 2128
+ 163 2134
= 2135 194
= 2134 1
+ 100 96
+ 101 2138
+ 86 162
+ 164 2140
= 2141 241
+ 1 86
= 505 2143
spec 15 100 206
spec 2144 96 2145
refl 2139
law 2147
subst 2142 2138 1805 2146 2148
+ 86 241
+ 164 505
= 2150 2151
spec 512 101 513
spec 2152 96 2153
subst 2137 2139 1806 2149 2154
refl 2133
law 2156
subst 2136 2132 1806 2155 2157
+ 86 194
+ 163 505
= 2159 2160
spec 512 97 513
spec 2161 2125 2162
subst 2131 2133 1807 2158 2163
* 100 39
* 100 888
+ 2165 2166
* 86 39
* 86 893
+ 2168 2169
= 2170 1
+ 100 2166
+ 86 2169
= 2173 505
= 2169 1
+ 97 96
+ 101 2176
+ 164 194
+ 163 241
= 2178 2179
spec 250 97 251
spec 2180 96 2181
* 100 887
+ 1487 2183
* 86 5
* 86 892
+ 2185 2186
= 2187 1
+ 101 2183
+ 164 2186
= 2190 241
= 2186 1
* 100 886
* 100 77
+ 2193 2194
* 86 98
* 86 82
+ 2196 2197
= 2198 1
+ 97 2194
+ 163 2197
= 2201 194
= 2197 1
* 5 136
* 17 1139
= 2205 58
refl 2204
law 2207
subst 2206 136 87 1147 2208
* 86 1
* 17 1143
= 2210 2211
spec 1435 79 1436
spec 2212 77 2213
subst 2203 2204 96 2209 2214
refl 2200
law 2216
subst 2202 2194 96 2215 2217
+ 1 2197
= 2198 2219
= 2196 1
* 5 1169
* 17 1171
= 2223 1
* 52 87
spec 1455 87 1456
* 47 87
* 57 161
= 2228 1186
refl 2227
law 2230
subst 2229 47 52 1464 2231
= 1 2228
spec 72 87 1469
subst 2233 2227 2222 2234 2231
subst 2224 2227 2225 2232 2235
subst 2224 2225 97 2226 2236
* 5 1203
* 17 1205
= 2239 58
refl 2238
law 2241
subst 2240 1203 1169 1248 2242
spec 2212 886 2213
subst 2221 2238 2222 2243 2244
subst 2221 2222 97 2237 2245
refl 2195
law 2247
subst 2220 2193 97 2246 2248
subst 2199 2200 2176 2218 2249
* 86 1259
+ 2196 2210
= 2251 2252
* 244 8
* 244 5
* 244 1
+ 2255 2256
= 2254 2257
all 2258
spec 62 100 206
spec 2259 886 2260
spec 2253 77 2261
subst 2192 2195 2176 2250 2262
refl 2189
law 2264
subst 2191 2183 2176 2263 2265
+ 1 2186
= 2187 2267
= 2185 1
* 5 1215
* 17 1217
= 2271 1
* 52 79
spec 1455 79 1456
* 47 79
* 57 76
= 2276 1144
refl 2275
law 2278
subst 2277 47 52 1464 2279
= 1 2276
spec 72 79 1469
subst 2281 2275 2270 2282 2279
subst 2272 2275 2273 2280 2283
subst 2272 2273 101 2274 2284
* 17 1225
= 2286 58
refl 1488
law 2288
subst 2287 1223 1215 1229 2289
spec 2212 1 2213
subst 2269 1488 2270 2290 2291
subst 2269 2270 101 2285 2292
refl 2184
law 2294
subst 2268 1487 101 2293 2295
subst 2188 2189 2177 2266 2296
* 86 8
+ 2185 2210
= 2298 2299
spec 2259 1 2260
spec 2300 887 2301
subst 2175 2184 2177 2297 2302
subst 2175 2177 2126 2182 2303
refl 2172
law 2305
subst 2174 2166 2126 2304 2306
+ 1 2169
= 2170 2308
spec 41 100 206
refl 2167
law 2311
subst 2309 2165 100 2310 2312
subst 2171 2172 2127 2307 2313
* 86 1325
+ 2168 2210
= 2315 2316
spec 2259 39 2260
spec 2317 888 2318
subst 2124 2167 2127 2314 2319
subst 2124 2127 1807 2164 2320
refl 1911
law 2322
subst 2123 1909 1807 2321 2323
subst 1915 1916 1810 2121 2324
* 88 1
+ 2210 2006
= 2326 2327
* 797 1
+ 2256 47
= 2329 2330
all 2331
spec 68 100 206
spec 2332 106 2333
spec 2328 889 2334
subst 1804 1911 1810 2325 2335
subst 1804 1810 152 1908 2336
* 1801 130
* 88 84
= 2339 2326
= 84 1
* 1325 1610
* 1613 1612
= 2343 1
+ 1 886
+ 1610 2345
+ 5 98
+ 1612 2347
= 2348 1
+ 77 2345
+ 39 2350
+ 82 2347
+ 39 2352
= 2353 1325
= 2352 1
+ 1 1635
+ 82 98
+ 5 2357
= 2358 8
refl 2356
law 2360
subst 2359 1635 887 1640 2361
+ 82 8
+ 5 1636
= 2363 2364
+ 79 8
+ 79 1
+ 5 2367
= 2366 2368
all 2369
spec 34 77 206
spec 2370 1 2371
spec 2365 886 2372
subst 2355 2356 888 2362 2373
refl 2351
law 2375
subst 2354 2350 888 2374 2376
+ 1612 1
+ 39 1636
= 2378 2379
spec 1620 77 1621
spec 2380 2345 2381
subst 2349 2351 889 2377 2382
* 39 1610
* 1 1610
+ 2384 2385
* 39 1612
* 5 1612
+ 2387 2388
= 2389 1
+ 1610 2385
+ 1612 2388
= 2392 2378
= 2388 1
+ 40 886
* 5 39
+ 2396 98
+ 1 98
= 2397 2398
spec 41 1 206
refl 2395
law 2401
subst 2399 40 1 2400 2402
* 5 1325
+ 2396 47
= 2404 2405
spec 62 1 206
spec 61 39 2407
spec 2406 77 2408
subst 2394 2395 2345 2403 2409
refl 2391
law 2411
subst 2393 2385 2345 2410 2412
+ 1 2388
= 2389 2414
= 2387 1
* 39 77
+ 1680 2417
* 39 82
+ 1680 2419
= 2420 1
+ 39 2417
+ 39 2419
= 2423 1325
spec 44 77 206
refl 2422
law 2426
subst 2424 2417 77 2425 2427
+ 1 2419
= 2420 2429
refl 2418
law 2431
subst 2430 1680 39 1694 2432
subst 2421 2422 1610 2428 2433
spec 1699 77 1705
subst 2416 2418 1610 2434 2435
refl 2386
law 2437
subst 2415 2384 1610 2436 2438
subst 2390 2391 2346 2413 2439
spec 1718 1 1719
spec 1717 1610 2441
subst 2344 2386 2346 2440 2442
subst 2344 2346 889 2383 2443
* 1325 129
* 1613 83
= 2446 1715
refl 2445
law 2448
subst 2447 129 1610 1778 2449
* 1 83
= 84 2451
refl 130
law 2453
subst 2452 128 1325 1750 2454
subst 2341 2445 2342 2450 2455
subst 2341 2342 889 2444 2456
refl 2338
law 2458
subst 2340 130 889 2457 2459
* 1 84
= 139 2461
= 138 1
+ 106 100
spec 1939 100 1940
+ 106 126
+ 87 137
= 2467 711
spec 1145 5 1146
refl 2466
law 2470
subst 2468 126 100 2469 2471
+ 1 137
= 138 2473
spec 1428 17 1429
refl 127
law 2476
subst 2474 125 106 2475 2477
subst 2463 2466 2464 2472 2478
subst 2463 2464 1801 2465 2479
refl 131
law 2481
subst 2462 127 1801 2480 2482
subst 1800 2338 1802 2460 2483
subst 1800 1802 152 2337 2484
refl 135
law 2486
subst 1799 131 152 2485 2487
subst 145 881 160 1797 2488
subst 145 160 124 880 2489
subst 144 135 124 2490 2487
+ 159 152
+ 187 174
= 2493 1
+ 158 152
+ 95 2495
+ 186 174
+ 176 2497
= 2498 192
= 2497 1
+ 97 121
+ 99 2501
+ 177 194
+ 163 239
= 2503 2504
spec 1397 97 1398
spec 2505 121 2506
+ 157 152
+ 99 2508
+ 185 174
+ 177 2510
= 2511 239
= 2510 1
+ 103 118
+ 101 2514
+ 97 2515
+ 105 2516
+ 167 227
+ 164 2518
+ 163 2519
+ 179 2520
= 2521 1
+ 105 2515
+ 97 2523
+ 179 2519
+ 163 2525
= 2526 194
= 2525 1
+ 105 2514
+ 101 2529
+ 179 2518
+ 164 2531
= 2532 241
+ 179 282
+ 167 331
= 2534 2535
* 82 198
* 17 2537
+ 2538 8
+ 2538 1
+ 5 2540
= 2539 2541
all 2542
spec 34 105 206
spec 2543 103 2544
spec 2536 118 2545
refl 2530
law 2547
subst 2533 2529 120 2546 2548
+ 179 241
+ 164 331
= 2550 2551
spec 2543 101 2544
spec 2552 2514 2553
subst 2528 2530 121 2549 2554
refl 2524
law 2556
subst 2527 2523 121 2555 2557
+ 179 194
+ 163 331
= 2559 2560
spec 2543 97 2544
spec 2561 2515 2562
subst 2522 2524 2501 2558 2563
+ 156 152
+ 105 2565
+ 184 174
+ 179 2567
= 2568 331
= 2567 1
+ 107 116
+ 103 2571
+ 101 2572
+ 97 2573
+ 109 2574
+ 96 225
+ 167 2576
+ 164 2577
+ 163 2578
+ 180 2579
= 2580 1
+ 109 2573
+ 97 2582
+ 180 2578
+ 163 2584
= 2585 194
= 2584 1
+ 109 2572
+ 101 2588
+ 180 2577
+ 164 2590
= 2591 241
= 2590 1
+ 109 2571
+ 103 2594
+ 180 2576
+ 167 2596
= 2597 282
+ 180 333
+ 96 403
= 2599 2600
spec 1112 107 1113
spec 2601 116 2602
refl 2595
law 2604
subst 2598 2594 118 2603 2605
+ 180 282
+ 167 403
= 2607 2608
spec 1112 103 1113
spec 2609 2571 2610
subst 2593 2595 2514 2606 2611
refl 2589
law 2613
subst 2592 2588 2514 2612 2614
+ 180 241
+ 164 403
= 2616 2617
spec 1112 101 1113
spec 2618 2572 2619
subst 2587 2589 2515 2615 2620
refl 2583
law 2622
subst 2586 2582 2515 2621 2623
+ 180 194
+ 163 403
= 2625 2626
spec 1112 97 1113
spec 2627 2573 2628
subst 2581 2583 2516 2624 2629
+ 155 152
+ 109 2631
+ 183 174
+ 180 2633
= 2634 403
= 2633 1
+ 107 115
+ 103 2637
+ 101 2638
+ 97 2639
+ 94 2640
+ 96 224
+ 167 2642
+ 164 2643
+ 163 2644
+ 175 2645
= 2646 1
+ 94 2639
+ 97 2648
+ 175 2644
+ 163 2650
= 2651 194
= 2650 1
+ 94 2638
+ 101 2654
+ 175 2643
+ 164 2656
= 2657 241
= 2656 1
+ 94 2637
+ 103 2660
+ 175 2642
+ 167 2662
= 2663 282
+ 175 333
+ 96 405
= 2665 2666
spec 942 107 943
spec 2667 115 2668
refl 2661
law 2670
subst 2664 2660 2571 2669 2671
+ 175 282
+ 167 405
= 2673 2674
spec 942 103 943
spec 2675 2637 2676
subst 2659 2661 2572 2672 2677
refl 2655
law 2679
subst 2658 2654 2572 2678 2680
+ 175 241
+ 164 405
= 2682 2683
spec 942 101 943
spec 2684 2638 2685
subst 2653 2655 2573 2681 2686
refl 2649
law 2688
subst 2652 2648 2573 2687 2689
+ 175 194
+ 163 405
= 2691 2692
spec 942 97 943
spec 2693 2639 2694
subst 2647 2649 2574 2690 2695
+ 154 152
+ 94 2697
+ 182 174
+ 175 2699
= 2700 405
= 2699 1
+ 96 113
+ 107 2703
+ 103 2704
+ 101 2705
+ 97 2706
+ 98 2707
+ 162 222
+ 96 2709
+ 167 2710
+ 164 2711
+ 163 2712
+ 108 2713
= 2714 1
+ 98 2706
+ 97 2716
+ 108 2712
+ 163 2718
= 2719 194
= 2718 1
+ 98 2705
+ 101 2722
+ 108 2711
+ 164 2724
= 2725 241
= 2724 1
+ 98 2704
+ 103 2728
+ 108 2710
+ 167 2730
= 2731 282
= 2730 1
+ 98 2703
+ 107 2734
+ 108 2709
+ 96 2736
= 2737 333
+ 108 337
+ 162 503
= 2739 2740
spec 973 96 974
spec 2741 113 2742
refl 2735
law 2744
subst 2738 2734 115 2743 2745
+ 108 333
+ 96 503
= 2747 2748
spec 973 107 974
spec 2749 2703 2750
subst 2733 2735 2637 2746 2751
refl 2729
law 2753
subst 2732 2728 2637 2752 2754
+ 108 282
+ 167 503
= 2756 2757
spec 973 103 974
spec 2758 2704 2759
subst 2727 2729 2638 2755 2760
refl 2723
law 2762
subst 2726 2722 2638 2761 2763
+ 108 241
+ 164 503
= 2765 2766
spec 973 101 974
spec 2767 2705 2768
subst 2721 2723 2639 2764 2769
refl 2717
law 2771
subst 2720 2716 2639 2770 2772
+ 108 194
+ 163 503
= 2774 2775
spec 973 97 974
spec 2776 2706 2777
subst 2715 2717 2640 2773 2778
+ 153 152
+ 98 2780
+ 181 174
+ 108 2782
= 2783 503
= 2782 1
+ 102 110
+ 100 2786
+ 96 2787
+ 107 2788
+ 103 2789
+ 101 2790
+ 97 2791
+ 104 2792
+ 166 219
+ 86 2794
+ 162 2795
+ 96 2796
+ 167 2797
+ 164 2798
+ 163 2799
+ 178 2800
= 2801 1
+ 104 2791
+ 97 2803
+ 178 2799
+ 163 2805
= 2806 194
= 2805 1
+ 104 2790
+ 101 2809
+ 178 2798
+ 164 2811
= 2812 241
= 2811 1
+ 104 2789
+ 103 2815
+ 178 2797
+ 167 2817
= 2818 282
= 2817 1
+ 104 2788
+ 107 2821
+ 178 2796
+ 96 2823
= 2824 333
= 2823 1
+ 104 2787
+ 96 2827
+ 178 2795
+ 162 2829
= 2830 337
= 2829 1
+ 104 2786
+ 100 2833
+ 178 2794
+ 86 2835
= 2836 505
+ 178 612
+ 166 709
= 2838 2839
+ 2537 8
+ 2537 1
+ 5 2842
= 2841 2843
all 2844
spec 34 104 206
spec 2845 102 2846
spec 2840 110 2847
refl 2834
law 2849
subst 2837 2833 112 2848 2850
+ 178 505
+ 86 709
= 2852 2853
spec 2845 100 2846
spec 2854 2786 2855
subst 2832 2834 113 2851 2856
refl 2828
law 2858
subst 2831 2827 113 2857 2859
+ 178 337
+ 162 709
= 2861 2862
spec 2845 96 2846
spec 2863 2787 2864
subst 2826 2828 2703 2860 2865
refl 2822
law 2867
subst 2825 2821 2703 2866 2868
+ 178 333
+ 96 709
= 2870 2871
spec 2845 107 2846
spec 2872 2788 2873
subst 2820 2822 2704 2869 2874
refl 2816
law 2876
subst 2819 2815 2704 2875 2877
+ 178 282
+ 167 709
= 2879 2880
spec 2845 103 2846
spec 2881 2789 2882
subst 2814 2816 2705 2878 2883
refl 2810
law 2885
subst 2813 2809 2705 2884 2886
+ 178 241
+ 164 709
= 2888 2889
spec 2845 101 2846
spec 2890 2790 2891
subst 2808 2810 2706 2887 2892
refl 2804
law 2894
subst 2807 2803 2706 2893 2895
+ 178 194
+ 163 709
= 2897 2898
spec 2845 97 2846
spec 2899 2791 2900
subst 2802 2804 2707 2896 2901
+ 108 152
+ 104 2903
+ 140 174
+ 178 2905
= 2906 709
= 2905 1
+ 108 151
+ 97 2909
+ 140 173
+ 163 2911
= 2912 194
= 2911 1
+ 108 150
+ 101 2915
+ 140 172
+ 164 2917
= 2918 241
= 2917 1
+ 108 149
+ 103 2921
+ 140 171
+ 167 2923
= 2924 282
= 2923 1
+ 108 148
+ 107 2927
+ 140 170
+ 96 2929
= 2930 333
= 2929 1
+ 108 147
+ 96 2933
+ 140 169
+ 162 2935
= 2936 337
= 2935 1
+ 108 146
+ 100 2939
+ 140 168
+ 86 2941
= 2942 505
= 2941 1
+ 108 106
+ 102 2945
+ 140 87
+ 166 2947
= 2948 612
spec 1063 106 1064
refl 2946
law 2951
subst 2949 2945 110 2950 2952
+ 140 612
+ 166 970
= 2954 2955
spec 1077 102 1078
spec 2956 106 2957
subst 2944 2946 2786 2953 2958
refl 2940
law 2960
subst 2943 2939 2786 2959 2961
+ 140 505
+ 86 970
= 2963 2964
spec 1077 100 1078
spec 2965 146 2966
subst 2938 2940 2787 2962 2967
refl 2934
law 2969
subst 2937 2933 2787 2968 2970
+ 140 337
+ 162 970
= 2972 2973
spec 1077 96 1078
spec 2974 147 2975
subst 2932 2934 2788 2971 2976
refl 2928
law 2978
subst 2931 2927 2788 2977 2979
+ 140 333
+ 96 970
= 2981 2982
spec 1077 107 1078
spec 2983 148 2984
subst 2926 2928 2789 2980 2985
refl 2922
law 2987
subst 2925 2921 2789 2986 2988
+ 140 282
+ 167 970
= 2990 2991
spec 1077 103 1078
spec 2992 149 2993
subst 2920 2922 2790 2989 2994
refl 2916
law 2996
subst 2919 2915 2790 2995 2997
+ 140 241
+ 164 970
= 2999 3000
spec 1077 101 1078
spec 3001 150 3002
subst 2914 2916 2791 2998 3003
refl 2910
law 3005
subst 2913 2909 2791 3004 3006
+ 140 194
+ 163 970
= 3008 3009
spec 1077 97 1078
spec 3010 151 3011
subst 2908 2910 2792 3007 3012
refl 2904
law 3014
subst 2907 2903 2792 3013 3015
+ 181 1
+ 178 970
= 3017 3018
+ 2537 5
+ 3020 1
= 3021 2841
all 3022
spec 23 104 206
spec 3023 108 3024
spec 3019 152 3025
subst 2785 2904 2793 3016 3026
subst 2785 2793 2707 2902 3027
refl 2781
law 3029
subst 2784 2780 2707 3028 3030
+ 182 1
+ 108 3017
= 3032 3033
+ 1596 1
= 3035 969
all 3036
spec 23 98 206
spec 3037 153 3038
spec 3034 152 3039
subst 2702 2781 2708 3031 3040
subst 2702 2708 2640 2779 3041
refl 2698
law 3043
subst 2701 2697 2640 3042 3044
+ 183 1
+ 175 3032
= 3046 3047
spec 995 154 996
spec 3048 152 3049
subst 2636 2698 2641 3045 3050
subst 2636 2641 2574 2696 3051
refl 2632
law 3053
subst 2635 2631 2574 3052 3054
+ 184 1
+ 180 3046
= 3056 3057
+ 1107 5
+ 3059 1
= 3060 1108
all 3061
spec 23 109 206
spec 3062 155 3063
spec 3058 152 3064
subst 2570 2632 2575 3055 3065
subst 2570 2575 2516 2630 3066
refl 2566
law 3068
subst 2569 2565 2516 3067 3069
+ 185 1
+ 179 3056
= 3071 3072
+ 2538 5
+ 3074 1
= 3075 2539
all 3076
spec 23 105 206
spec 3077 156 3078
spec 3073 152 3079
subst 2513 2566 2517 3070 3080
subst 2513 2517 2501 2564 3081
refl 2509
law 3083
subst 2512 2508 2501 3082 3084
+ 186 1
+ 177 3071
= 3086 3087
spec 1012 157 1013
spec 3088 152 3089
subst 2500 2509 2502 3085 3090
subst 2500 2502 123 2507 3091
refl 2496
law 3093
subst 2499 2495 123 3092 3094
+ 187 1
+ 176 3086
= 3096 3097
spec 1028 158 1029
spec 3098 152 3099
subst 2494 2496 124 3095 3100
* 1801 133
+ 159 3102
+ 187 90
= 3104 3096
= 90 1
= 90 2326
refl 3102
law 3108
subst 3107 133 889 1783 3109
subst 3106 1802 152 2337 3110
refl 3103
law 3112
subst 3105 3102 152 3111 3113
+ 1 90
= 91 3115
+ 80 1154
* 3117 130
= 85 1
* 885 130
* 891 84
= 3121 1593
refl 3120
law 3123
subst 3122 130 889 2457 3124
= 85 2461
= 81 1
+ 108 1154
+ 140 80
= 3129 970
spec 1428 5 1429
refl 3128
law 3132
subst 3130 1154 98 3131 3133
+ 1 80
= 81 3135
spec 1145 17 1146
refl 3117
law 3138
subst 3136 80 108 3137 3139
subst 3127 3128 132 3134 3140
subst 3127 132 885 1789 3141
refl 3118
law 3143
subst 3126 3117 885 3142 3144
subst 3119 3120 890 3125 3145
subst 3119 890 159 1605 3146
+ 3118 3102
refl 3148
law 3149
subst 3116 3118 159 3147 3150
subst 92 3103 2492 3114 3151
subst 92 2492 124 3101 3152
subst 92 124 135 2491 3153
gen 3154
gen 3155
gen 3156
gen 3157
gen 3158
gen 3159
intro 3160
* 57 128
* 5 128
* 17 3163
= 3162 3164
imp 72 3165
all 3166
* 47 0
* 1 0
* 5 3169
= 3168 3170
ind 72
* 57 0
= 3173 1
= 0 1
* 5 0
* 17 0
= 3177 58
= 1 3176
mul0 1
law 3180
refl 3169
law 3182
subst 3179 3169 0 3181 3183
refl 3176
law 3185
subst 3178 0 3169 3184 3186
= 1 3177
mul0 5
law 3189
subst 3188 3176 0 3190 3186
subst 3175 3176 3170 3187 3191
mul0 47
law 3193
subst 3174 0 3170 3192 3194
mp 3171 3172 3195
* 77 17
* 3197 6
= 3198 1
+ 70 57
* 3197 5
+ 3201 3197
= 3202 1
+ 71 57
* 77 57
+ 3205 3197
= 3206 1
+ 47 5
* 17 3208
+ 57 17
* 77 3210
= 3211 1141
* 17 6
= 1 3213
mulS 5 1
law 3215
refl 3163
law 3217
subst 3214 3163 3208 3216 3218
refl 3209
law 3220
subst 3212 3208 3163 3219 3221
= 1 3211
+ 57 1
* 77 3224
+ 3205 1141
= 3225 3226
* 82 8
+ 1154 1492
= 3228 3229
all 3230
spec 62 17 206
spec 3231 47 3232
spec 3227 5 3233
subst 3223 3209 3204 3234 3221
subst 3207 3209 3164 3222 3235
+ 1 3197
= 3202 3237
refl 3200
law 3239
subst 3238 70 71 206 3240
subst 3203 3204 3164 3236 3241
mulS 57 1
law 3243
subst 3199 3200 3164 3242 3244
intro 3245
gen 3246
mp 3167 3196 3247
gen 3248
gen 3249
mp 75 3161 3250
intro 3251
+ 77 17
* 3253 5
= 3254 1
* 1 18
* 5 3253
= 3257 1
+ 1174 52
+ 1176 1452
= 3260 1
+ 58 52
+ 1184 1452
+ 1184 1
= 3263 3264
spec 54 1 206
spec 53 5 3266
refl 3262
law 3268
subst 3265 52 47 3267 3269
+ 1 1452
= 3260 3271
spec 53 17 3266
refl 3259
law 3274
subst 3272 1174 58 3273 3275
subst 3261 3262 65 3270 3276
+ 77 1
* 5 3278
+ 1176 47
= 3279 3280
spec 61 17 2407
spec 3281 5 3282
subst 3258 3259 65 3277 3283
* 3253 1
* 1 3253
= 3285 3286
spec 54 18 206
spec 3287 1 3288
subst 3255 3256 65 3284 3289
gen 3290
gen 3291
gen 3292
mp 69 3252 3293
intro 3294
+ 5 128
* 17 3296
* 17 128
+ 57 3298
= 3297 3299
imp 60 3300
all 3301
* 5 1734
+ 47 3176
= 3303 3304
ind 60
* 17 1736
= 3307 1
= 57 1
+ 47 0
+ 57 0
= 3311 3224
refl 3310
law 3313
subst 3312 0 3176 3191 3314
= 1 3311
add0 47
law 3317
subst 3316 3310 47 3318 3314
subst 3309 3310 3304 3315 3319
= 3307 58
refl 3303
law 3322
subst 3321 1734 1 1740 3323
subst 3308 47 3304 3320 3324
mp 3305 3306 3325
+ 17 6
* 77 3327
= 3328 1
* 17 9
s 18
* 77 3331
= 3332 1
+ 56 17
* 77 18
+ 3335 77
= 3336 1
+ 59 17
+ 3197 1184
+ 3339 77
= 3340 1
+ 58 17
+ 57 3342
+ 1184 77
+ 3197 3344
+ 3197 1
= 3345 3346
* 77 6
= 1 3348
mulS 17 1
law 3350
refl 3298
law 3352
subst 3349 3298 3342 3351 3353
refl 3343
law 3355
subst 3347 3342 3298 3354 3356
+ 3339 1
+ 3197 3264
= 3358 3359
+ 1423 5
+ 3361 1
+ 1423 8
= 3362 3363
all 3364
spec 23 57 206
spec 3365 58 3366
spec 3360 17 3367
subst 3341 3343 3299 3357 3368
+ 1 77
= 3336 3370
refl 3334
law 3372
subst 3371 56 59 206 3373
subst 3337 3338 3299 3369 3374
mulS 17 8
law 3376
subst 3333 3334 3299 3375 3377
= 3328 1141
addS 5 1
law 3380
refl 3297
law 3382
subst 3379 3296 9 3381 3383
subst 3329 3330 3299 3378 3384
intro 3385
gen 3386
mp 3302 3326 3387
gen 3388
gen 3389
mp 63 3295 3390
intro 3391
* 128 5
= 3163 3393
imp 53 3394
all 3395
= 3169 36
ind 53
= 3176 1
* 0 5
= 1 3400
spec 37 1 206
refl 36
law 3403
subst 3401 36 0 3402 3404
subst 3399 0 36 3405 3181
mp 3397 3398 3406
= 3213 1
= 3210 1
+ 52 5
* 6 17
= 1 3411
spec 50 1 206
spec 49 5 3413
refl 3393
law 3415
subst 3412 3393 3410 3414 3416
+ 1 17
= 3210 3418
refl 3208
law 3420
subst 3419 47 52 206 3421
subst 3409 3410 3393 3417 3422
subst 3408 3208 3393 3423 3216
intro 3424
gen 3425
mp 3396 3407 3426
gen 3427
mp 55 3392 3428
intro 3429
* 6 128
+ 3163 128
= 3431 3432
imp 49 3433
all 3434
* 128 0
+ 3169 0
= 3436 3437
ind 49
* 6 0
= 3440 1
+ 3176 0
= 1 3442
add0 3169
law 3444
refl 3437
law 3446
subst 3443 3437 3169 3445 3447
subst 3175 3169 3437 3448 3184
mul0 128
law 3450
subst 3441 0 3437 3449 3451
mp 3438 3439 3452
s 17
* 3454 6
= 3455 1
+ 46 6
* 3454 5
+ 3458 3454
= 3459 1
+ 48 6
+ 57 5
+ 3462 3454
= 3463 1
+ 48 5
s 3465
+ 3462 17
s 3467
= 3468 1
+ 3208 1
s 3470
+ 3210 5
s 3472
= 3473 1
+ 3208 128
+ 3210 6
+ 1 6
= 3476 3477
refl 3475
law 3479
subst 3478 3208 3163 3219 3480
= 1 3476
addS 3208 1
law 3483
subst 3482 3475 3471 3484 3480
subst 3474 3475 3432 3481 3485
= 3468 128
+ 3462 1
+ 3224 5
= 3488 3489
+ 3197 5
+ 3491 1
+ 3346 5
= 3492 3493
all 3494
spec 29 47 206
spec 3495 1 3496
spec 3490 5 3497
refl 3466
law 3499
subst 3487 3465 3470 3498 3500
subst 3469 3471 3432 3486 3501
addS 48 5
law 3503
subst 3464 3466 3432 3502 3504
+ 1 3454
= 3459 3506
refl 3457
law 3508
subst 3507 46 48 206 3509
subst 3460 3461 3432 3505 3510
mulS 6 1
law 3512
subst 3456 3457 3432 3511 3513
intro 3514
gen 3515
mp 3435 3453 3516
gen 3517
mp 51 3430 3518
intro 3519
* 39 128
= 3521 128
imp 44 3522
all 3523
* 39 0
= 3525 0
ind 44
mul0 39
law 3528
mp 3526 3527 3529
* 39 6
= 3531 1
+ 43 39
+ 1682 39
= 3534 1
+ 43 0
s 3536
+ 1682 0
s 3538
= 3539 1
s 43
s 1682
= 3542 128
refl 3541
law 3544
subst 3543 43 1 206 3545
= 3539 128
add0 43
law 3548
refl 3537
law 3550
subst 3547 3536 43 3549 3551
subst 3540 3541 128 3546 3552
addS 43 0
law 3554
subst 3535 3537 128 3553 3555
mulS 39 1
law 3557
subst 3532 3533 128 3556 3558
intro 3559
gen 3560
mp 3524 3530 3561
mp 45 3520 3562
intro 3563
= 2396 1
+ 3169 1
+ 3176 5
= 3567 1
spec 3 1 206
= 3567 13
refl 3566
law 3571
subst 3570 3169 0 3181 3572
subst 3568 2 1 3569 3573
mulS 1 0
law 3575
subst 3565 3566 1 3574 3576
gen 3577
mp 42 3564 3578
intro 3579
* 0 128
= 3581 0
imp 37 3582
all 3583
* 0 0
= 3585 0
ind 37
mul0 0
law 3588
mp 3586 3587 3589
* 0 6
= 3591 1
+ 36 0
+ 3400 0
= 3594 1
add0 36
law 3596
subst 3595 36 0 206 3597
mulS 0 1
law 3599
subst 3592 3593 0 3598 3600
intro 3601
gen 3602
mp 3584 3590 3603
mp 38 3580 3604
intro 3605
+ 77 18
= 3607 1
+ 3253 5
= 3609 1
+ 5 17
+ 3611 1
+ 17 77
+ 3613 1
+ 17 3278
= 3614 3615
+ 77 5
+ 3617 1
+ 77 8
= 3618 3619
all 3620
spec 23 5 206
spec 3621 17 3622
spec 3616 1 3623
= 3609 13
= 3278 3370
spec 15 17 206
spec 3626 5 3627
refl 19
law 3629
subst 3625 18 3611 3628 3630
subst 3610 3612 31 3624 3631
= 1 3609
+ 3253 1
+ 77 25
= 3634 3635
+ 82 5
+ 3637 1
= 3638 2363
all 3639
spec 23 17 206
spec 3640 5 3641
spec 3636 1 3642
subst 3633 19 20 3643 3630
subst 3608 19 31 3632 3644
gen 3645
gen 3646
gen 3647
mp 35 3606 3648
intro 3649
+ 17 13
+ 3617 17
= 1 3652
spec 3640 1 3641
spec 3620 5 3654
refl 26
law 3656
subst 3653 26 3651 3655 3657
= 3607 3278
= 25 3418
spec 15 5 206
spec 3660 1 3661
refl 20
law 3663
subst 3659 8 13 3662 3664
subst 3608 3651 26 3658 3665
subst 3610 20 26 3666 3643
gen 3667
gen 3668
gen 3669
mp 30 3650 3670
intro 3671
+ 18 128
+ 17 3296
= 3673 3674
imp 21 3675
all 3676
+ 8 0
+ 5 1734
= 3678 3679
ind 21
+ 18 0
= 3682 1
= 18 25
= 1 1736
refl 1734
law 3686
subst 3685 1734 1 1740 3687
refl 8
law 3689
subst 3684 1 1734 3688 3690
add0 8
law 3692
subst 3683 8 3679 3691 3693
mp 3680 3681 3694
+ 3253 6
= 3696 1
s 19
s 3609
= 3699 1
s 20
s 3607
= 3702 1
+ 17 9
+ 77 3331
= 3705 3278
= 1 3327
refl 3296
law 3708
subst 3707 3296 9 3381 3709
refl 3704
law 3711
subst 3706 9 3296 3710 3712
= 1 3705
addS 17 8
law 3715
subst 3714 3704 3701 3716 3712
subst 3703 3704 3674 3713 3717
= 3699 128
refl 3698
law 3720
subst 3719 19 20 206 3721
subst 3700 3701 3674 3718 3722
addS 18 1
law 3724
subst 3697 3698 3674 3723 3725
intro 3726
gen 3727
mp 3677 3695 3728
gen 3729
gen 3730
mp 24 3672 3731
intro 3732
+ 128 5
= 3296 3734
imp 14 3735
all 3736
= 1734 2
ind 14
= 1736 1
+ 0 5
= 1 3741
refl 2
law 3743
subst 3742 2 1 3569 3744
subst 3740 1 2 3745 1740
mp 3738 3739 3746
= 3327 1
= 3331 1
s 13
+ 6 17
= 1 3751
spec 11 1 206
spec 10 5 3753
refl 3734
law 3755
subst 3752 3734 3750 3754 3756
= 3331 128
refl 9
law 3759
subst 3758 8 13 206 3760
subst 3749 3750 3734 3757 3761
subst 3748 9 3734 3762 3381
intro 3763
gen 3764
mp 3737 3747 3765
gen 3766
mp 16 3733 3767
intro 3768
+ 6 128
s 3296
= 3770 3771
imp 10 3772
all 3773
+ 128 0
= 3775 1735
ind 10
+ 6 0
= 3778 1
= 6 128
refl 128
law 3781
subst 3780 1 1734 3688 3782
add0 128
law 3784
subst 3779 128 1735 3783 3785
mp 3776 3777 3786
+ 3454 6
= 3788 1
s 7
+ 3454 5
s 3791
= 3792 1
s 9
s 3331
= 3795 128
refl 3794
law 3797
subst 3796 9 3296 3710 3798
= 3792 128
refl 3790
law 3801
subst 3800 7 9 206 3802
subst 3793 3794 3771 3799 3803
addS 6 1
law 3805
subst 3789 3790 3771 3804 3806
intro 3807
gen 3808
mp 3774 3787 3809
gen 3810
mp 12 3769 3811
intro 3812
+ 0 128
= 3814 128
imp 3 3815
all 3816
+ 0 0
= 3818 0
ind 3
add0 0
law 3821
mp 3819 3820 3822
+ 0 6
= 3824 1
s 2
s 3741
= 3827 128
refl 3826
law 3829
subst 3828 2 1 206 3830
addS 0 1
law 3832
subst 3825 3826 128 3831 3833
intro 3834
gen 3835
mp 3817 3823 3836
mp 4 3813 3837"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n3) + (n1 * n4)) * ((Nat.succ n5) * (Nat.succ n2))) + (((n4 * n0) + (n3 * n1)) * ((Nat.succ n2) * (Nat.succ n5)))) = ((((n1 * n3) + (n0 * n4)) * ((Nat.succ n5) * (Nat.succ n2))) + (((n3 * n0) + (n4 * n1)) * ((Nat.succ n2) * (Nat.succ n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n3) + (n1 * n4)) * ((Nat.succ n5) * (Nat.succ n2))) + (((n4 * n0) + (n3 * n1)) * ((Nat.succ n2) * (Nat.succ n5)))) = ((((n1 * n3) + (n0 * n4)) * ((Nat.succ n5) * (Nat.succ n2))) + (((n3 * n0) + (n4 * n1)) * ((Nat.succ n2) * (Nat.succ n5))))))))))) :=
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
