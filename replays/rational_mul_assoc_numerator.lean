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
v n3
* 0 1
v n4
v n2
* 3 4
+ 2 5
v n1
* 6 7
* 3 1
* 0 4
+ 9 10
v n0
* 11 12
+ 8 13
* 1 7
* 4 12
+ 15 16
* 0 17
* 4 7
* 1 12
+ 19 20
* 3 21
+ 18 22
= 14 23
all 24
all 25
all 26
all 27
all 28
all 29"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
* 50 1
* 17 40
= 63 64
all 65
all 66
all 67
v n6
v n4
* 69 70
v n5
v n3
* 72 73
+ 71 74
* 75 17
* 72 70
* 69 73
+ 77 78
* 79 5
+ 76 80
= 81 1
* 17 72
* 1 83
* 73 70
* 1 85
* 17 70
* 5 87
* 73 72
* 5 89
+ 88 90
+ 86 91
+ 84 92
* 73 5
+ 94 51
* 72 95
* 73 1
+ 50 97
* 70 98
+ 96 99
* 70 17
+ 101 94
* 69 102
* 73 17
* 70 5
+ 104 105
* 72 106
+ 103 107
= 1 108
= 108 1
+ 84 90
+ 86 88
+ 111 112
* 73 69
* 5 114
* 70 69
* 17 116
+ 115 117
* 70 72
* 5 119
* 17 89
+ 120 121
+ 118 122
= 123 1
+ 90 112
+ 84 125
+ 117 122
+ 115 127
+ 115 1
= 128 129
= 127 1
+ 90 88
+ 86 132
+ 117 121
+ 120 134
+ 120 1
= 135 136
+ 117 1
+ 1 117
= 138 139
hyp
spec 15 90 141
spec 140 88 142
refl 133
law 144
subst 137 132 91 143 145
+ 117 136
+ 120 138
= 147 148
v n7
* 72 150
* 73 151
+ 152 8
+ 152 1
+ 5 154
= 153 155
all 156
spec 34 90 141
spec 157 86 158
spec 149 88 159
subst 131 133 92 146 160
refl 126
law 162
subst 130 125 92 161 163
+ 118 1
+ 115 138
= 165 166
* 70 150
* 17 168
+ 169 5
+ 170 1
+ 169 8
= 171 172
all 173
spec 23 84 141
spec 174 90 175
spec 167 112 176
subst 124 126 93 164 177
+ 111 99
+ 118 107
= 180 165
= 107 1
* 1 73
* 5 17
+ 183 184
* 70 185
* 5 70
* 17 73
+ 187 188
* 72 189
= 190 1
* 70 183
* 70 184
+ 192 193
* 72 187
* 72 188
+ 195 196
= 197 1
+ 86 193
+ 120 196
= 200 136
= 196 1
* 5 101
* 17 74
= 204 51
* 72 1
* 1 72
= 206 207
spec 47 70 141
spec 208 17 209
refl 203
law 211
subst 205 101 87 210 212
* 187 17
* 83 1
* 17 206
= 215 216
* 94 1
* 73 40
= 218 219
all 220
spec 67 5 141
spec 221 70 222
spec 217 17 223
* 105 17
* 72 17
* 226 73
= 227 183
spec 208 5 209
refl 225
law 230
subst 228 105 187 229 231
= 1 227
* 226 1
* 72 51
= 234 235
* 69 5
* 237 1
* 69 40
= 238 239
all 240
spec 67 70 141
spec 241 5 242
spec 236 17 243
subst 233 225 193 244 231
subst 202 225 214 232 245
subst 202 214 203 224 246
subst 202 203 88 213 247
refl 199
law 249
subst 201 193 88 248 250
+ 1 196
= 197 252
= 195 1
* 70 73
* 1 255
* 5 77
= 257 40
spec 208 73 209
refl 256
law 260
subst 258 255 85 259 261
* 1 70
* 263 73
* 5 72
* 265 1
* 5 206
= 266 267
spec 67 1 141
spec 66 70 269
spec 268 73 270
* 70 1
* 272 73
* 72 5
* 274 70
= 275 263
spec 208 1 209
refl 273
law 278
subst 276 272 263 277 279
= 1 275
* 274 1
* 72 40
= 282 283
spec 241 1 242
spec 284 73 285
subst 281 273 192 286 279
subst 254 273 264 280 287
subst 254 264 256 271 288
subst 254 256 86 262 289
refl 194
law 291
subst 253 192 86 290 292
subst 198 199 112 251 293
+ 187 1
* 72 295
+ 195 206
= 296 297
* 69 8
* 69 1
+ 237 300
= 299 301
all 302
spec 55 70 141
spec 303 183 304
spec 298 184 305
subst 191 194 112 294 306
= 107 206
= 106 1
+ 184 183
+ 188 1
+ 1 188
= 311 312
spec 15 184 141
spec 313 183 314
+ 184 97
+ 188 105
= 317 311
= 272 263
spec 47 73 141
spec 319 1 320
refl 316
law 322
subst 318 97 183 321 323
+ 1 105
= 106 325
= 97 183
spec 47 17 141
spec 327 5 328
refl 98
law 330
subst 326 50 184 329 331
subst 309 316 310 324 332
subst 309 310 185 315 333
refl 99
law 335
subst 308 98 185 334 336
subst 182 186 112 307 337
refl 179
law 339
subst 181 99 112 338 340
+ 1 107
= 108 342
= 103 1
* 1 17
* 5 73
+ 345 346
* 72 347
+ 346 87
* 69 349
= 350 1
* 72 345
* 72 346
+ 352 353
* 69 346
* 69 87
+ 355 356
= 357 1
+ 84 353
+ 115 356
= 360 129
= 356 1
* 5 74
* 17 71
= 364 51
* 1 69
= 300 366
spec 47 72 141
spec 367 73 368
refl 363
law 370
subst 365 74 89 369 371
* 265 73
* 17 69
* 374 1
* 17 300
= 375 376
spec 221 72 222
spec 377 73 378
* 274 73
* 69 17
* 381 70
= 382 263
spec 367 5 368
refl 380
law 385
subst 383 274 265 384 386
= 1 382
* 381 1
* 69 51
= 389 390
* 150 5
* 392 1
* 150 40
= 393 394
all 395
spec 67 72 141
spec 396 5 397
spec 391 73 398
subst 388 380 353 399 386
subst 362 380 373 387 400
subst 362 373 363 379 401
subst 362 363 90 372 402
refl 359
law 404
subst 361 353 90 403 405
+ 1 356
= 357 407
= 355 1
* 1 226
* 5 78
= 411 40
spec 367 17 368
refl 410
law 414
subst 412 226 83 413 415
* 207 17
* 5 69
* 418 1
* 5 300
= 419 420
spec 66 72 269
spec 421 17 422
* 206 17
* 237 73
= 425 183
spec 367 1 368
refl 424
law 428
subst 426 206 207 427 429
= 1 425
spec 396 1 397
spec 240 17 432
subst 431 424 352 433 429
subst 409 424 417 430 434
subst 409 417 410 423 435
subst 409 410 84 416 436
refl 354
law 438
subst 408 352 84 437 439
subst 358 359 111 406 440
+ 346 1
* 69 442
+ 355 300
= 443 444
* 150 8
* 150 1
+ 392 447
= 446 448
all 449
spec 55 72 141
spec 450 345 451
spec 445 346 452
subst 351 354 111 441 453
= 103 300
= 102 1
+ 346 345
+ 87 1
+ 1 87
= 458 459
spec 15 346 141
spec 460 345 461
+ 346 51
+ 87 94
= 464 458
spec 327 1 328
refl 463
law 467
subst 465 51 345 466 468
+ 1 94
= 102 470
spec 319 5 320
refl 95
law 473
subst 471 94 346 472 474
subst 456 463 457 469 475
subst 456 457 347 462 476
refl 96
law 478
subst 455 95 347 477 479
subst 344 348 111 454 480
refl 100
law 482
subst 343 96 111 481 483
subst 110 179 113 341 484
subst 110 113 93 178 485
subst 109 100 93 486 483
+ 84 86
+ 91 488
+ 121 117
+ 115 120
+ 490 491
= 492 1
+ 86 90
+ 84 494
+ 88 495
+ 120 117
+ 115 497
+ 121 498
= 499 1
+ 88 494
+ 84 501
+ 121 497
+ 115 503
= 504 129
+ 121 136
+ 121 1
+ 120 507
= 506 508
* 73 116
+ 510 8
+ 510 1
+ 5 512
= 511 513
all 514
spec 34 88 141
spec 515 86 516
spec 509 90 517
refl 502
law 519
subst 505 501 92 518 520
+ 121 129
+ 115 507
= 522 523
spec 515 84 516
spec 524 494 525
subst 500 502 93 521 526
+ 90 488
+ 88 528
+ 117 491
+ 121 530
= 531 507
= 530 1
+ 90 86
+ 84 534
+ 117 120
+ 115 536
= 537 129
spec 140 86 142
refl 535
law 540
subst 538 534 494 539 541
+ 117 129
= 543 166
spec 157 84 158
spec 544 86 545
subst 533 535 495 542 546
refl 529
law 548
subst 532 528 495 547 549
+ 490 1
+ 121 138
= 551 552
+ 510 5
+ 554 1
= 555 511
all 556
spec 23 88 141
spec 557 90 558
spec 553 488 559
subst 493 529 496 550 560
subst 493 496 93 527 561
+ 255 226
* 563 1
+ 91 564
+ 490 80
= 566 551
= 80 1
+ 83 85
* 569 1
+ 114 119
* 571 5
= 572 1
* 85 1
+ 215 574
* 114 5
* 119 5
+ 576 577
= 578 1
+ 84 574
+ 115 577
= 581 129
= 577 1
* 73 263
* 70 265
= 585 1
* 183 70
* 187 1
* 5 272
= 588 589
spec 66 73 269
spec 590 70 591
* 97 70
* 105 72
= 594 207
refl 593
law 596
subst 595 97 183 321 597
= 1 594
* 105 1
* 70 40
= 600 601
all 284
spec 67 73 141
spec 603 1 604
spec 602 70 605
subst 599 593 584 606 597
subst 586 593 587 598 607
subst 586 587 86 592 608
* 73 272
* 70 274
= 611 272
refl 610
law 613
subst 612 272 263 277 614
* 119 1
* 70 206
= 616 617
spec 603 70 604
spec 618 1 619
subst 583 610 584 615 620
subst 583 584 86 609 621
refl 580
law 623
subst 582 574 86 622 624
+ 1 577
= 578 626
= 576 1
* 17 207
* 73 418
= 630 1
* 345 72
* 346 1
* 5 97
= 633 634
spec 66 17 269
spec 635 72 636
* 51 72
* 94 69
= 639 366
refl 638
law 641
subst 640 51 345 466 642
= 1 639
all 602
spec 67 17 141
spec 645 1 646
spec 220 72 647
subst 644 638 629 648 642
subst 631 638 632 643 649
subst 631 632 84 637 650
* 73 237
= 652 97
refl 216
law 654
subst 653 206 207 427 655
* 114 1
* 73 300
= 657 658
spec 645 72 646
spec 659 1 660
subst 628 216 629 656 661
subst 628 629 84 651 662
refl 575
law 664
subst 627 215 84 663 665
subst 579 580 488 625 666
* 571 1
+ 657 616
= 668 669
+ 168 5
* 671 1
* 168 1
+ 673 40
= 672 674
all 675
spec 61 83 141
spec 676 85 677
spec 670 1 678
subst 573 575 488 667 679
= 80 45
= 79 1
+ 85 83
+ 119 1
+ 1 119
= 684 685
spec 15 85 141
spec 686 83 687
+ 85 226
+ 119 78
= 690 684
refl 689
law 692
subst 691 226 83 413 693
+ 1 78
= 79 695
refl 563
law 697
subst 696 255 85 259 698
subst 682 689 683 694 699
subst 682 683 569 688 700
refl 564
law 702
subst 681 563 569 701 703
subst 568 570 488 680 704
refl 565
law 706
subst 567 564 488 705 707
+ 1 80
= 81 709
+ 74 101
* 711 5
= 76 1
+ 87 89
* 714 5
+ 89 116
* 716 17
= 717 1
* 87 5
* 89 5
+ 719 720
* 89 17
* 116 17
+ 722 723
= 724 1
+ 88 720
+ 121 723
= 727 507
= 723 1
* 73 265
* 70 374
= 731 1
* 346 72
* 87 1
* 17 272
= 734 735
spec 221 73 222
spec 736 72 737
* 94 72
* 101 69
= 740 366
refl 739
law 742
subst 741 94 346 472 743
= 1 740
* 101 1
* 70 51
= 746 747
spec 603 5 604
spec 748 72 749
subst 745 739 730 750 743
subst 732 739 733 744 751
subst 732 733 90 738 752
* 73 274
* 70 381
= 755 272
refl 754
law 757
subst 756 274 265 384 758
* 116 1
* 70 300
= 760 761
spec 603 72 604
spec 762 5 763
subst 729 754 730 759 764
subst 729 730 90 753 765
refl 726
law 767
subst 728 720 90 766 768
+ 1 723
= 724 770
= 722 1
* 17 187
* 73 83
= 774 1
* 184 70
* 188 1
* 17 97
= 777 778
spec 221 17 222
spec 779 70 780
* 50 70
* 104 72
= 783 207
refl 782
law 785
subst 784 50 184 329 786
= 1 783
* 104 1
* 73 51
= 789 790
spec 645 5 646
spec 791 70 792
subst 788 782 773 793 786
subst 775 782 776 787 794
subst 775 776 88 781 795
* 17 105
* 73 226
= 798 97
refl 797
law 800
subst 799 105 187 229 801
* 89 1
* 73 206
= 803 804
spec 645 70 646
spec 805 5 806
subst 772 797 773 802 807
subst 772 773 88 796 808
refl 721
law 810
subst 771 719 88 809 811
subst 725 726 91 769 812
* 716 1
+ 803 760
= 814 815
+ 116 5
* 817 1
+ 760 40
= 818 819
all 820
spec 61 87 141
spec 821 89 822
spec 816 5 823
subst 718 721 91 813 824
= 76 345
= 75 1
+ 89 87
+ 116 1
+ 1 116
= 829 830
spec 15 89 141
spec 831 87 832
+ 89 101
+ 116 74
= 835 829
refl 834
law 837
subst 836 101 87 210 838
+ 1 74
= 75 840
refl 711
law 842
subst 841 74 89 369 843
subst 827 834 828 839 844
subst 827 828 714 833 845
refl 712
law 847
subst 826 711 714 846 848
subst 713 715 91 825 849
+ 712 564
refl 851
law 852
subst 710 712 91 850 853
subst 82 565 489 708 854
subst 82 489 93 562 855
subst 82 93 100 487 856
gen 857
gen 858
gen 859
gen 860
gen 861
gen 862
intro 863
s 1
* 50 865
* 5 865
* 17 867
= 866 868
imp 65 869
all 870
* 40 0
* 1 0
* 5 873
= 872 874
ind 65
* 50 0
= 877 1
= 0 1
* 5 0
* 17 0
= 881 51
= 1 880
mul0 1
law 884
refl 873
law 886
subst 883 873 0 885 887
refl 880
law 889
subst 882 0 873 888 890
= 1 881
mul0 5
law 893
subst 892 880 0 894 890
subst 879 880 874 891 895
mul0 40
law 897
subst 878 0 874 896 898
mp 875 876 899
* 104 6
= 901 1
+ 63 50
* 104 5
+ 904 104
= 905 1
+ 64 50
* 73 50
+ 908 104
= 909 1
+ 40 5
* 17 911
+ 50 17
* 73 913
= 914 97
* 17 6
= 1 916
mulS 5 1
law 918
refl 867
law 920
subst 917 867 911 919 921
refl 912
law 923
subst 915 911 867 922 924
= 1 914
+ 50 1
* 73 927
+ 908 97
= 928 929
* 70 8
+ 105 272
= 931 932
all 933
spec 55 17 141
spec 934 40 935
spec 930 5 936
subst 926 912 907 937 924
subst 910 912 868 925 938
+ 1 104
= 905 940
refl 903
law 942
subst 941 63 64 141 943
subst 906 907 868 939 944
mulS 50 1
law 946
subst 902 903 868 945 947
intro 948
gen 949
mp 871 900 950
gen 951
gen 952
mp 68 864 953
intro 954
+ 73 17
* 956 5
= 957 1
* 1 18
* 5 956
= 960 1
+ 345 45
+ 346 184
= 963 1
+ 51 45
+ 94 184
+ 94 1
= 966 967
spec 47 1 141
spec 46 5 969
refl 965
law 971
subst 968 45 40 970 972
+ 1 184
= 963 974
spec 46 17 969
refl 962
law 977
subst 975 345 51 976 978
subst 964 965 58 973 979
+ 73 1
* 5 981
+ 346 40
= 982 983
spec 55 1 141
spec 54 17 985
spec 984 5 986
subst 961 962 58 980 987
* 956 1
* 1 956
= 989 990
spec 47 18 141
spec 991 1 992
subst 958 959 58 988 993
gen 994
gen 995
gen 996
mp 62 955 997
intro 998
+ 5 865
* 17 1000
* 17 865
+ 50 1002
= 1001 1003
imp 53 1004
all 1005
+ 1 0
* 5 1007
+ 40 880
= 1008 1009
ind 53
+ 5 0
* 17 1012
= 1013 1
= 50 1
+ 40 0
+ 50 0
= 1017 927
refl 1016
law 1019
subst 1018 0 880 895 1020
= 1 1017
add0 40
law 1023
subst 1022 1016 40 1024 1020
subst 1015 1016 1009 1021 1025
= 1013 51
add0 1
law 1028
refl 1008
law 1030
subst 1027 1007 1 1029 1031
subst 1014 40 1009 1026 1032
mp 1010 1011 1033
+ 17 6
* 73 1035
= 1036 1
* 17 9
s 18
* 73 1039
= 1040 1
+ 49 17
* 73 18
+ 1043 73
= 1044 1
+ 52 17
+ 104 94
+ 1047 73
= 1048 1
+ 51 17
+ 50 1050
+ 94 73
+ 104 1052
+ 104 1
= 1053 1054
* 73 6
= 1 1056
mulS 17 1
law 1058
refl 1002
law 1060
subst 1057 1002 1050 1059 1061
refl 1051
law 1063
subst 1055 1050 1002 1062 1064
+ 1047 1
+ 104 967
= 1066 1067
+ 255 5
+ 1069 1
+ 255 8
= 1070 1071
all 1072
spec 23 50 141
spec 1073 51 1074
spec 1068 17 1075
subst 1049 1051 1003 1065 1076
+ 1 73
= 1044 1078
refl 1042
law 1080
subst 1079 49 52 141 1081
subst 1045 1046 1003 1077 1082
mulS 17 8
law 1084
subst 1041 1042 1003 1083 1085
= 1036 97
addS 5 1
law 1088
refl 1001
law 1090
subst 1087 1000 9 1089 1091
subst 1037 1038 1003 1086 1092
intro 1093
gen 1094
mp 1006 1034 1095
gen 1096
gen 1097
mp 56 999 1098
intro 1099
* 865 5
= 867 1101
imp 46 1102
all 1103
= 873 36
ind 46
= 880 1
* 0 5
= 1 1108
spec 37 1 141
refl 36
law 1111
subst 1109 36 0 1110 1112
subst 1107 0 36 1113 885
mp 1105 1106 1114
= 916 1
= 913 1
+ 45 5
* 6 17
= 1 1119
spec 43 1 141
spec 42 5 1121
refl 1101
law 1123
subst 1120 1101 1118 1122 1124
+ 1 17
= 913 1126
refl 911
law 1128
subst 1127 40 45 141 1129
subst 1117 1118 1101 1125 1130
subst 1116 911 1101 1131 919
intro 1132
gen 1133
mp 1104 1115 1134
gen 1135
mp 48 1100 1136
intro 1137
* 6 865
+ 867 865
= 1139 1140
imp 42 1141
all 1142
* 865 0
+ 873 0
= 1144 1145
ind 42
* 6 0
= 1148 1
+ 880 0
= 1 1150
add0 873
law 1152
refl 1145
law 1154
subst 1151 1145 873 1153 1155
subst 879 873 1145 1156 888
mul0 865
law 1158
subst 1149 0 1145 1157 1159
mp 1146 1147 1160
s 17
* 1162 6
= 1163 1
+ 39 6
* 1162 5
+ 1166 1162
= 1167 1
+ 41 6
+ 50 5
+ 1170 1162
= 1171 1
+ 41 5
s 1173
+ 1170 17
s 1175
= 1176 1
+ 911 1
s 1178
+ 913 5
s 1180
= 1181 1
+ 911 865
+ 913 6
+ 1 6
= 1184 1185
refl 1183
law 1187
subst 1186 911 867 922 1188
= 1 1184
addS 911 1
law 1191
subst 1190 1183 1179 1192 1188
subst 1182 1183 1140 1189 1193
= 1176 865
+ 1170 1
+ 927 5
= 1196 1197
+ 104 5
+ 1199 1
+ 1054 5
= 1200 1201
all 1202
spec 29 40 141
spec 1203 1 1204
spec 1198 5 1205
refl 1174
law 1207
subst 1195 1173 1178 1206 1208
subst 1177 1179 1140 1194 1209
addS 41 5
law 1211
subst 1172 1174 1140 1210 1212
+ 1 1162
= 1167 1214
refl 1165
law 1216
subst 1215 39 41 141 1217
subst 1168 1169 1140 1213 1218
mulS 6 1
law 1220
subst 1164 1165 1140 1219 1221
intro 1222
gen 1223
mp 1143 1161 1224
gen 1225
mp 44 1138 1226
intro 1227
* 0 865
= 1229 0
imp 37 1230
all 1231
* 0 0
= 1233 0
ind 37
mul0 0
law 1236
mp 1234 1235 1237
* 0 6
= 1239 1
+ 36 0
+ 1108 0
= 1242 1
add0 36
law 1244
subst 1243 36 0 141 1245
mulS 0 1
law 1247
subst 1240 1241 0 1246 1248
intro 1249
gen 1250
mp 1232 1238 1251
mp 38 1228 1252
intro 1253
+ 73 18
= 1255 1
+ 956 5
= 1257 1
+ 5 17
+ 1259 1
+ 17 73
+ 1261 1
+ 17 981
= 1262 1263
+ 73 5
+ 1265 1
+ 73 8
= 1266 1267
all 1268
spec 23 5 141
spec 1269 17 1270
spec 1264 1 1271
= 1257 13
= 981 1078
spec 15 17 141
spec 1274 5 1275
refl 19
law 1277
subst 1273 18 1259 1276 1278
subst 1258 1260 31 1272 1279
= 1 1257
+ 956 1
+ 73 25
= 1282 1283
+ 70 5
+ 1285 1
+ 70 8
= 1286 1287
all 1288
spec 23 17 141
spec 1289 5 1290
spec 1284 1 1291
subst 1281 19 20 1292 1278
subst 1256 19 31 1280 1293
gen 1294
gen 1295
gen 1296
mp 35 1254 1297
intro 1298
+ 17 13
+ 1265 17
= 1 1301
spec 1289 1 1290
spec 1268 5 1303
refl 26
law 1305
subst 1302 26 1300 1304 1306
= 1255 981
= 25 1126
spec 15 5 141
spec 1309 1 1310
refl 20
law 1312
subst 1308 8 13 1311 1313
subst 1256 1300 26 1307 1314
subst 1258 20 26 1315 1292
gen 1316
gen 1317
gen 1318
mp 30 1299 1319
intro 1320
+ 18 865
+ 17 1000
= 1322 1323
imp 21 1324
all 1325
+ 8 0
+ 5 1007
= 1327 1328
ind 21
+ 18 0
= 1331 1
= 18 25
= 1 1012
refl 1007
law 1335
subst 1334 1007 1 1029 1336
refl 8
law 1338
subst 1333 1 1007 1337 1339
add0 8
law 1341
subst 1332 8 1328 1340 1342
mp 1329 1330 1343
+ 956 6
= 1345 1
s 19
s 1257
= 1348 1
s 20
s 1255
= 1351 1
+ 17 9
+ 73 1039
= 1354 981
= 1 1035
refl 1000
law 1357
subst 1356 1000 9 1089 1358
refl 1353
law 1360
subst 1355 9 1000 1359 1361
= 1 1354
addS 17 8
law 1364
subst 1363 1353 1350 1365 1361
subst 1352 1353 1323 1362 1366
= 1348 865
refl 1347
law 1369
subst 1368 19 20 141 1370
subst 1349 1350 1323 1367 1371
addS 18 1
law 1373
subst 1346 1347 1323 1372 1374
intro 1375
gen 1376
mp 1326 1344 1377
gen 1378
gen 1379
mp 24 1321 1380
intro 1381
+ 865 5
= 1000 1383
imp 14 1384
all 1385
= 1007 2
ind 14
= 1012 1
+ 0 5
= 1 1390
spec 3 1 141
refl 2
law 1393
subst 1391 2 1 1392 1394
subst 1389 1 2 1395 1029
mp 1387 1388 1396
= 1035 1
= 1039 1
s 13
+ 6 17
= 1 1401
spec 11 1 141
spec 10 5 1403
refl 1383
law 1405
subst 1402 1383 1400 1404 1406
= 1039 865
refl 9
law 1409
subst 1408 8 13 141 1410
subst 1399 1400 1383 1407 1411
subst 1398 9 1383 1412 1089
intro 1413
gen 1414
mp 1386 1397 1415
gen 1416
mp 16 1382 1417
intro 1418
+ 6 865
s 1000
= 1420 1421
imp 10 1422
all 1423
+ 865 0
s 1007
= 1425 1426
ind 10
+ 6 0
= 1429 1
= 6 865
refl 865
law 1432
subst 1431 1 1007 1337 1433
add0 865
law 1435
subst 1430 865 1426 1434 1436
mp 1427 1428 1437
+ 1162 6
= 1439 1
s 7
+ 1162 5
s 1442
= 1443 1
s 9
s 1039
= 1446 865
refl 1445
law 1448
subst 1447 9 1000 1359 1449
= 1443 865
refl 1441
law 1452
subst 1451 7 9 141 1453
subst 1444 1445 1421 1450 1454
addS 6 1
law 1456
subst 1440 1441 1421 1455 1457
intro 1458
gen 1459
mp 1424 1438 1460
gen 1461
mp 12 1419 1462
intro 1463
+ 0 865
= 1465 865
imp 3 1466
all 1467
+ 0 0
= 1469 0
ind 3
add0 0
law 1472
mp 1470 1471 1473
+ 0 6
= 1475 1
s 2
s 1390
= 1478 865
refl 1477
law 1480
subst 1479 2 1 141 1481
addS 0 1
law 1483
subst 1476 1477 865 1482 1484
intro 1485
gen 1486
mp 1468 1474 1487
mp 4 1464 1488"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) = ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) = ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5))))))))))) :=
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
