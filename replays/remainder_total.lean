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
  peanis_table% "v n1
z
= 0 1
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
imp 33 10
all 34
imp 35 10
all 36
all 37"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 136 135
imp 98 149
all 150
all 151
+ 51 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 157 146
all 158
= 153 6
imp 160 89
all 161
imp 162 89
all 163
s 102
= 7 165
imp 166 89
all 167
imp 168 89
* 165 1
+ 170 5
= 171 17
imp 172 89
all 173
imp 174 89
imp 175 89
imp 169 176
imp 177 89
imp 178 89
all 179
imp 180 89
all 181
all 182
= 7 102
imp 184 89
all 185
imp 186 89
+ 69 1
= 188 102
imp 189 89
imp 187 190
imp 191 89
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
imp 197 89
imp 157 198
all 199
all 200
= 17 0
= 1 102
imp 202 203
= 153 102
imp 205 89
all 206
imp 207 89
* 102 1
+ 209 5
v n4
= 210 211
imp 212 89
all 213
imp 214 89
imp 215 89
imp 187 216
imp 217 89
imp 208 218
imp 219 89
imp 204 220
imp 221 89
imp 192 222
all 223
all 224
all 225
all 226
= 5 0
= 1 17
imp 228 229
= 153 17
imp 231 89
all 232
imp 233 89
= 7 17
imp 235 89
all 236
imp 237 89
+ 70 5
= 239 102
imp 240 89
all 241
imp 242 89
imp 243 89
imp 238 244
imp 245 89
imp 234 246
imp 247 89
imp 230 248
imp 249 89
imp 250 89
all 251
imp 252 89
hyp
= 188 211
imp 255 89
imp 187 256
imp 257 89
imp 258 89
all 259
imp 260 89
imp 261 89
all 262
imp 263 89
imp 157 264
spec 200 5 254
spec 265 1 266
= 0 1
imp 268 89
imp 269 157
imp 92 270
spec 151 0 254
spec 271 1 272
spec 92 1 254
mp 92 273 274
refl 0
law 276
subst 140 0 1 254 277
mp 140 254 278
intro 279
mp 269 275 280
mp 157 267 281
imp 222 89
all 283
imp 284 89
= 102 0
= 1 211
imp 286 287
= 153 211
imp 289 89
all 290
imp 291 89
= 7 211
imp 293 89
all 294
imp 295 89
* 211 1
+ 297 5
v n5
= 298 299
imp 300 89
all 301
imp 302 89
imp 303 89
imp 296 304
imp 305 89
imp 292 306
imp 307 89
imp 288 308
imp 309 89
imp 310 89
all 311
imp 312 89
spec 311 1 254
* 102 17
+ 315 1
= 316 211
imp 317 89
imp 296 318
imp 319 89
imp 320 310
= 7 299
imp 322 89
all 323
imp 324 89
* 211 5
+ 326 1
= 327 299
imp 328 89
imp 325 329
imp 330 89
= 211 0
= 1 299
imp 332 333
= 153 299
imp 335 89
all 336
imp 337 89
* 299 1
+ 339 5
v n6
= 340 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 325 346
imp 347 89
imp 338 348
imp 349 89
imp 334 350
imp 351 89
imp 331 352
all 353
= 188 341
imp 355 89
imp 187 356
imp 357 89
= 1 341
imp 202 359
v n7
= 210 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 187 366
imp 367 89
imp 208 368
imp 369 89
imp 360 370
imp 371 89
imp 358 372
all 373
all 374
spec 226 102 254
spec 375 17 376
spec 354 5 377
spec 321 1 378
mp 192 379 254
mp 222 314 380
intro 381
mp 313 254 382
intro 383
gen 384
mp 194 254 385
intro 386
dne 387
mp 285 254 388
intro 389
gen 390
mp 197 282 391
intro 392
dne 393
mp 253 254 394
intro 395
= 5 5
imp 140 397
+ 59 17
= 399 17
imp 400 89
all 401
imp 402 89
imp 403 89
imp 135 404
imp 405 89
imp 157 406
imp 407 89
imp 398 408
imp 409 89
spec 251 5 254
refl 5
law 412
intro 413
mp 398 254 414
imp 157 269
spec 138 0 254
spec 416 1 417
mp 157 418 254
= 1 5
refl 1
law 421
subst 420 1 0 254 422
mp 268 419 423
intro 424
dne 425
intro 426
mp 407 415 427
intro 428
mp 410 411 429
intro 430
mp 253 254 431
intro 432
mp 141 396 433
intro 434
dne 435
gen 436
gen 437
intro 438
= 0 17
spec 416 17 417
= 153 117
imp 442 89
all 443
imp 444 89
imp 135 157
imp 445 446
imp 98 157
imp 234 448
all 449
spec 115 51 254
spec 450 142 451
spec 447 17 452
imp 92 163
spec 124 0 254
spec 454 1 455
mp 92 456 274
mp 163 453 457
mp 187 254 254
intro 459
intro 460
mp 191 254 461
intro 462
dne 463
mp 187 458 464
mp 208 441 465
refl 17
law 467
subst 203 17 0 254 468
mp 440 466 469
intro 470
dne 471
intro 472
mp 204 254 473
mp 187 254 464
spec 213 5 254
mp 189 254 254
intro 477
intro 478
mp 191 254 479
intro 480
dne 481
mp 189 476 482
intro 483
mp 215 475 484
intro 485
intro 486
mp 219 474 487
intro 488
intro 489
gen 490
gen 491
gen 492
gen 493
mp 227 439 494
intro 495
spec 158 1 254
mp 157 497 254
* 102 5
+ 499 1
= 500 211
imp 501 89
imp 296 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 507 89
all 508
imp 509 89
= 188 299
imp 511 89
imp 187 512
imp 513 89
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
subst 229 5 142 254 413
= 7 117
imp 522 89
all 523
imp 524 89
* 117 1
+ 526 5
= 527 211
imp 528 89
all 529
imp 530 89
imp 531 89
imp 525 532
imp 533 89
imp 534 89
all 535
spec 182 1 254
spec 181 17 537
s 211
= 7 539
imp 540 89
all 541
imp 542 89
* 165 5
+ 544 1
= 545 299
imp 546 89
imp 543 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 552 89
all 553
imp 554 89
s 299
= 7 556
imp 557 89
all 558
imp 559 89
* 539 5
+ 561 1
= 562 341
imp 563 89
imp 560 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 569 89
all 570
imp 571 89
spec 570 1 254
= 118 165
imp 574 89
all 575
imp 576 89
imp 577 529
imp 578 89
spec 550 5 254
mp 577 254 254
mp 528 581 254
intro 582
mp 579 580 583
intro 584
mp 552 573 585
intro 586
mp 572 254 587
intro 588
gen 589
mp 530 254 590
intro 591
dne 592
intro 593
mp 531 254 254
intro 595
intro 596
mp 533 254 597
intro 598
dne 599
mp 531 594 600
intro 601
mp 525 254 254
intro 603
intro 604
mp 533 254 605
intro 606
dne 607
mp 525 602 608
intro 609
mp 534 610 254
mp 555 254 611
intro 612
gen 613
mp 536 538 614
intro 615
dne 616
subst 520 142 5 521 617
mp 510 254 618
intro 619
gen 620
mp 145 498 621
intro 622
dne 623
intro 624
gen 625
gen 626
mp 201 496 627
intro 628
= 171 117
imp 630 89
all 631
imp 632 89
imp 633 89
imp 169 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 181 639
all 640
= 527 0
imp 642 89
all 643
imp 644 89
imp 645 89
imp 525 646
imp 647 89
imp 648 89
all 649
imp 650 89
ind 181
+ 58 0
= 653 0
imp 654 89
all 655
imp 656 89
imp 657 89
imp 163 658
imp 659 89
spec 649 0 254
spec 163 1 254
mp 163 254 662
* 142 0
+ 664 0
= 665 0
spec 655 0 254
* 6 0
+ 668 0
= 669 1
mul0 142
law 671
add0 664
law 673
subst 670 664 0 672 674
mp 666 667 675
intro 676
mp 657 663 677
intro 678
mp 660 661 679
intro 680
mp 651 652 681
* 539 1
+ 683 5
= 684 165
imp 685 89
all 686
imp 687 89
imp 688 89
imp 543 689
imp 690 89
imp 691 89
all 692
imp 693 89
mp 175 254 254
intro 695
intro 696
mp 177 254 697
intro 698
dne 699
* 556 1
+ 701 5
= 702 539
imp 703 89
all 704
imp 705 89
imp 706 89
imp 560 707
imp 708 89
imp 709 89
all 710
imp 711 89
= 6 165
imp 713 89
s 117
+ 715 1
= 716 539
imp 717 89
all 718
imp 719 89
+ 683 117
= 721 165
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
spec 710 6 254
= 118 539
imp 730 89
all 731
imp 732 89
+ 165 1
= 734 5
imp 735 89
all 736
imp 737 89
= 117 1
imp 739 89
s 165
+ 741 1
= 742 5
imp 743 89
all 744
imp 745 89
imp 740 746
imp 738 747
spec 151 6 254
spec 748 165 749
mp 733 750 254
mp 714 751 254
mp 720 254 752
+ 170 6
= 754 117
spec 723 1 254
+ 561 117
= 757 1
s 171
+ 561 17
s 760
= 761 142
refl 759
law 763
subst 762 171 17 254 764
addS 170 5
law 766
subst 758 759 117 765 767
mp 755 756 768
intro 769
mp 725 753 770
intro 771
mp 728 729 772
intro 773
mp 712 254 774
intro 775
= 153 539
imp 777 89
all 778
imp 779 89
+ 683 0
= 781 165
imp 782 89
all 783
imp 784 89
imp 785 89
imp 780 786
imp 787 89
spec 710 0 254
spec 163 102 254
mp 780 254 790
* 165 142
+ 792 0
= 793 117
spec 783 142 254
* 539 6
+ 796 0
= 797 1
+ 170 165
+ 561 539
= 800 1
+ 64 1
+ 64 117
= 802 803
= 1 539
= 1 117
refl 6
law 807
subst 806 6 165 254 808
refl 165
law 810
subst 805 165 6 809 811
+ 58 6
refl 813
law 814
subst 804 6 165 812 815
subst 801 754 117 768 816
mulS 165 1
law 818
add0 792
law 820
subst 798 792 799 819 821
subst 798 799 117 817 822
mp 794 795 823
intro 824
mp 785 791 825
intro 826
mp 788 789 827
intro 828
mp 712 254 829
intro 830
mp 714 776 831
intro 832
dne 833
mp 712 254 834
intro 835
gen 836
mp 174 700 837
intro 838
dne 839
intro 840
mp 169 254 254
intro 842
intro 843
mp 177 254 844
intro 845
dne 846
mp 169 841 847
mp 694 254 848
intro 849
gen 850
mp 180 254 851
intro 852
dne 853
intro 854
gen 855
mp 641 682 856
gen 857
mp 183 629 858
intro 859
gen 457
mp 164 860 861
intro 862
spec 147 1 254
mp 141 864 425
intro 865
gen 866
mp 159 863 867
intro 868
= 734 17
imp 870 89
all 871
imp 872 89
mp 141 864 254
+ 539 1
= 875 102
imp 876 89
all 877
imp 878 89
spec 877 1 254
+ 539 5
= 881 1
+ 102 5
+ 211 17
= 1 884
refl 883
law 886
subst 885 883 17 254 887
subst 203 17 883 888 468
+ 211 1
= 881 890
+ 1 102
+ 51 892
+ 102 142
+ 211 6
= 1 895
= 895 1
+ 102 153
+ 51 5
+ 211 899
= 900 1
+ 51 103
+ 211 5
+ 51 903
= 904 153
+ 1 211
= 890 906
spec 15 102 254
spec 907 1 908
refl 902
law 910
subst 905 103 892 909 911
+ 211 153
+ 51 890
= 913 914
+ 299 8
+ 299 1
+ 5 917
= 916 918
all 919
spec 34 102 254
spec 920 51 921
spec 915 1 922
subst 901 902 893 912 923
= 895 890
= 6 1
+ 1 51
spec 15 1 254
spec 14 51 928
+ 5 51
= 1 930
= 930 1
+ 1 0
s 933
+ 5 0
s 935
= 936 142
add0 1
law 938
refl 934
law 940
subst 937 933 1 939 941
addS 1 0
law 943
subst 932 934 142 942 944
refl 927
law 946
subst 931 927 142 945 947
subst 926 927 153 929 948
refl 894
law 950
subst 925 142 153 949 951
subst 897 898 893 924 952
subst 896 894 893 953 951
+ 51 102
+ 955 1
+ 51 211
+ 957 5
= 958 1
+ 957 1
= 960 914
+ 899 1
+ 51 8
= 962 963
all 964
spec 23 51 254
spec 965 102 966
spec 961 1 967
subst 959 902 893 912 968
= 881 13
= 539 1
+ 102 51
spec 907 51 908
+ 211 51
= 1 974
= 974 1
+ 102 0
s 977
+ 211 0
s 979
= 980 142
add0 102
law 982
refl 978
law 984
subst 981 977 102 983 985
addS 102 0
law 987
subst 976 978 165 986 988
refl 972
law 990
subst 975 972 165 989 991
subst 971 972 955 973 992
refl 734
law 994
subst 970 165 955 993 995
subst 882 956 893 969 996
subst 882 893 894 954 997
subst 891 142 5 521 998
subst 882 883 17 889 999
mp 870 880 1000
intro 1001
mp 879 254 1002
intro 1003
gen 1004
mp 145 874 1005
intro 1006
dne 1007
mp 873 254 1008
intro 1009
= 102 1
= 102 103
= 1 977
+ 17 0
add0 17
law 1015
refl 1014
law 1017
subst 1013 1014 17 1016 1018
subst 1012 0 1 423 1019
subst 1011 25 5 254 1020
mp 37 254 1021
intro 1022
dne 1023
mp 873 254 1024
intro 1025
mp 141 1010 1026
intro 1027
dne 1028
mp 873 254 1029
intro 1030
gen 1031
mp 97 254 1032
intro 1033
dne 1034
intro 1035
intro 1036
gen 1037
gen 1038
mp 152 869 1039
intro 1040
= 142 0
imp 1042 89
= 6 142
imp 1044 89
all 1045
imp 1046 89
imp 1043 1047
imp 147 1048
all 1049
= 0 0
imp 1051 89
= 0 142
imp 1053 89
all 1054
imp 1055 89
imp 1052 1056
ind 147
mp 1051 254 277
intro 1059
dne 1060
intro 1061
mp 1057 1058 1062
= 142 142
spec 1045 1 254
refl 142
law 1066
mp 1064 1065 1067
intro 1068
intro 1069
intro 1070
gen 1071
mp 1050 1063 1072
mp 148 1041 1073
intro 1074
= 118 17
imp 1076 89
all 1077
imp 1078 89
spec 130 5 254
= 8 17
imp 1081 89
all 1082
imp 1083 89
imp 98 738
imp 873 1085
= 875 17
imp 1087 89
all 1088
imp 1089 89
= 875 5
imp 1091 89
all 1092
imp 1093 89
imp 98 1094
imp 1090 1095
all 1096
spec 115 6 254
spec 1097 1 1098
spec 1086 5 1099
mp 135 1100 254
spec 100 1 254
spec 99 5 1102
subst 229 5 1 254 413
mp 420 1103 1104
mp 1084 1101 1105
mp 1079 1080 1106
intro 1107
intro 1108
gen 1109
gen 1110
mp 139 1075 1111
intro 1112
nz 1
law 1114
+ 5 142
= 1116 935
+ 1 6
= 1118 933
= 6 0
imp 1119 1120
+ 1 117
= 1122 13
= 117 5
imp 1123 1124
all 1125
spec 46 142 254
spec 1126 0 1127
spec 1121 5 1128
+ 17 6
= 1130 1
+ 117 5
= 1132 1
= 1 1014
add0 5
law 1135
refl 935
law 1137
subst 1134 935 5 1136 1138
subst 1133 5 935 1139 254
+ 51 13
= 1 1132
+ 51 17
+ 1143 5
= 1144 1
+ 51 18
= 1146 153
= 25 42
spec 15 5 254
spec 1148 1 1149
refl 963
law 1151
subst 1147 8 13 1150 1152
+ 1143 1
+ 51 25
= 1154 1155
spec 965 5 966
spec 1156 1 1157
subst 1145 963 1141 1153 1158
= 1132 13
spec 1148 51 1149
+ 17 51
= 1 1162
= 1162 1
s 1014
= 1165 142
refl 936
law 1167
subst 1166 935 5 1136 1168
addS 5 0
law 1170
subst 1164 936 6 1169 1171
refl 930
law 1173
subst 1163 930 6 1172 1174
subst 739 930 899 1161 1175
refl 7
law 1177
subst 1160 6 899 1176 1178
subst 1133 962 1141 1159 1179
subst 1142 7 1141 1180 1178
+ 5 153
+ 17 899
= 1183 1
+ 17 153
= 1185 1155
+ 102 8
+ 5 103
= 1187 1188
all 1189
spec 34 5 254
spec 1190 51 1191
spec 1186 1 1192
subst 1184 963 1141 1153 1193
= 1130 25
refl 1116
law 1196
subst 1195 142 153 949 1197
subst 1131 1182 1141 1194 1198
subst 1131 1141 7 1181 1199
subst 1131 7 935 1140 1200
mp 1117 1129 1201
mp 1042 1115 1202
mp 89 254 1203
intro 1204
gen 1205
mp 128 254 1206
intro 1207
dne 1208
intro 1209
gen 1210
mp 131 1113 1211
intro 1212
= 734 117
imp 1214 89
all 1215
imp 1216 89
spec 1215 1 254
+ 165 5
= 1219 142
= 1 883
refl 25
law 1222
subst 1221 25 5 254 1223
subst 229 5 25 1224 413
= 1219 1
+ 51 42
s 25
s 883
= 1 1229
= 1229 1
+ 42 51
+ 5 102
+ 1233 51
= 1234 1
+ 1 1143
= 1182 963
spec 34 1 254
spec 33 51 1238
spec 1237 17 1239
+ 1 1162
+ 5 972
= 1242 8
= 103 892
spec 15 17 254
spec 1244 51 1245
refl 1241
law 1247
subst 1243 1162 1143 1246 1248
+ 1233 1
= 1250 1188
spec 23 1 254
spec 22 17 1252
spec 1251 51 1253
subst 1235 1241 1236 1249 1254
subst 1235 1236 1227 1240 1255
s 42
= 1 1234
+ 42 0
s 1259
+ 1233 0
s 1261
= 1262 142
add0 42
law 1264
refl 1260
law 1266
subst 1263 1259 42 1265 1267
addS 42 0
law 1269
subst 1235 1260 1257 1268 1270
refl 1232
law 1272
subst 1258 1232 1257 1271 1273
= 1229 142
spec 1244 1 1245
refl 1228
law 1277
subst 1275 25 42 1276 1278
subst 1231 1257 1232 1274 1279
subst 1231 1232 1227 1256 1280
subst 1230 1228 1227 1281 1278
+ 955 5
= 1283 1
+ 51 883
= 1285 153
refl 1155
law 1287
subst 1286 25 42 1276 1288
= 956 902
spec 965 17 966
spec 1290 1 1291
subst 1284 1155 1227 1289 1292
= 1219 13
= 165 1
= 1 972
= 972 1
= 978 142
refl 1165
law 1299
subst 1298 1014 17 1016 1300
addS 17 0
law 1302
subst 1297 1165 117 1301 1303
refl 1162
law 1305
subst 1296 1162 117 1304 1306
subst 1295 1162 1143 1246 1307
refl 118
law 1309
subst 1294 117 1143 1308 1310
subst 1226 1154 1227 1293 1311
subst 1226 1227 1228 1282 1312
subst 1220 25 5 1225 1313
mp 119 1218 1314
intro 1315
mp 1217 254 1316
intro 1317
gen 1318
mp 97 254 1319
intro 1320
dne 1321
intro 1322
gen 1323
gen 1324
mp 125 1213 1325
intro 1326
= 890 17
imp 1328 89
all 1329
imp 1330 89
= 917 102
imp 1332 89
all 1333
imp 1334 89
+ 211 8
= 1336 17
spec 1333 8 254
+ 299 18
= 1339 1
= 1 903
refl 103
law 1342
subst 1341 103 17 254 1343
subst 203 17 103 1344 468
= 1339 13
+ 299 17
= 1 1347
refl 903
law 1349
subst 1348 903 102 254 1350
refl 102
law 1352
subst 287 102 903 1351 1353
+ 5 211
+ 1 1355
+ 903 1
+ 1347 5
= 1 1358
= 1358 1
+ 1355 1
+ 17 299
+ 1362 5
= 1363 1
+ 5 906
spec 1190 1 1191
spec 32 211 1366
+ 5 890
+ 299 5
+ 17 1369
= 1370 25
+ 1 299
= 917 1372
spec 15 211 254
spec 1373 1 1374
refl 1368
law 1376
subst 1371 890 906 1375 1377
+ 1362 1
+ 17 917
= 1379 1380
+ 883 1
= 1382 1187
all 1383
spec 23 5 254
spec 1384 211 1385
spec 1381 1 1386
subst 1364 1368 1365 1378 1387
subst 1364 1365 1356 1367 1388
= 1358 13
spec 1373 5 1374
refl 1357
law 1392
subst 1390 903 1355 1391 1393
subst 1360 1361 1356 1389 1394
subst 1359 1357 1356 1395 1393
+ 211 13
+ 5 17
+ 299 1398
= 1399 1
+ 1 903
+ 5 1347
= 1402 8
refl 1401
law 1404
subst 1403 903 1355 1391 1405
+ 341 8
+ 341 1
+ 5 1408
= 1407 1409
all 1410
spec 34 211 254
spec 1411 1 1412
spec 919 5 1413
subst 1400 1401 1356 1406 1414
= 1339 917
refl 1336
law 1417
subst 1416 8 13 1150 1418
subst 1340 1397 1356 1415 1419
subst 1340 1356 1357 1396 1420
subst 1346 903 102 1354 1421
subst 1340 103 17 1345 1422
mp 1337 1338 1423
intro 1424
mp 1335 254 1425
intro 1426
gen 1427
mp 106 254 1428
intro 1429
dne 1430
mp 1331 254 1431
intro 1432
gen 1433
mp 106 254 1434
intro 1435
dne 1436
intro 1437
intro 1438
gen 1439
gen 1440
gen 1441
mp 116 1327 1442
intro 1443
= 935 1
spec 96 0 254
= 1014 1
subst 1447 5 1 254 1136
mp 1445 1446 1448
intro 1449
intro 1450
gen 1451
gen 1452
mp 101 1444 1453
intro 1454
spec 90 1 254
spec 3 1 254
mp 3 1456 1457
intro 1458
gen 1459
mp 93 1455 1460
intro 1461
* 69 142
* 5 142
* 17 1464
= 1463 1465
imp 84 1466
all 1467
* 59 0
* 1 0
* 5 1470
= 1469 1471
ind 84
* 69 0
= 1474 1
* 5 0
* 17 0
= 1477 70
= 1 1476
mul0 1
law 1480
refl 1470
law 1482
subst 1479 1470 0 1481 1483
refl 1476
law 1485
subst 1478 0 1470 1484 1486
= 1 1477
mul0 5
law 1489
subst 1488 1476 0 1490 1486
subst 268 1476 1471 1487 1491
mul0 59
law 1493
subst 1475 0 1471 1492 1494
mp 1472 1473 1495
* 315 6
= 1497 1
+ 82 69
* 315 5
+ 1500 315
= 1501 1
+ 83 69
* 102 69
+ 1504 315
= 1505 1
+ 59 5
* 17 1507
+ 69 17
* 102 1509
= 1510 209
* 17 6
= 1 1512
mulS 5 1
law 1514
refl 1464
law 1516
subst 1513 1464 1507 1515 1517
refl 1508
law 1519
subst 1511 1507 1464 1518 1520
= 1 1510
* 102 188
+ 1504 209
= 1523 1524
* 211 8
+ 326 297
= 1526 1527
all 1528
spec 74 17 254
spec 1529 59 1530
spec 1525 5 1531
subst 1522 1508 1503 1532 1520
subst 1506 1508 1465 1521 1533
+ 1 315
= 1501 1535
refl 1499
law 1537
subst 1536 82 83 254 1538
subst 1502 1503 1465 1534 1539
mulS 69 1
law 1541
subst 1498 1499 1465 1540 1542
intro 1543
gen 1544
mp 1468 1496 1545
gen 1546
gen 1547
mp 87 1462 1548
intro 1549
+ 102 17
* 1551 5
= 1552 1
* 1 18
* 5 1551
= 1555 1
* 1 17
+ 1557 64
* 5 102
* 5 17
+ 1559 1560
= 1561 1
+ 70 64
+ 499 1560
= 1564 500
spec 66 1 254
spec 65 5 1566
refl 1563
law 1568
subst 1565 64 59 1567 1569
+ 1 1560
= 1561 1571
spec 65 17 1566
refl 1558
law 1574
subst 1572 1557 70 1573 1575
subst 1562 1563 77 1570 1576
* 5 103
+ 1559 59
= 1578 1579
spec 74 1 254
spec 73 17 1581
spec 1580 5 1582
subst 1556 1558 77 1577 1583
* 1551 1
* 1 1551
= 1585 1586
spec 66 18 254
spec 1587 1 1588
subst 1553 1554 77 1584 1589
gen 1590
gen 1591
gen 1592
mp 81 1550 1593
intro 1594
* 17 1116
* 17 142
+ 69 1597
= 1596 1598
imp 72 1599
all 1600
* 5 933
+ 59 1476
= 1602 1603
ind 72
* 17 935
= 1606 1
= 69 1
+ 59 0
+ 69 0
= 1610 188
refl 1609
law 1612
subst 1611 0 1476 1491 1613
= 1 1610
add0 59
law 1616
subst 1615 1609 59 1617 1613
subst 1608 1609 1603 1614 1618
= 1606 70
refl 1602
law 1621
subst 1620 933 1 939 1622
subst 1607 59 1603 1619 1623
mp 1604 1605 1624
* 102 1130
= 1626 1
* 17 9
s 18
* 102 1629
= 1630 1
+ 68 17
* 102 18
+ 1633 102
= 1634 1
+ 71 17
+ 315 499
+ 1637 102
= 1638 1
+ 70 17
+ 69 1640
+ 499 102
+ 315 1642
= 1643 316
* 102 6
= 1 1645
mulS 17 1
law 1647
refl 1597
law 1649
subst 1646 1597 1640 1648 1650
refl 1641
law 1652
subst 1644 1640 1597 1651 1653
+ 1637 1
+ 315 500
= 1655 1656
* 211 102
+ 1658 5
+ 1659 1
+ 1658 8
= 1660 1661
all 1662
spec 23 69 254
spec 1663 70 1664
spec 1657 17 1665
subst 1639 1641 1598 1654 1666
= 1634 892
refl 1632
law 1669
subst 1668 68 71 254 1670
subst 1635 1636 1598 1667 1671
mulS 17 8
law 1673
subst 1631 1632 1598 1672 1674
= 1626 209
addS 5 1
law 1677
refl 1596
law 1679
subst 1676 1116 9 1678 1680
subst 1627 1628 1598 1675 1681
intro 1682
gen 1683
mp 1601 1625 1684
gen 1685
gen 1686
mp 75 1595 1687
intro 1688
* 142 5
= 1464 1690
imp 65 1691
all 1692
= 1470 48
ind 65
= 1476 1
* 0 5
= 1 1697
spec 49 1 254
refl 48
law 1700
subst 1698 48 0 1699 1701
subst 1696 0 48 1702 1481
mp 1694 1695 1703
= 1512 1
= 1509 1
+ 64 5
* 6 17
= 1 1708
spec 62 1 254
spec 61 5 1710
refl 1690
law 1712
subst 1709 1690 1707 1711 1713
= 1509 42
refl 1507
law 1716
subst 1715 59 64 254 1717
subst 1706 1707 1690 1714 1718
subst 1705 1507 1690 1719 1515
intro 1720
gen 1721
mp 1693 1704 1722
gen 1723
mp 67 1689 1724
intro 1725
* 6 142
+ 1464 142
= 1727 1728
imp 61 1729
all 1730
+ 1470 0
= 664 1732
ind 61
= 668 1
+ 1476 0
= 1 1736
add0 1470
law 1738
refl 1732
law 1740
subst 1737 1732 1470 1739 1741
subst 268 1470 1732 1742 1484
subst 1735 0 1732 1743 672
mp 1733 1734 1744
* 117 6
= 1746 1
* 117 5
+ 1748 117
= 1749 1
+ 60 6
+ 69 5
+ 1752 117
= 1753 1
+ 60 5
s 1755
+ 1752 17
s 1757
= 1758 1
+ 1507 1
s 1760
+ 1509 5
s 1762
= 1763 1
+ 1507 142
+ 1509 6
= 1766 1118
refl 1765
law 1768
subst 1767 1507 1464 1518 1769
= 1 1766
addS 1507 1
law 1772
subst 1771 1765 1761 1773 1769
subst 1764 1765 1728 1770 1774
= 1758 142
+ 1752 1
+ 188 5
= 1777 1778
+ 315 5
+ 1780 1
+ 316 5
= 1781 1782
all 1783
spec 29 59 254
spec 1784 1 1785
spec 1779 5 1786
refl 1756
law 1788
subst 1776 1755 1760 1787 1789
subst 1759 1761 1728 1775 1790
addS 60 5
law 1792
subst 1754 1756 1728 1791 1793
= 1749 1122
subst 1795 58 60 254 815
subst 1750 1751 1728 1794 1796
mulS 6 1
law 1798
subst 1747 813 1728 1797 1799
intro 1800
gen 1801
mp 1731 1745 1802
gen 1803
mp 63 1726 1804
intro 1805
* 51 142
= 1807 142
imp 56 1808
all 1809
* 51 0
= 1811 0
ind 56
mul0 51
law 1814
mp 1812 1813 1815
* 51 6
= 1817 1
+ 55 51
* 51 5
+ 1820 51
= 1821 1
+ 55 0
s 1823
+ 1820 0
s 1825
= 1826 1
s 55
s 1820
= 1829 142
refl 1828
law 1831
subst 1830 55 1 254 1832
= 1826 142
add0 55
law 1835
refl 1824
law 1837
subst 1834 1823 55 1836 1838
subst 1827 1828 142 1833 1839
addS 55 0
law 1841
subst 1822 1824 142 1840 1842
mulS 51 1
law 1844
subst 1818 1819 142 1843 1845
intro 1846
gen 1847
mp 1810 1816 1848
mp 57 1806 1849
intro 1850
* 5 51
= 1852 1
+ 1470 1
+ 1476 5
= 1855 1
= 1855 13
refl 1854
law 1858
subst 1857 1470 0 1481 1859
subst 1856 2 1 1457 1860
mulS 1 0
law 1862
subst 1853 1854 1 1861 1863
gen 1864
mp 54 1851 1865
intro 1866
* 0 142
= 1868 0
imp 49 1869
all 1870
* 0 0
= 1872 0
ind 49
mul0 0
law 1875
mp 1873 1874 1876
* 0 6
= 1878 1
+ 48 0
+ 1697 0
= 1881 1
add0 48
law 1883
subst 1882 48 0 254 1884
mulS 0 1
law 1886
subst 1879 1880 0 1885 1887
intro 1888
gen 1889
mp 1871 1877 1890
mp 50 1867 1891
intro 1892
= 103 25
= 102 17
imp 1894 1895
= 890 8
= 211 5
imp 1897 1898
all 1899
spec 40 17 254
spec 1900 5 1901
spec 1896 1 1902
= 883 1
= 1233 1
spec 14 5 928
subst 1905 13 8 1906 254
subst 1904 42 8 1907 1276
mp 36 1903 1908
intro 1909
gen 1910
gen 1911
gen 1912
mp 47 1893 1913
intro 1914
+ 17 142
= 1916 1116
imp 1917 37
imp 38 1918
all 1919
= 935 933
imp 1921 94
ind 38
= 17 1
subst 1447 933 1 939 254
subst 1924 935 1 1925 1139
intro 1926
mp 1922 1923 1927
= 1228 9
inj 25 8
law 1930
+ 102 6
= 1932 1
subst 1933 1116 9 1678 254
= 1 1932
addS 17 1
law 1936
refl 1916
law 1938
subst 1935 1916 1228 1937 1939
subst 1231 1916 9 1934 1940
mp 1929 1931 1941
mp 36 254 1942
intro 1943
intro 1944
gen 1945
mp 1920 1928 1946
gen 1947
gen 1948
mp 41 1915 1949
intro 1950
+ 102 18
= 1952 1
+ 1551 5
= 1954 1
+ 1398 1
+ 17 102
+ 1957 1
+ 17 103
= 1958 1959
spec 1384 17 1385
spec 1960 1 1961
= 1954 13
spec 1244 5 1245
refl 19
law 1965
subst 1963 18 1398 1964 1966
subst 1955 1956 31 1962 1967
= 1 1954
+ 1551 1
+ 102 25
= 1970 1971
= 1357 1336
all 1973
spec 23 17 254
spec 1974 5 1975
spec 1972 1 1976
subst 1969 19 20 1977 1966
subst 1953 19 31 1968 1978
gen 1979
gen 1980
gen 1981
mp 35 1951 1982
intro 1983
+ 17 13
+ 883 17
= 1 1986
spec 1974 1 1975
spec 1383 5 1988
refl 26
law 1990
subst 1987 26 1985 1989 1991
= 1952 103
refl 20
law 1994
subst 1993 8 13 1150 1995
subst 1953 1985 26 1992 1996
subst 1955 20 26 1997 1977
gen 1998
gen 1999
gen 2000
mp 30 1984 2001
intro 2002
+ 18 142
+ 17 1116
= 2004 2005
imp 21 2006
all 2007
+ 8 0
+ 5 933
= 2009 2010
ind 21
+ 18 0
= 2013 1
= 18 25
= 1 935
refl 933
law 2017
subst 2016 933 1 939 2018
refl 8
law 2020
subst 2015 1 933 2019 2021
add0 8
law 2023
subst 2014 8 2010 2022 2024
mp 2011 2012 2025
+ 1551 6
= 2027 1
s 19
s 1954
= 2030 1
s 20
s 1952
= 2033 1
+ 17 9
+ 102 1629
= 2036 103
= 1 1130
subst 2038 1116 9 1678 1197
refl 2035
law 2040
subst 2037 9 1116 2039 2041
= 1 2036
addS 17 8
law 2044
subst 2043 2035 2032 2045 2041
subst 2034 2035 2005 2042 2046
= 2030 142
refl 2029
law 2049
subst 2048 19 20 254 2050
subst 2031 2032 2005 2047 2051
addS 18 1
law 2053
subst 2028 2029 2005 2052 2054
intro 2055
gen 2056
mp 2008 2026 2057
gen 2058
gen 2059
mp 24 2003 2060
intro 2061
+ 142 5
= 1116 2063
imp 14 2064
all 2065
= 933 2
ind 14
+ 0 5
= 1 2069
refl 2
law 2071
subst 2070 2 1 1457 2072
subst 1445 1 2 2073 939
mp 2067 2068 2074
= 1629 1
s 13
+ 6 17
= 1 2078
spec 11 1 254
spec 10 5 2080
refl 2063
law 2082
subst 2079 2063 2077 2081 2083
= 1629 142
refl 9
law 2086
subst 2085 8 13 254 2087
subst 2076 2077 2063 2084 2088
subst 1131 9 2063 2089 1678
intro 2090
gen 2091
mp 2066 2075 2092
gen 2093
mp 16 2062 2094
intro 2095
+ 6 142
s 1116
= 2097 2098
imp 10 2099
all 2100
+ 142 0
= 2102 934
ind 10
+ 6 0
= 2105 1
subst 1044 1 933 2019 1067
add0 142
law 2108
subst 2106 142 934 2107 2109
mp 2103 2104 2110
+ 117 6
= 2112 1
s 7
s 1132
= 2115 1
s 9
s 1629
= 2118 142
refl 2117
law 2120
subst 2119 9 1116 2039 2121
= 2115 142
refl 2114
law 2124
subst 2123 7 9 254 2125
subst 2116 2117 2098 2122 2126
addS 6 1
law 2128
subst 2113 2114 2098 2127 2129
intro 2130
gen 2131
mp 2101 2111 2132
gen 2133
mp 12 2096 2134
intro 2135
+ 0 142
= 2137 142
imp 3 2138
all 2139
+ 0 0
= 2141 0
ind 3
add0 0
law 2144
mp 2142 2143 2145
+ 0 6
= 2147 1
s 2
s 2069
= 2150 142
refl 2149
law 2152
subst 2151 2 1 254 2153
addS 0 1
law 2155
subst 2148 2149 142 2154 2156
intro 2157
gen 2158
mp 2140 2146 2159
mp 4 2136 2160"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0)))))))) :=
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
