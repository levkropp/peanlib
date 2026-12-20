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
= 3 1
imp 2 4
s 1
+ 6 3
v n2
= 7 8
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 8
imp 16 10
all 17
imp 18 10
* 8 3
+ 20 0
= 21 1
imp 22 10
all 23
imp 24 10
imp 25 10
imp 19 26
imp 27 10
imp 13 28
imp 29 10
imp 5 30
imp 31 10
imp 32 4
all 33
all 34"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 94
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 142 94
imp 269 76
all 270
imp 271 76
* 94 1
+ 273 17
= 274 109
imp 275 76
all 276
imp 277 76
imp 278 76
imp 272 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
= 1 94
imp 262 286
= 7 94
imp 288 76
all 289
imp 290 76
+ 273 5
= 292 109
imp 293 76
all 294
imp 295 76
imp 296 76
imp 291 297
imp 298 76
imp 268 299
imp 300 76
imp 287 301
imp 302 76
imp 303 86
imp 285 304
all 305
all 306
all 307
all 308
= 5 0
= 0 0
imp 310 311
= 190 17
imp 313 76
all 314
imp 315 76
+ 63 0
= 317 0
imp 318 76
all 319
imp 320 76
imp 321 76
imp 316 322
imp 323 76
imp 316 324
imp 325 76
imp 312 326
imp 327 76
imp 310 164
+ 63 5
= 330 0
imp 331 76
all 332
imp 333 76
imp 334 76
imp 200 335
imp 336 76
imp 316 337
imp 338 76
imp 329 339
imp 340 76
imp 262 310
= 274 0
imp 343 76
all 344
imp 345 76
imp 346 76
imp 272 347
imp 348 76
imp 268 349
imp 350 76
imp 342 351
imp 352 76
imp 262 164
= 292 0
imp 355 76
all 356
imp 357 76
imp 358 76
imp 291 359
imp 360 76
imp 268 361
imp 362 76
imp 354 363
imp 364 76
imp 365 86
imp 353 366
= 94 0
imp 368 310
= 190 109
imp 370 76
all 371
imp 372 76
= 142 109
imp 374 76
all 375
imp 376 76
* 109 1
+ 378 17
= 379 0
imp 380 76
all 381
imp 382 76
imp 383 76
imp 377 384
imp 385 76
imp 373 386
imp 387 76
imp 369 388
imp 389 76
imp 368 164
= 7 109
imp 392 76
all 393
imp 394 76
+ 378 5
= 396 0
imp 397 76
all 398
imp 399 76
imp 400 76
imp 395 401
imp 402 76
imp 373 403
imp 404 76
imp 391 405
imp 406 76
imp 407 86
imp 390 408
all 409
all 367
all 411
hyp
spec 308 0 413
spec 412 5 414
spec 410 1 415
spec 367 0 416
mp 341 417 413
refl 0
law 419
intro 420
mp 312 413 421
mp 316 413 413
* 5 0
+ 424 0
= 425 0
spec 319 0 413
* 17 0
+ 428 0
= 429 1
+ 0 0
add0 0
law 432
+ 1 0
= 429 434
mul0 5
law 436
refl 425
law 438
subst 435 424 0 437 439
subst 430 431 0 433 440
mp 426 427 441
intro 442
mp 321 423 443
intro 444
intro 445
mp 325 422 446
intro 447
mp 328 418 448
intro 449
gen 450
gen 451
intro 452
imp 262 76
= 228 109
imp 455 76
all 456
imp 457 76
imp 458 276
imp 459 76
= 379 206
imp 461 76
all 462
imp 463 76
imp 464 76
imp 377 465
imp 466 76
= 94 17
imp 232 462
imp 469 76
imp 468 76
imp 86 471
= 205 206
imp 473 76
all 474
imp 475 76
+ 243 94
= 477 206
imp 478 76
imp 476 479
imp 480 76
+ 207 1
v n6
= 482 483
imp 484 76
all 485
imp 486 76
* 206 17
+ 488 109
= 489 483
imp 490 76
imp 487 491
imp 492 76
= 7 483
imp 494 76
all 495
imp 496 76
* 206 5
+ 498 1
= 499 483
imp 500 76
imp 497 501
imp 502 76
= 109 1
imp 504 76
imp 37 505
imp 506 76
imp 503 507
imp 493 508
s 483
+ 510 1
v n7
= 511 512
imp 513 76
all 514
imp 515 76
* 483 94
+ 517 206
= 518 512
imp 519 76
imp 516 520
imp 521 76
= 7 512
imp 523 76
all 524
imp 525 76
* 483 5
+ 527 1
= 528 512
imp 529 76
imp 526 530
imp 531 76
= 206 1
imp 533 76
imp 249 534
imp 535 76
imp 532 536
imp 522 537
all 538
v n8
= 228 540
imp 541 76
all 542
imp 543 76
* 512 109
+ 545 17
= 546 540
imp 547 76
imp 544 548
imp 549 76
= 7 540
imp 551 76
all 552
imp 553 76
* 512 5
+ 555 1
= 556 540
imp 557 76
imp 554 558
imp 559 76
= 109 5
imp 561 251
imp 562 76
imp 560 563
imp 550 564
all 565
all 566
v n9
= 228 568
imp 569 76
all 570
imp 571 76
* 540 94
+ 573 17
= 574 568
imp 575 76
imp 572 576
imp 577 76
= 7 568
imp 579 76
all 580
imp 581 76
* 540 5
+ 583 1
= 584 568
imp 585 76
imp 582 586
imp 587 76
imp 588 253
imp 578 589
all 590
all 591
all 592
v n10
= 234 594
imp 595 76
imp 232 596
imp 597 76
= 244 594
imp 599 76
imp 242 600
imp 601 76
imp 602 253
imp 598 603
all 604
all 605
all 606
all 607
spec 260 206 413
spec 608 109 609
spec 593 5 610
spec 567 94 611
spec 539 1 612
spec 509 17 613
mp 481 614 413
mp 470 615 413
mp 468 413 413
intro 617
intro 618
mp 472 616 619
intro 620
dne 621
intro 622
mp 232 413 413
mp 461 624 413
intro 625
mp 470 623 626
mp 468 413 627
intro 628
gen 629
mp 463 413 630
intro 631
dne 632
intro 633
mp 464 413 413
intro 635
intro 636
mp 466 413 637
intro 638
dne 639
mp 464 634 640
intro 641
mp 377 413 413
intro 643
intro 644
mp 466 413 645
intro 646
dne 647
mp 377 642 648
intro 649
= 5 109
imp 368 651
imp 373 467
imp 653 76
imp 652 654
mp 653 413 413
intro 656
intro 657
mp 655 413 658
intro 659
dne 660
= 0 94
imp 662 76
= 2 109
imp 664 76
all 665
imp 666 76
= 0 1
imp 668 76
imp 669 194
imp 84 670
spec 183 0 413
spec 671 94 672
spec 84 94 413
mp 667 673 674
subst 164 0 94 413 420
mp 368 413 676
intro 677
mp 663 675 678
mp 373 661 679
mp 467 650 680
intro 681
mp 458 413 413
mp 275 683 413
intro 684
mp 460 682 685
mp 37 413 686
intro 687
gen 688
mp 277 413 689
intro 690
dne 691
intro 692
mp 278 413 413
intro 694
intro 695
mp 280 413 696
intro 697
dne 698
mp 278 693 699
intro 700
mp 272 413 413
intro 702
intro 703
mp 280 413 704
intro 705
dne 706
mp 272 701 707
intro 708
mp 282 413 413
intro 710
intro 711
mp 284 413 712
intro 713
dne 714
= 0 17
imp 716 76
= 2 94
imp 718 76
all 719
imp 720 76
spec 671 17 672
spec 84 17 413
mp 721 722 723
subst 164 0 17 413 420
mp 262 413 725
intro 726
mp 717 724 727
mp 268 715 728
mp 281 709 729
mp 86 413 730
intro 731
= 1 5
mp 287 413 413
intro 734
intro 735
mp 302 413 736
intro 737
dne 738
mp 262 739 413
refl 1
law 741
subst 733 1 94 740 742
mp 264 413 413
intro 744
intro 745
mp 284 413 746
intro 747
dne 748
mp 262 749 413
subst 250 94 1 743 750
mp 86 413 751
intro 752
mp 454 732 753
intro 754
dne 755
intro 756
intro 757
gen 758
gen 759
gen 760
gen 761
mp 309 453 762
intro 763
= 206 166
imp 765 76
all 766
= 190 206
imp 768 76
all 769
imp 770 76
spec 195 109 413
= 190 227
imp 773 76
all 774
imp 775 76
= 190 204
imp 777 76
all 778
imp 779 76
= 205 5
imp 781 76
all 782
imp 783 76
imp 784 194
imp 780 785
imp 90 194
imp 316 787
all 788
spec 107 189 413
spec 789 141 790
spec 786 109 791
= 190 6
imp 793 76
all 794
imp 795 76
imp 84 796
spec 148 0 413
spec 797 17 798
mp 721 799 723
mp 776 792 800
intro 624
intro 802
mp 237 413 803
intro 804
dne 805
mp 232 801 806
mp 771 772 807
= 109 17
imp 249 76
imp 809 810
imp 811 76
= 205 6
imp 813 76
all 814
imp 815 76
* 166 109
+ 817 94
= 818 483
imp 819 76
imp 816 820
imp 821 76
* 166 17
+ 823 5
= 824 483
imp 825 76
imp 146 826
imp 827 76
= 95 206
imp 829 76
all 830
imp 831 76
+ 206 1
= 833 94
imp 834 76
all 835
imp 836 76
+ 483 1
= 838 5
imp 839 76
all 840
imp 841 76
= 8 483
imp 843 76
all 844
imp 845 76
imp 846 533
imp 842 847
spec 187 109 413
spec 848 17 849
= 228 141
imp 851 76
all 852
imp 853 76
* 6 94
+ 855 17
= 856 512
+ 51 109
= 858 512
= 8 109
imp 860 76
all 861
imp 862 76
imp 859 863
imp 857 864
imp 854 865
= 205 227
imp 867 76
all 868
imp 869 76
* 141 5
+ 871 94
= 872 540
* 141 1
+ 874 206
= 875 540
imp 876 177
imp 873 877
imp 870 878
all 879
= 482 204
imp 881 76
all 882
imp 883 76
* 227 5
+ 885 109
= 886 568
* 227 1
+ 888 17
= 889 568
imp 890 177
imp 887 891
imp 884 892
all 893
all 894
= 213 594
= 216 594
imp 897 177
imp 896 898
imp 211 899
all 900
all 901
all 902
v n11
= 213 904
= 216 904
imp 906 177
imp 905 907
imp 211 908
all 909
all 910
all 911
all 912
spec 225 483 413
spec 913 1 914
spec 903 5 915
spec 895 94 916
spec 880 17 917
spec 866 109 918
mp 146 919 413
mp 825 920 413
mp 819 921 413
mp 837 850 922
= 482 141
imp 924 76
all 925
imp 926 76
* 6 206
+ 928 109
= 929 512
+ 51 17
= 931 512
imp 932 846
imp 930 933
imp 927 934
= 511 227
imp 936 76
all 937
imp 938 76
+ 871 206
= 940 540
+ 874 94
= 942 540
imp 943 177
imp 941 944
imp 939 945
all 946
s 512
+ 948 1
= 949 204
imp 950 76
all 951
imp 952 76
+ 885 483
= 954 568
imp 955 891
imp 953 956
all 957
all 958
spec 903 94 915
spec 959 5 960
spec 947 109 961
spec 935 17 962
mp 816 963 413
mp 819 964 413
mp 825 965 413
mp 832 923 966
mp 809 413 967
+ 817 5
= 818 969
+ 1 109
= 971 42
imp 972 809
+ 1 206
= 974 13
= 206 5
imp 975 976
all 977
spec 46 94 413
spec 978 5 979
spec 973 817 980
= 929 1
= 512 1
= 856 931
= 1 206
refl 109
law 986
subst 985 109 17 967 987
refl 824
law 989
subst 984 17 109 988 990
= 1 856
subst 992 824 483 413 990
subst 983 824 969 991 993
subst 982 483 969 994 413
mp 970 981 995
mp 249 968 996
intro 997
intro 998
mp 825 413 413
intro 1000
intro 1001
mp 827 413 1002
intro 1003
dne 1004
mp 825 999 1005
intro 1006
mp 146 413 413
intro 1008
intro 1009
mp 827 413 1010
intro 1011
dne 1012
mp 146 1007 1013
intro 1014
= 228 5
imp 1016 76
all 1017
imp 1018 76
* 1 94
+ 1020 17
= 1021 512
imp 1022 76
imp 1019 1023
imp 1024 76
subst 1025 206 166 413 413
mp 828 1015 1026
intro 1027
mp 819 413 413
intro 1029
intro 1030
mp 821 413 1031
intro 1032
dne 1033
mp 819 1028 1034
intro 1035
mp 816 413 413
intro 1037
intro 1038
mp 821 413 1039
intro 1040
dne 1041
mp 816 1036 1042
intro 1043
= 482 5
imp 1045 76
all 1046
imp 1047 76
* 1 206
+ 1049 109
= 1050 512
imp 1051 76
imp 1048 1052
imp 1053 76
subst 1054 206 166 413 413
mp 822 1044 1055
mp 812 413 1056
intro 1057
gen 1058
mp 767 808 1059
intro 1060
dne 1061
intro 1062
intro 1063
gen 1064
gen 1065
gen 1066
gen 1067
gen 1068
gen 1069
mp 261 764 1070
intro 1071
* 207 17
+ 1073 109
s 1074
+ 1075 1
= 1076 1074
imp 1077 76
all 1078
imp 1079 76
spec 154 213 413
* 207 5
+ 1082 94
+ 1083 1
= 1084 1074
imp 1085 76
all 1086
imp 1087 76
= 1076 1083
imp 1089 76
all 1090
imp 1091 76
* 510 94
+ 1093 206
s 1094
+ 1095 1
* 510 17
+ 1097 109
= 1096 1098
imp 1099 76
all 1100
imp 1101 76
+ 1098 1
= 1103 5
imp 1104 76
all 1105
imp 1106 76
= 1096 5
imp 1108 76
all 1109
imp 1110 76
imp 1107 1111
imp 1102 1112
* 948 109
+ 1114 483
s 1115
+ 1116 1
= 1117 17
imp 1118 76
all 1119
imp 1120 76
= 1117 5
imp 1122 76
all 1123
imp 1124 76
imp 90 1125
imp 1121 1126
all 1127
s 213
spec 107 1129 413
spec 1128 216 1130
spec 1113 213 1131
+ 1073 207
+ 1133 1
= 1134 1083
imp 1135 76
all 1136
imp 1137 76
= 1076 1133
imp 1139 76
all 1140
imp 1141 76
+ 1093 510
= 1096 1143
imp 1144 76
all 1145
imp 1146 76
+ 1143 1
= 1148 5
imp 1149 76
all 1150
imp 1151 76
imp 1152 1111
imp 1147 1153
+ 212 204
spec 1128 1155 1130
spec 1154 216 1156
+ 1073 204
+ 1158 1
= 1159 1133
imp 1160 76
all 1161
imp 1162 76
= 1076 1158
imp 1164 76
all 1165
imp 1166 76
+ 1093 207
= 1096 1168
imp 1169 76
all 1170
imp 1171 76
+ 1168 1
= 1173 5
imp 1174 76
all 1175
imp 1176 76
imp 1177 1111
imp 1172 1178
+ 212 227
spec 1128 1180 1130
spec 1179 1155 1181
= 1129 1180
= 1075 1
imp 1184 1111
spec 92 1129 413
spec 1185 1180 1186
= 1 1158
addS 212 94
law 1189
refl 1180
law 1191
subst 1188 1180 1129 1190 1192
mp 1183 1187 1193
mp 1167 1182 1194
+ 1073 1
= 1196 1073
imp 1197 76
all 1198
imp 1199 76
+ 1093 1
= 1201 1093
imp 1202 76
all 1203
imp 1204 76
+ 1093 5
= 1173 1206
imp 1207 76
all 1208
imp 1209 76
imp 1048 1210
imp 1205 1211
+ 1114 1
= 1213 1114
imp 1214 76
all 1215
imp 1216 76
+ 1114 17
+ 1218 1
+ 1114 5
= 1219 1220
imp 1221 76
all 1222
imp 1223 76
imp 90 1224
imp 1217 1225
all 1226
s 540
* 1228 206
+ 1229 1
= 1230 94
imp 1231 76
all 1232
imp 1233 76
+ 1229 17
+ 1235 1
= 1236 117
imp 1237 76
all 1238
imp 1239 76
imp 90 1240
imp 1234 1241
all 1242
all 1243
spec 126 212 413
spec 1244 212 1245
spec 1227 227 1246
spec 1212 204 1247
spec 79 212 413
mp 1200 1248 1249
mp 211 1250 413
mp 1163 1195 1251
mp 1142 1157 1252
+ 1082 1
= 1254 1083
imp 1255 76
all 1256
imp 1257 76
= 1134 1082
imp 1259 76
all 1260
imp 1261 76
= 1148 1097
imp 1263 76
all 1264
imp 1265 76
+ 1097 1
= 1267 5
imp 1268 76
all 1269
imp 1270 76
imp 1271 1152
imp 1266 1272
+ 1114 948
+ 1274 1
= 1275 17
imp 1276 76
all 1277
imp 1278 76
= 1275 5
imp 1280 76
all 1281
imp 1282 76
imp 90 1283
imp 1279 1284
all 1285
spec 107 1155 413
spec 1286 215 1287
spec 1273 216 1288
* 207 141
+ 1290 1
= 1291 1082
imp 1292 76
all 1293
imp 1294 76
= 1134 1290
imp 1296 76
all 1297
imp 1298 76
* 510 227
= 1148 1300
imp 1301 76
all 1302
imp 1303 76
+ 1300 1
= 1305 5
imp 1306 76
all 1307
imp 1308 76
imp 1309 1152
imp 1304 1310
* 204 6
spec 1286 1312 1287
spec 1311 215 1313
= 1155 1312
= 1133 1
imp 1316 1152
spec 92 1155 413
spec 1317 1312 1318
= 1 1290
mulS 204 5
law 1321
refl 1312
law 1323
subst 1320 1312 1155 1322 1324
mp 1315 1319 1325
mp 1299 1314 1326
= 482 207
imp 1328 76
all 1329
imp 1330 76
= 511 510
imp 1332 76
all 1333
imp 1334 76
* 510 5
= 1305 1336
imp 1337 76
all 1338
imp 1339 76
imp 1019 1340
imp 1335 1341
= 949 948
imp 1343 76
all 1344
imp 1345 76
* 948 17
+ 1347 1
* 948 5
= 1348 1349
imp 1350 76
all 1351
imp 1352 76
imp 90 1353
imp 1346 1354
all 1355
+ 1228 1
= 1357 94
imp 1358 76
all 1359
imp 1360 76
* 1228 17
+ 1362 1
= 1363 130
imp 1364 76
all 1365
imp 1366 76
imp 90 1367
imp 1361 1368
all 1369
all 1370
spec 139 204 413
spec 1371 204 1372
spec 1356 6 1373
spec 1342 1 1374
spec 79 204 413
mp 1331 1375 1376
mp 159 1377 413
mp 1295 1327 1378
mp 1262 1289 1379
= 216 216
spec 1256 17 413
refl 216
law 1383
mp 1381 1382 1384
intro 1385
mp 1258 1380 1386
mp 1138 1253 1387
mp 1092 1132 1388
= 216 213
= 1083 1
imp 1391 1107
spec 92 216 413
spec 1392 213 1393
= 1 1074
refl 213
law 1396
subst 1395 213 206 413 1397
subst 1391 206 213 1398 413
mp 1390 1394 1399
mp 1088 1389 1400
mp 1080 1081 1401
intro 1402
imp 177 76
spec 202 1 413
spec 201 5 1405
mp 1404 1406 413
mp 159 1403 1407
intro 1408
dne 1409
intro 1410
intro 1411
intro 1412
gen 1413
gen 1414
gen 1415
gen 1416
gen 1417
gen 1418
mp 226 1072 1419
intro 1420
imp 733 76
spec 183 1 413
spec 182 5 1423
imp 103 76
= 8 94
imp 1426 76
all 1427
imp 1428 76
imp 1425 1429
spec 179 5 413
spec 1430 1 1431
mp 173 1432 413
mp 177 1424 1433
imp 250 103
spec 92 5 413
spec 1435 1 1436
subst 733 1 5 413 742
mp 86 1437 1438
mp 90 413 1439
intro 1440
mp 1422 1434 1441
intro 1442
gen 1443
gen 1444
mp 203 1421 1445
intro 1446
spec 171 1 413
imp 194 669
spec 162 0 413
spec 1449 1 1450
mp 194 1451 413
subst 733 1 0 413 742
mp 668 1452 1453
intro 1454
mp 165 1448 1455
intro 1456
gen 1457
mp 196 1447 1458
intro 1459
= 142 17
imp 1461 76
all 1462
imp 1463 76
spec 154 5 413
= 228 17
imp 1466 76
all 1467
imp 1468 76
imp 90 1019
imp 1469 1470
= 205 17
imp 1472 76
all 1473
imp 1474 76
imp 90 784
imp 1475 1476
all 1477
spec 107 6 413
spec 1478 1 1479
spec 1471 5 1480
imp 251 1019
imp 103 1482
spec 183 5 413
spec 1483 1 1484
mp 90 1485 413
mp 160 1486 413
mp 159 1481 1487
mp 177 1488 413
mp 1464 1465 1489
intro 1490
dne 1491
intro 1492
intro 1493
gen 1494
gen 1495
mp 188 1460 1496
intro 1497
mp 165 1448 413
= 205 94
imp 1500 76
all 1501
imp 1502 76
spec 1501 1 413
+ 204 5
= 1505 1
= 1 115
refl 117
law 1508
subst 1507 117 17 413 1509
refl 17
law 1511
subst 286 17 117 1510 1512
= 1505 110
= 1 17
refl 5
law 1516
subst 1515 5 166 413 1517
+ 1 94
+ 189 1519
+ 94 166
+ 109 6
= 1 1522
= 1522 1
+ 94 190
+ 189 5
+ 109 1526
= 1527 1
+ 189 95
+ 109 5
+ 189 1530
= 1531 190
= 110 971
spec 15 94 413
spec 1533 1 1534
refl 1529
law 1536
subst 1532 95 1519 1535 1537
+ 109 190
+ 189 110
= 1539 1540
+ 206 8
+ 5 833
= 1542 1543
all 1544
spec 34 94 413
spec 1545 189 1546
spec 1541 1 1547
subst 1528 1529 1520 1538 1548
= 1522 110
= 6 1
+ 1 189
spec 15 1 413
spec 14 189 1553
+ 5 189
= 1 1555
= 1555 1
s 434
+ 5 0
s 1559
= 1560 166
add0 1
law 1562
refl 1558
law 1564
subst 1561 434 1 1563 1565
addS 1 0
law 1567
subst 1557 1558 166 1566 1568
refl 1552
law 1570
subst 1556 1552 166 1569 1571
subst 1551 1552 190 1554 1572
refl 1521
law 1574
subst 1550 166 190 1573 1575
subst 1524 1525 1520 1549 1576
subst 1523 1521 1520 1577 1575
+ 189 94
+ 1579 1
+ 189 109
+ 1581 5
= 1582 1
+ 1581 1
= 1584 1540
+ 1526 1
+ 189 8
= 1586 1587
all 1588
spec 23 189 413
spec 1589 94 1590
spec 1585 1 1591
subst 1583 1529 1520 1538 1592
= 1505 13
= 204 1
+ 94 189
spec 1533 189 1534
+ 109 189
= 1 1598
= 1598 1
+ 94 0
s 1601
+ 109 0
s 1603
= 1604 166
add0 94
law 1606
refl 1602
law 1608
subst 1605 1601 94 1607 1609
addS 94 0
law 1611
subst 1600 1602 227 1610 1612
refl 1596
law 1614
subst 1599 1596 227 1613 1615
subst 1595 1596 1579 1597 1616
refl 228
law 1618
subst 1594 227 1579 1617 1619
subst 1506 1580 1520 1593 1620
subst 1506 1520 1521 1578 1621
subst 1514 166 5 1518 1622
subst 1506 117 17 1513 1623
mp 1466 1504 1624
intro 1625
mp 1503 413 1626
intro 1627
gen 1628
mp 169 1499 1629
intro 1630
dne 1631
mp 1469 413 1632
intro 1633
= 94 1
= 94 95
= 1 1601
+ 17 0
add0 17
law 1639
refl 1638
law 1641
subst 1637 1638 17 1640 1642
subst 1636 0 1 1453 1643
subst 1635 25 5 413 1644
mp 37 413 1645
intro 1646
dne 1647
mp 1469 413 1648
intro 1649
mp 165 1634 1650
intro 1651
dne 1652
mp 1469 413 1653
intro 1654
gen 1655
mp 89 413 1656
intro 1657
dne 1658
intro 1659
intro 1660
gen 1661
gen 1662
mp 184 1498 1663
intro 1664
imp 159 76
= 8 141
imp 1667 76
all 1668
imp 1669 76
imp 1666 1670
all 1671
imp 179 1672
all 1673
imp 84 76
= 8 0
imp 1676 76
all 1677
imp 1678 76
imp 1675 1679
all 1680
ind 179
spec 84 1 413
mp 84 413 1683
intro 1684
dne 1685
intro 1686
gen 1687
mp 1681 1682 1688
= 25 227
imp 1690 76
all 1691
imp 1692 76
= 8 204
imp 1694 76
all 1695
imp 1696 76
spec 148 1 413
spec 147 17 1698
= 110 5
imp 1700 76
all 1701
imp 1702 76
imp 1703 76
imp 1704 863
spec 1705 1 413
imp 1703 816
spec 148 17 413
spec 1707 1 1708
mp 103 1709 413
subst 784 166 5 1518 1710
mp 1469 413 1711
intro 1712
mp 1425 1706 1713
mp 1429 1699 1714
subst 1697 166 5 1518 1715
mp 1693 413 1716
intro 1717
gen 1718
mp 169 1499 1719
intro 1720
dne 1721
mp 1670 413 1722
intro 1723
= 8 227
imp 1725 76
all 1726
imp 1727 76
spec 84 6 413
subst 1728 0 1 1453 1729
mp 1670 413 1730
intro 1731
mp 165 1724 1732
intro 1733
dne 1734
intro 1735
gen 1736
intro 1737
gen 1738
mp 1674 1689 1739
mp 180 1665 1740
intro 1741
= 166 0
imp 1743 76
= 6 166
imp 1745 76
all 1746
imp 1747 76
imp 1744 1748
imp 171 1749
all 1750
imp 311 76
= 0 166
imp 1753 76
all 1754
imp 1755 76
imp 1752 1756
ind 171
mp 311 413 420
intro 1759
dne 1760
intro 1761
mp 1757 1758 1762
= 166 166
spec 1746 1 413
refl 166
law 1766
mp 1764 1765 1767
intro 1768
intro 1769
intro 1770
gen 1771
mp 1751 1763 1772
mp 172 1742 1773
intro 1774
mp 159 1481 413
spec 92 1 413
spec 91 5 1777
subst 1515 5 1 413 1517
mp 733 1778 1779
mp 177 1776 1780
mp 1464 1465 1781
intro 1782
intro 1783
gen 1784
gen 1785
mp 163 1775 1786
intro 1787
nz 1
law 1789
+ 5 166
= 1791 1559
+ 1 6
= 1793 434
= 6 0
imp 1794 1795
+ 1 141
= 1797 13
= 141 5
imp 1798 1799
all 1800
spec 46 166 413
spec 1801 0 1802
spec 1796 5 1803
+ 17 6
= 1805 1
+ 141 5
= 1807 1
= 1 1638
add0 5
law 1810
refl 1559
law 1812
subst 1809 1559 5 1811 1813
subst 1808 5 1559 1814 413
+ 189 13
= 1 1807
+ 189 17
+ 1818 5
= 1819 1
+ 189 18
= 1821 190
= 25 42
spec 15 5 413
spec 1823 1 1824
refl 1587
law 1826
subst 1822 8 13 1825 1827
+ 1818 1
+ 189 25
= 1829 1830
spec 1589 5 1590
spec 1831 1 1832
subst 1820 1587 1816 1828 1833
= 1807 13
= 141 1
spec 1823 189 1824
+ 17 189
= 1 1838
= 1838 1
s 1638
= 1841 166
refl 1560
law 1843
subst 1842 1559 5 1811 1844
addS 5 0
law 1846
subst 1840 1560 6 1845 1847
refl 1555
law 1849
subst 1839 1555 6 1848 1850
subst 1836 1555 1526 1837 1851
refl 7
law 1853
subst 1835 6 1526 1852 1854
subst 1808 1586 1816 1834 1855
subst 1817 7 1816 1856 1854
+ 5 190
+ 17 1526
= 1859 1
+ 17 190
= 1861 1830
+ 94 8
+ 5 95
= 1863 1864
all 1865
spec 34 5 413
spec 1866 189 1867
spec 1862 1 1868
subst 1860 1587 1816 1828 1869
= 1805 25
refl 1791
law 1872
subst 1871 166 190 1573 1873
subst 1806 1858 1816 1870 1874
subst 1806 1816 7 1857 1875
subst 1806 7 1559 1815 1876
mp 1792 1804 1877
mp 1743 1790 1878
mp 76 413 1879
intro 1880
gen 1881
mp 152 413 1882
intro 1883
dne 1884
intro 1885
gen 1886
mp 155 1788 1887
intro 1888
spec 852 1 413
+ 227 5
= 1891 166
= 1 117
refl 25
law 1894
subst 1893 25 5 413 1895
subst 1515 5 25 1896 1517
= 1891 1
+ 189 42
s 25
s 117
= 1 1901
= 1901 1
+ 42 189
+ 5 94
+ 1905 189
= 1906 1
+ 1 1818
= 1858 1587
spec 34 1 413
spec 33 189 1910
spec 1909 17 1911
+ 1 1838
+ 5 1596
= 1914 8
= 95 1519
spec 15 17 413
spec 1916 189 1917
refl 1913
law 1919
subst 1915 1838 1818 1918 1920
+ 1905 1
= 1922 1864
spec 23 1 413
spec 22 17 1924
spec 1923 189 1925
subst 1907 1913 1908 1921 1926
subst 1907 1908 1899 1912 1927
s 42
= 1 1906
+ 42 0
s 1931
+ 1905 0
s 1933
= 1934 166
add0 42
law 1936
refl 1932
law 1938
subst 1935 1931 42 1937 1939
addS 42 0
law 1941
subst 1907 1932 1929 1940 1942
refl 1904
law 1944
subst 1930 1904 1929 1943 1945
= 1901 166
spec 1916 1 1917
refl 1900
law 1949
subst 1947 25 42 1948 1950
subst 1903 1929 1904 1946 1951
subst 1903 1904 1899 1928 1952
subst 1902 1900 1899 1953 1950
+ 1579 5
= 1955 1
+ 189 117
= 1957 190
refl 1830
law 1959
subst 1958 25 42 1948 1960
= 1580 1529
spec 1589 17 1590
spec 1962 1 1963
subst 1956 1830 1899 1961 1964
= 1891 13
= 227 1
= 1 1596
= 1596 1
= 1602 166
refl 1841
law 1971
subst 1970 1638 17 1640 1972
addS 17 0
law 1974
subst 1969 1841 141 1973 1975
refl 1838
law 1977
subst 1968 1838 141 1976 1978
subst 1967 1838 1818 1918 1979
refl 142
law 1981
subst 1966 141 1818 1980 1982
subst 1898 1829 1899 1965 1983
subst 1898 1899 1900 1954 1984
subst 1892 25 5 1897 1985
mp 143 1890 1986
intro 1987
mp 854 413 1988
intro 1989
gen 1990
mp 89 413 1991
intro 1992
dne 1993
intro 1994
gen 1995
gen 1996
mp 149 1889 1997
intro 1998
* 206 94
+ 2000 1
= 2001 128
imp 2002 76
all 2003
imp 2004 76
* 483 109
+ 2006 1
= 2007 2000
imp 2008 76
all 2009
imp 2010 76
* 5 94
+ 2012 378
+ 2000 2013
= 2014 128
spec 2009 2013 413
* 17 109
+ 2017 57
+ 2006 2018
= 2019 1020
+ 206 5
+ 483 17
= 1 2022
refl 2021
law 2024
subst 2023 2021 109 413 2025
subst 985 109 2021 2026 987
* 2022 5
+ 2017 2028
+ 2006 2029
* 2022 1
= 2030 2031
= 1 1530
refl 95
law 2034
subst 2033 95 17 413 2035
subst 286 17 95 2036 1512
= 2030 1
* 94 206
+ 2012 2039
+ 1049 2040
+ 57 2041
* 2021 95
* 2022 1530
= 1 2044
= 2044 1
+ 5 206
* 2047 1519
+ 17 483
+ 5 109
* 2049 2050
= 2051 1
+ 57 2012
+ 1049 2039
+ 2053 2054
* 5 17
+ 2056 2017
* 5 483
* 109 483
+ 2058 2059
+ 2057 2060
= 2061 1
+ 2012 2054
+ 57 2063
+ 2017 2060
+ 2056 2065
+ 2056 1
= 2066 2067
+ 2058 1
+ 2017 2069
+ 2017 1
+ 2058 2071
= 2070 2072
+ 2039 8
+ 2039 1
+ 5 2075
= 2074 2076
all 2077
spec 34 2012 413
spec 2078 1049 2079
spec 2073 2039 2080
refl 2064
law 2082
subst 2068 2063 2041 2081 2083
+ 2057 1
+ 2056 2071
= 2085 2086
* 17 94
+ 2088 5
+ 2089 1
+ 2088 8
= 2090 2091
all 2092
spec 23 57 413
spec 2093 2012 2094
spec 2087 2054 2095
subst 2062 2064 2042 2084 2096
* 5 1519
* 206 1519
+ 2098 2099
* 17 2050
* 483 2050
+ 2101 2102
= 2103 1
+ 2053 2099
+ 2057 2102
= 2106 2085
= 2102 1
* 206 1
+ 2109 2000
+ 527 2006
= 2111 1
+ 1049 2000
+ 2058 2006
= 2114 2069
* 483 1
* 1 483
= 2116 2117
spec 59 206 413
spec 2118 94 2119
refl 2113
law 2121
subst 2115 2000 2039 2120 2122
+ 1 2006
= 2111 2124
spec 2118 1 2119
refl 2110
law 2127
subst 2125 2109 1049 2126 2128
subst 2112 2113 2054 2123 2129
* 483 8
+ 527 2116
= 2131 2132
* 512 8
* 512 1
+ 555 2135
= 2134 2136
all 2137
spec 67 206 413
spec 2138 1 2139
spec 2133 94 2140
subst 2108 2110 2054 2130 2141
refl 2105
law 2143
subst 2107 2099 2054 2142 2144
+ 1 2102
= 2103 2146
= 2101 1
+ 52 2012
+ 62 2017
+ 1 2017
= 2150 2151
* 1 17
= 63 2153
spec 59 5 413
spec 2154 1 2155
refl 2149
law 2157
subst 2152 52 57 2156 2158
* 94 8
+ 130 273
= 2160 2161
all 2162
spec 67 5 413
spec 2163 1 2164
spec 65 94 2165
subst 2148 2149 2053 2159 2166
refl 2100
law 2168
subst 2147 2098 2053 2167 2169
subst 2104 2105 2055 2145 2170
* 2049 1
+ 63 2116
= 2172 2173
* 117 1
+ 273 52
= 2175 2176
all 2177
spec 73 5 413
spec 2178 206 2179
spec 2174 1519 2180
subst 2052 2100 2055 2171 2181
subst 2052 2055 2042 2097 2182
* 2047 95
* 2049 1530
= 2185 2172
refl 2184
law 2187
subst 2186 95 1519 1535 2188
* 1 1530
= 2044 2190
+ 1 483
= 838 2192
spec 15 206 413
spec 2193 5 2194
refl 2043
law 2196
subst 2191 2021 2047 2195 2197
subst 2046 2184 2048 2189 2198
subst 2046 2048 2042 2183 2199
subst 2045 2043 2042 2200 2197
+ 1049 2012
+ 57 2202
+ 2039 2203
+ 2058 2017
+ 2056 2205
+ 2059 2206
= 2207 1
+ 2039 2202
+ 57 2209
+ 2059 2205
+ 2056 2211
= 2212 2067
= 2211 1
+ 2039 2012
+ 1049 2215
+ 2059 2017
+ 2058 2217
= 2218 2069
+ 2059 1
+ 1 2059
= 2220 2221
spec 15 2039 413
spec 2222 2012 2223
refl 2216
law 2225
subst 2219 2215 2040 2224 2226
+ 2059 2069
+ 2058 2220
= 2228 2229
* 206 512
+ 2231 8
+ 2231 1
+ 5 2233
= 2232 2234
all 2235
spec 34 2039 413
spec 2236 1049 2237
spec 2230 2012 2238
subst 2214 2216 2041 2227 2239
refl 2210
law 2241
subst 2213 2209 2041 2240 2242
+ 2059 2067
+ 2056 2220
= 2244 2245
spec 2236 57 2237
spec 2246 2202 2247
subst 2208 2210 2042 2243 2248
* 2021 1
+ 2012 2250
+ 2039 2251
+ 2059 2029
= 2253 2220
= 2029 1
+ 57 1049
+ 2012 2256
+ 2056 2058
+ 2017 2258
= 2259 1
+ 2012 1049
+ 57 2261
+ 2017 2058
+ 2056 2263
= 2264 2067
= 2071 2151
spec 15 2012 413
spec 2266 1049 2267
refl 2262
law 2269
subst 2265 2261 2202 2268 2270
+ 2017 2067
= 2272 2086
spec 2078 57 2079
spec 2273 1049 2274
subst 2260 2262 2203 2271 2275
= 2029 2071
= 2028 1
* 2047 1
* 2049 5
= 2280 1
+ 52 2109
+ 62 527
= 2283 1
+ 57 2109
+ 2056 527
= 2286 2067
refl 2285
law 2288
subst 2287 2109 1049 2126 2289
+ 1 527
= 2283 2291
refl 2282
law 2293
subst 2292 52 57 2156 2294
subst 2284 2285 2256 2290 2295
spec 2174 1 2180
subst 2281 2282 2256 2296 2297
= 2028 57
refl 2250
law 2300
subst 2299 2021 2047 2195 2301
subst 2278 2279 2256 2298 2302
refl 2251
law 2304
subst 2277 2250 2256 2303 2305
subst 2255 2257 2203 2276 2306
refl 2252
law 2308
subst 2254 2251 2203 2307 2309
+ 1 2029
= 2030 2311
+ 2000 2251
refl 2313
law 2314
subst 2312 2000 2039 2120 2315
subst 2038 2252 2204 2310 2316
subst 2038 2204 2042 2249 2317
subst 2038 2042 2043 2201 2318
subst 2032 95 17 2037 2319
subst 2020 2021 109 2027 2320
mp 2015 2016 2321
intro 2322
mp 2011 413 2323
intro 2324
gen 2325
mp 98 413 2326
intro 2327
dne 2328
mp 2005 413 2329
intro 2330
gen 2331
mp 113 413 2332
intro 2333
dne 2334
intro 2335
intro 2336
gen 2337
gen 2338
gen 2339
gen 2340
mp 140 1999 2341
intro 2342
+ 206 94
+ 2344 1
= 2345 115
imp 2346 76
all 2347
imp 2348 76
+ 483 109
+ 2350 1
= 2351 2344
imp 2352 76
all 2353
imp 2354 76
+ 2344 8
= 2356 115
spec 2353 8 413
+ 2350 18
= 2359 1519
+ 2022 1
= 2359 2361
= 2359 1
+ 94 206
+ 5 2364
+ 1 2365
+ 2021 95
+ 2022 1530
= 1 2368
= 2368 1
+ 2047 1519
+ 2049 2050
= 2372 1
+ 1 2364
+ 5 2374
spec 1866 1 1867
spec 32 2364 2376
+ 206 1519
+ 5 2378
+ 483 2050
+ 17 2380
= 2381 25
= 2380 1
+ 1 2344
+ 5 2350
= 2385 8
spec 2193 94 2194
refl 2384
law 2388
subst 2386 2344 2364 2387 2389
+ 483 8
+ 5 838
= 2391 2392
+ 512 8
+ 512 1
+ 5 2395
= 2394 2396
all 2397
spec 34 206 413
spec 2398 1 2399
spec 2393 94 2400
subst 2383 2384 2374 2390 2401
refl 2379
law 2403
subst 2382 2378 2374 2402 2404
+ 2049 1
+ 17 838
= 2406 2407
+ 117 1
= 2409 1863
all 2410
spec 23 5 413
spec 2411 206 2412
spec 2408 1519 2413
subst 2373 2379 2375 2405 2414
subst 2373 2375 2366 2377 2415
+ 2047 95
+ 2049 1530
= 2418 2406
refl 2417
law 2420
subst 2419 95 1519 1535 2421
+ 1 1530
= 2368 2423
refl 2367
law 2425
subst 2424 2021 2047 2195 2426
subst 2370 2417 2371 2422 2427
subst 2370 2371 2366 2416 2428
subst 2369 2367 2366 2429 2426
+ 2364 13
+ 109 483
+ 5 17
+ 2432 2433
= 2434 1
+ 1 2047
+ 94 2436
+ 5 2049
+ 109 2438
= 2439 1
+ 94 2047
+ 1 2441
+ 109 2049
+ 5 2443
= 2444 8
+ 109 25
+ 17 110
= 2446 2447
spec 1545 5 1546
spec 2448 206 2449
refl 2442
law 2451
subst 2445 2441 2365 2450 2452
+ 109 8
+ 5 110
= 2454 2455
spec 1545 1 1546
spec 2456 2047 2457
subst 2440 2442 2366 2453 2458
+ 206 13
+ 94 2460
+ 483 2433
+ 109 2462
= 2463 110
= 2462 1
+ 1 2021
+ 5 2022
= 2467 8
refl 2466
law 2469
subst 2468 2021 2047 2195 2470
spec 2393 5 2400
subst 2465 2466 2436 2471 2472
refl 2461
law 2474
subst 2464 2460 2436 2473 2475
+ 2432 1
+ 109 838
= 2477 2478
+ 2021 1
= 2480 1542
all 2481
spec 23 94 413
spec 2482 206 2483
spec 2479 13 2484
subst 2435 2461 2437 2476 2485
subst 2435 2437 2366 2459 2486
+ 2364 8
+ 2432 18
= 2489 2477
refl 2488
law 2491
subst 2490 8 13 1825 2492
+ 1 18
= 2359 2494
refl 2356
law 2496
subst 2495 2344 2364 2387 2497
subst 2363 2488 2431 2493 2498
subst 2363 2431 2366 2487 2499
subst 2363 2366 2367 2430 2500
subst 2362 95 17 2037 2501
subst 2360 2021 109 2027 2502
mp 2357 2358 2503
intro 2504
mp 2355 413 2505
intro 2506
gen 2507
mp 98 413 2508
intro 2509
dne 2510
mp 2349 413 2511
intro 2512
gen 2513
mp 113 413 2514
intro 2515
dne 2516
intro 2517
intro 2518
gen 2519
gen 2520
gen 2521
gen 2522
mp 127 2343 2523
intro 2524
= 110 17
imp 2526 76
all 2527
imp 2528 76
= 2454 17
spec 835 8 413
+ 206 18
= 2532 1
= 2532 13
= 1 109
+ 206 17
= 1 2536
refl 1530
law 2538
subst 2537 1530 94 413 2539
refl 94
law 2541
subst 2535 94 1530 2540 2542
+ 1 2050
+ 1530 1
+ 2536 5
= 1 2546
= 2546 1
+ 2050 1
+ 17 206
+ 2550 5
= 2551 1
+ 5 971
spec 32 109 2376
+ 17 2021
= 2555 25
= 833 974
spec 15 109 413
spec 2557 1 2558
refl 2455
law 2560
subst 2556 110 971 2559 2561
+ 2550 1
+ 17 833
= 2563 2564
spec 2411 109 2412
spec 2565 1 2566
subst 2552 2455 2553 2562 2567
subst 2552 2553 2544 2554 2568
= 2546 13
spec 2557 5 2558
refl 2545
law 2572
subst 2570 1530 2050 2571 2573
subst 2548 2549 2544 2569 2574
subst 2547 2545 2544 2575 2573
+ 109 13
+ 206 2433
= 2578 1
+ 5 2536
= 2580 8
refl 2423
law 2582
subst 2581 1530 2050 2571 2583
all 2393
spec 34 109 413
spec 2585 1 2586
spec 1544 5 2587
subst 2579 2423 2544 2584 2588
= 2532 833
refl 2454
law 2591
subst 2590 8 13 1825 2592
subst 2533 2577 2544 2589 2593
subst 2533 2544 2545 2576 2594
subst 2534 1530 94 2543 2595
subst 2533 95 17 2037 2596
mp 2530 2531 2597
intro 2598
mp 837 413 2599
intro 2600
gen 2601
mp 98 413 2602
intro 2603
dne 2604
mp 2529 413 2605
intro 2606
gen 2607
mp 98 413 2608
intro 2609
dne 2610
intro 2611
intro 2612
gen 2613
gen 2614
gen 2615
mp 108 2525 2616
intro 2617
= 1559 1
spec 88 0 413
= 1638 1
subst 2621 5 1 413 1811
mp 2619 2620 2622
intro 2623
intro 2624
gen 2625
gen 2626
mp 93 2618 2627
intro 2628
spec 82 1 413
spec 3 1 413
mp 3 2630 2631
intro 2632
gen 2633
mp 85 2629 2634
intro 2635
= 434 1
spec 77 0 413
mp 2637 2638 1563
intro 2639
gen 2640
mp 80 2636 2641
intro 2642
+ 94 17
* 2644 5
= 2645 1
* 1 18
* 5 2644
= 2648 1
+ 2153 57
+ 2012 2056
= 2651 1
+ 63 57
+ 130 2056
+ 130 1
= 2654 2655
spec 59 1 413
spec 58 5 2657
refl 2653
law 2659
subst 2656 57 52 2658 2660
+ 1 2056
= 2651 2662
spec 58 17 2657
refl 2650
law 2665
subst 2663 2153 63 2664 2666
subst 2652 2653 70 2661 2667
* 5 95
+ 2012 52
= 2669 2670
spec 67 1 413
spec 66 17 2672
spec 2671 5 2673
subst 2649 2650 70 2668 2674
* 2644 1
* 1 2644
= 2676 2677
spec 59 18 413
spec 2678 1 2679
subst 2646 2647 70 2675 2680
gen 2681
gen 2682
gen 2683
mp 74 2643 2684
intro 2685
* 17 1791
* 17 166
+ 62 2688
= 2687 2689
imp 65 2690
all 2691
* 5 434
+ 52 424
= 2693 2694
ind 65
* 17 1559
= 2697 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2701 2702
= 1 428
refl 424
law 2705
subst 2704 424 0 437 2706
refl 2700
law 2708
subst 2703 0 424 2707 2709
= 1 2701
add0 52
law 2712
subst 2711 2700 52 2713 2709
subst 2699 2700 2694 2710 2714
= 2697 63
refl 2693
law 2717
subst 2716 434 1 1563 2718
subst 2698 52 2694 2715 2719
mp 2695 2696 2720
* 94 1805
= 2722 1
* 17 9
s 18
* 94 2725
= 2726 1
+ 61 17
* 94 18
+ 2729 94
= 2730 1
+ 64 17
* 94 17
+ 2733 130
+ 2734 94
= 2735 1
+ 63 17
+ 62 2737
+ 130 94
+ 2733 2739
+ 2733 1
= 2740 2741
* 94 6
= 1 2743
mulS 17 1
law 2745
refl 2688
law 2747
subst 2744 2688 2737 2746 2748
refl 2738
law 2750
subst 2742 2737 2688 2749 2751
+ 2734 1
+ 2733 2655
= 2753 2754
+ 233 5
+ 2756 1
+ 233 8
= 2757 2758
all 2759
spec 23 62 413
spec 2760 63 2761
spec 2755 17 2762
subst 2736 2738 2689 2752 2763
= 2730 1519
refl 2728
law 2766
subst 2765 61 64 413 2767
subst 2731 2732 2689 2764 2768
mulS 17 8
law 2770
subst 2727 2728 2689 2769 2771
= 2722 273
addS 5 1
law 2774
refl 2687
law 2776
subst 2773 1791 9 2775 2777
subst 2723 2724 2689 2772 2778
intro 2779
gen 2780
mp 2692 2721 2781
gen 2782
gen 2783
mp 68 2686 2784
intro 2785
* 5 166
* 166 5
= 2787 2788
imp 58 2789
all 2790
* 1 0
= 2792 48
ind 58
= 424 1
* 0 5
= 1 2796
spec 49 1 413
refl 48
law 2799
subst 2797 48 0 2798 2800
mul0 1
law 2802
subst 2795 0 48 2801 2803
mp 2793 2794 2804
* 17 6
= 2806 1
+ 52 5
+ 62 17
= 2809 1
+ 57 5
* 6 17
= 1 2812
spec 55 1 413
spec 54 5 2814
refl 2788
law 2816
subst 2813 2788 2811 2815 2817
= 2809 42
refl 2808
law 2820
subst 2819 52 57 413 2821
subst 2810 2811 2788 2818 2822
mulS 5 1
law 2824
subst 2807 2808 2788 2823 2825
intro 2826
gen 2827
mp 2791 2805 2828
gen 2829
mp 60 2786 2830
intro 2831
* 6 166
+ 2787 166
= 2833 2834
imp 54 2835
all 2836
* 166 0
+ 2792 0
= 2838 2839
ind 54
* 6 0
= 2842 1
= 1 425
add0 2792
law 2845
refl 2839
law 2847
subst 2844 2839 2792 2846 2848
= 1 424
refl 2792
law 2851
subst 2850 2792 0 2803 2852
subst 668 2792 2839 2849 2853
mul0 166
law 2855
subst 2843 0 2839 2854 2856
mp 2840 2841 2857
* 141 6
= 2859 1
+ 51 6
+ 871 141
= 2862 1
+ 53 6
+ 62 5
+ 2865 141
= 2866 1
+ 53 5
s 2868
+ 2865 17
s 2870
= 2871 1
+ 2808 1
s 2873
+ 2809 5
s 2875
= 2876 1
+ 2808 166
+ 2809 6
= 2879 1793
= 1 2806
refl 2787
law 2882
subst 2881 2787 2808 2825 2883
refl 2878
law 2885
subst 2880 2808 2787 2884 2886
= 1 2879
addS 2808 1
law 2889
subst 2888 2878 2874 2890 2886
subst 2877 2878 2834 2887 2891
= 2871 166
+ 2865 1
+ 2702 5
= 2894 2895
+ 2733 5
+ 2897 1
+ 2741 5
= 2898 2899
all 2900
spec 29 52 413
spec 2901 1 2902
spec 2896 5 2903
refl 2869
law 2905
subst 2893 2868 2873 2904 2906
subst 2872 2874 2834 2892 2907
addS 53 5
law 2909
subst 2867 2869 2834 2908 2910
= 2862 1797
refl 2861
law 2913
subst 2912 51 53 413 2914
subst 2863 2864 2834 2911 2915
mulS 6 1
law 2917
subst 2860 2861 2834 2916 2918
intro 2919
gen 2920
mp 2837 2858 2921
gen 2922
mp 56 2832 2923
intro 2924
* 0 166
= 2926 0
imp 49 2927
all 2928
* 0 0
= 2930 0
ind 49
mul0 0
law 2933
mp 2931 2932 2934
* 0 6
= 2936 1
+ 48 0
+ 2796 0
= 2939 1
add0 48
law 2941
subst 2940 48 0 413 2942
mulS 0 1
law 2944
subst 2937 2938 0 2943 2945
intro 2946
gen 2947
mp 2929 2935 2948
mp 50 2925 2949
intro 2950
= 95 25
imp 2952 468
= 110 8
imp 2954 561
all 2955
spec 40 17 413
spec 2956 5 2957
spec 2953 1 2958
= 117 1
= 1905 1
spec 14 5 1553
subst 2961 13 8 2962 413
subst 2960 42 8 2963 1948
mp 36 2959 2964
intro 2965
gen 2966
gen 2967
gen 2968
mp 47 2951 2969
intro 2970
+ 17 166
= 2972 1791
imp 2973 37
imp 38 2974
all 2975
= 1559 434
imp 2977 86
ind 38
subst 2621 434 1 1563 413
subst 250 1559 1 2980 1814
intro 2981
mp 2978 2979 2982
= 1900 9
inj 25 8
law 2985
+ 94 6
= 2987 1
subst 2988 1791 9 2775 413
= 1 2987
addS 17 1
law 2991
refl 2972
law 2993
subst 2990 2972 1900 2992 2994
subst 1903 2972 9 2989 2995
mp 2984 2986 2996
mp 36 413 2997
intro 2998
intro 2999
gen 3000
mp 2976 2983 3001
gen 3002
gen 3003
mp 41 2971 3004
intro 3005
+ 94 18
= 3007 1
+ 2644 5
= 3009 1
+ 2433 1
+ 17 94
+ 3012 1
+ 17 95
= 3013 3014
spec 2411 17 2412
spec 3015 1 3016
= 3009 13
spec 1916 5 1917
refl 19
law 3020
subst 3018 18 2433 3019 3021
subst 3010 3011 31 3017 3022
= 1 3009
+ 2644 1
+ 94 25
= 3025 3026
= 2545 2454
all 3028
spec 23 17 413
spec 3029 5 3030
spec 3027 1 3031
subst 3024 19 20 3032 3021
subst 3008 19 31 3023 3033
gen 3034
gen 3035
gen 3036
mp 35 3006 3037
intro 3038
+ 17 13
+ 117 17
= 1 3041
spec 3029 1 3030
spec 2410 5 3043
refl 26
law 3045
subst 3042 26 3040 3044 3046
= 3007 95
refl 20
law 3049
subst 3048 8 13 1825 3050
subst 3008 3040 26 3047 3051
subst 3010 20 26 3052 3032
gen 3053
gen 3054
gen 3055
mp 30 3039 3056
intro 3057
+ 18 166
+ 17 1791
= 3059 3060
imp 21 3061
all 3062
+ 8 0
+ 5 434
= 3064 3065
ind 21
+ 18 0
= 3068 1
= 18 25
= 1 1559
refl 434
law 3072
subst 3071 434 1 1563 3073
refl 8
law 3075
subst 3070 1 434 3074 3076
add0 8
law 3078
subst 3069 8 3065 3077 3079
mp 3066 3067 3080
+ 2644 6
= 3082 1
s 19
s 3009
= 3085 1
s 20
s 3007
= 3088 1
+ 17 9
+ 94 2725
= 3091 95
= 1 1805
subst 3093 1791 9 2775 1873
refl 3090
law 3095
subst 3092 9 1791 3094 3096
= 1 3091
addS 17 8
law 3099
subst 3098 3090 3087 3100 3096
subst 3089 3090 3060 3097 3101
= 3085 166
refl 3084
law 3104
subst 3103 19 20 413 3105
subst 3086 3087 3060 3102 3106
addS 18 1
law 3108
subst 3083 3084 3060 3107 3109
intro 3110
gen 3111
mp 3063 3081 3112
gen 3113
gen 3114
mp 24 3058 3115
intro 3116
+ 166 5
= 1791 3118
imp 14 3119
all 3120
= 434 2
ind 14
+ 0 5
= 1 3124
refl 2
law 3126
subst 3125 2 1 2631 3127
subst 2619 1 2 3128 1563
mp 3122 3123 3129
= 2725 1
s 13
+ 6 17
= 1 3133
spec 11 1 413
spec 10 5 3135
refl 3118
law 3137
subst 3134 3118 3132 3136 3138
= 2725 166
refl 9
law 3141
subst 3140 8 13 413 3142
subst 3131 3132 3118 3139 3143
subst 1806 9 3118 3144 2775
intro 3145
gen 3146
mp 3121 3130 3147
gen 3148
mp 16 3117 3149
intro 3150
+ 6 166
s 1791
= 3152 3153
imp 10 3154
all 3155
+ 166 0
= 3157 1558
ind 10
+ 6 0
= 3160 1
subst 1745 1 434 3074 1767
add0 166
law 3163
subst 3161 166 1558 3162 3164
mp 3158 3159 3165
+ 141 6
= 3167 1
s 7
s 1807
= 3170 1
s 9
s 2725
= 3173 166
refl 3172
law 3175
subst 3174 9 1791 3094 3176
= 3170 166
refl 3169
law 3179
subst 3178 7 9 413 3180
subst 3171 3172 3153 3177 3181
addS 6 1
law 3183
subst 3168 3169 3153 3182 3184
intro 3185
gen 3186
mp 3156 3166 3187
gen 3188
mp 12 3151 3189
intro 3190
+ 0 166
= 3192 166
imp 3 3193
all 3194
= 431 0
ind 3
mp 3196 3197 433
+ 0 6
= 3199 1
s 2
s 3124
= 3202 166
refl 3201
law 3204
subst 3203 2 1 413 3205
addS 0 1
law 3207
subst 3200 3201 166 3206 3208
intro 3209
gen 3210
mp 3195 3198 3211
mp 4 3191 3212"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))) :=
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
