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
  peanis_table% "v n4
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
+ 10 2
v n1
= 11 12
imp 13 6
all 14
imp 15 6
+ 0 10
s 17
+ 18 2
+ 4 12
= 19 20
imp 21 6
all 22
imp 23 6
imp 16 24
imp 9 25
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
= 5 1
= 25 5
bot
imp 77 78
all 79
imp 80 78
imp 76 81
all 82
all 83
v n3
+ 85 1
= 86 17
imp 87 78
all 88
imp 89 78
= 86 5
imp 91 78
all 92
imp 93 78
imp 81 94
imp 90 95
all 96
all 97
all 98
v n4
+ 100 1
= 101 85
imp 102 78
all 103
imp 104 78
+ 100 17
+ 106 1
+ 85 5
= 107 108
imp 109 78
all 110
imp 111 78
imp 81 112
imp 105 113
all 114
all 115
all 116
all 117
s 100
+ 119 17
+ 120 1
= 121 108
imp 122 78
all 123
imp 124 78
s 106
+ 126 1
= 127 120
imp 128 78
all 129
imp 130 78
v n5
+ 132 85
s 133
+ 134 1
s 132
+ 136 85
= 135 137
imp 138 78
all 139
imp 140 78
+ 137 1
= 142 5
imp 143 78
all 144
imp 145 78
= 135 5
imp 147 78
all 148
imp 149 78
imp 146 150
imp 141 151
v n6
+ 153 100
s 154
+ 155 1
= 156 17
imp 157 78
all 158
imp 159 78
= 156 5
imp 161 78
all 162
imp 163 78
imp 81 164
imp 160 165
all 166
s 85
+ 168 5
s 108
hyp
spec 98 170 171
spec 167 169 172
spec 152 25 173
= 170 169
= 126 1
imp 176 150
spec 83 170 171
spec 177 169 178
= 1 120
+ 119 1
s 101
= 181 182
spec 11 85 171
spec 183 5 184
refl 169
law 186
subst 180 169 170 185 187
mp 175 179 188
mp 131 174 189
= 181 85
imp 191 78
all 192
imp 193 78
+ 136 1
= 195 100
imp 196 78
all 197
imp 198 78
+ 100 5
= 142 200
imp 201 78
all 202
imp 203 78
imp 94 204
imp 199 205
s 153
+ 207 1
= 208 132
imp 209 78
all 210
imp 211 78
+ 207 17
+ 213 1
+ 132 5
= 214 215
imp 216 78
all 217
imp 218 78
imp 81 219
imp 212 220
all 221
v n7
s 223
+ 224 1
= 225 85
imp 226 78
all 227
imp 228 78
+ 224 17
+ 230 1
= 231 108
imp 232 78
all 233
imp 234 78
imp 81 235
imp 229 236
all 237
all 238
spec 117 168 171
spec 239 17 240
spec 222 5 241
spec 206 1 242
mp 194 243 171
mp 81 244 171
mp 125 190 245
intro 246
intro 247
gen 248
gen 249
gen 250
gen 251
intro 252
+ 133 1
= 254 106
imp 255 78
all 256
imp 257 78
+ 154 1
= 259 133
imp 260 78
all 261
imp 262 78
+ 133 8
= 264 106
spec 261 8 171
+ 154 18
+ 1 85
= 267 268
= 1 132
+ 153 17
= 1 271
refl 215
law 273
subst 272 215 100 171 274
refl 100
law 276
subst 270 100 215 275 277
+ 271 1
= 267 279
= 1 85
= 1 200
refl 86
law 283
subst 282 86 17 171 284
refl 17
law 286
subst 281 17 86 285 287
= 267 1
+ 85 132
+ 5 290
+ 1 291
+ 215 86
+ 271 200
= 1 294
= 294 1
+ 5 132
+ 297 268
+ 17 153
+ 5 100
+ 299 300
= 301 1
+ 1 290
+ 5 303
+ 85 8
+ 5 86
= 305 306
all 307
spec 34 5 171
spec 308 1 309
spec 32 290 310
+ 132 268
+ 5 312
+ 153 300
+ 17 314
= 315 25
= 314 1
+ 1 133
+ 5 154
= 319 8
+ 153 1
+ 1 153
= 321 322
spec 15 132 171
spec 323 85 324
refl 318
law 326
subst 320 133 290 325 327
+ 153 8
+ 5 321
= 329 330
+ 223 8
+ 223 1
+ 5 333
= 332 334
all 335
spec 34 132 171
spec 336 1 337
spec 331 85 338
subst 317 318 303 328 339
refl 313
law 341
subst 316 312 303 340 342
+ 299 1
+ 17 321
= 344 345
+ 108 1
= 347 305
all 348
spec 23 5 171
spec 349 132 350
spec 346 268 351
subst 302 313 304 343 352
subst 302 304 292 311 353
+ 297 86
+ 299 200
= 356 344
+ 1 100
= 101 358
spec 15 85 171
spec 359 1 360
refl 355
law 362
subst 357 86 268 361 363
+ 1 200
= 294 365
spec 323 5 324
refl 293
law 368
subst 366 215 297 367 369
subst 296 355 298 364 370
subst 296 298 292 354 371
subst 295 293 292 372 369
+ 290 13
+ 100 153
+ 5 17
+ 375 376
= 377 1
+ 1 297
+ 85 379
+ 5 299
+ 100 381
= 382 1
+ 85 297
+ 1 384
+ 100 299
+ 5 386
= 387 8
+ 100 25
+ 17 101
= 389 390
+ 132 8
+ 132 1
+ 5 393
= 392 394
all 395
spec 34 85 171
spec 396 5 397
spec 391 132 398
refl 385
law 400
subst 388 384 291 399 401
+ 100 8
+ 5 101
= 403 404
spec 396 1 397
spec 405 297 406
subst 383 385 292 402 407
+ 132 13
+ 85 409
+ 153 376
+ 100 411
= 412 101
= 411 1
+ 1 215
+ 5 271
= 416 8
refl 415
law 418
subst 417 215 297 367 419
spec 331 5 338
subst 414 415 379 420 421
refl 410
law 423
subst 413 409 379 422 424
+ 375 1
+ 100 321
= 426 427
+ 215 1
= 429 392
all 430
spec 23 85 171
spec 431 132 432
spec 428 13 433
subst 378 410 380 425 434
subst 378 380 292 408 435
+ 290 8
+ 375 18
= 438 426
+ 1 17
= 25 440
spec 15 5 171
spec 441 1 442
refl 437
law 444
subst 439 8 13 443 445
+ 1 18
= 267 447
refl 264
law 449
subst 448 133 290 325 450
subst 289 437 374 446 451
subst 289 374 292 436 452
subst 289 292 293 373 453
subst 280 86 17 288 454
subst 269 215 100 278 455
mp 265 266 456
intro 457
mp 263 171 458
intro 459
gen 460
mp 89 171 461
intro 462
dne 463
mp 258 171 464
intro 465
gen 466
mp 104 171 467
intro 468
dne 469
intro 470
intro 471
gen 472
gen 473
gen 474
gen 475
mp 118 253 476
intro 477
= 101 17
imp 479 78
all 480
imp 481 78
= 393 85
imp 483 78
all 484
imp 485 78
= 403 17
spec 484 8 171
+ 132 18
= 489 1
= 489 13
= 1 100
+ 132 17
= 1 493
refl 200
law 495
subst 494 200 85 171 496
refl 85
law 498
subst 492 85 200 497 499
+ 1 300
+ 200 1
+ 493 5
= 1 503
= 503 1
+ 300 1
+ 17 132
+ 507 5
= 508 1
+ 5 358
spec 32 100 310
+ 17 215
= 512 25
+ 1 132
= 393 514
spec 15 100 171
spec 515 1 516
refl 404
law 518
subst 513 101 358 517 519
+ 507 1
+ 17 393
= 521 522
spec 349 100 350
spec 523 1 524
subst 509 404 510 520 525
subst 509 510 501 511 526
= 503 13
spec 515 5 516
refl 502
law 530
subst 528 200 300 529 531
subst 505 506 501 527 532
subst 504 502 501 533 531
+ 100 13
+ 132 376
= 536 1
+ 5 493
= 538 8
refl 365
law 540
subst 539 200 300 529 541
all 331
spec 34 100 171
spec 543 1 544
spec 395 5 545
subst 537 365 501 542 546
= 489 393
refl 403
law 549
subst 548 8 13 443 550
subst 490 535 501 547 551
subst 490 501 502 534 552
subst 491 200 85 500 553
subst 490 86 17 288 554
mp 487 488 555
intro 556
mp 486 171 557
intro 558
gen 559
mp 89 171 560
intro 561
dne 562
mp 482 171 563
intro 564
gen 565
mp 89 171 566
intro 567
dne 568
intro 569
intro 570
gen 571
gen 572
gen 573
mp 99 478 574
intro 575
+ 5 0
= 577 1
spec 79 0 171
+ 17 0
= 580 1
add0 5
law 582
subst 581 5 1 171 583
mp 578 579 584
intro 585
intro 586
gen 587
gen 588
mp 84 576 589
intro 590
s 1
* 57 592
* 5 592
* 17 594
= 593 595
imp 72 596
all 597
* 47 0
* 1 0
* 5 600
= 599 601
ind 72
* 57 0
= 604 1
= 0 1
* 5 0
* 17 0
= 608 58
= 1 607
mul0 1
law 611
refl 600
law 613
subst 610 600 0 612 614
refl 607
law 616
subst 609 0 600 615 617
= 1 608
mul0 5
law 620
subst 619 607 0 621 617
subst 606 607 601 618 622
mul0 47
law 624
subst 605 0 601 623 625
mp 602 603 626
* 85 17
* 628 6
= 629 1
+ 70 57
* 628 5
+ 632 628
= 633 1
+ 71 57
* 85 57
+ 636 628
= 637 1
+ 47 5
* 17 639
+ 57 17
* 85 641
* 85 1
= 642 643
* 17 6
= 1 645
mulS 5 1
law 647
refl 594
law 649
subst 646 594 639 648 650
refl 640
law 652
subst 644 639 594 651 653
= 1 642
+ 57 1
* 85 656
+ 636 643
= 657 658
* 100 8
* 100 5
* 100 1
+ 661 662
= 660 663
all 664
spec 62 17 171
spec 665 47 666
spec 659 5 667
subst 655 640 635 668 653
subst 638 640 595 654 669
+ 1 628
= 633 671
refl 631
law 673
subst 672 70 71 171 674
subst 634 635 595 670 675
mulS 57 1
law 677
subst 630 631 595 676 678
intro 679
gen 680
mp 598 627 681
gen 682
gen 683
mp 75 591 684
intro 685
+ 85 17
* 687 5
= 688 1
* 1 18
* 5 687
= 691 1
* 1 17
+ 693 52
* 5 85
* 5 17
+ 695 696
= 697 1
+ 58 52
* 85 5
+ 700 696
+ 700 1
= 701 702
spec 54 1 171
spec 53 5 704
refl 699
law 706
subst 703 52 47 705 707
+ 1 696
= 697 709
spec 53 17 704
refl 694
law 712
subst 710 693 58 711 713
subst 698 699 65 708 714
* 5 86
+ 695 47
= 716 717
spec 62 1 171
spec 61 17 719
spec 718 5 720
subst 692 694 65 715 721
* 687 1
* 1 687
= 723 724
spec 54 18 171
spec 725 1 726
subst 689 690 65 722 727
gen 728
gen 729
gen 730
mp 69 686 731
intro 732
+ 5 592
* 17 734
* 17 592
+ 57 736
= 735 737
imp 60 738
all 739
+ 1 0
* 5 741
+ 47 607
= 742 743
ind 60
* 17 577
= 746 1
= 57 1
+ 47 0
+ 57 0
= 750 656
refl 749
law 752
subst 751 0 607 622 753
= 1 750
add0 47
law 756
subst 755 749 47 757 753
subst 748 749 743 754 758
= 746 58
add0 1
law 761
refl 742
law 763
subst 760 741 1 762 764
subst 747 47 743 759 765
mp 744 745 766
+ 17 6
* 85 768
= 769 1
* 17 9
s 18
* 85 772
= 773 1
+ 56 17
* 85 18
+ 776 85
= 777 1
+ 59 17
+ 628 700
+ 780 85
= 781 1
+ 58 17
+ 57 783
+ 700 85
+ 628 785
+ 628 1
= 786 787
* 85 6
= 1 789
mulS 17 1
law 791
refl 736
law 793
subst 790 736 783 792 794
refl 784
law 796
subst 788 783 736 795 797
+ 780 1
+ 628 702
= 799 800
* 100 85
+ 802 5
+ 803 1
+ 802 8
= 804 805
all 806
spec 23 57 171
spec 807 58 808
spec 801 17 809
subst 782 784 737 798 810
= 777 268
refl 775
law 813
subst 812 56 59 171 814
subst 778 779 737 811 815
mulS 17 8
law 817
subst 774 775 737 816 818
= 769 643
addS 5 1
law 821
refl 735
law 823
subst 820 734 9 822 824
subst 770 771 737 819 825
intro 826
gen 827
mp 740 767 828
gen 829
gen 830
mp 63 733 831
intro 832
* 592 5
= 594 834
imp 53 835
all 836
= 600 36
ind 53
= 607 1
* 0 5
= 1 841
spec 37 1 171
refl 36
law 844
subst 842 36 0 843 845
subst 840 0 36 846 612
mp 838 839 847
= 645 1
= 641 1
+ 52 5
* 6 17
= 1 852
spec 50 1 171
spec 49 5 854
refl 834
law 856
subst 853 834 851 855 857
= 641 440
refl 639
law 860
subst 859 47 52 171 861
subst 850 851 834 858 862
subst 849 639 834 863 648
intro 864
gen 865
mp 837 848 866
gen 867
mp 55 833 868
intro 869
* 6 592
+ 594 592
= 871 872
imp 49 873
all 874
* 592 0
+ 600 0
= 876 877
ind 49
* 6 0
= 880 1
+ 607 0
= 1 882
add0 600
law 884
refl 877
law 886
subst 883 877 600 885 887
subst 606 600 877 888 615
mul0 592
law 890
subst 881 0 877 889 891
mp 878 879 892
s 17
* 894 6
= 895 1
+ 46 6
* 894 5
+ 898 894
= 899 1
+ 48 6
+ 57 5
+ 902 894
= 903 1
+ 48 5
s 905
+ 902 17
s 907
= 908 1
+ 639 1
s 910
+ 641 5
s 912
= 913 1
+ 639 592
+ 641 6
+ 1 6
= 916 917
refl 915
law 919
subst 918 639 594 651 920
= 1 916
addS 639 1
law 923
subst 922 915 911 924 920
subst 914 915 872 921 925
= 908 592
+ 902 1
+ 656 5
= 928 929
+ 628 5
+ 931 1
+ 787 5
= 932 933
all 934
spec 29 47 171
spec 935 1 936
spec 930 5 937
refl 906
law 939
subst 927 905 910 938 940
subst 909 911 872 926 941
addS 48 5
law 943
subst 904 906 872 942 944
+ 1 894
= 899 946
refl 897
law 948
subst 947 46 48 171 949
subst 900 901 872 945 950
mulS 6 1
law 952
subst 896 897 872 951 953
intro 954
gen 955
mp 875 893 956
gen 957
mp 51 870 958
intro 959
* 39 592
= 961 592
imp 44 962
all 963
* 39 0
= 965 0
ind 44
mul0 39
law 968
mp 966 967 969
* 39 6
= 971 1
+ 43 39
* 39 5
+ 974 39
= 975 1
+ 43 0
s 977
+ 974 0
s 979
= 980 1
s 43
s 974
= 983 592
refl 982
law 985
subst 984 43 1 171 986
= 980 592
add0 43
law 989
refl 978
law 991
subst 988 977 43 990 992
subst 981 982 592 987 993
addS 43 0
law 995
subst 976 978 592 994 996
mulS 39 1
law 998
subst 972 973 592 997 999
intro 1000
gen 1001
mp 964 970 1002
mp 45 960 1003
intro 1004
* 5 39
= 1006 1
+ 600 1
+ 607 5
= 1009 1
spec 3 1 171
= 1009 13
refl 1008
law 1013
subst 1012 600 0 612 1014
subst 1010 2 1 1011 1015
mulS 1 0
law 1017
subst 1007 1008 1 1016 1018
gen 1019
mp 42 1005 1020
intro 1021
* 0 592
= 1023 0
imp 37 1024
all 1025
* 0 0
= 1027 0
ind 37
mul0 0
law 1030
mp 1028 1029 1031
* 0 6
= 1033 1
+ 36 0
+ 841 0
= 1036 1
add0 36
law 1038
subst 1037 36 0 171 1039
mulS 0 1
law 1041
subst 1034 1035 0 1040 1042
intro 1043
gen 1044
mp 1026 1032 1045
mp 38 1022 1046
intro 1047
+ 85 18
= 1049 1
+ 687 5
= 1051 1
+ 376 1
+ 17 85
+ 1054 1
+ 17 86
= 1055 1056
spec 349 17 350
spec 1057 1 1058
= 1051 13
= 86 268
spec 15 17 171
spec 1061 5 1062
refl 19
law 1064
subst 1060 18 376 1063 1065
subst 1052 1053 31 1059 1066
= 1 1051
+ 687 1
+ 85 25
= 1069 1070
= 502 403
all 1072
spec 23 17 171
spec 1073 5 1074
spec 1071 1 1075
subst 1068 19 20 1076 1065
subst 1050 19 31 1067 1077
gen 1078
gen 1079
gen 1080
mp 35 1048 1081
intro 1082
+ 17 13
+ 108 17
= 1 1085
spec 1073 1 1074
spec 348 5 1087
refl 26
law 1089
subst 1086 26 1084 1088 1090
= 1049 86
refl 20
law 1093
subst 1092 8 13 443 1094
subst 1050 1084 26 1091 1095
subst 1052 20 26 1096 1076
gen 1097
gen 1098
gen 1099
mp 30 1083 1100
intro 1101
+ 18 592
+ 17 734
= 1103 1104
imp 21 1105
all 1106
+ 8 0
+ 5 741
= 1108 1109
ind 21
+ 18 0
= 1112 1
= 18 25
= 1 577
refl 741
law 1116
subst 1115 741 1 762 1117
refl 8
law 1119
subst 1114 1 741 1118 1120
add0 8
law 1122
subst 1113 8 1109 1121 1123
mp 1110 1111 1124
+ 687 6
= 1126 1
s 19
s 1051
= 1129 1
s 20
s 1049
= 1132 1
+ 17 9
+ 85 772
= 1135 86
= 1 768
refl 734
law 1138
subst 1137 734 9 822 1139
refl 1134
law 1141
subst 1136 9 734 1140 1142
= 1 1135
addS 17 8
law 1145
subst 1144 1134 1131 1146 1142
subst 1133 1134 1104 1143 1147
= 1129 592
refl 1128
law 1150
subst 1149 19 20 171 1151
subst 1130 1131 1104 1148 1152
addS 18 1
law 1154
subst 1127 1128 1104 1153 1155
intro 1156
gen 1157
mp 1107 1125 1158
gen 1159
gen 1160
mp 24 1102 1161
intro 1162
+ 592 5
= 734 1164
imp 14 1165
all 1166
= 741 2
ind 14
+ 0 5
= 1 1170
refl 2
law 1172
subst 1171 2 1 1011 1173
subst 578 1 2 1174 762
mp 1168 1169 1175
= 768 1
= 772 1
s 13
+ 6 17
= 1 1180
spec 11 1 171
spec 10 5 1182
refl 1164
law 1184
subst 1181 1164 1179 1183 1185
= 772 592
refl 9
law 1188
subst 1187 8 13 171 1189
subst 1178 1179 1164 1186 1190
subst 1177 9 1164 1191 822
intro 1192
gen 1193
mp 1167 1176 1194
gen 1195
mp 16 1163 1196
intro 1197
+ 6 592
s 734
= 1199 1200
imp 10 1201
all 1202
+ 592 0
s 741
= 1204 1205
ind 10
+ 6 0
= 1208 1
= 6 592
refl 592
law 1211
subst 1210 1 741 1118 1212
add0 592
law 1214
subst 1209 592 1205 1213 1215
mp 1206 1207 1216
+ 894 6
= 1218 1
s 7
+ 894 5
s 1221
= 1222 1
s 9
s 772
= 1225 592
refl 1224
law 1227
subst 1226 9 734 1140 1228
= 1222 592
refl 1220
law 1231
subst 1230 7 9 171 1232
subst 1223 1224 1200 1229 1233
addS 6 1
law 1235
subst 1219 1220 1200 1234 1236
intro 1237
gen 1238
mp 1203 1217 1239
gen 1240
mp 12 1198 1241
intro 1242
+ 0 592
= 1244 592
imp 3 1245
all 1246
+ 0 0
= 1248 0
ind 3
add0 0
law 1251
mp 1249 1250 1252
+ 0 6
= 1254 1
s 2
s 1170
= 1257 592
refl 1256
law 1259
subst 1258 2 1 171 1260
addS 0 1
law 1262
subst 1255 1256 592 1261 1263
intro 1264
gen 1265
mp 1247 1253 1266
mp 4 1243 1267"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 + n2)) + n4) = (n1 + n3)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n0 + n2)) + n4) = (n1 + n3))))))))) :=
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
