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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 11 6
all 12
imp 13 6
+ 10 2
= 15 4
imp 16 6
all 17
imp 18 6
* 10 2
v n5
= 20 21
imp 22 6
all 23
imp 24 6
imp 19 25
imp 14 26
all 27
v n2
+ 29 2
v n3
= 30 31
imp 32 6
all 33
imp 34 6
s 10
+ 36 2
= 37 29
imp 38 6
all 39
imp 40 6
s 29
* 42 21
s 43
* 44 10
s 31
* 46 21
s 47
* 48 2
s 49
= 45 50
imp 51 6
all 52
imp 53 6
imp 54 6
all 55
imp 56 6
imp 41 57
imp 35 58
imp 28 59
imp 9 60
all 61
all 62
all 63
all 64"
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
v n4
+ 117 1
= 118 102
imp 119 89
all 120
imp 121 89
* 117 17
+ 123 1
* 102 5
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
s 17
+ 136 1
= 137 6
imp 138 89
all 139
imp 140 89
imp 98 141
all 142
all 143
= 7 5
imp 145 89
all 146
imp 147 89
imp 148 89
all 149
= 137 5
imp 151 89
all 152
imp 153 89
imp 94 89
imp 154 155
all 156
all 157
= 1 0
imp 159 89
s 1
= 5 161
imp 162 89
all 163
imp 164 89
imp 160 165
all 166
+ 51 1
= 168 6
imp 169 89
all 170
imp 171 89
all 172
= 168 5
imp 174 89
all 175
imp 176 89
imp 177 165
all 178
* 5 5
* 5 180
s 181
= 58 182
imp 183 89
all 184
imp 185 89
imp 177 186
all 187
= 168 17
imp 189 89
all 190
imp 191 89
= 168 69
imp 193 89
all 194
imp 195 89
imp 177 196
imp 192 197
all 198
all 199
* 102 17
* 201 59
* 125 70
= 202 203
all 204
all 205
all 206
all 207
= 7 17
imp 209 89
all 210
hyp
s 102
v n6
* 213 214
s 215
* 216 5
s 117
* 218 214
s 219
* 220 1
s 221
= 217 222
imp 223 89
all 224
imp 225 89
imp 226 89
all 227
imp 228 89
v n5
= 58 230
imp 231 89
all 232
= 7 117
imp 234 89
all 235
imp 236 89
= 8 230
imp 238 89
all 239
imp 240 89
= 59 214
imp 242 89
all 243
imp 244 89
imp 241 245
imp 177 246
spec 247 161 212
spec 172 1 212
mp 172 248 249
= 103 117
imp 251 89
all 252
imp 253 89
= 7 102
imp 255 89
all 256
imp 257 89
= 137 117
imp 259 89
all 260
imp 261 89
= 118 5
imp 263 89
all 264
imp 265 89
imp 266 154
imp 262 267
+ 213 1
= 269 17
imp 270 89
all 271
imp 272 89
= 269 5
imp 274 89
all 275
imp 276 89
imp 98 277
imp 273 278
all 279
spec 115 161 212
spec 280 17 281
spec 268 102 282
+ 161 5
= 284 17
spec 256 5 212
+ 6 17
= 287 1
+ 51 13
+ 136 5
= 1 290
= 290 1
+ 51 5
+ 293 1
+ 51 17
+ 295 5
= 296 1
+ 51 8
+ 51 18
= 299 168
= 25 42
spec 15 5 212
spec 301 1 302
refl 298
law 304
subst 300 8 13 303 305
+ 295 1
+ 51 25
= 307 308
= 294 298
all 310
spec 23 51 212
spec 311 5 312
spec 309 1 313
subst 297 298 289 306 314
= 290 13
= 136 1
+ 5 51
spec 301 51 302
+ 17 51
= 1 320
= 320 1
+ 5 0
s 323
+ 17 0
s 325
= 326 161
add0 5
law 328
refl 324
law 330
subst 327 323 5 329 331
addS 5 0
law 333
subst 322 324 6 332 334
refl 318
law 336
subst 321 318 6 335 337
subst 317 318 293 319 338
refl 7
law 340
subst 316 6 293 339 341
subst 292 294 289 315 342
subst 291 7 289 343 341
+ 168 5
spec 311 1 312
spec 310 5 346
= 287 42
= 6 1
+ 1 51
spec 15 1 212
spec 14 51 351
= 1 318
= 318 1
+ 1 0
s 355
= 324 161
add0 1
law 358
refl 356
law 360
subst 357 355 1 359 361
addS 1 0
law 363
subst 354 356 161 362 364
refl 350
law 366
subst 353 350 161 365 367
subst 349 350 168 352 368
refl 284
law 370
subst 348 161 168 369 371
subst 288 345 289 347 372
subst 288 289 7 344 373
subst 288 7 17 212 374
mp 285 286 375
intro 376
mp 258 283 377
mp 254 378 212
mp 237 250 379
v n7
* 218 381
s 382
* 383 5
s 230
* 385 381
s 386
* 387 1
s 388
= 384 389
imp 390 89
all 391
imp 392 89
imp 393 89
all 394
imp 395 89
* 216 1
* 215 215
* 215 398
s 399
= 397 400
imp 401 89
all 402
= 168 215
imp 404 89
all 405
imp 406 89
* 136 230
spec 187 408 212
= 168 214
imp 410 89
all 411
imp 412 89
= 168 213
imp 414 89
all 415
imp 416 89
= 168 218
imp 418 89
all 419
imp 420 89
* 218 5
= 168 422
imp 423 89
all 424
imp 425 89
imp 177 426
imp 421 427
spec 199 136 212
spec 428 230 429
spec 172 17 212
mp 417 430 431
mp 413 432 212
mp 407 409 433
v n8
* 385 435
s 436
* 437 5
s 214
* 439 435
s 440
* 441 1
s 442
= 438 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
* 218 17
* 218 382
* 451 452
+ 453 5
* 383 454
= 455 389
imp 456 89
all 457
imp 458 89
* 213 5
* 213 215
* 460 461
+ 462 1
spec 448 463 212
* 216 463
* 220 462
s 466
= 465 467
spec 457 462 212
= 455 1
* 216 462
+ 471 397
* 383 453
+ 473 384
= 474 1
+ 471 400
* 382 382
* 382 477
s 478
+ 473 479
= 480 1
* 136 214
* 482 462
s 483
+ 471 484
* 213 381
* 486 453
s 487
+ 473 488
= 489 1
+ 216 482
* 491 462
s 492
+ 383 486
* 494 453
s 495
* 1 453
s 497
= 496 498
= 1 387
= 387 1
+ 213 136
* 502 214
s 503
+ 218 213
* 505 381
s 506
= 507 1
+ 215 482
s 509
= 1 494
+ 383 1
+ 382 1
s 513
= 512 514
spec 11 215 212
spec 515 482 516
refl 491
law 518
subst 511 491 510 517 519
= 507 161
* 505 1
* 218 1
* 213 1
+ 523 524
= 522 525
+ 385 5
* 527 1
* 385 1
+ 529 59
= 528 530
all 531
spec 80 213 212
spec 532 136 533
spec 526 214 534
refl 504
law 536
subst 521 503 509 535 537
subst 508 510 491 520 538
* 1 381
s 540
= 387 541
= 385 1
+ 213 17
s 544
= 1 505
addS 213 17
law 547
refl 502
law 549
subst 546 502 545 548 550
= 385 161
+ 218 102
= 1 553
refl 544
law 555
subst 554 544 117 212 556
refl 218
law 558
subst 552 117 544 557 559
subst 543 545 502 551 560
refl 220
law 562
subst 542 218 502 561 563
subst 501 504 491 539 564
subst 500 220 491 565 563
refl 493
law 567
subst 499 491 220 566 568
+ 471 483
s 570
+ 473 487
s 572
= 573 161
= 1 495
* 494 1
* 383 1
* 486 1
+ 577 578
= 576 579
+ 437 5
* 581 1
* 437 1
+ 583 59
= 582 584
all 585
spec 80 216 212
spec 586 482 587
spec 580 462 588
refl 492
law 590
subst 575 492 570 589 591
refl 571
law 593
subst 574 570 492 592 594
addS 471 483
law 596
subst 490 571 493 595 597
subst 490 493 467 569 598
+ 473 161
= 480 600
= 1 487
= 487 1
* 136 460
* 214 461
* 604 605
* 381 452
* 1 607
= 608 478
* 213 451
= 1 610
= 610 1
* 136 5
* 213 613
* 213 17
* 218 615
= 616 523
refl 614
law 618
subst 617 613 214 212 619
* 5 17
* 17 102
* 5 622
* 5 102
+ 623 624
+ 621 625
+ 5 626
= 1 616
= 616 1
+ 51 102
+ 5 621
* 630 631
+ 51 117
+ 17 622
* 633 634
= 635 1
+ 631 625
+ 634 1
+ 622 1
+ 17 639
= 638 640
+ 102 5
+ 642 1
+ 102 8
= 643 644
all 645
spec 23 5 212
spec 646 621 647
spec 641 625 648
* 51 631
* 102 631
+ 650 651
* 51 634
* 117 634
+ 653 654
= 655 1
+ 631 651
+ 634 654
= 658 638
= 654 1
+ 624 623
* 17 117
+ 662 1
+ 1 662
= 663 664
spec 15 624 212
spec 665 623 666
* 102 621
+ 125 668
* 117 622
+ 123 670
= 671 1
+ 624 668
+ 662 670
= 674 663
= 670 1
* 5 201
* 117 102
* 17 678
= 679 70
* 117 1
* 1 117
= 681 682
spec 66 102 212
spec 683 17 684
refl 677
law 686
subst 680 201 622 685 687
* 624 17
* 662 1
* 17 681
= 690 691
* 125 1
* 102 59
= 693 694
all 695
spec 86 5 212
spec 696 102 697
spec 692 17 698
* 125 17
* 123 102
* 1 102
= 701 702
spec 683 5 684
refl 700
law 705
subst 703 125 624 704 706
= 1 701
* 123 1
* 117 70
= 709 710
* 230 5
* 712 1
* 230 59
= 713 714
all 715
spec 86 102 212
spec 716 5 717
spec 711 17 718
subst 708 700 668 719 706
subst 676 700 689 707 720
subst 676 689 677 699 721
subst 676 677 623 688 722
refl 673
law 724
subst 675 668 623 723 725
+ 1 670
= 671 727
refl 669
law 729
subst 728 125 624 704 730
subst 672 673 661 726 731
* 117 25
+ 123 681
= 733 734
* 230 8
* 230 1
+ 712 737
= 736 738
all 739
spec 74 102 212
spec 740 5 741
spec 735 621 742
subst 660 669 661 732 743
subst 660 661 625 667 744
refl 657
law 746
subst 659 651 625 745 747
+ 1 654
= 655 749
= 653 1
* 51 5
* 51 621
+ 752 753
* 51 17
* 51 622
+ 755 756
= 757 1
+ 5 753
+ 17 756
= 760 25
spec 56 621 212
refl 759
law 763
subst 761 753 621 762 764
+ 1 756
= 757 766
spec 56 5 212
refl 754
law 769
subst 767 752 5 768 770
subst 758 759 631 765 771
* 51 25
+ 755 55
= 773 774
* 51 8
+ 752 55
= 776 777
all 778
spec 74 51 212
spec 779 5 780
spec 775 621 781
subst 751 754 631 772 782
refl 652
law 784
subst 750 650 631 783 785
subst 656 657 637 748 786
* 633 1
+ 55 681
= 788 789
* 293 1
+ 55 59
= 791 792
all 793
spec 80 51 212
spec 794 102 795
spec 790 631 796
subst 636 652 637 787 797
subst 636 637 627 649 798
* 630 613
* 633 615
= 801 788
= 615 1
* 295 5
* 630 17
= 805 1
+ 752 69
+ 755 201
= 808 1
+ 5 69
+ 17 201
= 811 25
* 102 1
= 813 702
spec 66 17 212
spec 814 5 815
refl 810
law 817
subst 812 69 621 816 818
+ 1 201
= 808 820
refl 807
law 822
subst 821 752 5 768 823
subst 809 810 631 819 824
* 630 1
+ 55 813
= 826 827
spec 794 17 795
spec 828 5 829
subst 806 807 631 825 830
* 1 17
= 615 832
= 213 1
+ 1 102
= 103 835
spec 15 17 212
spec 836 51 837
+ 102 51
= 1 839
= 839 1
+ 102 0
s 842
= 843 161
add0 17
law 845
refl 326
law 847
subst 844 325 17 846 848
addS 17 0
law 850
subst 841 326 136 849 851
refl 320
law 853
subst 840 320 136 852 854
subst 834 320 295 838 855
refl 613
law 857
subst 833 136 295 856 858
subst 803 804 631 831 859
refl 800
law 861
subst 802 613 631 860 862
* 1 615
= 616 864
= 218 1
+ 1 117
= 118 867
spec 15 102 212
spec 868 51 869
+ 117 51
= 1 871
= 871 1
+ 117 0
s 874
= 875 161
add0 102
law 877
refl 843
law 879
subst 876 842 102 878 880
addS 102 0
law 882
subst 873 843 213 881 883
refl 839
law 885
subst 872 839 213 884 886
subst 866 839 630 870 887
subst 865 213 630 888 619
subst 629 800 632 863 889
subst 629 632 627 799 890
subst 628 614 627 891 619
+ 5 624
* 295 893
+ 17 662
* 630 895
= 896 1
+ 621 623
+ 893 898
* 102 117
* 17 900
+ 622 901
+ 895 902
= 903 1
+ 624 898
+ 5 905
+ 662 902
+ 17 907
= 908 25
= 907 1
+ 621 661
+ 662 901
+ 622 912
= 913 639
refl 911
law 915
subst 914 661 625 667 916
+ 662 639
+ 622 663
= 918 919
* 102 230
+ 921 8
+ 921 1
+ 5 923
= 922 924
all 925
spec 34 624 212
spec 926 621 927
spec 920 623 928
subst 910 911 626 917 929
refl 906
law 931
subst 909 905 626 930 932
+ 895 1
+ 17 663
= 934 935
spec 646 624 647
spec 936 898 937
subst 904 906 627 933 938
* 51 893
* 17 893
+ 940 941
* 51 895
* 102 895
+ 943 944
= 945 1
+ 893 941
+ 895 944
= 948 934
= 944 1
* 17 624
+ 69 951
* 102 662
+ 201 953
= 954 1
+ 621 951
+ 622 953
= 957 639
= 953 1
* 621 102
* 622 1
* 17 813
= 961 962
spec 696 17 697
spec 963 102 964
* 69 102
* 201 117
= 967 682
refl 966
law 969
subst 968 69 621 816 970
= 1 967
* 201 1
* 102 70
= 973 974
* 117 5
* 976 1
* 117 59
= 977 978
all 979
spec 86 17 212
spec 980 5 981
spec 975 102 982
subst 972 966 951 983 970
subst 959 966 960 971 984
subst 959 960 623 965 985
refl 956
law 987
subst 958 951 623 986 988
+ 1 953
= 954 990
refl 952
law 992
subst 991 69 621 816 993
subst 955 956 898 989 994
* 102 25
+ 201 813
= 996 997
* 117 8
+ 976 681
= 999 1000
all 1001
spec 74 17 212
spec 1002 5 1003
spec 998 624 1004
subst 950 952 898 995 1005
refl 947
law 1007
subst 949 941 898 1006 1008
+ 1 944
= 945 1010
= 943 1
* 51 624
+ 752 1013
* 51 662
+ 755 1015
= 1016 1
+ 5 1013
+ 17 1015
= 1019 25
spec 56 624 212
refl 1018
law 1022
subst 1020 1013 624 1021 1023
+ 1 1015
= 1016 1025
refl 1014
law 1027
subst 1026 752 5 768 1028
subst 1017 1018 893 1024 1029
spec 775 624 781
subst 1012 1014 893 1030 1031
refl 942
law 1033
subst 1011 940 893 1032 1034
subst 946 947 899 1009 1035
spec 828 893 829
subst 897 942 899 1036 1037
subst 897 899 627 939 1038
* 295 460
* 630 451
= 1041 826
= 451 1
* 630 5
* 633 17
= 1045 1
+ 752 125
+ 755 123
= 1048 1
+ 5 125
+ 17 123
= 1051 25
refl 1050
law 1053
subst 1052 125 624 704 1054
+ 1 123
= 1048 1056
refl 1047
law 1058
subst 1057 752 5 768 1059
subst 1049 1050 893 1055 1060
spec 790 5 796
subst 1046 1047 893 1061 1062
= 451 832
refl 460
law 1065
subst 1064 213 630 888 1066
subst 1043 1044 893 1063 1067
refl 1040
law 1069
subst 1042 460 893 1068 1070
* 1 451
= 610 1072
refl 604
law 1074
subst 1073 136 295 856 1075
subst 612 1040 894 1071 1076
subst 612 894 627 1039 1077
subst 612 627 614 892 1078
subst 612 614 215 620 1079
subst 611 604 215 1080 1075
* 382 1
= 1082 478
= 1 607
= 607 1
* 214 213
* 1086 215
* 381 218
* 1088 382
* 1 382
= 1089 1090
* 381 1
= 1092 540
spec 66 214 212
spec 1093 213 1094
refl 1087
law 1096
subst 1091 1086 215 1095 1097
= 1 1089
* 1088 1
* 381 523
= 1100 1101
* 435 5
* 1103 1
* 435 59
= 1104 1105
all 1106
spec 86 214 212
spec 1107 213 1108
spec 1102 215 1109
subst 1099 1087 605 1110 1097
subst 1085 1087 398 1098 1111
refl 605
law 1113
subst 1084 605 398 1112 1114
refl 399
law 1116
subst 1083 398 605 1115 1117
subst 609 215 604 1081 1118
* 451 1
* 486 1120
* 610 1092
= 1121 1122
* 218 435
* 1124 59
* 435 1
* 422 1126
= 1125 1127
all 1128
* 385 17
* 1130 59
* 385 5
* 1132 70
= 1131 1133
all 1134
all 1135
spec 207 136 212
spec 1136 214 1137
spec 1129 460 1138
spec 1123 461 1139
subst 603 606 399 1119 1140
refl 483
law 1142
subst 602 483 399 1141 1143
refl 476
law 1145
subst 601 399 483 1144 1146
subst 481 485 467 599 1147
+ 473 1
= 474 1149
refl 472
law 1151
subst 1150 397 400 212 1152
subst 475 476 467 1148 1153
+ 453 1
* 383 1155
+ 473 577
= 1156 1157
* 437 8
+ 438 583
= 1159 1160
all 1161
spec 74 216 212
spec 1162 462 1163
spec 1158 1 1164
subst 470 472 467 1154 1165
mp 468 469 1166
intro 1167
mp 459 464 1168
intro 1169
mp 450 212 1170
intro 1171
gen 1172
mp 403 434 1173
intro 1174
dne 1175
mp 396 212 1176
intro 1177
gen 1178
mp 233 380 1179
intro 1180
dne 1181
mp 229 212 1182
intro 1183
gen 1184
mp 211 212 1185
intro 1186
dne 1187
intro 1188
intro 1189
intro 1190
intro 1191
gen 1192
gen 1193
gen 1194
gen 1195
intro 1196
* 678 69
= 1198 1
* 102 83
* 102 69
* 117 1201
= 1202 1
* 5 70
* 102 1204
* 123 125
= 1 1206
spec 711 70 718
refl 203
law 1209
subst 1207 203 1205 1208 1210
= 1202 681
= 1201 1
* 1 621
* 17 125
= 1 1215
= 1215 1
* 5 832
= 951 1
* 64 17
* 621 1
= 1221 1204
spec 86 1 212
spec 85 5 1223
spec 1222 17 1224
* 59 17
= 966 702
= 70 832
spec 66 5 212
spec 1228 1 1229
refl 1226
law 1231
subst 1227 59 64 1230 1232
= 1 966
spec 696 1 697
spec 84 17 1235
subst 1234 1226 1218 1236 1232
subst 1219 1226 1220 1233 1237
subst 1219 1220 1214 1225 1238
= 1215 70
spec 814 1 815
refl 1204
law 1242
subst 1240 70 832 1241 1243
subst 1217 1218 1214 1239 1244
subst 1216 1204 1214 1245 1243
* 17 64
= 668 1
* 1 69
= 677 59
refl 1249
law 1251
subst 1250 69 621 816 1252
* 832 5
* 624 1
* 5 813
= 1255 1256
spec 85 17 1223
spec 1257 5 1258
* 70 5
= 700 832
refl 1260
law 1262
subst 1261 70 832 1241 1263
= 1 700
spec 980 1 981
spec 695 5 1266
subst 1265 1260 1247 1267 1263
subst 1248 1260 1254 1264 1268
subst 1248 1254 1249 1259 1269
subst 1248 1249 1214 1253 1270
= 1201 813
refl 83
law 1273
subst 1272 59 64 1230 1274
subst 1213 1247 1214 1271 1275
subst 1213 1214 1204 1246 1276
refl 1200
law 1278
subst 1212 83 1204 1277 1279
subst 1203 1205 203 1211 1280
* 678 1
* 117 813
= 1282 1283
spec 716 17 717
spec 1284 59 1285
subst 1199 1200 203 1281 1286
gen 1287
gen 1288
gen 1289
gen 1290
mp 208 1197 1291
intro 1292
* 51 51
+ 1294 1
= 1295 69
imp 1296 89
all 1297
imp 1298 89
= 168 1294
imp 1300 89
all 1301
imp 1302 89
= 1295 5
imp 1304 89
all 1305
imp 1306 89
imp 1307 177
imp 1303 1308
imp 98 177
imp 192 1310
all 1311
spec 115 51 212
spec 1312 1294 1313
spec 1309 59 1314
= 51 1294
= 51 1
imp 1317 177
spec 100 51 212
spec 1318 1294 1319
= 1 1294
spec 56 51 212
refl 1294
law 1323
subst 1321 1294 51 1322 1324
mp 1316 1320 1325
mp 1303 1315 1326
= 168 102
imp 1328 89
all 1329
imp 1330 89
= 1295 125
imp 1332 89
all 1333
imp 1334 89
imp 177 1335
imp 1331 1336
= 168 117
imp 1338 89
all 1339
imp 1340 89
+ 755 1
= 1342 976
imp 1343 89
all 1344
imp 1345 89
imp 98 1346
imp 1341 1347
all 1348
= 1342 125
imp 1350 89
all 1351
imp 1352 89
imp 98 1353
imp 1331 1354
all 1355
all 1356
spec 134 51 212
spec 1357 5 1358
spec 1349 51 1359
spec 1337 1 1360
mp 192 1361 212
mp 177 1362 212
mp 1299 1327 1363
intro 1364
intro 1365
gen 1366
gen 1367
mp 200 1293 1368
intro 1369
spec 178 1 212
mp 177 1371 212
* 136 1
* 17 17
* 17 1374
s 1375
= 1373 1376
imp 1377 89
all 1378
imp 1379 89
s 59
* 6 1381
= 1382 182
spec 1378 1381 212
s 64
* 161 1385
* 1 1
* 1 1387
s 1388
= 1386 1389
= 1 17
refl 5
law 1392
subst 1391 5 161 212 1393
s 6
* 6 5
s 1396
* 1395 1397
= 1398 1
+ 1387 1388
+ 1387 1400
+ 1387 1401
+ 1 1402
+ 1 1403
+ 1 1404
+ 51 1405
+ 51 1406
* 161 161
* 161 1408
s 1409
* 6 6
* 6 1411
s 1412
= 1 1413
= 1413 1
+ 1406 51
+ 180 181
+ 180 1417
+ 180 1418
+ 5 1419
+ 5 1420
+ 5 1421
+ 51 1422
+ 1423 51
= 1424 1
+ 1405 51
+ 51 1426
+ 1422 51
+ 51 1428
= 1429 168
= 1428 1
+ 51 1404
+ 1 1432
+ 5 168
= 1434 298
spec 34 1 212
spec 33 51 1436
spec 1435 1404 1437
+ 1404 51
+ 1 1439
+ 1421 51
+ 5 1441
= 1442 8
= 1441 1
+ 51 1403
+ 1 1445
spec 1435 1403 1437
+ 1403 51
+ 1 1448
+ 1420 51
+ 5 1450
= 1451 8
= 1450 1
+ 51 1402
+ 1 1454
spec 1435 1402 1437
+ 1402 51
+ 1 1457
+ 1419 51
+ 5 1459
= 1460 8
= 1459 1
+ 51 1401
+ 1387 1463
+ 180 168
+ 180 1
+ 51 1466
= 1465 1467
+ 1374 8
+ 1374 1
+ 5 1470
= 1469 1471
all 1472
spec 34 1387 212
spec 1473 51 1474
spec 1468 1401 1475
+ 1401 51
+ 1387 1477
+ 1418 51
+ 180 1479
= 1480 1466
= 1479 1
+ 51 1400
+ 1387 1483
spec 1468 1400 1475
+ 1400 51
+ 1387 1486
+ 1417 51
+ 180 1488
= 1489 1466
= 1488 1
+ 51 1388
+ 1387 1492
spec 1468 1388 1475
+ 1388 51
+ 1387 1495
+ 181 51
+ 180 1497
= 1498 1466
+ 181 1
+ 1 181
= 1500 1501
spec 15 1388 212
spec 1502 51 1503
refl 1496
law 1505
subst 1499 1495 1492 1504 1506
+ 1417 1
+ 180 1500
= 1508 1509
+ 1374 5
+ 1511 1
= 1512 1469
all 1513
spec 23 1387 212
spec 1514 1388 1515
spec 1510 51 1516
subst 1491 1496 1493 1507 1517
subst 1491 1493 1483 1494 1518
refl 1487
law 1520
subst 1490 1486 1483 1519 1521
+ 1418 1
+ 180 1508
= 1523 1524
spec 1514 1400 1515
spec 1525 51 1526
subst 1482 1487 1484 1522 1527
subst 1482 1484 1463 1485 1528
refl 1478
law 1530
subst 1481 1477 1463 1529 1531
+ 1419 1
+ 180 1523
= 1533 1534
spec 1514 1401 1515
spec 1535 51 1536
subst 1462 1478 1464 1532 1537
subst 1462 1464 1454 1476 1538
refl 1458
law 1540
subst 1461 1457 1454 1539 1541
+ 1420 1
+ 5 1533
= 1543 1544
spec 23 1 212
spec 22 1402 1546
spec 1545 51 1547
subst 1453 1458 1455 1542 1548
subst 1453 1455 1445 1456 1549
refl 1449
law 1551
subst 1452 1448 1445 1550 1552
+ 1421 1
+ 5 1543
= 1554 1555
spec 22 1403 1546
spec 1556 51 1557
subst 1444 1449 1446 1553 1558
subst 1444 1446 1432 1447 1559
refl 1440
law 1561
subst 1443 1439 1432 1560 1562
+ 1422 1
+ 5 1554
= 1564 1565
spec 22 1404 1546
spec 1566 51 1567
subst 1431 1440 1433 1563 1568
subst 1431 1433 1406 1438 1569
refl 1427
law 1571
subst 1430 1426 1406 1570 1572
+ 1423 1
+ 51 1564
= 1574 1575
spec 311 1405 312
spec 1576 51 1577
subst 1425 1427 1407 1573 1578
s 1406
= 1 1424
+ 1406 0
s 1582
+ 1423 0
s 1584
= 1585 161
add0 1406
law 1587
refl 1583
law 1589
subst 1586 1582 1406 1588 1590
addS 1406 0
law 1592
subst 1425 1583 1580 1591 1593
refl 1416
law 1595
subst 1581 1416 1580 1594 1596
= 1413 161
= 1412 1
+ 1 1387
+ 1 1600
+ 51 1601
* 168 1602
+ 5 180
+ 5 1604
+ 51 1605
* 293 1606
= 1607 1
+ 1 1401
+ 1602 1609
+ 5 1418
+ 1606 1611
= 1612 1
+ 1601 1609
+ 51 1614
+ 1605 1611
+ 51 1616
= 1617 168
= 1616 1
+ 1600 1609
+ 1 1620
+ 1604 1611
+ 5 1622
= 1623 8
= 1622 1
+ 1387 1609
+ 1 1626
+ 180 1611
+ 5 1628
= 1629 8
+ 180 8
+ 5 1466
= 1631 1632
spec 1473 1 1474
spec 1633 1401 1634
refl 1627
law 1636
subst 1630 1626 1403 1635 1637
+ 1604 1
= 1639 1632
spec 22 1387 1546
spec 1640 1609 1641
subst 1625 1627 1404 1638 1642
refl 1621
law 1644
subst 1624 1620 1404 1643 1645
+ 1605 1
+ 5 1639
= 1647 1648
spec 22 1600 1546
spec 1649 1609 1650
subst 1619 1621 1405 1646 1651
refl 1615
law 1653
subst 1618 1614 1405 1652 1654
+ 1606 1
+ 51 1647
= 1656 1657
spec 311 1601 312
spec 1658 1609 1659
subst 1613 1615 1406 1655 1660
* 51 1602
* 1 1602
+ 1662 1663
* 51 1606
* 5 1606
+ 1665 1666
= 1667 1
+ 1602 1663
+ 1606 1666
= 1670 1656
= 1666 1
* 1 1601
+ 52 1673
* 5 51
* 5 1605
+ 1675 1676
= 1677 1
+ 1 1673
+ 5 1676
= 1680 8
= 1676 1
* 1 1600
+ 1387 1683
* 5 1604
+ 180 1685
= 1686 1466
* 5 8
+ 180 59
= 1688 1689
spec 74 1 212
spec 73 1 1691
spec 1690 1387 1692
refl 1684
law 1694
subst 1687 1683 1400 1693 1695
spec 1690 1600 1692
subst 1682 1684 1401 1696 1697
refl 1679
law 1699
subst 1681 1673 1401 1698 1700
+ 1 1676
= 1677 1702
spec 53 1 212
refl 1674
law 1705
subst 1703 52 1 1704 1706
subst 1678 1679 1609 1701 1707
* 5 168
+ 1675 59
= 1709 1710
spec 73 51 1691
spec 1711 1601 1712
subst 1672 1674 1609 1708 1713
refl 1669
law 1715
subst 1671 1663 1609 1714 1716
+ 1 1666
= 1667 1718
= 1665 1
* 51 1601
+ 1294 1721
* 51 1605
+ 1294 1723
= 1724 1
+ 51 1721
+ 51 1723
= 1727 168
= 1723 1
* 51 1600
+ 55 1730
* 51 1604
+ 752 1732
= 1733 1
+ 1 1730
+ 5 1732
= 1736 8
= 1732 1
* 51 1387
+ 55 1739
* 51 180
+ 752 1741
= 1742 1
+ 1 1739
+ 5 1741
= 1745 8
spec 56 1387 212
refl 1744
law 1748
subst 1746 1739 1387 1747 1749
+ 1 1741
= 1742 1751
spec 56 1 212
refl 1740
law 1754
subst 1752 55 1 1753 1755
subst 1743 1744 1600 1750 1756
spec 779 1 780
spec 778 1387 1758
subst 1738 1740 1600 1757 1759
refl 1735
law 1761
subst 1737 1730 1600 1760 1762
+ 1 1732
= 1733 1764
refl 1731
law 1766
subst 1765 55 1 1753 1767
subst 1734 1735 1601 1763 1768
spec 778 1600 1758
subst 1729 1731 1601 1769 1770
refl 1726
law 1772
subst 1728 1721 1601 1771 1773
+ 1 1723
= 1724 1775
refl 1722
law 1777
subst 1776 1294 51 1322 1778
subst 1725 1726 1602 1774 1779
* 51 168
+ 1294 55
= 1781 1782
spec 779 51 780
spec 1783 1601 1784
subst 1720 1722 1602 1780 1785
refl 1664
law 1787
subst 1719 1662 1602 1786 1788
subst 1668 1669 1610 1717 1789
spec 794 1 795
spec 793 1602 1791
subst 1608 1664 1610 1790 1792
subst 1608 1610 1406 1661 1793
* 168 1408
* 293 1411
= 1796 791
= 1411 1
* 168 168
* 293 293
= 1800 1
+ 168 1600
spec 310 1600 346
* 1 168
+ 1781 1804
* 51 293
* 5 293
+ 1806 1807
= 1808 1
+ 168 1804
+ 293 1807
= 1811 294
= 1807 1
+ 52 1387
+ 1675 180
+ 1 180
= 1815 1816
refl 1814
law 1818
subst 1817 52 1 1704 1819
spec 1711 1 1712
subst 1813 1814 1600 1820 1821
refl 1810
law 1823
subst 1812 1804 1600 1822 1824
+ 1 1807
= 1808 1826
= 1806 1
+ 1294 752
= 1829 1
+ 51 55
+ 51 752
= 1832 168
refl 1831
law 1834
subst 1833 55 1 1753 1835
+ 1 752
= 1829 1837
refl 1782
law 1839
subst 1838 1294 51 1322 1840
subst 1830 1831 168 1836 1841
spec 1783 1 1784
subst 1828 1782 168 1842 1843
refl 1805
law 1845
subst 1827 1781 168 1844 1846
subst 1809 1810 1802 1825 1847
spec 793 168 1791
subst 1801 1805 1802 1848 1849
subst 1801 1802 1602 1803 1850
* 168 161
* 293 6
= 1853 791
refl 1852
law 1855
subst 1854 161 168 369 1856
* 1 6
= 1411 1858
refl 1408
law 1860
subst 1859 161 168 369 1861
subst 1798 1852 1799 1857 1862
subst 1798 1799 1602 1851 1863
refl 1795
law 1865
subst 1797 1408 1602 1864 1866
* 1 1411
= 1412 1868
refl 1409
law 1870
subst 1869 161 168 369 1871
subst 1599 1795 1603 1867 1872
subst 1599 1603 1406 1794 1873
refl 1410
law 1875
subst 1598 1409 1406 1874 1876
subst 1415 1580 1416 1597 1877
subst 1415 1416 1407 1579 1878
subst 1414 1410 1407 1879 1876
+ 51 168
+ 51 1600
* 1881 1882
+ 51 293
+ 51 1604
* 1884 1885
= 1886 1
+ 1 1609
+ 51 1888
+ 1882 1889
+ 5 1611
+ 51 1891
+ 1885 1892
= 1893 1
+ 1600 1889
+ 51 1895
+ 1604 1892
+ 51 1897
= 1898 168
= 1897 1
+ 1387 1889
+ 1 1901
+ 180 1892
+ 5 1903
= 1904 8
= 1903 1
+ 1387 1888
+ 51 1907
+ 180 1891
+ 51 1909
= 1910 168
= 1909 1
spec 1633 1609 1634
subst 1912 1627 1404 1638 1913
refl 1908
law 1915
subst 1911 1907 1404 1914 1916
spec 1468 1888 1475
subst 1906 1908 1432 1917 1918
refl 1902
law 1920
subst 1905 1901 1432 1919 1921
spec 1640 1889 1641
subst 1900 1902 1433 1922 1923
subst 1900 1433 1406 1438 1924
refl 1896
law 1926
subst 1899 1895 1406 1925 1927
+ 1885 1
+ 51 1639
= 1929 1930
spec 311 1600 312
spec 1931 1889 1932
subst 1894 1896 1407 1928 1933
* 51 1882
* 168 1882
+ 1935 1936
* 51 1885
* 293 1885
+ 1938 1939
= 1940 1
+ 1882 1936
+ 1885 1939
= 1943 1929
= 1939 1
+ 1 1400
+ 1882 1946
+ 5 1417
+ 1885 1948
= 1949 1
+ 1600 1946
+ 51 1951
+ 1604 1948
+ 51 1953
= 1954 168
= 1953 1
+ 1387 1946
+ 1 1957
+ 180 1948
+ 5 1959
= 1960 8
spec 1633 1400 1634
refl 1958
law 1963
subst 1961 1957 1609 1962 1964
spec 1640 1946 1641
subst 1956 1958 1888 1965 1966
refl 1952
law 1968
subst 1955 1951 1888 1967 1969
spec 1931 1946 1932
subst 1950 1952 1889 1970 1971
* 1 1882
+ 1935 1973
* 5 1885
+ 1938 1975
= 1976 1
+ 1882 1973
+ 1885 1975
= 1979 1929
= 1975 1
+ 52 1683
+ 1675 1685
= 1983 1
+ 1 1683
+ 5 1685
= 1986 8
refl 1985
law 1988
subst 1987 1683 1400 1693 1989
+ 1 1685
= 1983 1991
refl 1982
law 1993
subst 1992 52 1 1704 1994
subst 1984 1985 1946 1990 1995
spec 1711 1600 1712
subst 1981 1982 1946 1996 1997
refl 1978
law 1999
subst 1980 1973 1946 1998 2000
+ 1 1975
= 1976 2002
= 1938 1
+ 1294 1730
+ 1294 1732
= 2006 1
+ 51 1730
+ 51 1732
= 2009 168
refl 2008
law 2011
subst 2010 1730 1600 1760 2012
= 2006 1764
refl 2005
law 2015
subst 2014 1294 51 1322 2016
subst 2007 2008 1882 2013 2017
spec 1783 1600 1784
subst 2004 2005 1882 2018 2019
refl 1974
law 2021
subst 2003 1935 1882 2020 2022
subst 1977 1978 1947 2001 2023
spec 793 1882 1791
subst 1945 1974 1947 2024 2025
subst 1945 1947 1889 1972 2026
refl 1942
law 2028
subst 1944 1936 1889 2027 2029
+ 1 1939
= 1940 2031
refl 1937
law 2033
subst 2032 1935 1882 2020 2034
subst 1941 1942 1890 2030 2035
* 1884 1
+ 55 791
= 2037 2038
spec 794 168 795
spec 2039 1882 2040
subst 1887 1937 1890 2036 2041
subst 1887 1890 1407 1934 2042
* 161 1
s 2044
* 1881 2045
* 1884 1397
= 2047 2037
= 1397 1
+ 1600 51
+ 1604 51
= 2051 1
+ 51 1387
+ 1 2053
spec 1435 1387 1437
+ 1387 51
+ 1 2056
+ 180 51
+ 5 2058
= 2059 8
= 1466 1816
spec 15 1387 212
spec 2061 51 2062
refl 2057
law 2064
subst 2060 2056 2053 2063 2065
spec 1640 51 1641
subst 2052 2057 2054 2066 2067
subst 2052 2054 1882 2055 2068
s 1600
= 1 2051
+ 1600 0
s 2072
+ 1604 0
s 2074
= 2075 161
add0 1600
law 2077
refl 2073
law 2079
subst 2076 2072 1600 2078 2080
addS 1600 0
law 2082
subst 2052 2073 2070 2081 2083
refl 2050
law 2085
subst 2071 2050 2070 2084 2086
= 1397 161
= 1396 1
* 168 1
* 293 5
= 2091 1
+ 55 1387
+ 752 180
= 2094 1816
refl 2093
law 2096
subst 2095 55 1 1753 2097
spec 793 1 1791
subst 2092 2093 1600 2098 2099
= 1396 64
refl 2044
law 2102
subst 2101 161 168 369 2103
subst 2089 2090 1600 2100 2104
refl 2045
law 2106
subst 2088 2044 1600 2105 2107
subst 2049 2070 2050 2087 2108
subst 2049 2050 1882 2069 2109
refl 2046
law 2111
subst 2048 2045 1882 2110 2112
* 1 1397
= 1398 2114
s 161
= 1395 1
+ 168 51
+ 293 51
= 2119 1
+ 51 350
+ 51 318
= 2122 168
refl 2121
law 2124
subst 2123 350 168 352 2125
spec 310 51 346
subst 2120 2121 1881 2126 2127
s 168
= 1 2119
+ 168 0
s 2131
+ 293 0
s 2133
= 2134 161
add0 168
law 2136
refl 2132
law 2138
subst 2135 2131 168 2137 2139
addS 168 0
law 2141
subst 2120 2132 2129 2140 2142
refl 2118
law 2144
subst 2130 2118 2129 2143 2145
= 1395 161
refl 2116
law 2148
subst 2147 161 168 369 2149
subst 2117 2129 2118 2146 2150
subst 2117 2118 1881 2128 2151
* 2116 2045
refl 2153
law 2154
subst 2115 2116 1881 2152 2155
subst 1399 2046 1883 2113 2156
subst 1399 1883 1407 2043 2157
subst 1399 1407 1410 1880 2158
subst 1390 161 5 1394 2159
mp 1383 1384 2160
intro 2161
mp 1380 212 2162
intro 2163
gen 2164
mp 164 1372 2165
intro 2166
dne 2167
intro 2168
gen 2169
mp 188 1370 2170
intro 2171
spec 166 1 212
= 0 1
imp 2174 89
imp 177 2175
spec 157 0 212
spec 2176 1 2177
mp 177 2178 212
= 1 5
refl 1
law 2181
subst 2180 1 0 212 2182
mp 2174 2179 2183
intro 2184
mp 160 2173 2185
intro 2186
gen 2187
mp 179 2172 2188
intro 2189
imp 92 172
spec 143 0 212
spec 2191 1 2192
spec 92 1 212
mp 92 2193 2194
gen 2195
mp 173 2190 2196
intro 2197
= 161 0
imp 2199 89
= 6 161
imp 2201 89
all 2202
imp 2203 89
imp 2200 2204
imp 166 2205
all 2206
= 0 0
imp 2208 89
= 0 161
imp 2210 89
all 2211
imp 2212 89
imp 2209 2213
ind 166
refl 0
law 2216
mp 2208 212 2217
intro 2218
dne 2219
intro 2220
mp 2214 2215 2221
= 161 161
spec 2202 1 212
refl 161
law 2225
mp 2223 2224 2226
intro 2227
intro 2228
intro 2229
gen 2230
mp 2207 2222 2231
mp 167 2198 2232
intro 2233
= 137 17
imp 2235 89
all 2236
imp 2237 89
spec 149 5 212
= 8 17
imp 2240 89
all 2241
imp 2242 89
+ 218 1
= 2244 17
imp 2245 89
all 2246
imp 2247 89
= 2244 5
imp 2249 89
all 2250
imp 2251 89
imp 98 2252
imp 2248 2253
all 2254
spec 115 6 212
spec 2255 1 2256
spec 279 5 2257
mp 154 2258 212
spec 100 1 212
spec 99 5 2260
subst 1391 5 1 212 1393
mp 2180 2261 2262
mp 2243 2259 2263
mp 2238 2239 2264
intro 2265
intro 2266
gen 2267
gen 2268
mp 158 2234 2269
intro 2270
nz 1
law 2272
+ 5 161
= 2274 323
+ 1 6
= 2276 355
= 6 0
imp 2277 2278
+ 1 136
= 2280 13
= 136 5
imp 2281 2282
all 2283
spec 46 161 212
spec 2284 0 2285
spec 2279 5 2286
+ 17 6
= 2288 1
= 1 325
refl 323
law 2291
subst 2290 323 5 329 2292
subst 292 5 323 2293 212
+ 17 293
= 2295 1
+ 17 168
= 2297 308
+ 5 103
= 644 2299
all 2300
spec 34 5 212
spec 2301 51 2302
spec 2298 1 2303
subst 2296 298 289 306 2304
= 2288 25
refl 2274
law 2307
subst 2306 161 168 369 2308
subst 2289 1434 289 2305 2309
subst 2289 289 7 344 2310
subst 2289 7 323 2294 2311
mp 2275 2287 2312
mp 2199 2273 2313
mp 89 212 2314
intro 2315
gen 2316
mp 147 212 2317
intro 2318
dne 2319
intro 2320
gen 2321
mp 150 2271 2322
intro 2323
= 269 136
imp 2325 89
all 2326
imp 2327 89
spec 2326 1 212
+ 213 5
= 2330 161
= 1 642
refl 25
law 2333
subst 2332 25 5 212 2334
subst 1391 5 25 2335 1393
= 2330 1
+ 51 42
s 25
s 642
= 1 2340
= 2340 1
+ 42 51
+ 5 102
+ 2344 51
= 2345 1
+ 1 295
spec 1435 17 1437
+ 1 320
+ 5 839
= 2350 8
refl 2349
law 2352
subst 2351 320 295 838 2353
+ 2344 1
= 2355 2299
spec 22 17 1546
spec 2356 51 2357
subst 2346 2349 2347 2354 2358
subst 2346 2347 2338 2348 2359
s 42
= 1 2345
+ 42 0
s 2363
+ 2344 0
s 2365
= 2366 161
add0 42
law 2368
refl 2364
law 2370
subst 2367 2363 42 2369 2371
addS 42 0
law 2373
subst 2346 2364 2361 2372 2374
refl 2343
law 2376
subst 2362 2343 2361 2375 2377
= 2340 161
spec 836 1 837
refl 2339
law 2381
subst 2379 25 42 2380 2382
subst 2342 2361 2343 2378 2383
subst 2342 2343 2338 2360 2384
subst 2341 2339 2338 2385 2382
+ 630 5
= 2387 1
+ 51 642
= 2389 168
refl 308
law 2391
subst 2390 25 42 2380 2392
+ 630 1
+ 51 103
= 2394 2395
spec 311 17 312
spec 2396 1 2397
subst 2388 308 2338 2393 2398
= 2330 13
refl 137
law 2401
subst 2400 136 295 856 2402
subst 2337 307 2338 2399 2403
subst 2337 2338 2339 2386 2404
subst 2331 25 5 2336 2405
mp 138 2329 2406
intro 2407
mp 2328 212 2408
intro 2409
gen 2410
mp 97 212 2411
intro 2412
dne 2413
intro 2414
gen 2415
gen 2416
mp 144 2324 2417
intro 2418
* 230 102
+ 2420 1
= 2421 123
imp 2422 89
all 2423
imp 2424 89
* 214 117
+ 2426 1
= 2427 2420
imp 2428 89
all 2429
imp 2430 89
+ 624 681
+ 2420 2432
= 2433 123
spec 2429 2432 212
+ 662 64
+ 2426 2436
= 2437 702
+ 230 5
= 1 230
+ 214 17
= 1 2441
refl 2439
law 2443
subst 2442 2439 117 212 2444
refl 117
law 2446
subst 2440 117 2439 2445 2447
* 2441 5
+ 662 2449
+ 2426 2450
* 2441 1
= 2451 2452
= 1 102
+ 117 5
= 1 2455
refl 103
law 2457
subst 2456 103 17 212 2458
refl 17
law 2460
subst 2454 17 103 2459 2461
= 2451 1
* 1 230
+ 624 921
+ 2464 2465
+ 64 2466
* 2439 103
* 2441 2455
= 1 2469
= 2469 1
+ 5 230
* 2472 835
+ 17 214
+ 5 117
* 2474 2475
= 2476 1
+ 64 624
+ 2464 921
+ 2478 2479
+ 621 662
* 5 214
* 117 214
+ 2482 2483
+ 2481 2484
= 2485 1
+ 624 2479
+ 64 2487
+ 662 2484
+ 621 2489
+ 621 1
= 2490 2491
+ 2482 1
+ 662 2493
+ 2482 663
= 2494 2495
spec 926 2464 927
spec 2496 921 2497
refl 2488
law 2499
subst 2492 2487 2466 2498 2500
+ 2481 1
+ 621 663
= 2502 2503
+ 622 5
+ 2505 1
+ 622 8
= 2506 2507
all 2508
spec 23 64 212
spec 2509 624 2510
spec 2504 2479 2511
subst 2486 2488 2467 2501 2512
* 5 835
* 230 835
+ 2514 2515
* 17 2475
* 214 2475
+ 2517 2518
= 2519 1
+ 2478 2515
+ 2481 2518
= 2522 2502
= 2518 1
+ 737 2420
* 214 5
+ 2526 2426
= 2527 1
+ 2464 2420
+ 2482 2426
= 2530 2493
* 214 1
* 1 214
= 2532 2533
spec 66 230 212
spec 2534 102 2535
refl 2529
law 2537
subst 2531 2420 921 2536 2538
+ 1 2426
= 2527 2540
spec 2534 1 2535
refl 2525
law 2543
subst 2541 737 2464 2542 2544
subst 2528 2529 2479 2539 2545
* 214 8
+ 2526 2532
= 2547 2548
* 381 8
* 381 5
+ 2551 1092
= 2550 2552
all 2553
spec 74 230 212
spec 2554 1 2555
spec 2549 102 2556
subst 2524 2525 2479 2546 2557
refl 2521
law 2559
subst 2523 2515 2479 2558 2560
+ 1 2518
= 2519 2562
= 2517 1
+ 59 624
+ 69 662
= 2566 664
refl 2565
law 2568
subst 2567 59 64 1230 2569
* 102 8
+ 125 813
= 2571 2572
all 2573
spec 74 5 212
spec 2574 1 2575
spec 72 102 2576
subst 2564 2565 2478 2570 2577
refl 2516
law 2579
subst 2563 2514 2478 2578 2580
subst 2520 2521 2480 2561 2581
* 2474 1
+ 70 2532
= 2583 2584
* 642 1
+ 813 59
= 2586 2587
all 2588
spec 80 5 212
spec 2589 230 2590
spec 2585 835 2591
subst 2477 2516 2480 2582 2592
subst 2477 2480 2467 2513 2593
* 2472 103
* 2474 2455
= 2596 2583
spec 868 1 869
refl 2595
law 2599
subst 2597 103 835 2598 2600
* 1 2455
= 2469 2602
+ 214 1
+ 1 214
= 2604 2605
spec 15 230 212
spec 2606 5 2607
refl 2468
law 2609
subst 2603 2439 2472 2608 2610
subst 2471 2595 2473 2601 2611
subst 2471 2473 2467 2594 2612
subst 2470 2468 2467 2613 2610
+ 2464 624
+ 64 2615
+ 921 2616
+ 2482 662
+ 621 2618
+ 2483 2619
= 2620 1
+ 921 2615
+ 64 2622
+ 2483 2618
+ 621 2624
= 2625 2491
= 2624 1
+ 921 624
+ 2464 2628
+ 2483 662
+ 2482 2630
= 2631 2493
+ 2483 1
+ 1 2483
= 2633 2634
spec 15 921 212
spec 2635 624 2636
refl 2629
law 2638
subst 2632 2628 2465 2637 2639
+ 2483 2493
+ 2482 2633
= 2641 2642
* 230 381
+ 2644 8
+ 2644 1
+ 5 2646
= 2645 2647
all 2648
spec 34 921 212
spec 2649 2464 2650
spec 2643 624 2651
subst 2627 2629 2466 2640 2652
refl 2623
law 2654
subst 2626 2622 2466 2653 2655
+ 2483 2491
+ 621 2633
= 2657 2658
spec 2649 64 2650
spec 2659 2615 2660
subst 2621 2623 2467 2656 2661
* 2439 1
+ 624 2663
+ 921 2664
+ 2483 2450
= 2666 2633
= 2450 1
+ 64 2464
+ 624 2669
+ 621 2482
+ 662 2671
= 2672 1
+ 624 2464
+ 64 2674
+ 662 2482
+ 621 2676
= 2677 2491
spec 665 2464 666
refl 2675
law 2680
subst 2678 2674 2615 2679 2681
+ 662 2491
= 2683 2503
spec 926 64 927
spec 2684 2464 2685
subst 2673 2675 2616 2682 2686
= 2450 663
= 2449 1
* 2472 1
* 2474 5
= 2691 1
+ 59 737
+ 69 2526
= 2694 1
+ 64 737
+ 621 2526
= 2697 2491
refl 2696
law 2699
subst 2698 737 2464 2542 2700
+ 1 2526
= 2694 2702
refl 2693
law 2704
subst 2703 59 64 1230 2705
subst 2695 2696 2669 2701 2706
spec 2585 1 2591
subst 2692 2693 2669 2707 2708
= 2449 64
refl 2663
law 2711
subst 2710 2439 2472 2608 2712
subst 2689 2690 2669 2709 2713
refl 2664
law 2715
subst 2688 2663 2669 2714 2716
subst 2668 2670 2616 2687 2717
refl 2665
law 2719
subst 2667 2664 2616 2718 2720
+ 1 2450
= 2451 2722
+ 2420 2664
refl 2724
law 2725
subst 2723 2420 921 2536 2726
subst 2463 2665 2617 2721 2727
subst 2463 2617 2467 2662 2728
subst 2463 2467 2468 2614 2729
subst 2453 103 17 2462 2730
subst 2438 2439 117 2448 2731
mp 2434 2435 2732
intro 2733
mp 2431 212 2734
intro 2735
gen 2736
mp 106 212 2737
intro 2738
dne 2739
mp 2425 212 2740
intro 2741
gen 2742
mp 121 212 2743
intro 2744
dne 2745
intro 2746
intro 2747
gen 2748
gen 2749
gen 2750
gen 2751
mp 135 2419 2752
intro 2753
= 118 17
imp 2755 89
all 2756
imp 2757 89
+ 230 1
= 2759 102
imp 2760 89
all 2761
imp 2762 89
+ 117 8
= 2764 17
spec 2761 8 212
+ 230 18
= 2767 1
= 2767 13
= 1 117
+ 230 17
= 1 2771
refl 2455
law 2773
subst 2772 2455 102 212 2774
refl 102
law 2776
subst 2770 102 2455 2775 2777
+ 1 2475
+ 2455 1
+ 2771 5
= 1 2781
= 2781 1
+ 2475 1
+ 17 230
+ 2785 5
= 2786 1
+ 5 867
spec 2301 1 2302
spec 32 117 2789
+ 5 118
+ 17 2439
= 2792 25
+ 1 230
= 2759 2794
spec 15 117 212
spec 2795 1 2796
refl 2791
law 2798
subst 2793 118 867 2797 2799
+ 2785 1
+ 17 2759
= 2801 2802
spec 646 117 647
spec 2803 1 2804
subst 2787 2791 2788 2800 2805
subst 2787 2788 2779 2790 2806
= 2781 13
spec 2795 5 2796
refl 2780
law 2810
subst 2808 2455 2475 2809 2811
subst 2783 2784 2779 2807 2812
subst 2782 2780 2779 2813 2811
+ 117 13
+ 5 17
+ 230 2816
= 2817 1
+ 1 2455
+ 5 2771
= 2820 8
refl 2819
law 2822
subst 2821 2455 2475 2809 2823
+ 230 8
+ 5 2759
= 2825 2826
+ 214 8
+ 5 2604
= 2828 2829
all 2830
spec 34 117 212
spec 2831 1 2832
spec 2827 5 2833
subst 2818 2819 2779 2824 2834
= 2767 2759
refl 2764
law 2837
subst 2836 8 13 303 2838
subst 2768 2815 2779 2835 2839
subst 2768 2779 2780 2814 2840
subst 2769 2455 102 2778 2841
subst 2768 103 17 2462 2842
mp 2765 2766 2843
intro 2844
mp 2763 212 2845
intro 2846
gen 2847
mp 106 212 2848
intro 2849
dne 2850
mp 2758 212 2851
intro 2852
gen 2853
mp 106 212 2854
intro 2855
dne 2856
intro 2857
intro 2858
gen 2859
gen 2860
gen 2861
mp 116 2754 2862
intro 2863
= 323 1
spec 96 0 212
= 325 1
subst 2867 5 1 212 329
mp 2865 2866 2868
intro 2869
intro 2870
gen 2871
gen 2872
mp 101 2864 2873
intro 2874
spec 90 1 212
spec 3 1 212
mp 3 2876 2877
intro 2878
gen 2879
mp 93 2875 2880
intro 2881
* 69 161
* 5 161
* 17 2884
= 2883 2885
imp 84 2886
all 2887
* 59 0
* 1 0
* 5 2890
= 2889 2891
ind 84
* 69 0
= 2894 1
* 5 0
* 17 0
= 2897 70
= 1 2896
mul0 1
law 2900
refl 2890
law 2902
subst 2899 2890 0 2901 2903
refl 2896
law 2905
subst 2898 0 2890 2904 2906
= 1 2897
mul0 5
law 2909
subst 2908 2896 0 2910 2906
subst 2174 2896 2891 2907 2911
mul0 59
law 2913
subst 2895 0 2891 2912 2914
mp 2892 2893 2915
* 201 6
= 2917 1
+ 82 69
* 201 5
+ 2920 201
= 2921 1
+ 83 69
+ 1201 201
= 2924 1
+ 59 5
* 17 2926
+ 69 17
* 102 2928
= 2929 813
* 17 6
= 1 2931
mulS 5 1
law 2933
refl 2884
law 2935
subst 2932 2884 2926 2934 2936
refl 2927
law 2938
subst 2930 2926 2884 2937 2939
= 1 2929
+ 69 1
* 102 2942
+ 1201 813
= 2943 2944
spec 1002 59 1003
spec 2945 5 2946
subst 2941 2927 2923 2947 2939
subst 2925 2927 2885 2940 2948
= 2921 820
refl 2919
law 2951
subst 2950 82 83 212 2952
subst 2922 2923 2885 2949 2953
mulS 69 1
law 2955
subst 2918 2919 2885 2954 2956
intro 2957
gen 2958
mp 2888 2916 2959
gen 2960
gen 2961
mp 87 2882 2962
intro 2963
+ 102 17
* 2965 5
= 2966 1
* 1 18
* 5 2965
= 2969 1
+ 832 64
+ 624 621
= 2972 1
+ 70 64
+ 125 621
+ 125 1
= 2975 2976
spec 66 1 212
spec 65 5 2978
refl 2974
law 2980
subst 2977 64 59 2979 2981
+ 1 621
= 2972 2983
spec 65 17 2978
refl 2971
law 2986
subst 2984 832 70 2985 2987
subst 2973 2974 77 2982 2988
* 5 103
+ 624 59
= 2990 2991
spec 73 17 1691
spec 2992 5 2993
subst 2970 2971 77 2989 2994
* 2965 1
* 1 2965
= 2996 2997
spec 66 18 212
spec 2998 1 2999
subst 2967 2968 77 2995 3000
gen 3001
gen 3002
gen 3003
mp 81 2964 3004
intro 3005
* 17 2274
* 17 161
+ 69 3008
= 3007 3009
imp 72 3010
all 3011
* 5 355
+ 59 2896
= 3013 3014
ind 72
* 17 323
= 3017 1
= 69 1
+ 59 0
+ 69 0
= 3021 2942
refl 3020
law 3023
subst 3022 0 2896 2911 3024
= 1 3021
add0 59
law 3027
subst 3026 3020 59 3028 3024
subst 3019 3020 3014 3025 3029
= 3017 70
refl 3013
law 3032
subst 3031 355 1 359 3033
subst 3018 59 3014 3030 3034
mp 3015 3016 3035
* 102 2288
= 3037 1
* 17 9
s 18
* 102 3040
= 3041 1
+ 68 17
* 102 18
+ 3044 102
= 3045 1
+ 71 17
+ 201 125
+ 3048 102
= 3049 1
+ 70 17
+ 69 3051
+ 125 102
+ 201 3053
+ 201 1
= 3054 3055
* 102 6
= 1 3057
mulS 17 1
law 3059
refl 3008
law 3061
subst 3058 3008 3051 3060 3062
refl 3052
law 3064
subst 3056 3051 3008 3063 3065
+ 3048 1
+ 201 2976
= 3067 3068
+ 678 5
+ 3070 1
+ 678 8
= 3071 3072
all 3073
spec 23 69 212
spec 3074 70 3075
spec 3069 17 3076
subst 3050 3052 3009 3066 3077
= 3045 835
refl 3043
law 3080
subst 3079 68 71 212 3081
subst 3046 3047 3009 3078 3082
mulS 17 8
law 3084
subst 3042 3043 3009 3083 3085
= 3037 813
addS 5 1
law 3088
refl 3007
law 3090
subst 3087 2274 9 3089 3091
subst 3038 3039 3009 3086 3092
intro 3093
gen 3094
mp 3012 3036 3095
gen 3096
gen 3097
mp 75 3006 3098
intro 3099
* 161 5
= 2884 3101
imp 65 3102
all 3103
= 2890 48
ind 65
= 2896 1
* 0 5
= 1 3108
spec 49 1 212
refl 48
law 3111
subst 3109 48 0 3110 3112
subst 3107 0 48 3113 2901
mp 3105 3106 3114
= 2931 1
= 2928 1
+ 64 5
* 6 17
= 1 3119
spec 62 1 212
spec 61 5 3121
refl 3101
law 3123
subst 3120 3101 3118 3122 3124
= 2928 42
refl 2926
law 3127
subst 3126 59 64 212 3128
subst 3117 3118 3101 3125 3129
subst 3116 2926 3101 3130 2934
intro 3131
gen 3132
mp 3104 3115 3133
gen 3134
mp 67 3100 3135
intro 3136
* 6 161
+ 2884 161
= 3138 3139
imp 61 3140
all 3141
* 161 0
+ 2890 0
= 3143 3144
ind 61
* 6 0
= 3147 1
+ 2896 0
= 1 3149
add0 2890
law 3151
refl 3144
law 3153
subst 3150 3144 2890 3152 3154
subst 2174 2890 3144 3155 2904
mul0 161
law 3157
subst 3148 0 3144 3156 3158
mp 3145 3146 3159
* 136 6
= 3161 1
+ 58 6
+ 613 136
= 3164 1
+ 60 6
+ 69 5
+ 3167 136
= 3168 1
+ 60 5
s 3170
+ 3167 17
s 3172
= 3173 1
+ 2926 1
s 3175
+ 2928 5
s 3177
= 3178 1
+ 2926 161
+ 2928 6
= 3181 2276
refl 3180
law 3183
subst 3182 2926 2884 2937 3184
= 1 3181
addS 2926 1
law 3187
subst 3186 3180 3176 3188 3184
subst 3179 3180 3139 3185 3189
= 3173 161
+ 3167 1
+ 2942 5
= 3192 3193
+ 201 5
+ 3195 1
+ 3055 5
= 3196 3197
all 3198
spec 29 59 212
spec 3199 1 3200
spec 3194 5 3201
refl 3171
law 3203
subst 3191 3170 3175 3202 3204
subst 3174 3176 3139 3190 3205
addS 60 5
law 3207
subst 3169 3171 3139 3206 3208
= 3164 2280
refl 3163
law 3211
subst 3210 58 60 212 3212
subst 3165 3166 3139 3209 3213
mulS 6 1
law 3215
subst 3162 3163 3139 3214 3216
intro 3217
gen 3218
mp 3142 3160 3219
gen 3220
mp 63 3137 3221
intro 3222
* 51 161
= 3224 161
imp 56 3225
all 3226
* 51 0
= 3228 0
ind 56
mul0 51
law 3231
mp 3229 3230 3232
* 51 6
= 3234 1
+ 55 51
+ 752 51
= 3237 1
+ 55 0
s 3239
+ 752 0
s 3241
= 3242 1
s 55
s 752
= 3245 161
refl 3244
law 3247
subst 3246 55 1 212 3248
= 3242 161
add0 55
law 3251
refl 3240
law 3253
subst 3250 3239 55 3252 3254
subst 3243 3244 161 3249 3255
addS 55 0
law 3257
subst 3238 3240 161 3256 3258
mulS 51 1
law 3260
subst 3235 3236 161 3259 3261
intro 3262
gen 3263
mp 3227 3233 3264
mp 57 3223 3265
intro 3266
= 1675 1
+ 2890 1
+ 2896 5
= 3270 1
= 3270 13
refl 3269
law 3273
subst 3272 2890 0 2901 3274
subst 3271 2 1 2877 3275
mulS 1 0
law 3277
subst 3268 3269 1 3276 3278
gen 3279
mp 54 3267 3280
intro 3281
* 0 161
= 3283 0
imp 49 3284
all 3285
* 0 0
= 3287 0
ind 49
mul0 0
law 3290
mp 3288 3289 3291
* 0 6
= 3293 1
+ 48 0
+ 3108 0
= 3296 1
add0 48
law 3298
subst 3297 48 0 212 3299
mulS 0 1
law 3301
subst 3294 3295 0 3300 3302
intro 3303
gen 3304
mp 3286 3292 3305
mp 50 3282 3306
intro 3307
= 103 25
= 102 17
imp 3309 3310
= 118 8
= 117 5
imp 3312 3313
all 3314
spec 40 17 212
spec 3315 5 3316
spec 3311 1 3317
= 642 1
= 2344 1
spec 14 5 351
subst 3320 13 8 3321 212
subst 3319 42 8 3322 2380
mp 36 3318 3323
intro 3324
gen 3325
gen 3326
gen 3327
mp 47 3308 3328
intro 3329
+ 17 161
= 3331 2274
imp 3332 37
imp 38 3333
all 3334
= 323 355
imp 3336 94
ind 38
= 17 1
subst 2867 355 1 359 212
subst 3339 323 1 3340 2293
intro 3341
mp 3337 3338 3342
= 2339 9
inj 25 8
law 3345
+ 102 6
= 3347 1
subst 3348 2274 9 3089 212
= 1 3347
addS 17 1
law 3351
refl 3331
law 3353
subst 3350 3331 2339 3352 3354
subst 2342 3331 9 3349 3355
mp 3344 3346 3356
mp 36 212 3357
intro 3358
intro 3359
gen 3360
mp 3335 3343 3361
gen 3362
gen 3363
mp 41 3330 3364
intro 3365
+ 102 18
= 3367 1
+ 2965 5
= 3369 1
+ 2816 1
+ 17 102
+ 3372 1
+ 17 103
= 3373 3374
spec 646 17 647
spec 3375 1 3376
= 3369 13
spec 836 5 837
refl 19
law 3380
subst 3378 18 2816 3379 3381
subst 3370 3371 31 3377 3382
= 1 3369
+ 2965 1
+ 102 25
= 3385 3386
= 2780 2764
all 3388
spec 23 17 212
spec 3389 5 3390
spec 3387 1 3391
subst 3384 19 20 3392 3381
subst 3368 19 31 3383 3393
gen 3394
gen 3395
gen 3396
mp 35 3366 3397
intro 3398
+ 17 13
+ 642 17
= 1 3401
spec 3389 1 3390
spec 645 5 3403
refl 26
law 3405
subst 3402 26 3400 3404 3406
= 3367 103
refl 20
law 3409
subst 3408 8 13 303 3410
subst 3368 3400 26 3407 3411
subst 3370 20 26 3412 3392
gen 3413
gen 3414
gen 3415
mp 30 3399 3416
intro 3417
+ 18 161
+ 17 2274
= 3419 3420
imp 21 3421
all 3422
+ 8 0
+ 5 355
= 3424 3425
ind 21
+ 18 0
= 3428 1
= 18 25
= 1 323
refl 355
law 3432
subst 3431 355 1 359 3433
refl 8
law 3435
subst 3430 1 355 3434 3436
add0 8
law 3438
subst 3429 8 3425 3437 3439
mp 3426 3427 3440
+ 2965 6
= 3442 1
s 19
s 3369
= 3445 1
s 20
s 3367
= 3448 1
+ 17 9
+ 102 3040
= 3451 103
= 1 2288
subst 3453 2274 9 3089 2308
refl 3450
law 3455
subst 3452 9 2274 3454 3456
= 1 3451
addS 17 8
law 3459
subst 3458 3450 3447 3460 3456
subst 3449 3450 3420 3457 3461
= 3445 161
refl 3444
law 3464
subst 3463 19 20 212 3465
subst 3446 3447 3420 3462 3466
addS 18 1
law 3468
subst 3443 3444 3420 3467 3469
intro 3470
gen 3471
mp 3423 3441 3472
gen 3473
gen 3474
mp 24 3418 3475
intro 3476
= 2274 284
imp 14 3478
all 3479
= 355 2
ind 14
+ 0 5
= 1 3483
refl 2
law 3485
subst 3484 2 1 2877 3486
subst 2865 1 2 3487 359
mp 3481 3482 3488
= 3040 1
s 13
= 1 287
spec 11 1 212
spec 10 5 3493
subst 3492 284 3491 3494 371
= 3040 161
refl 9
law 3497
subst 3496 8 13 212 3498
subst 3490 3491 284 3495 3499
subst 2289 9 284 3500 3089
intro 3501
gen 3502
mp 3480 3489 3503
gen 3504
mp 16 3477 3505
intro 3506
+ 6 161
s 2274
= 3508 3509
imp 10 3510
all 3511
+ 161 0
= 3513 356
ind 10
+ 6 0
= 3516 1
subst 2201 1 355 3434 2226
add0 161
law 3519
subst 3517 161 356 3518 3520
mp 3514 3515 3521
+ 136 6
= 3523 1
s 7
s 290
= 3526 1
s 9
s 3040
= 3529 161
refl 3528
law 3531
subst 3530 9 2274 3454 3532
= 3526 161
refl 3525
law 3535
subst 3534 7 9 212 3536
subst 3527 3528 3509 3533 3537
addS 6 1
law 3539
subst 3524 3525 3509 3538 3540
intro 3541
gen 3542
mp 3512 3522 3543
gen 3544
mp 12 3507 3545
intro 3546
+ 0 161
= 3548 161
imp 3 3549
all 3550
+ 0 0
= 3552 0
ind 3
add0 0
law 3555
mp 3553 3554 3556
+ 0 6
= 3558 1
s 2
s 3483
= 3561 161
refl 3560
law 3563
subst 3562 2 1 212 3564
addS 0 1
law 3566
subst 3559 3560 161 3565 3567
intro 3568
gen 3569
mp 3551 3557 3570
mp 4 3547 3571"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False)))) → (((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ ((Nat.succ n3) * n0)) * n4) = (Nat.succ ((Nat.succ ((Nat.succ n2) * n0)) * n5))) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, ((n4 + n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n0))))) → ((∃ n4 : Nat, ((n2 + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ ((Nat.succ n3) * n0)) * n4) = (Nat.succ ((Nat.succ ((Nat.succ n2) * n0)) * n5))))))))))))) :=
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
