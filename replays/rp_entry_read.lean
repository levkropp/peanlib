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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
s 4
v n3
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n4
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
imp 23 10
all 24
imp 25 10
all 26
all 27
all 28"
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
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
= 5 1
imp 104 77
= 87 5
imp 106 77
all 107
imp 108 77
imp 105 109
imp 85 110
all 111
all 112
+ 39 1
= 114 6
imp 115 77
all 116
imp 117 77
all 118
v n3
s 120
= 7 121
imp 122 77
all 123
imp 124 77
* 121 1
+ 126 5
= 127 17
imp 128 77
all 129
imp 130 77
imp 131 77
imp 125 132
imp 133 77
imp 134 77
all 135
imp 136 77
all 137
all 138
* 86 120
s 140
= 7 141
imp 142 77
all 143
imp 144 77
* 141 1
+ 146 5
v n4
= 147 148
imp 149 77
all 150
imp 151 77
imp 152 77
imp 145 153
imp 154 77
* 1 141
+ 156 5
= 148 157
imp 158 77
all 159
imp 160 77
imp 161 77
imp 145 162
imp 163 77
imp 155 164
all 165
all 166
all 167
all 168
imp 155 77
all 170
* 121 148
s 172
= 7 173
imp 174 77
all 175
imp 176 77
* 173 1
+ 178 5
= 179 17
imp 180 77
all 181
imp 182 77
imp 183 77
imp 177 184
imp 185 77
imp 186 77
all 187
imp 188 77
* 97 5
hyp
spec 138 190 191
spec 189 17 192
v n5
* 1 173
+ 195 5
= 194 196
imp 197 77
all 198
imp 199 77
imp 200 77
imp 177 201
imp 202 77
imp 203 77
all 204
imp 205 77
spec 204 1 191
= 179 194
imp 208 77
all 209
imp 210 77
imp 211 77
imp 177 212
imp 213 77
imp 214 203
* 86 194
s 216
= 7 217
imp 218 77
all 219
imp 220 77
* 217 1
+ 222 5
v n6
= 223 224
imp 225 77
all 226
imp 227 77
imp 228 77
imp 221 229
imp 230 77
* 1 217
+ 232 5
= 224 233
imp 234 77
all 235
imp 236 77
imp 237 77
imp 221 238
imp 239 77
imp 231 240
all 241
v n7
= 147 243
imp 244 77
all 245
imp 246 77
imp 247 77
imp 145 248
imp 249 77
= 243 157
imp 251 77
all 252
imp 253 77
imp 254 77
imp 145 255
imp 256 77
imp 250 257
all 258
all 259
spec 168 120 191
spec 260 17 261
spec 242 5 262
spec 215 1 263
mp 155 264 191
mp 164 207 265
intro 266
mp 206 191 267
intro 268
gen 269
mp 171 193 270
intro 271
dne 272
gen 273
gen 274
gen 275
intro 276
mp 145 191 191
intro 278
intro 279
mp 154 191 280
intro 281
dne 282
mp 145 191 283
mp 152 191 191
intro 285
intro 286
mp 154 191 287
intro 288
dne 289
+ 195 17
= 194 291
imp 292 77
all 293
imp 294 77
spec 293 1 191
= 194 1
* 173 5
+ 298 17
+ 1 17
= 299 300
= 178 195
spec 54 141 191
spec 302 1 303
refl 147
law 305
subst 301 146 156 304 306
= 1 299
subst 308 147 148 191 306
subst 297 147 157 307 309
mp 158 296 310
intro 311
mp 295 191 312
intro 313
gen 314
mp 151 290 315
intro 316
dne 317
mp 161 284 318
intro 319
intro 320
gen 321
gen 322
gen 323
gen 324
mp 169 277 325
intro 326
= 127 86
imp 328 77
all 329
imp 330 77
imp 331 77
imp 125 332
imp 333 77
imp 334 77
all 335
imp 336 77
imp 137 337
all 338
= 7 86
imp 340 77
all 341
imp 342 77
* 86 1
+ 344 5
= 345 0
imp 346 77
all 347
imp 348 77
imp 349 77
imp 343 350
imp 351 77
imp 352 77
all 353
imp 354 77
ind 137
+ 46 0
= 357 0
imp 358 77
all 359
imp 360 77
imp 361 77
imp 118 362
imp 363 77
spec 353 0 191
spec 118 1 191
mp 118 191 366
* 97 0
+ 368 0
= 369 0
spec 359 0 191
* 6 0
+ 372 0
= 373 1
mul0 97
law 375
add0 368
law 377
subst 374 368 0 376 378
mp 370 371 379
intro 380
mp 361 367 381
intro 382
mp 364 365 383
intro 384
mp 355 356 385
s 148
= 7 387
imp 388 77
all 389
imp 390 77
* 387 1
+ 392 5
= 393 121
imp 394 77
all 395
imp 396 77
imp 397 77
imp 391 398
imp 399 77
imp 400 77
all 401
imp 402 77
mp 131 191 191
intro 404
intro 405
mp 133 191 406
intro 407
dne 408
s 194
= 7 410
imp 411 77
all 412
imp 413 77
* 410 1
+ 415 5
= 416 387
imp 417 77
all 418
imp 419 77
imp 420 77
imp 414 421
imp 422 77
imp 423 77
all 424
imp 425 77
= 6 121
imp 427 77
s 86
+ 429 1
= 430 387
imp 431 77
all 432
imp 433 77
+ 392 86
= 435 121
imp 436 77
all 437
imp 438 77
imp 439 77
imp 434 440
imp 441 77
spec 424 6 191
= 87 387
imp 444 77
all 445
imp 446 77
+ 121 1
= 448 5
imp 449 77
all 450
imp 451 77
= 86 1
imp 453 77
s 121
+ 455 1
= 456 5
imp 457 77
all 458
imp 459 77
imp 454 460
imp 452 461
spec 112 6 191
spec 462 121 463
mp 447 464 191
mp 428 465 191
mp 434 191 466
+ 126 6
= 468 86
spec 437 1 191
* 387 5
+ 471 86
= 472 1
s 127
+ 471 17
s 475
= 476 97
refl 474
law 478
subst 477 127 17 191 479
addS 126 5
law 481
subst 473 474 86 480 482
mp 469 470 483
intro 484
mp 439 467 485
intro 486
mp 442 443 487
intro 488
mp 426 191 489
intro 490
= 114 387
imp 492 77
all 493
imp 494 77
+ 392 0
= 496 121
imp 497 77
all 498
imp 499 77
imp 500 77
imp 495 501
imp 502 77
spec 424 0 191
spec 118 120 191
mp 495 191 505
* 121 97
+ 507 0
= 508 86
spec 498 97 191
* 387 6
+ 511 0
= 512 1
+ 126 121
+ 471 387
= 515 1
+ 52 1
+ 52 86
= 517 518
= 1 387
= 1 86
refl 6
law 522
subst 521 6 121 191 523
refl 121
law 525
subst 520 121 6 524 526
+ 46 6
refl 528
law 529
subst 519 6 121 527 530
subst 516 468 86 483 531
mulS 121 1
law 533
add0 507
law 535
subst 513 507 514 534 536
subst 513 514 86 532 537
mp 509 510 538
intro 539
mp 500 506 540
intro 541
mp 503 504 542
intro 543
mp 426 191 544
intro 545
mp 428 491 546
intro 547
dne 548
mp 426 191 549
intro 550
gen 551
mp 130 409 552
intro 553
dne 554
intro 555
mp 125 191 191
intro 557
intro 558
mp 133 191 559
intro 560
dne 561
mp 125 556 562
mp 403 191 563
intro 564
gen 565
mp 136 191 566
intro 567
dne 568
intro 569
gen 570
mp 339 386 571
gen 572
mp 139 327 573
intro 574
imp 80 118
spec 93 0 191
spec 576 1 577
spec 80 1 191
mp 80 578 579
gen 580
mp 119 575 581
intro 582
= 448 17
imp 584 77
all 585
imp 586 77
spec 102 1 191
mp 96 588 191
+ 387 1
= 590 120
imp 591 77
all 592
imp 593 77
spec 592 1 191
+ 387 5
= 596 1
+ 120 5
= 1 120
+ 148 17
= 1 600
refl 598
law 602
subst 601 598 17 191 603
refl 17
law 605
subst 599 17 598 604 606
+ 148 1
= 596 608
= 1 17
refl 5
law 611
subst 610 5 97 191 612
+ 1 120
+ 39 614
+ 120 97
+ 148 6
= 1 617
= 617 1
+ 120 114
+ 39 5
+ 148 621
= 622 1
+ 120 1
+ 39 624
+ 148 5
+ 39 626
= 627 114
+ 1 148
= 608 629
spec 15 120 191
spec 630 1 631
refl 625
law 633
subst 628 624 614 632 634
+ 148 114
+ 39 608
= 636 637
+ 194 8
+ 194 1
+ 5 640
= 639 641
all 642
spec 34 120 191
spec 643 39 644
spec 638 1 645
subst 623 625 615 635 646
= 617 608
= 6 1
+ 1 39
spec 15 1 191
spec 14 39 651
+ 5 39
= 1 653
= 653 1
+ 1 0
s 656
+ 5 0
s 658
= 659 97
add0 1
law 661
refl 657
law 663
subst 660 656 1 662 664
addS 1 0
law 666
subst 655 657 97 665 667
refl 650
law 669
subst 654 650 97 668 670
subst 649 650 114 652 671
refl 616
law 673
subst 648 97 114 672 674
subst 619 620 615 647 675
subst 618 616 615 676 674
+ 39 120
+ 678 1
+ 39 148
+ 680 5
= 681 1
+ 680 1
= 683 637
+ 621 1
+ 39 8
= 685 686
all 687
spec 23 39 191
spec 688 120 689
spec 684 1 690
subst 682 625 615 635 691
= 596 13
= 387 1
+ 120 39
spec 630 39 631
+ 148 39
= 1 697
= 697 1
+ 120 0
s 700
+ 148 0
s 702
= 703 97
add0 120
law 705
refl 701
law 707
subst 704 700 120 706 708
addS 120 0
law 710
subst 699 701 121 709 711
refl 695
law 713
subst 698 695 121 712 714
subst 694 695 678 696 715
refl 448
law 717
subst 693 121 678 716 718
subst 597 679 615 692 719
subst 597 615 616 677 720
subst 609 97 5 613 721
subst 597 598 17 607 722
mp 584 595 723
intro 724
mp 594 191 725
intro 726
gen 727
mp 100 589 728
intro 729
dne 730
mp 587 191 731
intro 732
= 17 5
= 120 1
= 120 624
= 1 5
refl 1
law 738
subst 737 1 0 191 739
= 1 700
+ 17 0
add0 17
law 743
refl 742
law 745
subst 741 742 17 744 746
subst 736 0 1 740 747
subst 735 25 5 191 748
mp 734 191 749
intro 750
dne 751
mp 587 191 752
intro 753
mp 96 733 754
intro 755
dne 756
mp 587 191 757
intro 758
gen 759
mp 84 191 760
intro 761
dne 762
intro 763
intro 764
gen 765
gen 766
mp 113 583 767
intro 768
= 97 0
imp 770 77
= 6 97
imp 772 77
all 773
imp 774 77
imp 771 775
imp 102 776
all 777
= 0 0
imp 779 77
= 0 97
imp 781 77
all 782
imp 783 77
imp 780 784
ind 102
refl 0
law 787
mp 779 191 788
intro 789
dne 790
intro 791
mp 785 786 792
= 97 97
spec 773 1 191
refl 97
law 796
mp 794 795 797
intro 798
intro 799
intro 800
gen 801
mp 778 793 802
mp 103 769 803
intro 804
= 448 86
imp 806 77
all 807
imp 808 77
spec 807 1 191
+ 121 5
= 811 97
= 1 598
refl 25
law 814
subst 813 25 5 191 815
subst 610 5 25 816 612
= 811 1
+ 39 300
s 25
s 598
= 1 821
= 821 1
+ 300 39
+ 5 120
+ 825 39
= 826 1
+ 39 17
+ 1 828
+ 5 114
= 830 686
spec 34 1 191
spec 33 39 832
spec 831 17 833
+ 17 39
+ 1 835
+ 5 695
= 837 8
= 624 614
spec 15 17 191
spec 839 39 840
refl 836
law 842
subst 838 835 828 841 843
+ 825 1
+ 5 624
= 845 846
spec 23 1 191
spec 22 17 848
spec 847 39 849
subst 827 836 829 844 850
subst 827 829 819 834 851
s 300
= 1 826
+ 300 0
s 855
+ 825 0
s 857
= 858 97
add0 300
law 860
refl 856
law 862
subst 859 855 300 861 863
addS 300 0
law 865
subst 827 856 853 864 866
refl 824
law 868
subst 854 824 853 867 869
= 821 97
spec 839 1 840
refl 820
law 873
subst 871 25 300 872 874
subst 823 853 824 870 875
subst 823 824 819 852 876
subst 822 820 819 877 874
+ 828 1
+ 678 5
= 880 1
+ 39 25
+ 39 598
= 883 114
refl 882
law 885
subst 884 25 300 872 886
= 679 625
spec 688 17 689
spec 888 1 889
subst 881 882 819 887 890
= 811 13
= 121 1
= 1 695
= 695 1
s 742
= 701 97
refl 896
law 898
subst 897 742 17 744 899
addS 17 0
law 901
subst 895 896 86 900 902
refl 835
law 904
subst 894 835 86 903 905
subst 893 835 828 841 906
refl 87
law 908
subst 892 86 828 907 909
subst 818 879 819 891 910
subst 818 819 820 878 911
subst 812 25 5 817 912
mp 88 810 913
intro 914
mp 809 191 915
intro 916
gen 917
mp 84 191 918
intro 919
dne 920
intro 921
gen 922
gen 923
mp 94 805 924
intro 925
spec 78 1 191
spec 3 1 191
mp 3 927 928
intro 929
gen 930
mp 81 926 931
intro 932
* 57 97
* 5 97
* 17 935
= 934 936
imp 72 937
all 938
* 47 0
* 1 0
* 5 941
= 940 942
ind 72
* 57 0
= 945 1
= 0 1
* 5 0
* 17 0
= 949 58
= 1 948
mul0 1
law 952
refl 941
law 954
subst 951 941 0 953 955
refl 948
law 957
subst 950 0 941 956 958
= 1 949
mul0 5
law 961
subst 960 948 0 962 958
subst 947 948 942 959 963
mul0 47
law 965
subst 946 0 942 964 966
mp 943 944 967
* 120 17
* 969 6
= 970 1
+ 70 57
* 969 5
+ 973 969
= 974 1
+ 71 57
* 120 57
+ 977 969
= 978 1
+ 47 5
* 17 980
+ 57 17
* 120 982
* 120 1
= 983 984
* 17 6
= 1 986
mulS 5 1
law 988
refl 935
law 990
subst 987 935 980 989 991
refl 981
law 993
subst 985 980 935 992 994
= 1 983
+ 57 1
* 120 997
+ 977 984
= 998 999
* 148 8
* 148 5
* 148 1
+ 1002 1003
= 1001 1004
all 1005
spec 62 17 191
spec 1006 47 1007
spec 1000 5 1008
subst 996 981 976 1009 994
subst 979 981 936 995 1010
+ 1 969
= 974 1012
refl 972
law 1014
subst 1013 70 71 191 1015
subst 975 976 936 1011 1016
mulS 57 1
law 1018
subst 971 972 936 1017 1019
intro 1020
gen 1021
mp 939 968 1022
gen 1023
gen 1024
mp 75 933 1025
intro 1026
+ 120 17
* 1028 5
= 1029 1
* 1 18
* 5 1028
= 1032 1
* 1 17
+ 1034 52
* 5 120
* 5 17
+ 1036 1037
= 1038 1
+ 58 52
* 120 5
+ 1041 1037
+ 1041 1
= 1042 1043
spec 54 1 191
spec 53 5 1045
refl 1040
law 1047
subst 1044 52 47 1046 1048
+ 1 1037
= 1038 1050
spec 53 17 1045
refl 1035
law 1053
subst 1051 1034 58 1052 1054
subst 1039 1040 65 1049 1055
* 5 624
+ 1036 47
= 1057 1058
spec 62 1 191
spec 61 17 1060
spec 1059 5 1061
subst 1033 1035 65 1056 1062
* 1028 1
* 1 1028
= 1064 1065
spec 54 18 191
spec 1066 1 1067
subst 1030 1031 65 1063 1068
gen 1069
gen 1070
gen 1071
mp 69 1027 1072
intro 1073
+ 5 97
* 17 1075
* 17 97
+ 57 1077
= 1076 1078
imp 60 1079
all 1080
* 5 656
+ 47 948
= 1082 1083
ind 60
* 17 658
= 1086 1
= 57 1
+ 47 0
+ 57 0
= 1090 997
refl 1089
law 1092
subst 1091 0 948 963 1093
= 1 1090
add0 47
law 1096
subst 1095 1089 47 1097 1093
subst 1088 1089 1083 1094 1098
= 1086 58
refl 1082
law 1101
subst 1100 656 1 662 1102
subst 1087 47 1083 1099 1103
mp 1084 1085 1104
+ 17 6
* 120 1106
= 1107 1
* 17 9
s 18
* 120 1110
= 1111 1
+ 56 17
* 120 18
+ 1114 120
= 1115 1
+ 59 17
+ 969 1041
+ 1118 120
= 1119 1
+ 58 17
+ 57 1121
+ 1041 120
+ 969 1123
+ 969 1
= 1124 1125
* 120 6
= 1 1127
mulS 17 1
law 1129
refl 1077
law 1131
subst 1128 1077 1121 1130 1132
refl 1122
law 1134
subst 1126 1121 1077 1133 1135
+ 1118 1
+ 969 1043
= 1137 1138
* 148 120
+ 1140 5
+ 1141 1
+ 1140 8
= 1142 1143
all 1144
spec 23 57 191
spec 1145 58 1146
spec 1139 17 1147
subst 1120 1122 1078 1136 1148
= 1115 614
refl 1113
law 1151
subst 1150 56 59 191 1152
subst 1116 1117 1078 1149 1153
mulS 17 8
law 1155
subst 1112 1113 1078 1154 1156
= 1107 984
addS 5 1
law 1159
refl 1076
law 1161
subst 1158 1075 9 1160 1162
subst 1108 1109 1078 1157 1163
intro 1164
gen 1165
mp 1081 1105 1166
gen 1167
gen 1168
mp 63 1074 1169
intro 1170
= 935 190
imp 53 1172
all 1173
= 941 36
ind 53
= 948 1
* 0 5
= 1 1178
spec 37 1 191
refl 36
law 1181
subst 1179 36 0 1180 1182
subst 1177 0 36 1183 953
mp 1175 1176 1184
= 986 1
= 982 1
+ 52 5
* 6 17
= 1 1189
spec 50 1 191
spec 49 5 1191
refl 190
law 1193
subst 1190 190 1188 1192 1194
= 982 300
refl 980
law 1197
subst 1196 47 52 191 1198
subst 1187 1188 190 1195 1199
subst 1186 980 190 1200 989
intro 1201
gen 1202
mp 1174 1185 1203
gen 1204
mp 55 1171 1205
intro 1206
* 6 97
+ 935 97
= 1208 1209
imp 49 1210
all 1211
+ 941 0
= 368 1213
ind 49
= 372 1
+ 948 0
= 1 1217
add0 941
law 1219
refl 1213
law 1221
subst 1218 1213 941 1220 1222
subst 947 941 1213 1223 956
subst 1216 0 1213 1224 376
mp 1214 1215 1225
* 86 6
= 1227 1
* 86 5
+ 1229 86
= 1230 1
+ 48 6
+ 57 5
+ 1233 86
= 1234 1
+ 48 5
s 1236
+ 1233 17
s 1238
= 1239 1
+ 980 1
s 1241
+ 982 5
s 1243
= 1244 1
+ 980 97
+ 982 6
+ 1 6
= 1247 1248
refl 1246
law 1250
subst 1249 980 935 992 1251
= 1 1247
addS 980 1
law 1254
subst 1253 1246 1242 1255 1251
subst 1245 1246 1209 1252 1256
= 1239 97
+ 1233 1
+ 997 5
= 1259 1260
+ 969 5
+ 1262 1
+ 1125 5
= 1263 1264
all 1265
spec 29 47 191
spec 1266 1 1267
spec 1261 5 1268
refl 1237
law 1270
subst 1258 1236 1241 1269 1271
subst 1240 1242 1209 1257 1272
addS 48 5
law 1274
subst 1235 1237 1209 1273 1275
+ 1 86
= 1230 1277
subst 1278 46 48 191 530
subst 1231 1232 1209 1276 1279
mulS 6 1
law 1281
subst 1228 528 1209 1280 1282
intro 1283
gen 1284
mp 1212 1226 1285
gen 1286
mp 51 1207 1287
intro 1288
* 39 97
= 1290 97
imp 44 1291
all 1292
* 39 0
= 1294 0
ind 44
mul0 39
law 1297
mp 1295 1296 1298
* 39 6
= 1300 1
+ 43 39
* 39 5
+ 1303 39
= 1304 1
+ 43 0
s 1306
+ 1303 0
s 1308
= 1309 1
s 43
s 1303
= 1312 97
refl 1311
law 1314
subst 1313 43 1 191 1315
= 1309 97
add0 43
law 1318
refl 1307
law 1320
subst 1317 1306 43 1319 1321
subst 1310 1311 97 1316 1322
addS 43 0
law 1324
subst 1305 1307 97 1323 1325
mulS 39 1
law 1327
subst 1301 1302 97 1326 1328
intro 1329
gen 1330
mp 1293 1299 1331
mp 45 1289 1332
intro 1333
* 5 39
= 1335 1
+ 941 1
+ 948 5
= 1338 1
= 1338 13
refl 1337
law 1341
subst 1340 941 0 953 1342
subst 1339 2 1 928 1343
mulS 1 0
law 1345
subst 1336 1337 1 1344 1346
gen 1347
mp 42 1334 1348
intro 1349
* 0 97
= 1351 0
imp 37 1352
all 1353
* 0 0
= 1355 0
ind 37
mul0 0
law 1358
mp 1356 1357 1359
* 0 6
= 1361 1
+ 36 0
+ 1178 0
= 1364 1
add0 36
law 1366
subst 1365 36 0 191 1367
mulS 0 1
law 1369
subst 1362 1363 0 1368 1370
intro 1371
gen 1372
mp 1354 1360 1373
mp 38 1350 1374
intro 1375
+ 120 18
= 1377 1
+ 1028 5
= 1379 1
+ 5 17
+ 1381 1
+ 17 120
+ 1383 1
+ 17 624
= 1384 1385
+ 598 1
+ 120 8
= 1387 1388
all 1389
spec 23 5 191
spec 1390 17 1391
spec 1386 1 1392
= 1379 13
spec 839 5 840
refl 19
law 1396
subst 1394 18 1381 1395 1397
subst 1380 1382 31 1393 1398
= 1 1379
+ 1028 1
+ 120 25
= 1401 1402
+ 626 1
+ 148 8
= 1404 1405
all 1406
spec 23 17 191
spec 1407 5 1408
spec 1403 1 1409
subst 1400 19 20 1410 1397
subst 1378 19 31 1399 1411
gen 1412
gen 1413
gen 1414
mp 35 1376 1415
intro 1416
+ 17 13
+ 598 17
= 1 1419
spec 1407 1 1408
spec 1389 5 1421
refl 26
law 1423
subst 1420 26 1418 1422 1424
= 1377 624
= 25 300
spec 15 5 191
spec 1427 1 1428
refl 20
law 1430
subst 1426 8 13 1429 1431
subst 1378 1418 26 1425 1432
subst 1380 20 26 1433 1410
gen 1434
gen 1435
gen 1436
mp 30 1417 1437
intro 1438
+ 18 97
+ 17 1075
= 1440 1441
imp 21 1442
all 1443
+ 8 0
+ 5 656
= 1445 1446
ind 21
+ 18 0
= 1449 1
= 18 25
= 1 658
refl 656
law 1453
subst 1452 656 1 662 1454
refl 8
law 1456
subst 1451 1 656 1455 1457
add0 8
law 1459
subst 1450 8 1446 1458 1460
mp 1447 1448 1461
+ 1028 6
= 1463 1
s 19
s 1379
= 1466 1
s 20
s 1377
= 1469 1
+ 17 9
+ 120 1110
= 1472 624
= 1 1106
refl 1075
law 1475
subst 1474 1075 9 1160 1476
refl 1471
law 1478
subst 1473 9 1075 1477 1479
= 1 1472
addS 17 8
law 1482
subst 1481 1471 1468 1483 1479
subst 1470 1471 1441 1480 1484
= 1466 97
refl 1465
law 1487
subst 1486 19 20 191 1488
subst 1467 1468 1441 1485 1489
addS 18 1
law 1491
subst 1464 1465 1441 1490 1492
intro 1493
gen 1494
mp 1444 1462 1495
gen 1496
gen 1497
mp 24 1439 1498
intro 1499
+ 97 5
= 1075 1501
imp 14 1502
all 1503
= 656 2
ind 14
= 658 1
+ 0 5
= 1 1508
refl 2
law 1510
subst 1509 2 1 928 1511
subst 1507 1 2 1512 662
mp 1505 1506 1513
= 1106 1
= 1110 1
s 13
+ 6 17
= 1 1518
spec 11 1 191
spec 10 5 1520
refl 1501
law 1522
subst 1519 1501 1517 1521 1523
= 1110 97
refl 9
law 1526
subst 1525 8 13 191 1527
subst 1516 1517 1501 1524 1528
subst 1515 9 1501 1529 1160
intro 1530
gen 1531
mp 1504 1514 1532
gen 1533
mp 16 1500 1534
intro 1535
+ 6 97
s 1075
= 1537 1538
imp 10 1539
all 1540
+ 97 0
= 1542 657
ind 10
+ 6 0
= 1545 1
subst 772 1 656 1455 797
add0 97
law 1548
subst 1546 97 657 1547 1549
mp 1543 1544 1550
+ 86 6
= 1552 1
s 7
+ 86 5
s 1555
= 1556 1
s 9
s 1110
= 1559 97
refl 1558
law 1561
subst 1560 9 1075 1477 1562
= 1556 97
refl 1554
law 1565
subst 1564 7 9 191 1566
subst 1557 1558 1538 1563 1567
addS 6 1
law 1569
subst 1553 1554 1538 1568 1570
intro 1571
gen 1572
mp 1541 1551 1573
gen 1574
mp 12 1536 1575
intro 1576
+ 0 97
= 1578 97
imp 3 1579
all 1580
+ 0 0
= 1582 0
ind 3
add0 0
law 1585
mp 1583 1584 1586
+ 0 6
= 1588 1
s 2
s 1508
= 1591 97
refl 1590
law 1593
subst 1592 2 1 191 1594
addS 0 1
law 1596
subst 1589 1590 97 1595 1597
intro 1598
gen 1599
mp 1581 1587 1600
mp 4 1577 1601"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))))))) :=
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
