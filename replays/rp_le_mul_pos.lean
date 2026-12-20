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
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 10 2
* 10 4
= 11 12
imp 13 6
all 14
imp 15 6
imp 9 16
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
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 8 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
v n3
+ 90 1
= 91 17
imp 92 77
all 93
imp 94 77
= 91 5
imp 96 77
all 97
imp 98 77
imp 86 99
imp 95 100
all 101
all 102
all 103
v n4
+ 105 1
= 106 90
imp 107 77
all 108
imp 109 77
* 105 17
+ 111 1
* 90 5
= 112 113
imp 114 77
all 115
imp 116 77
imp 86 117
imp 110 118
all 119
all 120
all 121
all 122
* 17 39
+ 124 1
= 125 57
imp 126 77
all 127
imp 128 77
= 25 124
imp 130 77
all 131
imp 132 77
* 90 39
= 91 134
imp 135 77
all 136
imp 137 77
+ 134 1
= 139 5
imp 140 77
all 141
imp 142 77
imp 143 99
imp 138 144
= 106 17
imp 146 77
all 147
imp 148 77
= 106 5
imp 150 77
all 151
imp 152 77
imp 86 153
imp 149 154
all 155
* 5 39
hyp
spec 103 5 158
spec 156 157 159
spec 145 47 160
= 5 157
= 17 1
imp 163 99
spec 88 5 158
spec 164 157 165
= 1 124
spec 41 5 158
refl 157
law 169
subst 167 157 5 168 170
mp 162 166 171
mp 133 161 172
+ 39 1
= 174 5
imp 175 77
all 176
imp 177 77
= 25 17
imp 179 77
all 180
imp 181 77
= 91 90
imp 183 77
all 184
imp 185 77
= 139 113
imp 187 77
all 188
imp 189 77
imp 178 190
imp 186 191
= 106 105
imp 193 77
all 194
imp 195 77
* 105 5
= 112 197
imp 198 77
all 199
imp 200 77
imp 86 201
imp 196 202
all 203
v n5
+ 205 1
= 206 90
imp 207 77
all 208
imp 209 77
* 205 17
+ 211 1
= 212 113
imp 213 77
all 214
imp 215 77
imp 86 216
imp 210 217
all 218
all 219
spec 122 5 158
spec 220 5 221
spec 204 39 222
spec 192 1 223
spec 80 5 158
mp 182 224 225
mp 178 226 158
mp 129 173 227
intro 228
gen 229
gen 230
intro 231
* 205 90
+ 233 1
= 234 111
imp 235 77
all 236
imp 237 77
v n6
* 239 105
+ 240 1
= 241 233
imp 242 77
all 243
imp 244 77
* 5 90
* 105 1
+ 246 247
+ 233 248
= 249 111
spec 243 248 158
* 17 105
+ 252 52
+ 240 253
* 1 90
= 254 255
+ 205 5
= 1 205
+ 239 17
= 1 259
refl 257
law 261
subst 260 257 105 158 262
refl 105
law 264
subst 258 105 257 263 265
* 259 5
+ 252 267
+ 240 268
* 259 1
= 269 270
= 1 90
+ 105 5
= 1 273
refl 91
law 275
subst 274 91 17 158 276
refl 17
law 278
subst 272 17 91 277 279
= 269 1
* 1 205
* 90 205
+ 246 283
+ 282 284
+ 52 285
* 257 91
* 259 273
= 1 288
= 288 1
+ 5 205
+ 1 90
* 291 292
+ 17 239
+ 5 105
* 294 295
= 296 1
+ 52 246
+ 282 283
+ 298 299
* 5 17
+ 301 252
* 5 239
* 105 239
+ 303 304
+ 302 305
= 306 1
+ 246 299
+ 52 308
+ 252 305
+ 301 310
+ 301 1
= 311 312
+ 303 1
+ 252 314
+ 252 1
+ 303 316
= 315 317
+ 283 8
+ 283 1
+ 5 320
= 319 321
all 322
spec 34 246 158
spec 323 282 324
spec 318 283 325
refl 309
law 327
subst 313 308 285 326 328
+ 302 1
+ 301 316
= 330 331
* 17 90
+ 333 5
+ 334 1
+ 333 8
= 335 336
all 337
spec 23 52 158
spec 338 246 339
spec 332 299 340
subst 307 309 286 329 341
* 5 292
* 205 292
+ 343 344
* 17 295
* 239 295
+ 346 347
= 348 1
+ 298 344
+ 302 347
= 351 330
= 347 1
* 205 1
+ 354 233
* 239 5
+ 356 240
= 357 1
+ 282 233
+ 303 240
= 360 314
* 239 1
* 1 239
= 362 363
spec 54 205 158
spec 364 90 365
refl 359
law 367
subst 361 233 283 366 368
+ 1 240
= 357 370
spec 364 1 365
refl 355
law 373
subst 371 354 282 372 374
subst 358 359 299 369 375
* 239 8
+ 356 362
= 377 378
v n7
* 380 8
* 380 5
* 380 1
+ 382 383
= 381 384
all 385
spec 62 205 158
spec 386 1 387
spec 379 90 388
subst 353 355 299 376 389
refl 350
law 391
subst 352 344 299 390 392
+ 1 347
= 348 394
= 346 1
+ 47 246
+ 57 252
+ 1 252
= 398 399
* 1 17
= 58 401
spec 54 5 158
spec 402 1 403
refl 397
law 405
subst 400 47 52 404 406
* 90 8
* 90 1
+ 113 409
= 408 410
all 411
spec 62 5 158
spec 412 1 413
spec 60 90 414
subst 396 397 298 407 415
refl 345
law 417
subst 395 343 298 416 418
subst 349 350 300 393 419
* 294 1
+ 58 362
= 421 422
+ 90 5
* 424 1
+ 409 47
= 425 426
all 427
spec 68 5 158
spec 428 205 429
spec 423 292 430
subst 297 345 300 420 431
subst 297 300 286 342 432
* 291 91
* 294 273
= 435 421
+ 1 105
= 106 437
spec 15 90 158
spec 438 1 439
refl 434
law 441
subst 436 91 292 440 442
* 1 273
= 288 444
+ 239 1
+ 1 239
= 446 447
spec 15 205 158
spec 448 5 449
refl 287
law 451
subst 445 257 291 450 452
subst 290 434 293 443 453
subst 290 293 286 433 454
subst 289 287 286 455 452
+ 282 246
+ 52 457
+ 283 458
+ 303 252
+ 301 460
+ 304 461
= 462 1
+ 283 457
+ 52 464
+ 304 460
+ 301 466
= 467 312
= 466 1
+ 283 246
+ 282 470
+ 304 252
+ 303 472
= 473 314
+ 304 1
+ 1 304
= 475 476
spec 15 283 158
spec 477 246 478
refl 471
law 480
subst 474 470 284 479 481
+ 304 314
+ 303 475
= 483 484
* 205 380
+ 486 8
+ 486 1
+ 5 488
= 487 489
all 490
spec 34 283 158
spec 491 282 492
spec 485 246 493
subst 469 471 285 482 494
refl 465
law 496
subst 468 464 285 495 497
+ 304 312
+ 301 475
= 499 500
spec 491 52 492
spec 501 457 502
subst 463 465 286 498 503
* 257 1
+ 246 505
+ 283 506
+ 304 268
= 508 475
= 268 1
+ 52 282
+ 246 511
+ 301 303
+ 252 513
= 514 1
+ 246 282
+ 52 516
+ 252 303
+ 301 518
= 519 312
= 316 399
spec 15 246 158
spec 521 282 522
refl 517
law 524
subst 520 516 457 523 525
+ 252 312
= 527 331
spec 323 52 324
spec 528 282 529
subst 515 517 458 526 530
= 268 316
= 267 1
* 291 1
* 294 5
= 535 1
+ 47 354
+ 57 356
= 538 1
+ 52 354
+ 301 356
= 541 312
refl 540
law 543
subst 542 354 282 372 544
+ 1 356
= 538 546
refl 537
law 548
subst 547 47 52 404 549
subst 539 540 511 545 550
spec 423 1 430
subst 536 537 511 551 552
= 267 52
refl 505
law 555
subst 554 257 291 450 556
subst 533 534 511 553 557
refl 506
law 559
subst 532 505 511 558 560
subst 510 512 458 531 561
refl 507
law 563
subst 509 506 458 562 564
+ 1 268
= 269 566
+ 233 506
refl 568
law 569
subst 567 233 283 366 570
subst 281 507 459 565 571
subst 281 459 286 504 572
subst 281 286 287 456 573
subst 271 91 17 280 574
subst 256 257 105 266 575
mp 250 251 576
intro 577
mp 245 158 578
intro 579
gen 580
mp 94 158 581
intro 582
dne 583
mp 238 158 584
intro 585
gen 586
mp 109 158 587
intro 588
dne 589
intro 590
intro 591
gen 592
gen 593
gen 594
gen 595
mp 123 232 596
intro 597
+ 105 8
= 599 17
spec 208 8 158
+ 205 18
= 602 1
= 602 13
= 1 105
+ 205 17
= 1 606
refl 273
law 608
subst 607 273 90 158 609
refl 90
law 611
subst 605 90 273 610 612
+ 1 295
+ 273 1
+ 606 5
= 1 616
= 616 1
+ 295 1
+ 17 205
+ 620 5
= 621 1
+ 5 437
+ 90 8
+ 5 91
= 624 625
all 626
spec 34 5 158
spec 627 1 628
spec 32 105 629
+ 5 106
+ 17 257
= 632 25
+ 1 205
= 206 634
spec 15 105 158
spec 635 1 636
refl 631
law 638
subst 633 106 437 637 639
+ 620 1
+ 17 206
= 641 642
+ 424 1
= 644 624
all 645
spec 23 5 158
spec 646 105 647
spec 643 1 648
subst 622 631 623 640 649
subst 622 623 614 630 650
= 616 13
spec 635 5 636
refl 615
law 654
subst 652 273 295 653 655
subst 618 619 614 651 656
subst 617 615 614 657 655
+ 105 13
+ 5 17
+ 205 660
= 661 1
+ 1 273
+ 5 606
= 664 8
refl 663
law 666
subst 665 273 295 653 667
+ 205 8
+ 5 206
= 669 670
+ 239 8
+ 5 446
= 672 673
all 674
spec 34 105 158
spec 675 1 676
spec 671 5 677
subst 662 663 614 668 678
= 602 206
+ 1 17
= 25 681
spec 15 5 158
spec 682 1 683
refl 599
law 685
subst 680 8 13 684 686
subst 603 659 614 679 687
subst 603 614 615 658 688
subst 604 273 90 613 689
subst 603 91 17 280 690
mp 600 601 691
intro 692
mp 210 158 693
intro 694
gen 695
mp 94 158 696
intro 697
dne 698
mp 149 158 699
intro 700
gen 701
mp 94 158 702
intro 703
dne 704
intro 705
intro 706
gen 707
gen 708
gen 709
mp 104 598 710
intro 711
+ 5 0
= 713 1
spec 84 0 158
+ 17 0
= 716 1
add0 5
law 718
subst 717 5 1 158 719
mp 714 715 720
intro 721
intro 722
gen 723
gen 724
mp 89 712 725
intro 726
+ 1 0
= 728 1
spec 78 0 158
add0 1
law 731
mp 729 730 732
intro 733
gen 734
mp 81 727 735
intro 736
s 1
* 57 738
* 5 738
* 17 740
= 739 741
imp 72 742
all 743
* 47 0
* 1 0
* 5 746
= 745 747
ind 72
* 57 0
= 750 1
= 0 1
* 5 0
* 17 0
= 754 58
= 1 753
mul0 1
law 757
refl 746
law 759
subst 756 746 0 758 760
refl 753
law 762
subst 755 0 746 761 763
= 1 754
mul0 5
law 766
subst 765 753 0 767 763
subst 752 753 747 764 768
mul0 47
law 770
subst 751 0 747 769 771
mp 748 749 772
* 90 17
* 774 6
= 775 1
+ 70 57
* 774 5
+ 778 774
= 779 1
+ 71 57
* 90 57
+ 782 774
= 783 1
+ 47 5
* 17 785
+ 57 17
* 90 787
= 788 409
* 17 6
= 1 790
mulS 5 1
law 792
refl 740
law 794
subst 791 740 785 793 795
refl 786
law 797
subst 789 785 740 796 798
= 1 788
+ 57 1
* 90 801
+ 782 409
= 802 803
* 105 8
+ 197 247
= 805 806
all 807
spec 62 17 158
spec 808 47 809
spec 804 5 810
subst 800 786 781 811 798
subst 784 786 741 799 812
+ 1 774
= 779 814
refl 777
law 816
subst 815 70 71 158 817
subst 780 781 741 813 818
mulS 57 1
law 820
subst 776 777 741 819 821
intro 822
gen 823
mp 744 773 824
gen 825
gen 826
mp 75 737 827
intro 828
+ 90 17
* 830 5
= 831 1
* 1 18
* 5 830
= 834 1
+ 401 52
+ 246 301
= 837 1
+ 58 52
+ 113 301
+ 113 1
= 840 841
spec 54 1 158
spec 53 5 843
refl 839
law 845
subst 842 52 47 844 846
+ 1 301
= 837 848
spec 53 17 843
refl 836
law 851
subst 849 401 58 850 852
subst 838 839 65 847 853
* 5 91
+ 246 47
= 855 856
spec 62 1 158
spec 61 17 858
spec 857 5 859
subst 835 836 65 854 860
* 830 1
* 1 830
= 862 863
spec 54 18 158
spec 864 1 865
subst 832 833 65 861 866
gen 867
gen 868
gen 869
mp 69 829 870
intro 871
+ 5 738
* 17 873
* 17 738
+ 57 875
= 874 876
imp 60 877
all 878
* 5 728
+ 47 753
= 880 881
ind 60
* 17 713
= 884 1
= 57 1
+ 47 0
+ 57 0
= 888 801
refl 887
law 890
subst 889 0 753 768 891
= 1 888
add0 47
law 894
subst 893 887 47 895 891
subst 886 887 881 892 896
= 884 58
refl 880
law 899
subst 898 728 1 732 900
subst 885 47 881 897 901
mp 882 883 902
+ 17 6
* 90 904
= 905 1
* 17 9
s 18
* 90 908
= 909 1
+ 56 17
* 90 18
+ 912 90
= 913 1
+ 59 17
+ 774 113
+ 916 90
= 917 1
+ 58 17
+ 57 919
+ 113 90
+ 774 921
+ 774 1
= 922 923
* 90 6
= 1 925
mulS 17 1
law 927
refl 875
law 929
subst 926 875 919 928 930
refl 920
law 932
subst 924 919 875 931 933
+ 916 1
+ 774 841
= 935 936
* 105 90
+ 938 5
+ 939 1
+ 938 8
= 940 941
all 942
spec 23 57 158
spec 943 58 944
spec 937 17 945
subst 918 920 876 934 946
= 913 292
refl 911
law 949
subst 948 56 59 158 950
subst 914 915 876 947 951
mulS 17 8
law 953
subst 910 911 876 952 954
= 905 409
addS 5 1
law 957
refl 874
law 959
subst 956 873 9 958 960
subst 906 907 876 955 961
intro 962
gen 963
mp 879 903 964
gen 965
gen 966
mp 63 872 967
intro 968
* 738 5
= 740 970
imp 53 971
all 972
= 746 36
ind 53
= 753 1
* 0 5
= 1 977
spec 37 1 158
refl 36
law 980
subst 978 36 0 979 981
subst 976 0 36 982 758
mp 974 975 983
= 790 1
= 787 1
+ 52 5
* 6 17
= 1 988
spec 50 1 158
spec 49 5 990
refl 970
law 992
subst 989 970 987 991 993
= 787 681
refl 785
law 996
subst 995 47 52 158 997
subst 986 987 970 994 998
subst 985 785 970 999 793
intro 1000
gen 1001
mp 973 984 1002
gen 1003
mp 55 969 1004
intro 1005
* 6 738
+ 740 738
= 1007 1008
imp 49 1009
all 1010
* 738 0
+ 746 0
= 1012 1013
ind 49
* 6 0
= 1016 1
+ 753 0
= 1 1018
add0 746
law 1020
refl 1013
law 1022
subst 1019 1013 746 1021 1023
subst 752 746 1013 1024 761
mul0 738
law 1026
subst 1017 0 1013 1025 1027
mp 1014 1015 1028
s 17
* 1030 6
= 1031 1
+ 46 6
* 1030 5
+ 1034 1030
= 1035 1
+ 48 6
+ 57 5
+ 1038 1030
= 1039 1
+ 48 5
s 1041
+ 1038 17
s 1043
= 1044 1
+ 785 1
s 1046
+ 787 5
s 1048
= 1049 1
+ 785 738
+ 787 6
+ 1 6
= 1052 1053
refl 1051
law 1055
subst 1054 785 740 796 1056
= 1 1052
addS 785 1
law 1059
subst 1058 1051 1047 1060 1056
subst 1050 1051 1008 1057 1061
= 1044 738
+ 1038 1
+ 801 5
= 1064 1065
+ 774 5
+ 1067 1
+ 923 5
= 1068 1069
all 1070
spec 29 47 158
spec 1071 1 1072
spec 1066 5 1073
refl 1042
law 1075
subst 1063 1041 1046 1074 1076
subst 1045 1047 1008 1062 1077
addS 48 5
law 1079
subst 1040 1042 1008 1078 1080
+ 1 1030
= 1035 1082
refl 1033
law 1084
subst 1083 46 48 158 1085
subst 1036 1037 1008 1081 1086
mulS 6 1
law 1088
subst 1032 1033 1008 1087 1089
intro 1090
gen 1091
mp 1011 1029 1092
gen 1093
mp 51 1006 1094
intro 1095
* 39 738
= 1097 738
imp 44 1098
all 1099
* 39 0
= 1101 0
ind 44
mul0 39
law 1104
mp 1102 1103 1105
* 39 6
= 1107 1
+ 43 39
* 39 5
+ 1110 39
= 1111 1
+ 43 0
s 1113
+ 1110 0
s 1115
= 1116 1
s 43
s 1110
= 1119 738
refl 1118
law 1121
subst 1120 43 1 158 1122
= 1116 738
add0 43
law 1125
refl 1114
law 1127
subst 1124 1113 43 1126 1128
subst 1117 1118 738 1123 1129
addS 43 0
law 1131
subst 1112 1114 738 1130 1132
mulS 39 1
law 1134
subst 1108 1109 738 1133 1135
intro 1136
gen 1137
mp 1100 1106 1138
mp 45 1096 1139
intro 1140
= 157 1
+ 746 1
+ 753 5
= 1144 1
spec 3 1 158
= 1144 13
refl 1143
law 1148
subst 1147 746 0 758 1149
subst 1145 2 1 1146 1150
mulS 1 0
law 1152
subst 1142 1143 1 1151 1153
gen 1154
mp 42 1141 1155
intro 1156
* 0 738
= 1158 0
imp 37 1159
all 1160
* 0 0
= 1162 0
ind 37
mul0 0
law 1165
mp 1163 1164 1166
* 0 6
= 1168 1
+ 36 0
+ 977 0
= 1171 1
add0 36
law 1173
subst 1172 36 0 158 1174
mulS 0 1
law 1176
subst 1169 1170 0 1175 1177
intro 1178
gen 1179
mp 1161 1167 1180
mp 38 1157 1181
intro 1182
+ 90 18
= 1184 1
+ 830 5
= 1186 1
+ 660 1
+ 17 90
+ 1189 1
+ 17 91
= 1190 1191
spec 646 17 647
spec 1192 1 1193
= 1186 13
= 91 292
spec 15 17 158
spec 1196 5 1197
refl 19
law 1199
subst 1195 18 660 1198 1200
subst 1187 1188 31 1194 1201
= 1 1186
+ 830 1
+ 90 25
= 1204 1205
= 615 599
all 1207
spec 23 17 158
spec 1208 5 1209
spec 1206 1 1210
subst 1203 19 20 1211 1200
subst 1185 19 31 1202 1212
gen 1213
gen 1214
gen 1215
mp 35 1183 1216
intro 1217
+ 17 13
+ 424 17
= 1 1220
spec 1208 1 1209
spec 645 5 1222
refl 26
law 1224
subst 1221 26 1219 1223 1225
= 1184 91
refl 20
law 1228
subst 1227 8 13 684 1229
subst 1185 1219 26 1226 1230
subst 1187 20 26 1231 1211
gen 1232
gen 1233
gen 1234
mp 30 1218 1235
intro 1236
+ 18 738
+ 17 873
= 1238 1239
imp 21 1240
all 1241
+ 8 0
+ 5 728
= 1243 1244
ind 21
+ 18 0
= 1247 1
= 18 25
= 1 713
refl 728
law 1251
subst 1250 728 1 732 1252
refl 8
law 1254
subst 1249 1 728 1253 1255
add0 8
law 1257
subst 1248 8 1244 1256 1258
mp 1245 1246 1259
+ 830 6
= 1261 1
s 19
s 1186
= 1264 1
s 20
s 1184
= 1267 1
+ 17 9
+ 90 908
= 1270 91
= 1 904
refl 873
law 1273
subst 1272 873 9 958 1274
refl 1269
law 1276
subst 1271 9 873 1275 1277
= 1 1270
addS 17 8
law 1280
subst 1279 1269 1266 1281 1277
subst 1268 1269 1239 1278 1282
= 1264 738
refl 1263
law 1285
subst 1284 19 20 158 1286
subst 1265 1266 1239 1283 1287
addS 18 1
law 1289
subst 1262 1263 1239 1288 1290
intro 1291
gen 1292
mp 1242 1260 1293
gen 1294
gen 1295
mp 24 1237 1296
intro 1297
+ 738 5
= 873 1299
imp 14 1300
all 1301
= 728 2
ind 14
+ 0 5
= 1 1305
refl 2
law 1307
subst 1306 2 1 1146 1308
subst 714 1 2 1309 732
mp 1303 1304 1310
= 904 1
= 908 1
s 13
+ 6 17
= 1 1315
spec 11 1 158
spec 10 5 1317
refl 1299
law 1319
subst 1316 1299 1314 1318 1320
= 908 738
refl 9
law 1323
subst 1322 8 13 158 1324
subst 1313 1314 1299 1321 1325
subst 1312 9 1299 1326 958
intro 1327
gen 1328
mp 1302 1311 1329
gen 1330
mp 16 1298 1331
intro 1332
+ 6 738
s 873
= 1334 1335
imp 10 1336
all 1337
+ 738 0
s 728
= 1339 1340
ind 10
+ 6 0
= 1343 1
= 6 738
refl 738
law 1346
subst 1345 1 728 1253 1347
add0 738
law 1349
subst 1344 738 1340 1348 1350
mp 1341 1342 1351
+ 1030 6
= 1353 1
s 7
+ 1030 5
s 1356
= 1357 1
s 9
s 908
= 1360 738
refl 1359
law 1362
subst 1361 9 873 1275 1363
= 1357 738
refl 1355
law 1366
subst 1365 7 9 158 1367
subst 1358 1359 1335 1364 1368
addS 6 1
law 1370
subst 1354 1355 1335 1369 1371
intro 1372
gen 1373
mp 1338 1352 1374
gen 1375
mp 12 1333 1376
intro 1377
+ 0 738
= 1379 738
imp 3 1380
all 1381
+ 0 0
= 1383 0
ind 3
add0 0
law 1386
mp 1384 1385 1387
+ 0 6
= 1389 1
s 2
s 1305
= 1392 738
refl 1391
law 1394
subst 1393 2 1 158 1395
addS 0 1
law 1397
subst 1390 1391 738 1396 1398
intro 1399
gen 1400
mp 1382 1388 1401
mp 4 1378 1402"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = (n0 * n1)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, ((n0 + n2) = (n0 * n1)))))) :=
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
