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
v n2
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
* 4 10
= 3 15
imp 16 6
all 17
imp 18 6
imp 14 19
imp 9 20
all 21
all 22"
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
* 100 17
+ 106 1
* 85 5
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
* 39 39
+ 119 1
= 120 57
imp 121 78
all 122
imp 123 78
+ 39 1
= 125 119
imp 126 78
all 127
imp 128 78
= 120 5
imp 130 78
all 131
imp 132 78
= 125 5
imp 134 78
all 135
imp 136 78
imp 133 137
imp 129 138
= 125 17
imp 140 78
all 141
imp 142 78
imp 81 137
imp 143 144
all 145
hyp
spec 98 39 147
spec 146 119 148
spec 139 47 149
= 39 119
= 39 1
imp 152 137
spec 83 39 147
spec 153 119 154
= 1 119
spec 44 39 147
refl 119
law 158
subst 156 119 39 157 159
mp 151 155 160
mp 129 150 161
= 125 85
imp 163 78
all 164
imp 165 78
= 120 108
imp 167 78
all 168
imp 169 78
imp 137 170
imp 166 171
= 125 100
imp 173 78
all 174
imp 175 78
* 39 17
+ 177 1
* 100 5
= 178 179
imp 180 78
all 181
imp 182 78
imp 81 183
imp 176 184
all 185
= 178 108
imp 187 78
all 188
imp 189 78
imp 81 190
imp 166 191
all 192
all 193
spec 117 39 147
spec 194 5 195
spec 186 39 196
spec 172 1 197
mp 143 198 147
mp 137 199 147
mp 124 162 200
intro 201
intro 202
gen 203
gen 204
intro 205
v n5
* 207 85
+ 208 1
= 209 106
imp 210 78
all 211
imp 212 78
v n6
* 214 100
+ 215 1
= 216 208
imp 217 78
all 218
imp 219 78
* 5 85
* 100 1
+ 221 222
+ 208 223
= 224 106
spec 218 223 147
* 17 100
+ 227 52
+ 215 228
* 1 85
= 229 230
+ 207 5
= 1 207
+ 214 17
= 1 234
refl 232
law 236
subst 235 232 100 147 237
refl 100
law 239
subst 233 100 232 238 240
* 234 5
+ 227 242
+ 215 243
* 234 1
= 244 245
= 1 85
+ 100 5
= 1 248
refl 86
law 250
subst 249 86 17 147 251
refl 17
law 253
subst 247 17 86 252 254
= 244 1
* 1 207
* 85 207
+ 221 258
+ 257 259
+ 52 260
* 232 86
* 234 248
= 1 263
= 263 1
+ 5 207
+ 1 85
* 266 267
+ 17 214
+ 5 100
* 269 270
= 271 1
+ 52 221
+ 257 258
+ 273 274
* 5 17
+ 276 227
* 5 214
* 100 214
+ 278 279
+ 277 280
= 281 1
+ 221 274
+ 52 283
+ 227 280
+ 276 285
+ 276 1
= 286 287
+ 278 1
+ 227 289
+ 227 1
+ 278 291
= 290 292
+ 258 8
+ 258 1
+ 5 295
= 294 296
all 297
spec 34 221 147
spec 298 257 299
spec 293 258 300
refl 284
law 302
subst 288 283 260 301 303
+ 277 1
+ 276 291
= 305 306
* 17 85
+ 308 5
+ 309 1
+ 308 8
= 310 311
all 312
spec 23 52 147
spec 313 221 314
spec 307 274 315
subst 282 284 261 304 316
* 5 267
* 207 267
+ 318 319
* 17 270
* 214 270
+ 321 322
= 323 1
+ 273 319
+ 277 322
= 326 305
= 322 1
* 207 1
+ 329 208
* 214 5
+ 331 215
= 332 1
+ 257 208
+ 278 215
= 335 289
* 214 1
* 1 214
= 337 338
spec 54 207 147
spec 339 85 340
refl 334
law 342
subst 336 208 258 341 343
+ 1 215
= 332 345
spec 339 1 340
refl 330
law 348
subst 346 329 257 347 349
subst 333 334 274 344 350
* 214 8
+ 331 337
= 352 353
v n7
* 355 8
* 355 5
* 355 1
+ 357 358
= 356 359
all 360
spec 62 207 147
spec 361 1 362
spec 354 85 363
subst 328 330 274 351 364
refl 325
law 366
subst 327 319 274 365 367
+ 1 322
= 323 369
= 321 1
+ 47 221
+ 57 227
+ 1 227
= 373 374
* 1 17
= 58 376
spec 54 5 147
spec 377 1 378
refl 372
law 380
subst 375 47 52 379 381
* 85 8
* 85 1
+ 108 384
= 383 385
all 386
spec 62 5 147
spec 387 1 388
spec 60 85 389
subst 371 372 273 382 390
refl 320
law 392
subst 370 318 273 391 393
subst 324 325 275 368 394
* 269 1
+ 58 337
= 396 397
+ 85 5
* 399 1
+ 384 47
= 400 401
all 402
spec 68 5 147
spec 403 207 404
spec 398 267 405
subst 272 320 275 395 406
subst 272 275 261 317 407
* 266 86
* 269 248
= 410 396
+ 1 100
= 101 412
spec 15 85 147
spec 413 1 414
refl 409
law 416
subst 411 86 267 415 417
* 1 248
= 263 419
+ 214 1
+ 1 214
= 421 422
spec 15 207 147
spec 423 5 424
refl 262
law 426
subst 420 232 266 425 427
subst 265 409 268 418 428
subst 265 268 261 408 429
subst 264 262 261 430 427
+ 257 221
+ 52 432
+ 258 433
+ 278 227
+ 276 435
+ 279 436
= 437 1
+ 258 432
+ 52 439
+ 279 435
+ 276 441
= 442 287
= 441 1
+ 258 221
+ 257 445
+ 279 227
+ 278 447
= 448 289
+ 279 1
+ 1 279
= 450 451
spec 15 258 147
spec 452 221 453
refl 446
law 455
subst 449 445 259 454 456
+ 279 289
+ 278 450
= 458 459
* 207 355
+ 461 8
+ 461 1
+ 5 463
= 462 464
all 465
spec 34 258 147
spec 466 257 467
spec 460 221 468
subst 444 446 260 457 469
refl 440
law 471
subst 443 439 260 470 472
+ 279 287
+ 276 450
= 474 475
spec 466 52 467
spec 476 432 477
subst 438 440 261 473 478
* 232 1
+ 221 480
+ 258 481
+ 279 243
= 483 450
= 243 1
+ 52 257
+ 221 486
+ 276 278
+ 227 488
= 489 1
+ 221 257
+ 52 491
+ 227 278
+ 276 493
= 494 287
= 291 374
spec 15 221 147
spec 496 257 497
refl 492
law 499
subst 495 491 432 498 500
+ 227 287
= 502 306
spec 298 52 299
spec 503 257 504
subst 490 492 433 501 505
= 243 291
= 242 1
* 266 1
* 269 5
= 510 1
+ 47 329
+ 57 331
= 513 1
+ 52 329
+ 276 331
= 516 287
refl 515
law 518
subst 517 329 257 347 519
+ 1 331
= 513 521
refl 512
law 523
subst 522 47 52 379 524
subst 514 515 486 520 525
spec 398 1 405
subst 511 512 486 526 527
= 242 52
refl 480
law 530
subst 529 232 266 425 531
subst 508 509 486 528 532
refl 481
law 534
subst 507 480 486 533 535
subst 485 487 433 506 536
refl 482
law 538
subst 484 481 433 537 539
+ 1 243
= 244 541
+ 208 481
refl 543
law 544
subst 542 208 258 341 545
subst 256 482 434 540 546
subst 256 434 261 479 547
subst 256 261 262 431 548
subst 246 86 17 255 549
subst 231 232 100 241 550
mp 225 226 551
intro 552
mp 220 147 553
intro 554
gen 555
mp 89 147 556
intro 557
dne 558
mp 213 147 559
intro 560
gen 561
mp 104 147 562
intro 563
dne 564
intro 565
intro 566
gen 567
gen 568
gen 569
gen 570
mp 118 206 571
intro 572
= 101 17
imp 574 78
all 575
imp 576 78
+ 207 1
= 578 85
imp 579 78
all 580
imp 581 78
+ 100 8
= 583 17
spec 580 8 147
+ 207 18
= 586 1
= 586 13
= 1 100
+ 207 17
= 1 590
refl 248
law 592
subst 591 248 85 147 593
refl 85
law 595
subst 589 85 248 594 596
+ 1 270
+ 248 1
+ 590 5
= 1 600
= 600 1
+ 270 1
+ 17 207
+ 604 5
= 605 1
+ 5 412
+ 85 8
+ 5 86
= 608 609
all 610
spec 34 5 147
spec 611 1 612
spec 32 100 613
+ 5 101
+ 17 232
= 616 25
+ 1 207
= 578 618
spec 15 100 147
spec 619 1 620
refl 615
law 622
subst 617 101 412 621 623
+ 604 1
+ 17 578
= 625 626
+ 399 1
= 628 608
all 629
spec 23 5 147
spec 630 100 631
spec 627 1 632
subst 606 615 607 624 633
subst 606 607 598 614 634
= 600 13
spec 619 5 620
refl 599
law 638
subst 636 248 270 637 639
subst 602 603 598 635 640
subst 601 599 598 641 639
+ 100 13
+ 5 17
+ 207 644
= 645 1
+ 1 248
+ 5 590
= 648 8
refl 647
law 650
subst 649 248 270 637 651
+ 207 8
+ 5 578
= 653 654
+ 214 8
+ 5 421
= 656 657
all 658
spec 34 100 147
spec 659 1 660
spec 655 5 661
subst 646 647 598 652 662
= 586 578
+ 1 17
= 25 665
spec 15 5 147
spec 666 1 667
refl 583
law 669
subst 664 8 13 668 670
subst 587 643 598 663 671
subst 587 598 599 642 672
subst 588 248 85 597 673
subst 587 86 17 255 674
mp 584 585 675
intro 676
mp 582 147 677
intro 678
gen 679
mp 89 147 680
intro 681
dne 682
mp 577 147 683
intro 684
gen 685
mp 89 147 686
intro 687
dne 688
intro 689
intro 690
gen 691
gen 692
gen 693
mp 99 573 694
intro 695
+ 5 0
= 697 1
spec 79 0 147
+ 17 0
= 700 1
add0 5
law 702
subst 701 5 1 147 703
mp 698 699 704
intro 705
intro 706
gen 707
gen 708
mp 84 696 709
intro 710
s 1
* 57 712
* 5 712
* 17 714
= 713 715
imp 72 716
all 717
* 47 0
* 1 0
* 5 720
= 719 721
ind 72
* 57 0
= 724 1
= 0 1
* 5 0
* 17 0
= 728 58
= 1 727
mul0 1
law 731
refl 720
law 733
subst 730 720 0 732 734
refl 727
law 736
subst 729 0 720 735 737
= 1 728
mul0 5
law 740
subst 739 727 0 741 737
subst 726 727 721 738 742
mul0 47
law 744
subst 725 0 721 743 745
mp 722 723 746
* 85 17
* 748 6
= 749 1
+ 70 57
* 748 5
+ 752 748
= 753 1
+ 71 57
* 85 57
+ 756 748
= 757 1
+ 47 5
* 17 759
+ 57 17
* 85 761
= 762 384
* 17 6
= 1 764
mulS 5 1
law 766
refl 714
law 768
subst 765 714 759 767 769
refl 760
law 771
subst 763 759 714 770 772
= 1 762
+ 57 1
* 85 775
+ 756 384
= 776 777
* 100 8
+ 179 222
= 779 780
all 781
spec 62 17 147
spec 782 47 783
spec 778 5 784
subst 774 760 755 785 772
subst 758 760 715 773 786
+ 1 748
= 753 788
refl 751
law 790
subst 789 70 71 147 791
subst 754 755 715 787 792
mulS 57 1
law 794
subst 750 751 715 793 795
intro 796
gen 797
mp 718 747 798
gen 799
gen 800
mp 75 711 801
intro 802
+ 85 17
* 804 5
= 805 1
* 1 18
* 5 804
= 808 1
+ 376 52
+ 221 276
= 811 1
+ 58 52
+ 108 276
+ 108 1
= 814 815
spec 54 1 147
spec 53 5 817
refl 813
law 819
subst 816 52 47 818 820
+ 1 276
= 811 822
spec 53 17 817
refl 810
law 825
subst 823 376 58 824 826
subst 812 813 65 821 827
* 5 86
+ 221 47
= 829 830
spec 62 1 147
spec 61 17 832
spec 831 5 833
subst 809 810 65 828 834
* 804 1
* 1 804
= 836 837
spec 54 18 147
spec 838 1 839
subst 806 807 65 835 840
gen 841
gen 842
gen 843
mp 69 803 844
intro 845
+ 5 712
* 17 847
* 17 712
+ 57 849
= 848 850
imp 60 851
all 852
+ 1 0
* 5 854
+ 47 727
= 855 856
ind 60
* 17 697
= 859 1
= 57 1
+ 47 0
+ 57 0
= 863 775
refl 862
law 865
subst 864 0 727 742 866
= 1 863
add0 47
law 869
subst 868 862 47 870 866
subst 861 862 856 867 871
= 859 58
add0 1
law 874
refl 855
law 876
subst 873 854 1 875 877
subst 860 47 856 872 878
mp 857 858 879
+ 17 6
* 85 881
= 882 1
* 17 9
s 18
* 85 885
= 886 1
+ 56 17
* 85 18
+ 889 85
= 890 1
+ 59 17
+ 748 108
+ 893 85
= 894 1
+ 58 17
+ 57 896
+ 108 85
+ 748 898
+ 748 1
= 899 900
* 85 6
= 1 902
mulS 17 1
law 904
refl 849
law 906
subst 903 849 896 905 907
refl 897
law 909
subst 901 896 849 908 910
+ 893 1
+ 748 815
= 912 913
* 100 85
+ 915 5
+ 916 1
+ 915 8
= 917 918
all 919
spec 23 57 147
spec 920 58 921
spec 914 17 922
subst 895 897 850 911 923
= 890 267
refl 888
law 926
subst 925 56 59 147 927
subst 891 892 850 924 928
mulS 17 8
law 930
subst 887 888 850 929 931
= 882 384
addS 5 1
law 934
refl 848
law 936
subst 933 847 9 935 937
subst 883 884 850 932 938
intro 939
gen 940
mp 853 880 941
gen 942
gen 943
mp 63 846 944
intro 945
* 712 5
= 714 947
imp 53 948
all 949
= 720 36
ind 53
= 727 1
* 0 5
= 1 954
spec 37 1 147
refl 36
law 957
subst 955 36 0 956 958
subst 953 0 36 959 732
mp 951 952 960
= 764 1
= 761 1
+ 52 5
* 6 17
= 1 965
spec 50 1 147
spec 49 5 967
refl 947
law 969
subst 966 947 964 968 970
= 761 665
refl 759
law 973
subst 972 47 52 147 974
subst 963 964 947 971 975
subst 962 759 947 976 767
intro 977
gen 978
mp 950 961 979
gen 980
mp 55 946 981
intro 982
* 6 712
+ 714 712
= 984 985
imp 49 986
all 987
* 712 0
+ 720 0
= 989 990
ind 49
* 6 0
= 993 1
+ 727 0
= 1 995
add0 720
law 997
refl 990
law 999
subst 996 990 720 998 1000
subst 726 720 990 1001 735
mul0 712
law 1003
subst 994 0 990 1002 1004
mp 991 992 1005
s 17
* 1007 6
= 1008 1
+ 46 6
* 1007 5
+ 1011 1007
= 1012 1
+ 48 6
+ 57 5
+ 1015 1007
= 1016 1
+ 48 5
s 1018
+ 1015 17
s 1020
= 1021 1
+ 759 1
s 1023
+ 761 5
s 1025
= 1026 1
+ 759 712
+ 761 6
+ 1 6
= 1029 1030
refl 1028
law 1032
subst 1031 759 714 770 1033
= 1 1029
addS 759 1
law 1036
subst 1035 1028 1024 1037 1033
subst 1027 1028 985 1034 1038
= 1021 712
+ 1015 1
+ 775 5
= 1041 1042
+ 748 5
+ 1044 1
+ 900 5
= 1045 1046
all 1047
spec 29 47 147
spec 1048 1 1049
spec 1043 5 1050
refl 1019
law 1052
subst 1040 1018 1023 1051 1053
subst 1022 1024 985 1039 1054
addS 48 5
law 1056
subst 1017 1019 985 1055 1057
+ 1 1007
= 1012 1059
refl 1010
law 1061
subst 1060 46 48 147 1062
subst 1013 1014 985 1058 1063
mulS 6 1
law 1065
subst 1009 1010 985 1064 1066
intro 1067
gen 1068
mp 988 1006 1069
gen 1070
mp 51 983 1071
intro 1072
* 39 712
= 1074 712
imp 44 1075
all 1076
* 39 0
= 1078 0
ind 44
mul0 39
law 1081
mp 1079 1080 1082
* 39 6
= 1084 1
+ 43 39
* 39 5
+ 1087 39
= 1088 1
+ 43 0
s 1090
+ 1087 0
s 1092
= 1093 1
s 43
s 1087
= 1096 712
refl 1095
law 1098
subst 1097 43 1 147 1099
= 1093 712
add0 43
law 1102
refl 1091
law 1104
subst 1101 1090 43 1103 1105
subst 1094 1095 712 1100 1106
addS 43 0
law 1108
subst 1089 1091 712 1107 1109
mulS 39 1
law 1111
subst 1085 1086 712 1110 1112
intro 1113
gen 1114
mp 1077 1083 1115
mp 45 1073 1116
intro 1117
* 5 39
= 1119 1
+ 720 1
+ 727 5
= 1122 1
spec 3 1 147
= 1122 13
refl 1121
law 1126
subst 1125 720 0 732 1127
subst 1123 2 1 1124 1128
mulS 1 0
law 1130
subst 1120 1121 1 1129 1131
gen 1132
mp 42 1118 1133
intro 1134
* 0 712
= 1136 0
imp 37 1137
all 1138
* 0 0
= 1140 0
ind 37
mul0 0
law 1143
mp 1141 1142 1144
* 0 6
= 1146 1
+ 36 0
+ 954 0
= 1149 1
add0 36
law 1151
subst 1150 36 0 147 1152
mulS 0 1
law 1154
subst 1147 1148 0 1153 1155
intro 1156
gen 1157
mp 1139 1145 1158
mp 38 1135 1159
intro 1160
+ 85 18
= 1162 1
+ 804 5
= 1164 1
+ 644 1
+ 17 85
+ 1167 1
+ 17 86
= 1168 1169
spec 630 17 631
spec 1170 1 1171
= 1164 13
= 86 267
spec 15 17 147
spec 1174 5 1175
refl 19
law 1177
subst 1173 18 644 1176 1178
subst 1165 1166 31 1172 1179
= 1 1164
+ 804 1
+ 85 25
= 1182 1183
= 599 583
all 1185
spec 23 17 147
spec 1186 5 1187
spec 1184 1 1188
subst 1181 19 20 1189 1178
subst 1163 19 31 1180 1190
gen 1191
gen 1192
gen 1193
mp 35 1161 1194
intro 1195
+ 17 13
+ 399 17
= 1 1198
spec 1186 1 1187
spec 629 5 1200
refl 26
law 1202
subst 1199 26 1197 1201 1203
= 1162 86
refl 20
law 1206
subst 1205 8 13 668 1207
subst 1163 1197 26 1204 1208
subst 1165 20 26 1209 1189
gen 1210
gen 1211
gen 1212
mp 30 1196 1213
intro 1214
+ 18 712
+ 17 847
= 1216 1217
imp 21 1218
all 1219
+ 8 0
+ 5 854
= 1221 1222
ind 21
+ 18 0
= 1225 1
= 18 25
= 1 697
refl 854
law 1229
subst 1228 854 1 875 1230
refl 8
law 1232
subst 1227 1 854 1231 1233
add0 8
law 1235
subst 1226 8 1222 1234 1236
mp 1223 1224 1237
+ 804 6
= 1239 1
s 19
s 1164
= 1242 1
s 20
s 1162
= 1245 1
+ 17 9
+ 85 885
= 1248 86
= 1 881
refl 847
law 1251
subst 1250 847 9 935 1252
refl 1247
law 1254
subst 1249 9 847 1253 1255
= 1 1248
addS 17 8
law 1258
subst 1257 1247 1244 1259 1255
subst 1246 1247 1217 1256 1260
= 1242 712
refl 1241
law 1263
subst 1262 19 20 147 1264
subst 1243 1244 1217 1261 1265
addS 18 1
law 1267
subst 1240 1241 1217 1266 1268
intro 1269
gen 1270
mp 1220 1238 1271
gen 1272
gen 1273
mp 24 1215 1274
intro 1275
+ 712 5
= 847 1277
imp 14 1278
all 1279
= 854 2
ind 14
+ 0 5
= 1 1283
refl 2
law 1285
subst 1284 2 1 1124 1286
subst 698 1 2 1287 875
mp 1281 1282 1288
= 881 1
= 885 1
s 13
+ 6 17
= 1 1293
spec 11 1 147
spec 10 5 1295
refl 1277
law 1297
subst 1294 1277 1292 1296 1298
= 885 712
refl 9
law 1301
subst 1300 8 13 147 1302
subst 1291 1292 1277 1299 1303
subst 1290 9 1277 1304 935
intro 1305
gen 1306
mp 1280 1289 1307
gen 1308
mp 16 1276 1309
intro 1310
+ 6 712
s 847
= 1312 1313
imp 10 1314
all 1315
+ 712 0
s 854
= 1317 1318
ind 10
+ 6 0
= 1321 1
= 6 712
refl 712
law 1324
subst 1323 1 854 1231 1325
add0 712
law 1327
subst 1322 712 1318 1326 1328
mp 1319 1320 1329
+ 1007 6
= 1331 1
s 7
+ 1007 5
s 1334
= 1335 1
s 9
s 885
= 1338 712
refl 1337
law 1340
subst 1339 9 847 1253 1341
= 1335 712
refl 1333
law 1344
subst 1343 7 9 147 1345
subst 1336 1337 1313 1342 1346
addS 6 1
law 1348
subst 1332 1333 1313 1347 1349
intro 1350
gen 1351
mp 1316 1330 1352
gen 1353
mp 12 1311 1354
intro 1355
+ 0 712
= 1357 712
imp 3 1358
all 1359
+ 0 0
= 1361 0
ind 3
add0 0
law 1364
mp 1362 1363 1365
+ 0 6
= 1367 1
s 2
s 1283
= 1370 712
refl 1369
law 1372
subst 1371 2 1 147 1373
addS 0 1
law 1375
subst 1368 1369 712 1374 1376
intro 1377
gen 1378
mp 1360 1366 1379
mp 4 1356 1380"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (n0 * n1)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = (n0 * n1))))))) :=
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
