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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 1 11
v n3
+ 12 13
= 14 4
* 1 2
v n2
+ 16 17
= 18 4
+ 11 2
= 20 17
imp 21 7
all 22
imp 23 7
imp 19 24
imp 15 25
imp 10 26
all 27
all 28
all 29
all 30
all 31
all 32"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
= 7 17
imp 195 89
all 196
imp 197 89
imp 178 198
all 199
all 200
v n5
s 202
* 203 17
+ 204 122
s 205
+ 206 1
= 207 205
imp 208 89
all 209
imp 210 89
s 122
* 212 5
+ 213 107
hyp
spec 167 214 215
* 203 5
+ 217 107
+ 218 1
= 219 205
imp 220 89
all 221
imp 222 89
= 207 218
imp 224 89
all 225
imp 226 89
v n6
s 228
* 229 107
+ 230 202
s 231
+ 232 1
* 229 17
+ 234 122
= 233 235
imp 236 89
all 237
imp 238 89
+ 235 1
= 240 5
imp 241 89
all 242
imp 243 89
= 233 5
imp 245 89
all 246
imp 247 89
imp 244 248
imp 239 249
v n7
s 251
* 252 122
+ 253 228
s 254
+ 255 1
= 256 17
imp 257 89
all 258
imp 259 89
= 256 5
imp 261 89
all 262
imp 263 89
imp 103 264
imp 260 265
all 266
* 212 1
+ 268 17
s 214
spec 120 270 215
spec 267 269 271
spec 250 214 272
+ 204 203
+ 274 1
= 275 218
imp 276 89
all 277
imp 278 89
= 207 274
imp 280 89
all 281
imp 282 89
+ 230 229
= 233 284
imp 285 89
all 286
imp 287 89
+ 284 1
= 289 5
imp 290 89
all 291
imp 292 89
imp 293 248
imp 288 294
+ 213 212
spec 267 296 271
spec 295 269 297
+ 204 212
+ 299 1
= 300 274
imp 301 89
all 302
imp 303 89
= 207 299
imp 305 89
all 306
imp 307 89
+ 230 203
= 233 309
imp 310 89
all 311
imp 312 89
+ 309 1
= 314 5
imp 315 89
all 316
imp 317 89
imp 318 248
imp 313 319
s 107
+ 213 321
spec 267 322 271
spec 320 296 323
= 270 322
= 206 1
imp 326 248
spec 105 270 215
spec 327 322 328
= 1 299
addS 213 107
law 331
refl 322
law 333
subst 330 322 270 332 334
mp 325 329 335
mp 308 324 336
+ 212 1
= 338 203
imp 339 89
all 340
imp 341 89
+ 204 1
= 343 204
imp 344 89
all 345
imp 346 89
+ 230 1
= 348 230
imp 349 89
all 350
imp 351 89
+ 203 1
= 353 5
imp 354 89
all 355
imp 356 89
+ 230 5
= 314 358
imp 359 89
all 360
imp 361 89
imp 357 362
imp 352 363
+ 253 1
= 365 253
imp 366 89
all 367
imp 368 89
+ 253 17
+ 370 1
+ 253 5
= 371 372
imp 373 89
all 374
imp 375 89
imp 103 376
imp 369 377
all 378
v n8
s 380
* 381 202
+ 382 1
= 383 107
imp 384 89
all 385
imp 386 89
+ 382 17
+ 388 1
= 389 130
imp 390 89
all 391
imp 392 89
imp 103 393
imp 387 394
all 395
all 396
spec 139 213 215
spec 397 213 398
spec 379 321 399
spec 364 212 400
spec 92 213 215
mp 347 401 402
mp 342 403 215
mp 304 337 404
mp 283 298 405
+ 217 1
= 407 218
imp 408 89
all 409
imp 410 89
= 275 217
imp 412 89
all 413
imp 414 89
= 289 234
imp 416 89
all 417
imp 418 89
+ 234 1
= 420 5
imp 421 89
all 422
imp 423 89
imp 424 293
imp 419 425
+ 253 252
+ 427 1
= 428 17
imp 429 89
all 430
imp 431 89
= 428 5
imp 433 89
all 434
imp 435 89
imp 103 436
imp 432 437
all 438
spec 120 296 215
spec 439 268 440
spec 426 269 441
* 203 154
+ 443 1
= 444 217
imp 445 89
all 446
imp 447 89
= 275 443
imp 449 89
all 450
imp 451 89
* 229 321
= 289 453
imp 454 89
all 455
imp 456 89
+ 453 1
= 458 5
imp 459 89
all 460
imp 461 89
imp 462 293
imp 457 463
* 212 6
spec 439 465 440
spec 464 268 466
= 296 465
= 274 1
imp 469 293
spec 105 296 215
spec 470 465 471
= 1 443
mulS 212 5
law 474
refl 465
law 476
subst 473 465 296 475 477
mp 468 472 478
mp 452 467 479
= 353 203
imp 481 89
all 482
imp 483 89
+ 229 1
= 485 229
imp 486 89
all 487
imp 488 89
+ 321 1
= 490 5
imp 491 89
all 492
imp 493 89
* 229 5
= 458 495
imp 496 89
all 497
imp 498 89
imp 494 499
imp 489 500
+ 252 1
= 502 252
imp 503 89
all 504
imp 505 89
* 252 17
+ 507 1
* 252 5
= 508 509
imp 510 89
all 511
imp 512 89
imp 103 513
imp 506 514
all 515
+ 381 1
= 517 107
imp 518 89
all 519
imp 520 89
* 381 17
+ 522 1
= 523 143
imp 524 89
all 525
imp 526 89
imp 103 527
imp 521 528
all 529
all 530
spec 152 212 215
spec 531 212 532
spec 516 6 533
spec 501 1 534
spec 92 212 215
mp 484 535 536
mp 190 537 215
mp 448 480 538
mp 415 442 539
= 269 269
spec 409 17 215
refl 269
law 543
mp 541 542 544
intro 545
mp 411 540 546
mp 279 406 547
mp 227 273 548
= 269 214
= 218 1
imp 551 244
spec 105 269 215
spec 552 214 553
= 1 205
refl 214
law 556
subst 555 214 202 215 557
subst 551 202 214 558 215
mp 550 554 559
mp 223 549 560
mp 211 216 561
intro 562
imp 182 89
spec 200 1 215
spec 199 5 565
mp 564 566 215
mp 190 563 567
intro 568
dne 569
intro 570
intro 571
intro 572
gen 573
gen 574
gen 575
gen 576
gen 577
gen 578
intro 579
= 1 5
imp 581 89
spec 193 1 215
spec 192 5 583
imp 116 89
= 8 107
imp 586 89
all 587
imp 588 89
imp 585 589
spec 184 5 215
spec 590 1 591
mp 178 592 215
mp 182 584 593
= 17 1
imp 595 116
spec 105 5 215
spec 596 1 597
refl 1
law 599
subst 581 1 5 215 600
mp 99 598 601
mp 103 215 602
intro 603
mp 582 594 604
intro 605
gen 606
gen 607
mp 201 580 608
intro 609
= 490 17
imp 611 89
all 612
imp 613 89
spec 176 1 215
mp 170 615 215
= 338 107
imp 617 89
all 618
imp 619 89
spec 618 1 215
+ 212 5
= 622 1
= 1 107
= 1 128
refl 130
law 626
subst 625 130 17 215 627
refl 17
law 629
subst 624 17 130 628 630
= 622 123
= 1 17
refl 5
law 634
subst 633 5 171 215 635
+ 1 107
+ 51 637
+ 107 171
+ 122 6
= 1 640
= 640 1
+ 51 1
+ 107 643
+ 51 5
+ 122 645
= 646 1
+ 51 108
+ 122 5
+ 51 649
= 650 643
+ 1 122
= 123 652
spec 15 107 215
spec 653 1 654
refl 648
law 656
subst 651 108 637 655 657
+ 122 643
+ 51 123
= 659 660
+ 202 8
+ 202 1
+ 5 663
= 662 664
all 665
spec 34 107 215
spec 666 51 667
spec 661 1 668
subst 647 648 638 658 669
= 640 123
= 6 1
+ 1 51
spec 15 1 215
spec 14 51 674
+ 5 51
= 1 676
= 676 1
+ 1 0
s 679
+ 5 0
s 681
= 682 171
add0 1
law 684
refl 680
law 686
subst 683 679 1 685 687
addS 1 0
law 689
subst 678 680 171 688 690
refl 673
law 692
subst 677 673 171 691 693
subst 672 673 643 675 694
refl 639
law 696
subst 671 171 643 695 697
subst 642 644 638 670 698
subst 641 639 638 699 697
+ 51 107
+ 701 1
+ 51 122
+ 703 5
= 704 1
+ 703 1
= 706 660
+ 645 1
+ 51 8
= 708 709
all 710
spec 23 51 215
spec 711 107 712
spec 707 1 713
subst 705 648 638 658 714
= 622 13
= 212 1
+ 107 51
spec 653 51 654
+ 122 51
= 1 720
= 720 1
+ 107 0
s 723
+ 122 0
s 725
= 726 171
add0 107
law 728
refl 724
law 730
subst 727 723 107 729 731
addS 107 0
law 733
subst 722 724 321 732 734
refl 718
law 736
subst 721 718 321 735 737
subst 717 718 701 719 738
refl 490
law 740
subst 716 321 701 739 741
subst 623 702 638 715 742
subst 623 638 639 700 743
subst 632 171 5 636 744
subst 623 130 17 631 745
mp 611 621 746
intro 747
mp 620 215 748
intro 749
gen 750
mp 174 616 751
intro 752
dne 753
mp 614 215 754
intro 755
= 107 1
= 107 108
subst 581 1 0 215 600
= 1 723
+ 17 0
add0 17
law 762
refl 761
law 764
subst 760 761 17 763 765
subst 758 0 1 759 766
subst 757 25 5 215 767
mp 37 215 768
intro 769
dne 770
mp 614 215 771
intro 772
mp 170 756 773
intro 774
dne 775
mp 614 215 776
intro 777
gen 778
mp 102 215 779
intro 780
dne 781
intro 782
intro 783
gen 784
gen 785
mp 194 610 786
intro 787
imp 190 89
= 8 154
imp 790 89
all 791
imp 792 89
imp 789 793
all 794
imp 184 795
all 796
imp 97 89
= 8 0
imp 799 89
all 800
imp 801 89
imp 798 802
all 803
ind 184
spec 97 1 215
mp 97 215 806
intro 807
dne 808
intro 809
gen 810
mp 804 805 811
= 25 321
imp 813 89
all 814
imp 815 89
= 8 212
imp 817 89
all 818
imp 819 89
spec 161 1 215
spec 160 17 821
= 123 5
imp 823 89
all 824
imp 825 89
imp 826 89
= 8 122
imp 828 89
all 829
imp 830 89
imp 827 831
spec 832 1 215
= 338 5
imp 834 89
all 835
imp 836 89
= 338 6
imp 838 89
all 839
imp 840 89
imp 826 841
spec 161 17 215
spec 842 1 843
mp 116 844 215
subst 837 171 5 636 845
mp 614 215 846
intro 847
mp 585 833 848
mp 589 822 849
subst 820 171 5 636 850
mp 816 215 851
intro 852
gen 853
mp 174 616 854
intro 855
dne 856
mp 793 215 857
intro 858
= 8 321
imp 860 89
all 861
imp 862 89
spec 97 6 215
subst 863 0 1 759 864
mp 793 215 865
intro 866
mp 170 859 867
intro 868
dne 869
intro 870
gen 871
intro 872
gen 873
mp 797 812 874
mp 185 788 875
intro 876
= 171 0
imp 878 89
= 6 171
imp 880 89
all 881
imp 882 89
imp 879 883
imp 176 884
all 885
= 0 0
imp 887 89
= 0 171
imp 889 89
all 890
imp 891 89
imp 888 892
ind 176
refl 0
law 895
mp 887 215 896
intro 897
dne 898
intro 899
mp 893 894 900
= 171 171
spec 881 1 215
refl 171
law 904
mp 902 903 905
intro 906
intro 907
intro 908
gen 909
mp 886 901 910
mp 177 877 911
intro 912
nz 1
law 914
+ 5 171
= 916 681
+ 1 6
= 918 679
= 6 0
imp 919 920
+ 1 154
= 922 13
= 154 5
imp 923 924
all 925
spec 46 171 215
spec 926 0 927
spec 921 5 928
+ 17 6
= 930 1
+ 154 5
= 932 1
= 1 761
add0 5
law 935
refl 681
law 937
subst 934 681 5 936 938
subst 933 5 681 939 215
+ 51 13
= 1 932
+ 51 17
+ 943 5
= 944 1
+ 51 18
= 946 643
= 25 42
spec 15 5 215
spec 948 1 949
refl 709
law 951
subst 947 8 13 950 952
+ 943 1
+ 51 25
= 954 955
spec 711 5 712
spec 956 1 957
subst 945 709 941 953 958
= 932 13
= 154 1
spec 948 51 949
+ 17 51
= 1 963
= 963 1
s 761
= 966 171
refl 682
law 968
subst 967 681 5 936 969
addS 5 0
law 971
subst 965 682 6 970 972
refl 676
law 974
subst 964 676 6 973 975
subst 961 676 645 962 976
refl 7
law 978
subst 960 6 645 977 979
subst 933 708 941 959 980
subst 942 7 941 981 979
+ 5 643
+ 17 645
= 984 1
+ 17 643
= 986 955
+ 107 8
+ 5 108
= 988 989
all 990
spec 34 5 215
spec 991 51 992
spec 987 1 993
subst 985 709 941 953 994
= 930 25
refl 916
law 997
subst 996 171 643 695 998
subst 931 983 941 995 999
subst 931 941 7 982 1000
subst 931 7 681 940 1001
mp 917 929 1002
mp 878 915 1003
mp 89 215 1004
intro 1005
gen 1006
mp 165 215 1007
intro 1008
dne 1009
intro 1010
gen 1011
mp 168 913 1012
intro 1013
= 490 154
imp 1015 89
all 1016
imp 1017 89
spec 1016 1 215
+ 321 5
= 1020 171
= 1 130
refl 25
law 1023
subst 1022 25 5 215 1024
subst 633 5 25 1025 635
= 1020 1
+ 51 42
s 25
s 130
= 1 1030
= 1030 1
+ 42 51
+ 5 107
+ 1034 51
= 1035 1
+ 1 943
= 983 709
spec 34 1 215
spec 33 51 1039
spec 1038 17 1040
+ 1 963
+ 5 718
= 1043 8
= 108 637
spec 15 17 215
spec 1045 51 1046
refl 1042
law 1048
subst 1044 963 943 1047 1049
+ 1034 1
= 1051 989
spec 23 1 215
spec 22 17 1053
spec 1052 51 1054
subst 1036 1042 1037 1050 1055
subst 1036 1037 1028 1041 1056
s 42
= 1 1035
+ 42 0
s 1060
+ 1034 0
s 1062
= 1063 171
add0 42
law 1065
refl 1061
law 1067
subst 1064 1060 42 1066 1068
addS 42 0
law 1070
subst 1036 1061 1058 1069 1071
refl 1033
law 1073
subst 1059 1033 1058 1072 1074
= 1030 171
spec 1045 1 1046
refl 1029
law 1078
subst 1076 25 42 1077 1079
subst 1032 1058 1033 1075 1080
subst 1032 1033 1028 1057 1081
subst 1031 1029 1028 1082 1079
+ 701 5
= 1084 1
+ 51 130
= 1086 643
refl 955
law 1088
subst 1087 25 42 1077 1089
= 702 648
spec 711 17 712
spec 1091 1 1092
subst 1085 955 1028 1090 1093
= 1020 13
= 321 1
= 1 718
= 718 1
= 724 171
refl 966
law 1100
subst 1099 761 17 763 1101
addS 17 0
law 1103
subst 1098 966 154 1102 1104
refl 963
law 1106
subst 1097 963 154 1105 1107
subst 1096 963 943 1047 1108
refl 155
law 1110
subst 1095 154 943 1109 1111
subst 1027 954 1028 1094 1112
subst 1027 1028 1029 1083 1113
subst 1021 25 5 1026 1114
mp 156 1019 1115
intro 1116
mp 1018 215 1117
intro 1118
gen 1119
mp 102 215 1120
intro 1121
dne 1122
intro 1123
gen 1124
gen 1125
mp 162 1014 1126
intro 1127
* 202 107
+ 1129 1
= 1130 141
imp 1131 89
all 1132
imp 1133 89
* 228 122
+ 1135 1
= 1136 1129
imp 1137 89
all 1138
imp 1139 89
* 5 107
* 122 1
+ 1141 1142
+ 1129 1143
= 1144 141
spec 1138 1143 215
* 17 122
+ 1147 64
+ 1135 1148
* 1 107
= 1149 1150
+ 202 5
= 1 202
+ 228 17
= 1 1154
refl 1152
law 1156
subst 1155 1152 122 215 1157
refl 122
law 1159
subst 1153 122 1152 1158 1160
* 1154 5
+ 1147 1162
+ 1135 1163
* 1154 1
= 1164 1165
= 1 649
refl 108
law 1168
subst 1167 108 17 215 1169
subst 624 17 108 1170 630
= 1164 1
* 1 202
* 107 202
+ 1141 1174
+ 1173 1175
+ 64 1176
* 1152 108
* 1154 649
= 1 1179
= 1179 1
+ 5 202
* 1182 637
+ 17 228
+ 5 122
* 1184 1185
= 1186 1
+ 64 1141
+ 1173 1174
+ 1188 1189
* 5 17
+ 1191 1147
* 5 228
* 122 228
+ 1193 1194
+ 1192 1195
= 1196 1
+ 1141 1189
+ 64 1198
+ 1147 1195
+ 1191 1200
+ 1191 1
= 1201 1202
+ 1193 1
+ 1147 1204
+ 1147 1
+ 1193 1206
= 1205 1207
+ 1174 8
+ 1174 1
+ 5 1210
= 1209 1211
all 1212
spec 34 1141 215
spec 1213 1173 1214
spec 1208 1174 1215
refl 1199
law 1217
subst 1203 1198 1176 1216 1218
+ 1192 1
+ 1191 1206
= 1220 1221
* 17 107
+ 1223 5
+ 1224 1
+ 1223 8
= 1225 1226
all 1227
spec 23 64 215
spec 1228 1141 1229
spec 1222 1189 1230
subst 1197 1199 1177 1219 1231
* 5 637
* 202 637
+ 1233 1234
* 17 1185
* 228 1185
+ 1236 1237
= 1238 1
+ 1188 1234
+ 1192 1237
= 1241 1220
= 1237 1
* 202 1
+ 1244 1129
* 228 5
+ 1246 1135
= 1247 1
+ 1173 1129
+ 1193 1135
= 1250 1204
* 228 1
* 1 228
= 1252 1253
spec 66 202 215
spec 1254 107 1255
refl 1249
law 1257
subst 1251 1129 1174 1256 1258
+ 1 1135
= 1247 1260
spec 1254 1 1255
refl 1245
law 1263
subst 1261 1244 1173 1262 1264
subst 1248 1249 1189 1259 1265
* 228 8
+ 1246 1252
= 1267 1268
* 251 8
* 251 5
* 251 1
+ 1271 1272
= 1270 1273
all 1274
spec 74 202 215
spec 1275 1 1276
spec 1269 107 1277
subst 1243 1245 1189 1266 1278
refl 1240
law 1280
subst 1242 1234 1189 1279 1281
+ 1 1237
= 1238 1283
= 1236 1
+ 59 1141
+ 69 1147
+ 1 1147
= 1287 1288
* 1 17
= 70 1290
spec 66 5 215
spec 1291 1 1292
refl 1286
law 1294
subst 1289 59 64 1293 1295
* 107 8
* 107 1
+ 143 1298
= 1297 1299
all 1300
spec 74 5 215
spec 1301 1 1302
spec 72 107 1303
subst 1285 1286 1188 1296 1304
refl 1235
law 1306
subst 1284 1233 1188 1305 1307
subst 1239 1240 1190 1282 1308
* 1184 1
+ 70 1252
= 1310 1311
* 130 1
+ 1298 59
= 1313 1314
all 1315
spec 80 5 215
spec 1316 202 1317
spec 1312 637 1318
subst 1187 1235 1190 1309 1319
subst 1187 1190 1177 1232 1320
* 1182 108
* 1184 649
= 1323 1310
refl 1322
law 1325
subst 1324 108 637 655 1326
* 1 649
= 1179 1328
+ 228 1
+ 1 228
= 1330 1331
spec 15 202 215
spec 1332 5 1333
refl 1178
law 1335
subst 1329 1152 1182 1334 1336
subst 1181 1322 1183 1327 1337
subst 1181 1183 1177 1321 1338
subst 1180 1178 1177 1339 1336
+ 1173 1141
+ 64 1341
+ 1174 1342
+ 1193 1147
+ 1191 1344
+ 1194 1345
= 1346 1
+ 1174 1341
+ 64 1348
+ 1194 1344
+ 1191 1350
= 1351 1202
= 1350 1
+ 1174 1141
+ 1173 1354
+ 1194 1147
+ 1193 1356
= 1357 1204
+ 1194 1
+ 1 1194
= 1359 1360
spec 15 1174 215
spec 1361 1141 1362
refl 1355
law 1364
subst 1358 1354 1175 1363 1365
+ 1194 1204
+ 1193 1359
= 1367 1368
* 202 251
+ 1370 8
+ 1370 1
+ 5 1372
= 1371 1373
all 1374
spec 34 1174 215
spec 1375 1173 1376
spec 1369 1141 1377
subst 1353 1355 1176 1366 1378
refl 1349
law 1380
subst 1352 1348 1176 1379 1381
+ 1194 1202
+ 1191 1359
= 1383 1384
spec 1375 64 1376
spec 1385 1341 1386
subst 1347 1349 1177 1382 1387
* 1152 1
+ 1141 1389
+ 1174 1390
+ 1194 1163
= 1392 1359
= 1163 1
+ 64 1173
+ 1141 1395
+ 1191 1193
+ 1147 1397
= 1398 1
+ 1141 1173
+ 64 1400
+ 1147 1193
+ 1191 1402
= 1403 1202
= 1206 1288
spec 15 1141 215
spec 1405 1173 1406
refl 1401
law 1408
subst 1404 1400 1341 1407 1409
+ 1147 1202
= 1411 1221
spec 1213 64 1214
spec 1412 1173 1413
subst 1399 1401 1342 1410 1414
= 1163 1206
= 1162 1
* 1182 1
* 1184 5
= 1419 1
+ 59 1244
+ 69 1246
= 1422 1
+ 64 1244
+ 1191 1246
= 1425 1202
refl 1424
law 1427
subst 1426 1244 1173 1262 1428
+ 1 1246
= 1422 1430
refl 1421
law 1432
subst 1431 59 64 1293 1433
subst 1423 1424 1395 1429 1434
spec 1312 1 1318
subst 1420 1421 1395 1435 1436
= 1162 64
refl 1389
law 1439
subst 1438 1152 1182 1334 1440
subst 1417 1418 1395 1437 1441
refl 1390
law 1443
subst 1416 1389 1395 1442 1444
subst 1394 1396 1342 1415 1445
refl 1391
law 1447
subst 1393 1390 1342 1446 1448
+ 1 1163
= 1164 1450
+ 1129 1390
refl 1452
law 1453
subst 1451 1129 1174 1256 1454
subst 1172 1391 1343 1449 1455
subst 1172 1343 1177 1388 1456
subst 1172 1177 1178 1340 1457
subst 1166 108 17 1171 1458
subst 1151 1152 122 1161 1459
mp 1145 1146 1460
intro 1461
mp 1140 215 1462
intro 1463
gen 1464
mp 111 215 1465
intro 1466
dne 1467
mp 1134 215 1468
intro 1469
gen 1470
mp 126 215 1471
intro 1472
dne 1473
intro 1474
intro 1475
gen 1476
gen 1477
gen 1478
gen 1479
mp 153 1128 1480
intro 1481
+ 202 107
+ 1483 1
= 1484 128
imp 1485 89
all 1486
imp 1487 89
+ 228 122
+ 1489 1
= 1490 1483
imp 1491 89
all 1492
imp 1493 89
+ 1483 8
= 1495 128
spec 1492 8 215
+ 1489 18
= 1498 637
+ 1154 1
= 1498 1500
= 1498 1
+ 107 202
+ 5 1503
+ 1 1504
+ 1152 108
+ 1154 649
= 1 1507
= 1507 1
+ 1182 637
+ 1184 1185
= 1511 1
+ 1 1503
+ 5 1513
spec 991 1 992
spec 32 1503 1515
+ 202 637
+ 5 1517
+ 228 1185
+ 17 1519
= 1520 25
= 1519 1
+ 1 1483
+ 5 1489
= 1524 8
spec 1332 107 1333
refl 1523
law 1527
subst 1525 1483 1503 1526 1528
+ 228 8
+ 5 1330
= 1530 1531
+ 251 8
+ 251 1
+ 5 1534
= 1533 1535
all 1536
spec 34 202 215
spec 1537 1 1538
spec 1532 107 1539
subst 1522 1523 1513 1529 1540
refl 1518
law 1542
subst 1521 1517 1513 1541 1543
+ 1184 1
+ 17 1330
= 1545 1546
+ 130 1
= 1548 988
all 1549
spec 23 5 215
spec 1550 202 1551
spec 1547 637 1552
subst 1512 1518 1514 1544 1553
subst 1512 1514 1505 1516 1554
+ 1182 108
+ 1184 649
= 1557 1545
refl 1556
law 1559
subst 1558 108 637 655 1560
+ 1 649
= 1507 1562
refl 1506
law 1564
subst 1563 1152 1182 1334 1565
subst 1509 1556 1510 1561 1566
subst 1509 1510 1505 1555 1567
subst 1508 1506 1505 1568 1565
+ 1503 13
+ 122 228
+ 5 17
+ 1571 1572
= 1573 1
+ 1 1182
+ 107 1575
+ 5 1184
+ 122 1577
= 1578 1
+ 107 1182
+ 1 1580
+ 122 1184
+ 5 1582
= 1583 8
+ 122 25
+ 17 123
= 1585 1586
spec 666 5 667
spec 1587 202 1588
refl 1581
law 1590
subst 1584 1580 1504 1589 1591
+ 122 8
+ 5 123
= 1593 1594
spec 666 1 667
spec 1595 1182 1596
subst 1579 1581 1505 1592 1597
+ 202 13
+ 107 1599
+ 228 1572
+ 122 1601
= 1602 123
= 1601 1
+ 1 1152
+ 5 1154
= 1606 8
refl 1605
law 1608
subst 1607 1152 1182 1334 1609
spec 1532 5 1539
subst 1604 1605 1575 1610 1611
refl 1600
law 1613
subst 1603 1599 1575 1612 1614
+ 1571 1
+ 122 1330
= 1616 1617
+ 1152 1
= 1619 662
all 1620
spec 23 107 215
spec 1621 202 1622
spec 1618 13 1623
subst 1574 1600 1576 1615 1624
subst 1574 1576 1505 1598 1625
+ 1503 8
+ 1571 18
= 1628 1616
refl 1627
law 1630
subst 1629 8 13 950 1631
+ 1 18
= 1498 1633
refl 1495
law 1635
subst 1634 1483 1503 1526 1636
subst 1502 1627 1570 1632 1637
subst 1502 1570 1505 1626 1638
subst 1502 1505 1506 1569 1639
subst 1501 108 17 1171 1640
subst 1499 1152 122 1161 1641
mp 1496 1497 1642
intro 1643
mp 1494 215 1644
intro 1645
gen 1646
mp 111 215 1647
intro 1648
dne 1649
mp 1488 215 1650
intro 1651
gen 1652
mp 126 215 1653
intro 1654
dne 1655
intro 1656
intro 1657
gen 1658
gen 1659
gen 1660
gen 1661
mp 140 1482 1662
intro 1663
= 123 17
imp 1665 89
all 1666
imp 1667 89
= 663 107
imp 1669 89
all 1670
imp 1671 89
= 1593 17
spec 1670 8 215
+ 202 18
= 1675 1
= 1675 13
= 1 122
+ 202 17
= 1 1679
refl 649
law 1681
subst 1680 649 107 215 1682
refl 107
law 1684
subst 1678 107 649 1683 1685
+ 1 1185
+ 649 1
+ 1679 5
= 1 1689
= 1689 1
+ 1185 1
+ 17 202
+ 1693 5
= 1694 1
+ 5 652
spec 32 122 1515
+ 17 1152
= 1698 25
+ 1 202
= 663 1700
spec 15 122 215
spec 1701 1 1702
refl 1594
law 1704
subst 1699 123 652 1703 1705
+ 1693 1
+ 17 663
= 1707 1708
spec 1550 122 1551
spec 1709 1 1710
subst 1695 1594 1696 1706 1711
subst 1695 1696 1687 1697 1712
= 1689 13
spec 1701 5 1702
refl 1688
law 1716
subst 1714 649 1185 1715 1717
subst 1691 1692 1687 1713 1718
subst 1690 1688 1687 1719 1717
+ 122 13
+ 202 1572
= 1722 1
+ 5 1679
= 1724 8
refl 1562
law 1726
subst 1725 649 1185 1715 1727
all 1532
spec 34 122 215
spec 1729 1 1730
spec 665 5 1731
subst 1723 1562 1687 1728 1732
= 1675 663
refl 1593
law 1735
subst 1734 8 13 950 1736
subst 1676 1721 1687 1733 1737
subst 1676 1687 1688 1720 1738
subst 1677 649 107 1686 1739
subst 1676 108 17 1171 1740
mp 1673 1674 1741
intro 1742
mp 1672 215 1743
intro 1744
gen 1745
mp 111 215 1746
intro 1747
dne 1748
mp 1668 215 1749
intro 1750
gen 1751
mp 111 215 1752
intro 1753
dne 1754
intro 1755
intro 1756
gen 1757
gen 1758
gen 1759
mp 121 1664 1760
intro 1761
= 681 1
spec 101 0 215
= 761 1
subst 1765 5 1 215 936
mp 1763 1764 1766
intro 1767
intro 1768
gen 1769
gen 1770
mp 106 1762 1771
intro 1772
spec 95 1 215
spec 3 1 215
mp 3 1774 1775
intro 1776
gen 1777
mp 98 1773 1778
intro 1779
= 679 1
spec 90 0 215
mp 1781 1782 685
intro 1783
gen 1784
mp 93 1780 1785
intro 1786
* 69 171
* 5 171
* 17 1789
= 1788 1790
imp 84 1791
all 1792
* 59 0
* 1 0
* 5 1795
= 1794 1796
ind 84
* 69 0
= 1799 1
= 0 1
* 5 0
* 17 0
= 1803 70
= 1 1802
mul0 1
law 1806
refl 1795
law 1808
subst 1805 1795 0 1807 1809
refl 1802
law 1811
subst 1804 0 1795 1810 1812
= 1 1803
mul0 5
law 1815
subst 1814 1802 0 1816 1812
subst 1801 1802 1796 1813 1817
mul0 59
law 1819
subst 1800 0 1796 1818 1820
mp 1797 1798 1821
* 107 17
* 1823 6
= 1824 1
+ 82 69
* 1823 5
+ 1827 1823
= 1828 1
+ 83 69
* 107 69
+ 1831 1823
= 1832 1
+ 59 5
* 17 1834
+ 69 17
* 107 1836
= 1837 1298
* 17 6
= 1 1839
mulS 5 1
law 1841
refl 1789
law 1843
subst 1840 1789 1834 1842 1844
refl 1835
law 1846
subst 1838 1834 1789 1845 1847
= 1 1837
+ 69 1
* 107 1850
+ 1831 1298
= 1851 1852
* 122 8
* 122 5
+ 1855 1142
= 1854 1856
all 1857
spec 74 17 215
spec 1858 59 1859
spec 1853 5 1860
subst 1849 1835 1830 1861 1847
subst 1833 1835 1790 1848 1862
+ 1 1823
= 1828 1864
refl 1826
law 1866
subst 1865 82 83 215 1867
subst 1829 1830 1790 1863 1868
mulS 69 1
law 1870
subst 1825 1826 1790 1869 1871
intro 1872
gen 1873
mp 1793 1822 1874
gen 1875
gen 1876
mp 87 1787 1877
intro 1878
+ 107 17
* 1880 5
= 1881 1
* 1 18
* 5 1880
= 1884 1
+ 1290 64
+ 1141 1191
= 1887 1
+ 70 64
+ 143 1191
+ 143 1
= 1890 1891
spec 66 1 215
spec 65 5 1893
refl 1889
law 1895
subst 1892 64 59 1894 1896
+ 1 1191
= 1887 1898
spec 65 17 1893
refl 1886
law 1901
subst 1899 1290 70 1900 1902
subst 1888 1889 77 1897 1903
* 5 108
+ 1141 59
= 1905 1906
spec 74 1 215
spec 73 17 1908
spec 1907 5 1909
subst 1885 1886 77 1904 1910
* 1880 1
* 1 1880
= 1912 1913
spec 66 18 215
spec 1914 1 1915
subst 1882 1883 77 1911 1916
gen 1917
gen 1918
gen 1919
mp 81 1879 1920
intro 1921
* 17 916
* 17 171
+ 69 1924
= 1923 1925
imp 72 1926
all 1927
* 5 679
+ 59 1802
= 1929 1930
ind 72
* 17 681
= 1933 1
= 69 1
+ 59 0
+ 69 0
= 1937 1850
refl 1936
law 1939
subst 1938 0 1802 1817 1940
= 1 1937
add0 59
law 1943
subst 1942 1936 59 1944 1940
subst 1935 1936 1930 1941 1945
= 1933 70
refl 1929
law 1948
subst 1947 679 1 685 1949
subst 1934 59 1930 1946 1950
mp 1931 1932 1951
* 107 930
= 1953 1
* 17 9
s 18
* 107 1956
= 1957 1
+ 68 17
* 107 18
+ 1960 107
= 1961 1
+ 71 17
+ 1823 143
+ 1964 107
= 1965 1
+ 70 17
+ 69 1967
+ 143 107
+ 1823 1969
+ 1823 1
= 1970 1971
* 107 6
= 1 1973
mulS 17 1
law 1975
refl 1924
law 1977
subst 1974 1924 1967 1976 1978
refl 1968
law 1980
subst 1972 1967 1924 1979 1981
+ 1964 1
+ 1823 1891
= 1983 1984
* 122 107
+ 1986 5
+ 1987 1
+ 1986 8
= 1988 1989
all 1990
spec 23 69 215
spec 1991 70 1992
spec 1985 17 1993
subst 1966 1968 1925 1982 1994
= 1961 637
refl 1959
law 1997
subst 1996 68 71 215 1998
subst 1962 1963 1925 1995 1999
mulS 17 8
law 2001
subst 1958 1959 1925 2000 2002
= 1953 1298
addS 5 1
law 2005
refl 1923
law 2007
subst 2004 916 9 2006 2008
subst 1954 1955 1925 2003 2009
intro 2010
gen 2011
mp 1928 1952 2012
gen 2013
gen 2014
mp 75 1922 2015
intro 2016
* 171 5
= 1789 2018
imp 65 2019
all 2020
= 1795 48
ind 65
= 1802 1
* 0 5
= 1 2025
spec 49 1 215
refl 48
law 2028
subst 2026 48 0 2027 2029
subst 2024 0 48 2030 1807
mp 2022 2023 2031
= 1839 1
= 1836 1
+ 64 5
* 6 17
= 1 2036
spec 62 1 215
spec 61 5 2038
refl 2018
law 2040
subst 2037 2018 2035 2039 2041
= 1836 42
refl 1834
law 2044
subst 2043 59 64 215 2045
subst 2034 2035 2018 2042 2046
subst 2033 1834 2018 2047 1842
intro 2048
gen 2049
mp 2021 2032 2050
gen 2051
mp 67 2017 2052
intro 2053
* 6 171
+ 1789 171
= 2055 2056
imp 61 2057
all 2058
* 171 0
+ 1795 0
= 2060 2061
ind 61
* 6 0
= 2064 1
+ 1802 0
= 1 2066
add0 1795
law 2068
refl 2061
law 2070
subst 2067 2061 1795 2069 2071
subst 1801 1795 2061 2072 1810
mul0 171
law 2074
subst 2065 0 2061 2073 2075
mp 2062 2063 2076
* 154 6
= 2078 1
+ 58 6
* 154 5
+ 2081 154
= 2082 1
+ 60 6
+ 69 5
+ 2085 154
= 2086 1
+ 60 5
s 2088
+ 2085 17
s 2090
= 2091 1
+ 1834 1
s 2093
+ 1836 5
s 2095
= 2096 1
+ 1834 171
+ 1836 6
= 2099 918
refl 2098
law 2101
subst 2100 1834 1789 1845 2102
= 1 2099
addS 1834 1
law 2105
subst 2104 2098 2094 2106 2102
subst 2097 2098 2056 2103 2107
= 2091 171
+ 2085 1
+ 1850 5
= 2110 2111
+ 1823 5
+ 2113 1
+ 1971 5
= 2114 2115
all 2116
spec 29 59 215
spec 2117 1 2118
spec 2112 5 2119
refl 2089
law 2121
subst 2109 2088 2093 2120 2122
subst 2092 2094 2056 2108 2123
addS 60 5
law 2125
subst 2087 2089 2056 2124 2126
= 2082 922
refl 2080
law 2129
subst 2128 58 60 215 2130
subst 2083 2084 2056 2127 2131
mulS 6 1
law 2133
subst 2079 2080 2056 2132 2134
intro 2135
gen 2136
mp 2059 2077 2137
gen 2138
mp 63 2054 2139
intro 2140
* 51 171
= 2142 171
imp 56 2143
all 2144
* 51 0
= 2146 0
ind 56
mul0 51
law 2149
mp 2147 2148 2150
* 51 6
= 2152 1
+ 55 51
* 51 5
+ 2155 51
= 2156 1
+ 55 0
s 2158
+ 2155 0
s 2160
= 2161 1
s 55
s 2155
= 2164 171
refl 2163
law 2166
subst 2165 55 1 215 2167
= 2161 171
add0 55
law 2170
refl 2159
law 2172
subst 2169 2158 55 2171 2173
subst 2162 2163 171 2168 2174
addS 55 0
law 2176
subst 2157 2159 171 2175 2177
mulS 51 1
law 2179
subst 2153 2154 171 2178 2180
intro 2181
gen 2182
mp 2145 2151 2183
mp 57 2141 2184
intro 2185
* 5 51
= 2187 1
+ 1795 1
+ 1802 5
= 2190 1
= 2190 13
refl 2189
law 2193
subst 2192 1795 0 1807 2194
subst 2191 2 1 1775 2195
mulS 1 0
law 2197
subst 2188 2189 1 2196 2198
gen 2199
mp 54 2186 2200
intro 2201
* 0 171
= 2203 0
imp 49 2204
all 2205
* 0 0
= 2207 0
ind 49
mul0 0
law 2210
mp 2208 2209 2211
* 0 6
= 2213 1
+ 48 0
+ 2025 0
= 2216 1
add0 48
law 2218
subst 2217 48 0 215 2219
mulS 0 1
law 2221
subst 2214 2215 0 2220 2222
intro 2223
gen 2224
mp 2206 2212 2225
mp 50 2202 2226
intro 2227
= 108 25
= 107 17
imp 2229 2230
= 123 8
= 122 5
imp 2232 2233
all 2234
spec 40 17 215
spec 2235 5 2236
spec 2231 1 2237
= 130 1
= 1034 1
spec 14 5 674
subst 2240 13 8 2241 215
subst 2239 42 8 2242 1077
mp 36 2238 2243
intro 2244
gen 2245
gen 2246
gen 2247
mp 47 2228 2248
intro 2249
+ 17 171
= 2251 916
imp 2252 37
imp 38 2253
all 2254
= 681 679
imp 2256 99
ind 38
subst 1765 679 1 685 215
subst 595 681 1 2259 939
intro 2260
mp 2257 2258 2261
= 1029 9
inj 25 8
law 2264
+ 107 6
= 2266 1
subst 2267 916 9 2006 215
= 1 2266
addS 17 1
law 2270
refl 2251
law 2272
subst 2269 2251 1029 2271 2273
subst 1032 2251 9 2268 2274
mp 2263 2265 2275
mp 36 215 2276
intro 2277
intro 2278
gen 2279
mp 2255 2262 2280
gen 2281
gen 2282
mp 41 2250 2283
intro 2284
+ 107 18
= 2286 1
+ 1880 5
= 2288 1
+ 1572 1
+ 17 107
+ 2291 1
+ 17 108
= 2292 2293
spec 1550 17 1551
spec 2294 1 2295
= 2288 13
spec 1045 5 1046
refl 19
law 2299
subst 2297 18 1572 2298 2300
subst 2289 2290 31 2296 2301
= 1 2288
+ 1880 1
+ 107 25
= 2304 2305
= 1688 1593
all 2307
spec 23 17 215
spec 2308 5 2309
spec 2306 1 2310
subst 2303 19 20 2311 2300
subst 2287 19 31 2302 2312
gen 2313
gen 2314
gen 2315
mp 35 2285 2316
intro 2317
+ 17 13
+ 130 17
= 1 2320
spec 2308 1 2309
spec 1549 5 2322
refl 26
law 2324
subst 2321 26 2319 2323 2325
= 2286 108
refl 20
law 2328
subst 2327 8 13 950 2329
subst 2287 2319 26 2326 2330
subst 2289 20 26 2331 2311
gen 2332
gen 2333
gen 2334
mp 30 2318 2335
intro 2336
+ 18 171
+ 17 916
= 2338 2339
imp 21 2340
all 2341
+ 8 0
+ 5 679
= 2343 2344
ind 21
+ 18 0
= 2347 1
= 18 25
= 1 681
refl 679
law 2351
subst 2350 679 1 685 2352
refl 8
law 2354
subst 2349 1 679 2353 2355
add0 8
law 2357
subst 2348 8 2344 2356 2358
mp 2345 2346 2359
+ 1880 6
= 2361 1
s 19
s 2288
= 2364 1
s 20
s 2286
= 2367 1
+ 17 9
+ 107 1956
= 2370 108
= 1 930
subst 2372 916 9 2006 998
refl 2369
law 2374
subst 2371 9 916 2373 2375
= 1 2370
addS 17 8
law 2378
subst 2377 2369 2366 2379 2375
subst 2368 2369 2339 2376 2380
= 2364 171
refl 2363
law 2383
subst 2382 19 20 215 2384
subst 2365 2366 2339 2381 2385
addS 18 1
law 2387
subst 2362 2363 2339 2386 2388
intro 2389
gen 2390
mp 2342 2360 2391
gen 2392
gen 2393
mp 24 2337 2394
intro 2395
+ 171 5
= 916 2397
imp 14 2398
all 2399
= 679 2
ind 14
+ 0 5
= 1 2403
refl 2
law 2405
subst 2404 2 1 1775 2406
subst 1763 1 2 2407 685
mp 2401 2402 2408
= 1956 1
s 13
+ 6 17
= 1 2412
spec 11 1 215
spec 10 5 2414
refl 2397
law 2416
subst 2413 2397 2411 2415 2417
= 1956 171
refl 9
law 2420
subst 2419 8 13 215 2421
subst 2410 2411 2397 2418 2422
subst 931 9 2397 2423 2006
intro 2424
gen 2425
mp 2400 2409 2426
gen 2427
mp 16 2396 2428
intro 2429
+ 6 171
s 916
= 2431 2432
imp 10 2433
all 2434
+ 171 0
= 2436 680
ind 10
+ 6 0
= 2439 1
subst 880 1 679 2353 905
add0 171
law 2442
subst 2440 171 680 2441 2443
mp 2437 2438 2444
+ 154 6
= 2446 1
s 7
s 932
= 2449 1
s 9
s 1956
= 2452 171
refl 2451
law 2454
subst 2453 9 916 2373 2455
= 2449 171
refl 2448
law 2458
subst 2457 7 9 215 2459
subst 2450 2451 2432 2456 2460
addS 6 1
law 2462
subst 2447 2448 2432 2461 2463
intro 2464
gen 2465
mp 2435 2445 2466
gen 2467
mp 12 2430 2468
intro 2469
+ 0 171
= 2471 171
imp 3 2472
all 2473
+ 0 0
= 2475 0
ind 3
add0 0
law 2478
mp 2476 2477 2479
+ 0 6
= 2481 1
s 2
s 2403
= 2484 171
refl 2483
law 2486
subst 2485 2 1 215 2487
addS 0 1
law 2489
subst 2482 2483 171 2488 2490
intro 2491
gen 2492
mp 2474 2480 2493
mp 4 2470 2494"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ n1)) → False)) → False) → (((((Nat.succ n1) * n4) + n2) = n0) → (((((Nat.succ n1) * n5) + n3) = n0) → ((∀ n6 : Nat, (((n5 + n6) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ n1))) → (((((Nat.succ n1) * n4) + n2) = n0) → (((((Nat.succ n1) * n5) + n3) = n0) → (∃ n6 : Nat, ((n5 + n6) = n4))))))))))) :=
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
