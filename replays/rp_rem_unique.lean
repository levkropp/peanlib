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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
* 5 2
+ 11 0
v n4
= 12 13
imp 14 7
all 15
imp 16 7
imp 17 7
imp 10 18
imp 19 7
v n1
s 21
+ 22 2
= 23 5
imp 24 7
all 25
imp 26 7
+ 11 21
= 28 13
imp 29 7
all 30
imp 31 7
imp 32 7
imp 27 33
imp 34 7
= 21 2
imp 35 36
imp 20 37
all 38
all 39
all 40
all 41"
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
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
hyp
imp 219 89
all 256
= 107 17
+ 214 17
= 215 259
+ 1 122
+ 1 107
= 261 262
= 122 107
imp 263 264
+ 1 208
= 266 13
= 208 5
imp 267 268
all 269
spec 46 107 255
spec 270 17 271
spec 265 214 272
* 209 17
+ 274 122
= 275 1
v n6
= 277 1
* 209 1
+ 279 107
+ 274 107
= 280 281
= 1 5
= 1 17
= 8 107
imp 285 89
all 286
imp 287 89
= 17 1
imp 288 289
imp 116 290
spec 197 5 255
spec 291 1 292
+ 229 1
= 294 209
imp 295 89
all 296
imp 297 89
s 277
= 207 299
imp 300 89
all 301
imp 302 89
* 209 5
+ 304 107
= 305 277
+ 279 122
= 307 277
imp 308 182
imp 306 309
imp 303 310
+ 209 1
v n7
s 313
= 312 314
imp 315 89
all 316
imp 317 89
* 299 5
+ 319 122
= 320 313
* 299 1
+ 322 208
= 323 313
imp 324 182
imp 321 325
imp 318 326
all 327
+ 299 1
v n8
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 314 5
+ 336 208
= 337 330
* 314 1
+ 339 17
= 340 330
imp 341 182
imp 338 342
imp 335 343
all 344
all 345
v n9
s 347
= 207 348
imp 349 89
all 350
imp 351 89
* 331 5
+ 353 107
= 354 347
* 331 1
+ 356 17
= 357 347
imp 358 182
imp 355 359
imp 352 360
all 361
all 362
all 363
v n10
= 215 365
= 218 365
imp 367 182
imp 366 368
imp 213 369
all 370
all 371
all 372
all 373
spec 227 208 255
spec 374 122 375
spec 364 17 376
spec 346 107 377
spec 328 1 378
spec 311 5 379
mp 298 380 255
mp 219 381 255
mp 216 382 255
mp 103 293 383
= 312 299
imp 385 89
all 386
imp 387 89
= 275 277
= 280 277
imp 390 288
imp 389 391
imp 388 392
= 329 314
imp 394 89
all 395
imp 396 89
+ 319 208
= 398 313
+ 322 122
= 400 313
imp 401 182
imp 399 402
imp 397 403
all 404
+ 314 1
= 406 331
imp 407 89
all 408
imp 409 89
+ 336 277
= 411 330
imp 412 342
imp 410 413
all 414
all 415
spec 364 107 376
spec 416 17 417
spec 405 5 418
spec 393 1 419
mp 213 420 255
mp 216 421 255
mp 219 422 255
mp 182 384 423
refl 5
law 425
subst 284 5 1 424 426
refl 1
law 428
subst 283 1 5 427 429
refl 259
law 431
subst 282 5 1 430 432
= 1 305
refl 218
law 435
subst 434 218 208 255 436
subst 278 218 259 433 437
subst 276 208 259 438 255
mp 260 273 439
mp 258 255 440
intro 441
gen 442
mp 257 255 443
intro 444
dne 445
mp 37 255 446
intro 447
gen 448
mp 238 255 449
intro 450
dne 451
intro 452
mp 251 255 255
intro 454
intro 455
mp 253 255 456
intro 457
dne 458
mp 251 453 459
intro 460
mp 246 255 255
intro 462
intro 463
mp 253 255 464
intro 465
dne 466
mp 246 461 467
intro 468
mp 254 469 255
intro 470
mp 239 255 255
intro 472
intro 473
mp 241 255 474
intro 475
dne 476
mp 239 471 477
intro 478
mp 233 255 255
intro 480
intro 481
mp 241 255 482
intro 483
dne 484
mp 233 479 485
intro 486
mp 242 487 255
intro 488
intro 489
gen 490
gen 491
gen 492
gen 493
intro 494
s 275
+ 496 1
= 497 275
imp 498 89
all 499
imp 500 89
spec 167 215 255
+ 305 1
= 503 275
imp 504 89
all 505
imp 506 89
= 497 305
imp 508 89
all 509
imp 510 89
* 299 107
+ 512 208
s 513
+ 514 1
* 299 17
+ 516 122
= 515 517
imp 518 89
all 519
imp 520 89
+ 517 1
= 522 5
imp 523 89
all 524
imp 525 89
= 515 5
imp 527 89
all 528
imp 529 89
imp 526 530
imp 521 531
* 314 122
+ 533 277
s 534
+ 535 1
= 536 17
imp 537 89
all 538
imp 539 89
= 536 5
imp 541 89
all 542
imp 543 89
imp 103 544
imp 540 545
all 546
s 215
spec 120 548 255
spec 547 218 549
spec 532 215 550
+ 274 209
+ 552 1
= 553 305
imp 554 89
all 555
imp 556 89
= 497 552
imp 558 89
all 559
imp 560 89
+ 512 299
= 515 562
imp 563 89
all 564
imp 565 89
+ 562 1
= 567 5
imp 568 89
all 569
imp 570 89
imp 571 530
imp 566 572
+ 214 206
spec 547 574 549
spec 573 218 575
+ 274 206
+ 577 1
= 578 552
imp 579 89
all 580
imp 581 89
= 497 577
imp 583 89
all 584
imp 585 89
+ 512 209
= 515 587
imp 588 89
all 589
imp 590 89
+ 587 1
= 592 5
imp 593 89
all 594
imp 595 89
imp 596 530
imp 591 597
+ 214 229
spec 547 599 549
spec 598 574 600
= 548 599
= 496 1
imp 603 530
spec 105 548 255
spec 604 599 605
= 1 577
addS 214 107
law 608
refl 599
law 610
subst 607 599 548 609 611
mp 602 606 612
mp 586 601 613
+ 274 1
= 615 274
imp 616 89
all 617
imp 618 89
+ 512 1
= 620 512
imp 621 89
all 622
imp 623 89
= 312 5
imp 625 89
all 626
imp 627 89
+ 512 5
= 592 629
imp 630 89
all 631
imp 632 89
imp 628 633
imp 624 634
+ 533 1
= 636 533
imp 637 89
all 638
imp 639 89
+ 533 17
+ 641 1
+ 533 5
= 642 643
imp 644 89
all 645
imp 646 89
imp 103 647
imp 640 648
all 649
* 331 208
+ 651 1
= 652 107
imp 653 89
all 654
imp 655 89
+ 651 17
+ 657 1
= 658 130
imp 659 89
all 660
imp 661 89
imp 103 662
imp 656 663
all 664
all 665
spec 139 214 255
spec 666 214 667
spec 650 229 668
spec 635 206 669
spec 92 214 255
mp 619 670 671
mp 213 672 255
mp 582 614 673
mp 561 576 674
+ 304 1
= 676 305
imp 677 89
all 678
imp 679 89
= 553 304
imp 681 89
all 682
imp 683 89
= 567 516
imp 685 89
all 686
imp 687 89
+ 516 1
= 689 5
imp 690 89
all 691
imp 692 89
imp 693 571
imp 688 694
+ 533 314
+ 696 1
= 697 17
imp 698 89
all 699
imp 700 89
= 697 5
imp 702 89
all 703
imp 704 89
imp 103 705
imp 701 706
all 707
spec 120 574 255
spec 708 217 709
spec 695 218 710
* 209 154
+ 712 1
= 713 304
imp 714 89
all 715
imp 716 89
= 553 712
imp 718 89
all 719
imp 720 89
* 299 229
= 567 722
imp 723 89
all 724
imp 725 89
+ 722 1
= 727 5
imp 728 89
all 729
imp 730 89
imp 731 571
imp 726 732
* 206 6
spec 708 734 709
spec 733 217 735
= 574 734
= 552 1
imp 738 571
spec 105 574 255
spec 739 734 740
= 1 712
mulS 206 5
law 743
refl 734
law 745
subst 742 734 574 744 746
mp 737 741 747
mp 721 736 748
= 312 209
imp 750 89
all 751
imp 752 89
= 329 299
imp 754 89
all 755
imp 756 89
= 294 5
imp 758 89
all 759
imp 760 89
= 727 319
imp 762 89
all 763
imp 764 89
imp 761 765
imp 757 766
= 406 314
imp 768 89
all 769
imp 770 89
* 314 17
+ 772 1
= 773 336
imp 774 89
all 775
imp 776 89
imp 103 777
imp 771 778
all 779
+ 331 1
= 781 107
imp 782 89
all 783
imp 784 89
* 331 17
+ 786 1
= 787 143
imp 788 89
all 789
imp 790 89
imp 103 791
imp 785 792
all 793
all 794
spec 152 206 255
spec 795 206 796
spec 780 6 797
spec 767 1 798
spec 92 206 255
mp 753 799 800
mp 190 801 255
mp 717 749 802
mp 684 711 803
= 218 218
spec 678 17 255
mp 805 806 436
intro 807
mp 680 804 808
mp 557 675 809
mp 511 551 810
= 218 215
= 305 1
imp 813 526
spec 105 218 255
spec 814 215 815
= 1 275
refl 215
law 818
subst 817 215 208 255 819
subst 813 208 215 820 255
mp 812 816 821
mp 507 811 822
mp 501 502 823
intro 824
imp 182 89
spec 204 1 255
spec 203 5 827
mp 826 828 255
mp 190 825 829
intro 830
dne 831
intro 832
intro 833
intro 834
gen 835
gen 836
gen 837
gen 838
gen 839
gen 840
mp 228 495 841
intro 842
imp 283 89
spec 193 1 255
spec 192 5 845
imp 116 89
imp 847 288
spec 184 5 255
spec 848 1 849
mp 178 850 255
mp 182 846 851
imp 289 116
spec 105 5 255
spec 853 1 854
subst 283 1 5 255 429
mp 99 855 856
mp 103 255 857
intro 858
mp 844 852 859
intro 860
gen 861
gen 862
mp 205 843 863
intro 864
= 155 17
imp 866 89
all 867
imp 868 89
spec 167 5 255
= 294 17
imp 871 89
all 872
imp 873 89
imp 103 761
imp 874 875
= 207 17
imp 877 89
all 878
imp 879 89
= 207 5
imp 881 89
all 882
imp 883 89
imp 103 884
imp 880 885
all 886
spec 120 6 255
spec 887 1 888
spec 876 5 889
imp 289 89
imp 891 761
imp 116 892
spec 193 5 255
spec 893 1 894
mp 103 895 255
mp 186 896 255
mp 190 890 897
mp 182 898 255
mp 869 870 899
intro 900
dne 901
intro 902
intro 903
gen 904
gen 905
mp 198 865 906
intro 907
spec 176 1 255
mp 170 909 255
= 207 107
imp 911 89
all 912
imp 913 89
spec 912 1 255
+ 206 5
= 916 1
= 1 107
= 1 128
refl 130
law 920
subst 919 130 17 255 921
refl 17
law 923
subst 918 17 130 922 924
= 916 123
subst 284 5 171 255 426
+ 51 262
+ 107 171
+ 122 6
= 1 930
= 930 1
+ 51 1
+ 107 933
+ 51 5
+ 122 935
= 936 1
+ 51 108
+ 122 5
+ 51 939
= 940 933
= 123 261
spec 15 107 255
spec 942 1 943
refl 938
law 945
subst 941 108 262 944 946
+ 122 933
+ 51 123
= 948 949
+ 208 8
+ 208 1
+ 5 952
= 951 953
all 954
spec 34 107 255
spec 955 51 956
spec 950 1 957
subst 937 938 928 947 958
= 930 123
= 6 1
+ 1 51
spec 15 1 255
spec 14 51 963
+ 5 51
= 1 965
= 965 1
+ 1 0
s 968
+ 5 0
s 970
= 971 171
add0 1
law 973
refl 969
law 975
subst 972 968 1 974 976
addS 1 0
law 978
subst 967 969 171 977 979
refl 962
law 981
subst 966 962 171 980 982
subst 961 962 933 964 983
refl 929
law 985
subst 960 171 933 984 986
subst 932 934 928 959 987
subst 931 929 928 988 986
+ 51 107
+ 990 1
+ 51 122
+ 992 5
= 993 1
+ 992 1
= 995 949
+ 935 1
+ 51 8
= 997 998
all 999
spec 23 51 255
spec 1000 107 1001
spec 996 1 1002
subst 994 938 928 947 1003
= 916 13
= 206 1
+ 107 51
spec 942 51 943
+ 122 51
= 1 1009
= 1009 1
+ 107 0
s 1012
+ 122 0
s 1014
= 1015 171
add0 107
law 1017
refl 1013
law 1019
subst 1016 1012 107 1018 1020
addS 107 0
law 1022
subst 1011 1013 229 1021 1023
refl 1007
law 1025
subst 1010 1007 229 1024 1026
subst 1006 1007 990 1008 1027
refl 294
law 1029
subst 1005 229 990 1028 1030
subst 917 991 928 1004 1031
subst 917 928 929 989 1032
subst 926 171 5 927 1033
subst 917 130 17 925 1034
mp 871 915 1035
intro 1036
mp 914 255 1037
intro 1038
gen 1039
mp 174 910 1040
intro 1041
dne 1042
mp 874 255 1043
intro 1044
= 107 1
= 107 108
subst 283 1 0 255 429
= 1 1012
+ 17 0
add0 17
law 1051
refl 1050
law 1053
subst 1049 1050 17 1052 1054
subst 1047 0 1 1048 1055
subst 1046 25 5 255 1056
mp 37 255 1057
intro 1058
dne 1059
mp 874 255 1060
intro 1061
mp 170 1045 1062
intro 1063
dne 1064
mp 874 255 1065
intro 1066
gen 1067
mp 102 255 1068
intro 1069
dne 1070
intro 1071
intro 1072
gen 1073
gen 1074
mp 194 908 1075
intro 1076
imp 190 89
= 8 154
imp 1079 89
all 1080
imp 1081 89
imp 1078 1082
all 1083
imp 184 1084
all 1085
imp 97 89
= 8 0
imp 1088 89
all 1089
imp 1090 89
imp 1087 1091
all 1092
ind 184
spec 97 1 255
mp 97 255 1095
intro 1096
dne 1097
intro 1098
gen 1099
mp 1093 1094 1100
= 25 229
imp 1102 89
all 1103
imp 1104 89
= 8 206
imp 1106 89
all 1107
imp 1108 89
spec 161 1 255
spec 160 17 1110
= 123 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 8 122
imp 1117 89
all 1118
imp 1119 89
imp 1116 1120
spec 1121 1 255
= 207 6
imp 1123 89
all 1124
imp 1125 89
imp 1115 1126
spec 161 17 255
spec 1127 1 1128
mp 116 1129 255
subst 884 171 5 927 1130
mp 874 255 1131
intro 1132
mp 847 1122 1133
mp 288 1111 1134
subst 1109 171 5 927 1135
mp 1105 255 1136
intro 1137
gen 1138
mp 174 910 1139
intro 1140
dne 1141
mp 1082 255 1142
intro 1143
= 8 229
imp 1145 89
all 1146
imp 1147 89
spec 97 6 255
subst 1148 0 1 1048 1149
mp 1082 255 1150
intro 1151
mp 170 1144 1152
intro 1153
dne 1154
intro 1155
gen 1156
intro 1157
gen 1158
mp 1086 1101 1159
mp 185 1077 1160
intro 1161
= 171 0
imp 1163 89
= 6 171
imp 1165 89
all 1166
imp 1167 89
imp 1164 1168
imp 176 1169
all 1170
= 0 0
imp 1172 89
= 0 171
imp 1174 89
all 1175
imp 1176 89
imp 1173 1177
ind 176
refl 0
law 1180
mp 1172 255 1181
intro 1182
dne 1183
intro 1184
mp 1178 1179 1185
= 171 171
spec 1166 1 255
refl 171
law 1189
mp 1187 1188 1190
intro 1191
intro 1192
intro 1193
gen 1194
mp 1171 1186 1195
mp 177 1162 1196
intro 1197
nz 1
law 1199
+ 5 171
= 1201 970
+ 1 6
= 1203 968
= 6 0
imp 1204 1205
+ 1 154
= 1207 13
= 154 5
imp 1208 1209
all 1210
spec 46 171 255
spec 1211 0 1212
spec 1206 5 1213
+ 17 6
= 1215 1
+ 154 5
= 1217 1
= 1 1050
add0 5
law 1220
refl 970
law 1222
subst 1219 970 5 1221 1223
subst 1218 5 970 1224 255
+ 51 13
= 1 1217
+ 51 17
+ 1228 5
= 1229 1
+ 51 18
= 1231 933
= 25 42
spec 15 5 255
spec 1233 1 1234
refl 998
law 1236
subst 1232 8 13 1235 1237
+ 1228 1
+ 51 25
= 1239 1240
spec 1000 5 1001
spec 1241 1 1242
subst 1230 998 1226 1238 1243
= 1217 13
= 154 1
spec 1233 51 1234
+ 17 51
= 1 1248
= 1248 1
s 1050
= 1251 171
refl 971
law 1253
subst 1252 970 5 1221 1254
addS 5 0
law 1256
subst 1250 971 6 1255 1257
refl 965
law 1259
subst 1249 965 6 1258 1260
subst 1246 965 935 1247 1261
refl 7
law 1263
subst 1245 6 935 1262 1264
subst 1218 997 1226 1244 1265
subst 1227 7 1226 1266 1264
+ 5 933
+ 17 935
= 1269 1
+ 17 933
= 1271 1240
+ 107 8
+ 5 108
= 1273 1274
all 1275
spec 34 5 255
spec 1276 51 1277
spec 1272 1 1278
subst 1270 998 1226 1238 1279
= 1215 25
refl 1201
law 1282
subst 1281 171 933 984 1283
subst 1216 1268 1226 1280 1284
subst 1216 1226 7 1267 1285
subst 1216 7 970 1225 1286
mp 1202 1214 1287
mp 1163 1200 1288
mp 89 255 1289
intro 1290
gen 1291
mp 165 255 1292
intro 1293
dne 1294
intro 1295
gen 1296
mp 168 1198 1297
intro 1298
= 294 154
imp 1300 89
all 1301
imp 1302 89
spec 1301 1 255
+ 229 5
= 1305 171
= 1 130
refl 25
law 1308
subst 1307 25 5 255 1309
subst 284 5 25 1310 426
= 1305 1
+ 51 42
s 25
s 130
= 1 1315
= 1315 1
+ 42 51
+ 5 107
+ 1319 51
= 1320 1
+ 1 1228
= 1268 998
spec 34 1 255
spec 33 51 1324
spec 1323 17 1325
+ 1 1248
+ 5 1007
= 1328 8
= 108 262
spec 15 17 255
spec 1330 51 1331
refl 1327
law 1333
subst 1329 1248 1228 1332 1334
+ 1319 1
= 1336 1274
spec 23 1 255
spec 22 17 1338
spec 1337 51 1339
subst 1321 1327 1322 1335 1340
subst 1321 1322 1313 1326 1341
s 42
= 1 1320
+ 42 0
s 1345
+ 1319 0
s 1347
= 1348 171
add0 42
law 1350
refl 1346
law 1352
subst 1349 1345 42 1351 1353
addS 42 0
law 1355
subst 1321 1346 1343 1354 1356
refl 1318
law 1358
subst 1344 1318 1343 1357 1359
= 1315 171
spec 1330 1 1331
refl 1314
law 1363
subst 1361 25 42 1362 1364
subst 1317 1343 1318 1360 1365
subst 1317 1318 1313 1342 1366
subst 1316 1314 1313 1367 1364
+ 990 5
= 1369 1
+ 51 130
= 1371 933
refl 1240
law 1373
subst 1372 25 42 1362 1374
= 991 938
spec 1000 17 1001
spec 1376 1 1377
subst 1370 1240 1313 1375 1378
= 1305 13
= 229 1
= 1 1007
= 1007 1
= 1013 171
refl 1251
law 1385
subst 1384 1050 17 1052 1386
addS 17 0
law 1388
subst 1383 1251 154 1387 1389
refl 1248
law 1391
subst 1382 1248 154 1390 1392
subst 1381 1248 1228 1332 1393
refl 155
law 1395
subst 1380 154 1228 1394 1396
subst 1312 1239 1313 1379 1397
subst 1312 1313 1314 1368 1398
subst 1306 25 5 1311 1399
mp 156 1304 1400
intro 1401
mp 1303 255 1402
intro 1403
gen 1404
mp 102 255 1405
intro 1406
dne 1407
intro 1408
gen 1409
gen 1410
mp 162 1299 1411
intro 1412
* 208 107
+ 1414 1
= 1415 141
imp 1416 89
all 1417
imp 1418 89
* 277 122
+ 1420 1
= 1421 1414
imp 1422 89
all 1423
imp 1424 89
* 5 107
* 122 1
+ 1426 1427
+ 1414 1428
= 1429 141
spec 1423 1428 255
* 17 122
+ 1432 64
+ 1420 1433
* 1 107
= 1434 1435
+ 208 5
= 1 208
+ 277 17
= 1 1439
refl 1437
law 1441
subst 1440 1437 122 255 1442
refl 122
law 1444
subst 1438 122 1437 1443 1445
* 1439 5
+ 1432 1447
+ 1420 1448
* 1439 1
= 1449 1450
= 1 939
refl 108
law 1453
subst 1452 108 17 255 1454
subst 918 17 108 1455 924
= 1449 1
* 1 208
* 107 208
+ 1426 1459
+ 1458 1460
+ 64 1461
* 1437 108
* 1439 939
= 1 1464
= 1464 1
+ 5 208
* 1467 262
+ 17 277
+ 5 122
* 1469 1470
= 1471 1
+ 64 1426
+ 1458 1459
+ 1473 1474
* 5 17
+ 1476 1432
* 5 277
* 122 277
+ 1478 1479
+ 1477 1480
= 1481 1
+ 1426 1474
+ 64 1483
+ 1432 1480
+ 1476 1485
+ 1476 1
= 1486 1487
+ 1478 1
+ 1432 1489
+ 1432 1
+ 1478 1491
= 1490 1492
+ 1459 8
+ 1459 1
+ 5 1495
= 1494 1496
all 1497
spec 34 1426 255
spec 1498 1458 1499
spec 1493 1459 1500
refl 1484
law 1502
subst 1488 1483 1461 1501 1503
+ 1477 1
+ 1476 1491
= 1505 1506
* 17 107
+ 1508 5
+ 1509 1
+ 1508 8
= 1510 1511
all 1512
spec 23 64 255
spec 1513 1426 1514
spec 1507 1474 1515
subst 1482 1484 1462 1504 1516
* 5 262
* 208 262
+ 1518 1519
* 17 1470
* 277 1470
+ 1521 1522
= 1523 1
+ 1473 1519
+ 1477 1522
= 1526 1505
= 1522 1
* 208 1
+ 1529 1414
* 277 5
+ 1531 1420
= 1532 1
+ 1458 1414
+ 1478 1420
= 1535 1489
* 277 1
* 1 277
= 1537 1538
spec 66 208 255
spec 1539 107 1540
refl 1534
law 1542
subst 1536 1414 1459 1541 1543
+ 1 1420
= 1532 1545
spec 1539 1 1540
refl 1530
law 1548
subst 1546 1529 1458 1547 1549
subst 1533 1534 1474 1544 1550
* 277 8
+ 1531 1537
= 1552 1553
* 313 8
* 313 5
* 313 1
+ 1556 1557
= 1555 1558
all 1559
spec 74 208 255
spec 1560 1 1561
spec 1554 107 1562
subst 1528 1530 1474 1551 1563
refl 1525
law 1565
subst 1527 1519 1474 1564 1566
+ 1 1522
= 1523 1568
= 1521 1
+ 59 1426
+ 69 1432
+ 1 1432
= 1572 1573
* 1 17
= 70 1575
spec 66 5 255
spec 1576 1 1577
refl 1571
law 1579
subst 1574 59 64 1578 1580
* 107 8
* 107 1
+ 143 1583
= 1582 1584
all 1585
spec 74 5 255
spec 1586 1 1587
spec 72 107 1588
subst 1570 1571 1473 1581 1589
refl 1520
law 1591
subst 1569 1518 1473 1590 1592
subst 1524 1525 1475 1567 1593
* 1469 1
+ 70 1537
= 1595 1596
* 130 1
+ 1583 59
= 1598 1599
all 1600
spec 80 5 255
spec 1601 208 1602
spec 1597 262 1603
subst 1472 1520 1475 1594 1604
subst 1472 1475 1462 1517 1605
* 1467 108
* 1469 939
= 1608 1595
refl 1607
law 1610
subst 1609 108 262 944 1611
* 1 939
= 1464 1613
+ 277 1
+ 1 277
= 1615 1616
spec 15 208 255
spec 1617 5 1618
refl 1463
law 1620
subst 1614 1437 1467 1619 1621
subst 1466 1607 1468 1612 1622
subst 1466 1468 1462 1606 1623
subst 1465 1463 1462 1624 1621
+ 1458 1426
+ 64 1626
+ 1459 1627
+ 1478 1432
+ 1476 1629
+ 1479 1630
= 1631 1
+ 1459 1626
+ 64 1633
+ 1479 1629
+ 1476 1635
= 1636 1487
= 1635 1
+ 1459 1426
+ 1458 1639
+ 1479 1432
+ 1478 1641
= 1642 1489
+ 1479 1
+ 1 1479
= 1644 1645
spec 15 1459 255
spec 1646 1426 1647
refl 1640
law 1649
subst 1643 1639 1460 1648 1650
+ 1479 1489
+ 1478 1644
= 1652 1653
* 208 313
+ 1655 8
+ 1655 1
+ 5 1657
= 1656 1658
all 1659
spec 34 1459 255
spec 1660 1458 1661
spec 1654 1426 1662
subst 1638 1640 1461 1651 1663
refl 1634
law 1665
subst 1637 1633 1461 1664 1666
+ 1479 1487
+ 1476 1644
= 1668 1669
spec 1660 64 1661
spec 1670 1626 1671
subst 1632 1634 1462 1667 1672
* 1437 1
+ 1426 1674
+ 1459 1675
+ 1479 1448
= 1677 1644
= 1448 1
+ 64 1458
+ 1426 1680
+ 1476 1478
+ 1432 1682
= 1683 1
+ 1426 1458
+ 64 1685
+ 1432 1478
+ 1476 1687
= 1688 1487
= 1491 1573
spec 15 1426 255
spec 1690 1458 1691
refl 1686
law 1693
subst 1689 1685 1626 1692 1694
+ 1432 1487
= 1696 1506
spec 1498 64 1499
spec 1697 1458 1698
subst 1684 1686 1627 1695 1699
= 1448 1491
= 1447 1
* 1467 1
* 1469 5
= 1704 1
+ 59 1529
+ 69 1531
= 1707 1
+ 64 1529
+ 1476 1531
= 1710 1487
refl 1709
law 1712
subst 1711 1529 1458 1547 1713
+ 1 1531
= 1707 1715
refl 1706
law 1717
subst 1716 59 64 1578 1718
subst 1708 1709 1680 1714 1719
spec 1597 1 1603
subst 1705 1706 1680 1720 1721
= 1447 64
refl 1674
law 1724
subst 1723 1437 1467 1619 1725
subst 1702 1703 1680 1722 1726
refl 1675
law 1728
subst 1701 1674 1680 1727 1729
subst 1679 1681 1627 1700 1730
refl 1676
law 1732
subst 1678 1675 1627 1731 1733
+ 1 1448
= 1449 1735
+ 1414 1675
refl 1737
law 1738
subst 1736 1414 1459 1541 1739
subst 1457 1676 1628 1734 1740
subst 1457 1628 1462 1673 1741
subst 1457 1462 1463 1625 1742
subst 1451 108 17 1456 1743
subst 1436 1437 122 1446 1744
mp 1430 1431 1745
intro 1746
mp 1425 255 1747
intro 1748
gen 1749
mp 111 255 1750
intro 1751
dne 1752
mp 1419 255 1753
intro 1754
gen 1755
mp 126 255 1756
intro 1757
dne 1758
intro 1759
intro 1760
gen 1761
gen 1762
gen 1763
gen 1764
mp 153 1413 1765
intro 1766
+ 208 107
+ 1768 1
= 1769 128
imp 1770 89
all 1771
imp 1772 89
+ 277 122
+ 1774 1
= 1775 1768
imp 1776 89
all 1777
imp 1778 89
+ 1768 8
= 1780 128
spec 1777 8 255
+ 1774 18
= 1783 262
+ 1439 1
= 1783 1785
= 1783 1
+ 107 208
+ 5 1788
+ 1 1789
+ 1437 108
+ 1439 939
= 1 1792
= 1792 1
+ 1467 262
+ 1469 1470
= 1796 1
+ 1 1788
+ 5 1798
spec 1276 1 1277
spec 32 1788 1800
+ 208 262
+ 5 1802
+ 277 1470
+ 17 1804
= 1805 25
= 1804 1
+ 1 1768
+ 5 1774
= 1809 8
spec 1617 107 1618
refl 1808
law 1812
subst 1810 1768 1788 1811 1813
+ 277 8
+ 5 1615
= 1815 1816
+ 313 8
+ 313 1
+ 5 1819
= 1818 1820
all 1821
spec 34 208 255
spec 1822 1 1823
spec 1817 107 1824
subst 1807 1808 1798 1814 1825
refl 1803
law 1827
subst 1806 1802 1798 1826 1828
+ 1469 1
+ 17 1615
= 1830 1831
+ 130 1
= 1833 1273
all 1834
spec 23 5 255
spec 1835 208 1836
spec 1832 262 1837
subst 1797 1803 1799 1829 1838
subst 1797 1799 1790 1801 1839
+ 1467 108
+ 1469 939
= 1842 1830
refl 1841
law 1844
subst 1843 108 262 944 1845
+ 1 939
= 1792 1847
refl 1791
law 1849
subst 1848 1437 1467 1619 1850
subst 1794 1841 1795 1846 1851
subst 1794 1795 1790 1840 1852
subst 1793 1791 1790 1853 1850
+ 1788 13
+ 122 277
+ 5 17
+ 1856 1857
= 1858 1
+ 1 1467
+ 107 1860
+ 5 1469
+ 122 1862
= 1863 1
+ 107 1467
+ 1 1865
+ 122 1469
+ 5 1867
= 1868 8
+ 122 25
+ 17 123
= 1870 1871
spec 955 5 956
spec 1872 208 1873
refl 1866
law 1875
subst 1869 1865 1789 1874 1876
+ 122 8
+ 5 123
= 1878 1879
spec 955 1 956
spec 1880 1467 1881
subst 1864 1866 1790 1877 1882
+ 208 13
+ 107 1884
+ 277 1857
+ 122 1886
= 1887 123
= 1886 1
+ 1 1437
+ 5 1439
= 1891 8
refl 1890
law 1893
subst 1892 1437 1467 1619 1894
spec 1817 5 1824
subst 1889 1890 1860 1895 1896
refl 1885
law 1898
subst 1888 1884 1860 1897 1899
+ 1856 1
+ 122 1615
= 1901 1902
+ 1437 1
= 1904 951
all 1905
spec 23 107 255
spec 1906 208 1907
spec 1903 13 1908
subst 1859 1885 1861 1900 1909
subst 1859 1861 1790 1883 1910
+ 1788 8
+ 1856 18
= 1913 1901
refl 1912
law 1915
subst 1914 8 13 1235 1916
+ 1 18
= 1783 1918
refl 1780
law 1920
subst 1919 1768 1788 1811 1921
subst 1787 1912 1855 1917 1922
subst 1787 1855 1790 1911 1923
subst 1787 1790 1791 1854 1924
subst 1786 108 17 1456 1925
subst 1784 1437 122 1446 1926
mp 1781 1782 1927
intro 1928
mp 1779 255 1929
intro 1930
gen 1931
mp 111 255 1932
intro 1933
dne 1934
mp 1773 255 1935
intro 1936
gen 1937
mp 126 255 1938
intro 1939
dne 1940
intro 1941
intro 1942
gen 1943
gen 1944
gen 1945
gen 1946
mp 140 1767 1947
intro 1948
= 123 17
imp 1950 89
all 1951
imp 1952 89
= 952 107
imp 1954 89
all 1955
imp 1956 89
= 1878 17
spec 1955 8 255
+ 208 18
= 1960 1
= 1960 13
= 1 122
+ 208 17
= 1 1964
refl 939
law 1966
subst 1965 939 107 255 1967
refl 107
law 1969
subst 1963 107 939 1968 1970
+ 1 1470
+ 939 1
+ 1964 5
= 1 1974
= 1974 1
+ 1470 1
+ 17 208
+ 1978 5
= 1979 1
+ 5 261
spec 32 122 1800
+ 17 1437
= 1983 25
= 952 266
spec 15 122 255
spec 1985 1 1986
refl 1879
law 1988
subst 1984 123 261 1987 1989
+ 1978 1
+ 17 952
= 1991 1992
spec 1835 122 1836
spec 1993 1 1994
subst 1980 1879 1981 1990 1995
subst 1980 1981 1972 1982 1996
= 1974 13
spec 1985 5 1986
refl 1973
law 2000
subst 1998 939 1470 1999 2001
subst 1976 1977 1972 1997 2002
subst 1975 1973 1972 2003 2001
+ 122 13
+ 208 1857
= 2006 1
+ 5 1964
= 2008 8
refl 1847
law 2010
subst 2009 939 1470 1999 2011
all 1817
spec 34 122 255
spec 2013 1 2014
spec 954 5 2015
subst 2007 1847 1972 2012 2016
= 1960 952
refl 1878
law 2019
subst 2018 8 13 1235 2020
subst 1961 2005 1972 2017 2021
subst 1961 1972 1973 2004 2022
subst 1962 939 107 1971 2023
subst 1961 108 17 1456 2024
mp 1958 1959 2025
intro 2026
mp 1957 255 2027
intro 2028
gen 2029
mp 111 255 2030
intro 2031
dne 2032
mp 1953 255 2033
intro 2034
gen 2035
mp 111 255 2036
intro 2037
dne 2038
intro 2039
intro 2040
gen 2041
gen 2042
gen 2043
mp 121 1949 2044
intro 2045
= 970 1
spec 101 0 255
= 1050 1
subst 2049 5 1 255 1221
mp 2047 2048 2050
intro 2051
intro 2052
gen 2053
gen 2054
mp 106 2046 2055
intro 2056
spec 95 1 255
spec 3 1 255
mp 3 2058 2059
intro 2060
gen 2061
mp 98 2057 2062
intro 2063
= 968 1
spec 90 0 255
mp 2065 2066 974
intro 2067
gen 2068
mp 93 2064 2069
intro 2070
* 69 171
* 5 171
* 17 2073
= 2072 2074
imp 84 2075
all 2076
* 59 0
* 1 0
* 5 2079
= 2078 2080
ind 84
* 69 0
= 2083 1
= 0 1
* 5 0
* 17 0
= 2087 70
= 1 2086
mul0 1
law 2090
refl 2079
law 2092
subst 2089 2079 0 2091 2093
refl 2086
law 2095
subst 2088 0 2079 2094 2096
= 1 2087
mul0 5
law 2099
subst 2098 2086 0 2100 2096
subst 2085 2086 2080 2097 2101
mul0 59
law 2103
subst 2084 0 2080 2102 2104
mp 2081 2082 2105
* 107 17
* 2107 6
= 2108 1
+ 82 69
* 2107 5
+ 2111 2107
= 2112 1
+ 83 69
* 107 69
+ 2115 2107
= 2116 1
+ 59 5
* 17 2118
+ 69 17
* 107 2120
= 2121 1583
* 17 6
= 1 2123
mulS 5 1
law 2125
refl 2073
law 2127
subst 2124 2073 2118 2126 2128
refl 2119
law 2130
subst 2122 2118 2073 2129 2131
= 1 2121
+ 69 1
* 107 2134
+ 2115 1583
= 2135 2136
* 122 8
* 122 5
+ 2139 1427
= 2138 2140
all 2141
spec 74 17 255
spec 2142 59 2143
spec 2137 5 2144
subst 2133 2119 2114 2145 2131
subst 2117 2119 2074 2132 2146
+ 1 2107
= 2112 2148
refl 2110
law 2150
subst 2149 82 83 255 2151
subst 2113 2114 2074 2147 2152
mulS 69 1
law 2154
subst 2109 2110 2074 2153 2155
intro 2156
gen 2157
mp 2077 2106 2158
gen 2159
gen 2160
mp 87 2071 2161
intro 2162
+ 107 17
* 2164 5
= 2165 1
* 1 18
* 5 2164
= 2168 1
+ 1575 64
+ 1426 1476
= 2171 1
+ 70 64
+ 143 1476
+ 143 1
= 2174 2175
spec 66 1 255
spec 65 5 2177
refl 2173
law 2179
subst 2176 64 59 2178 2180
+ 1 1476
= 2171 2182
spec 65 17 2177
refl 2170
law 2185
subst 2183 1575 70 2184 2186
subst 2172 2173 77 2181 2187
* 5 108
+ 1426 59
= 2189 2190
spec 74 1 255
spec 73 17 2192
spec 2191 5 2193
subst 2169 2170 77 2188 2194
* 2164 1
* 1 2164
= 2196 2197
spec 66 18 255
spec 2198 1 2199
subst 2166 2167 77 2195 2200
gen 2201
gen 2202
gen 2203
mp 81 2163 2204
intro 2205
* 17 1201
* 17 171
+ 69 2208
= 2207 2209
imp 72 2210
all 2211
* 5 968
+ 59 2086
= 2213 2214
ind 72
* 17 970
= 2217 1
= 69 1
+ 59 0
+ 69 0
= 2221 2134
refl 2220
law 2223
subst 2222 0 2086 2101 2224
= 1 2221
add0 59
law 2227
subst 2226 2220 59 2228 2224
subst 2219 2220 2214 2225 2229
= 2217 70
refl 2213
law 2232
subst 2231 968 1 974 2233
subst 2218 59 2214 2230 2234
mp 2215 2216 2235
* 107 1215
= 2237 1
* 17 9
s 18
* 107 2240
= 2241 1
+ 68 17
* 107 18
+ 2244 107
= 2245 1
+ 71 17
+ 2107 143
+ 2248 107
= 2249 1
+ 70 17
+ 69 2251
+ 143 107
+ 2107 2253
+ 2107 1
= 2254 2255
* 107 6
= 1 2257
mulS 17 1
law 2259
refl 2208
law 2261
subst 2258 2208 2251 2260 2262
refl 2252
law 2264
subst 2256 2251 2208 2263 2265
+ 2248 1
+ 2107 2175
= 2267 2268
* 122 107
+ 2270 5
+ 2271 1
+ 2270 8
= 2272 2273
all 2274
spec 23 69 255
spec 2275 70 2276
spec 2269 17 2277
subst 2250 2252 2209 2266 2278
= 2245 262
refl 2243
law 2281
subst 2280 68 71 255 2282
subst 2246 2247 2209 2279 2283
mulS 17 8
law 2285
subst 2242 2243 2209 2284 2286
= 2237 1583
addS 5 1
law 2289
refl 2207
law 2291
subst 2288 1201 9 2290 2292
subst 2238 2239 2209 2287 2293
intro 2294
gen 2295
mp 2212 2236 2296
gen 2297
gen 2298
mp 75 2206 2299
intro 2300
* 171 5
= 2073 2302
imp 65 2303
all 2304
= 2079 48
ind 65
= 2086 1
* 0 5
= 1 2309
spec 49 1 255
refl 48
law 2312
subst 2310 48 0 2311 2313
subst 2308 0 48 2314 2091
mp 2306 2307 2315
= 2123 1
= 2120 1
+ 64 5
* 6 17
= 1 2320
spec 62 1 255
spec 61 5 2322
refl 2302
law 2324
subst 2321 2302 2319 2323 2325
= 2120 42
refl 2118
law 2328
subst 2327 59 64 255 2329
subst 2318 2319 2302 2326 2330
subst 2317 2118 2302 2331 2126
intro 2332
gen 2333
mp 2305 2316 2334
gen 2335
mp 67 2301 2336
intro 2337
* 6 171
+ 2073 171
= 2339 2340
imp 61 2341
all 2342
* 171 0
+ 2079 0
= 2344 2345
ind 61
* 6 0
= 2348 1
+ 2086 0
= 1 2350
add0 2079
law 2352
refl 2345
law 2354
subst 2351 2345 2079 2353 2355
subst 2085 2079 2345 2356 2094
mul0 171
law 2358
subst 2349 0 2345 2357 2359
mp 2346 2347 2360
* 154 6
= 2362 1
+ 58 6
* 154 5
+ 2365 154
= 2366 1
+ 60 6
+ 69 5
+ 2369 154
= 2370 1
+ 60 5
s 2372
+ 2369 17
s 2374
= 2375 1
+ 2118 1
s 2377
+ 2120 5
s 2379
= 2380 1
+ 2118 171
+ 2120 6
= 2383 1203
refl 2382
law 2385
subst 2384 2118 2073 2129 2386
= 1 2383
addS 2118 1
law 2389
subst 2388 2382 2378 2390 2386
subst 2381 2382 2340 2387 2391
= 2375 171
+ 2369 1
+ 2134 5
= 2394 2395
+ 2107 5
+ 2397 1
+ 2255 5
= 2398 2399
all 2400
spec 29 59 255
spec 2401 1 2402
spec 2396 5 2403
refl 2373
law 2405
subst 2393 2372 2377 2404 2406
subst 2376 2378 2340 2392 2407
addS 60 5
law 2409
subst 2371 2373 2340 2408 2410
= 2366 1207
refl 2364
law 2413
subst 2412 58 60 255 2414
subst 2367 2368 2340 2411 2415
mulS 6 1
law 2417
subst 2363 2364 2340 2416 2418
intro 2419
gen 2420
mp 2343 2361 2421
gen 2422
mp 63 2338 2423
intro 2424
* 51 171
= 2426 171
imp 56 2427
all 2428
* 51 0
= 2430 0
ind 56
mul0 51
law 2433
mp 2431 2432 2434
* 51 6
= 2436 1
+ 55 51
* 51 5
+ 2439 51
= 2440 1
+ 55 0
s 2442
+ 2439 0
s 2444
= 2445 1
s 55
s 2439
= 2448 171
refl 2447
law 2450
subst 2449 55 1 255 2451
= 2445 171
add0 55
law 2454
refl 2443
law 2456
subst 2453 2442 55 2455 2457
subst 2446 2447 171 2452 2458
addS 55 0
law 2460
subst 2441 2443 171 2459 2461
mulS 51 1
law 2463
subst 2437 2438 171 2462 2464
intro 2465
gen 2466
mp 2429 2435 2467
mp 57 2425 2468
intro 2469
* 5 51
= 2471 1
+ 2079 1
+ 2086 5
= 2474 1
= 2474 13
refl 2473
law 2477
subst 2476 2079 0 2091 2478
subst 2475 2 1 2059 2479
mulS 1 0
law 2481
subst 2472 2473 1 2480 2482
gen 2483
mp 54 2470 2484
intro 2485
* 0 171
= 2487 0
imp 49 2488
all 2489
* 0 0
= 2491 0
ind 49
mul0 0
law 2494
mp 2492 2493 2495
* 0 6
= 2497 1
+ 48 0
+ 2309 0
= 2500 1
add0 48
law 2502
subst 2501 48 0 255 2503
mulS 0 1
law 2505
subst 2498 2499 0 2504 2506
intro 2507
gen 2508
mp 2490 2496 2509
mp 50 2486 2510
intro 2511
= 108 25
imp 2513 258
= 123 8
= 122 5
imp 2515 2516
all 2517
spec 40 17 255
spec 2518 5 2519
spec 2514 1 2520
= 130 1
= 1319 1
spec 14 5 963
subst 2523 13 8 2524 255
subst 2522 42 8 2525 1362
mp 36 2521 2526
intro 2527
gen 2528
gen 2529
gen 2530
mp 47 2512 2531
intro 2532
+ 17 171
= 2534 1201
imp 2535 37
imp 38 2536
all 2537
= 970 968
imp 2539 99
ind 38
subst 2049 968 1 974 255
subst 289 970 1 2542 1224
intro 2543
mp 2540 2541 2544
= 1314 9
inj 25 8
law 2547
+ 107 6
= 2549 1
subst 2550 1201 9 2290 255
= 1 2549
addS 17 1
law 2553
refl 2534
law 2555
subst 2552 2534 1314 2554 2556
subst 1317 2534 9 2551 2557
mp 2546 2548 2558
mp 36 255 2559
intro 2560
intro 2561
gen 2562
mp 2538 2545 2563
gen 2564
gen 2565
mp 41 2533 2566
intro 2567
+ 107 18
= 2569 1
+ 2164 5
= 2571 1
+ 1857 1
+ 17 107
+ 2574 1
+ 17 108
= 2575 2576
spec 1835 17 1836
spec 2577 1 2578
= 2571 13
spec 1330 5 1331
refl 19
law 2582
subst 2580 18 1857 2581 2583
subst 2572 2573 31 2579 2584
= 1 2571
+ 2164 1
+ 107 25
= 2587 2588
= 1973 1878
all 2590
spec 23 17 255
spec 2591 5 2592
spec 2589 1 2593
subst 2586 19 20 2594 2583
subst 2570 19 31 2585 2595
gen 2596
gen 2597
gen 2598
mp 35 2568 2599
intro 2600
+ 17 13
+ 130 17
= 1 2603
spec 2591 1 2592
spec 1834 5 2605
refl 26
law 2607
subst 2604 26 2602 2606 2608
= 2569 108
refl 20
law 2611
subst 2610 8 13 1235 2612
subst 2570 2602 26 2609 2613
subst 2572 20 26 2614 2594
gen 2615
gen 2616
gen 2617
mp 30 2601 2618
intro 2619
+ 18 171
+ 17 1201
= 2621 2622
imp 21 2623
all 2624
+ 8 0
+ 5 968
= 2626 2627
ind 21
+ 18 0
= 2630 1
= 18 25
= 1 970
refl 968
law 2634
subst 2633 968 1 974 2635
refl 8
law 2637
subst 2632 1 968 2636 2638
add0 8
law 2640
subst 2631 8 2627 2639 2641
mp 2628 2629 2642
+ 2164 6
= 2644 1
s 19
s 2571
= 2647 1
s 20
s 2569
= 2650 1
+ 17 9
+ 107 2240
= 2653 108
= 1 1215
subst 2655 1201 9 2290 1283
refl 2652
law 2657
subst 2654 9 1201 2656 2658
= 1 2653
addS 17 8
law 2661
subst 2660 2652 2649 2662 2658
subst 2651 2652 2622 2659 2663
= 2647 171
refl 2646
law 2666
subst 2665 19 20 255 2667
subst 2648 2649 2622 2664 2668
addS 18 1
law 2670
subst 2645 2646 2622 2669 2671
intro 2672
gen 2673
mp 2625 2643 2674
gen 2675
gen 2676
mp 24 2620 2677
intro 2678
+ 171 5
= 1201 2680
imp 14 2681
all 2682
= 968 2
ind 14
+ 0 5
= 1 2686
refl 2
law 2688
subst 2687 2 1 2059 2689
subst 2047 1 2 2690 974
mp 2684 2685 2691
= 2240 1
s 13
+ 6 17
= 1 2695
spec 11 1 255
spec 10 5 2697
refl 2680
law 2699
subst 2696 2680 2694 2698 2700
= 2240 171
refl 9
law 2703
subst 2702 8 13 255 2704
subst 2693 2694 2680 2701 2705
subst 1216 9 2680 2706 2290
intro 2707
gen 2708
mp 2683 2692 2709
gen 2710
mp 16 2679 2711
intro 2712
+ 6 171
s 1201
= 2714 2715
imp 10 2716
all 2717
+ 171 0
= 2719 969
ind 10
+ 6 0
= 2722 1
subst 1165 1 968 2636 1190
add0 171
law 2725
subst 2723 171 969 2724 2726
mp 2720 2721 2727
+ 154 6
= 2729 1
s 7
s 1217
= 2732 1
s 9
s 2240
= 2735 171
refl 2734
law 2737
subst 2736 9 1201 2656 2738
= 2732 171
refl 2731
law 2741
subst 2740 7 9 255 2742
subst 2733 2734 2715 2739 2743
addS 6 1
law 2745
subst 2730 2731 2715 2744 2746
intro 2747
gen 2748
mp 2718 2728 2749
gen 2750
mp 12 2713 2751
intro 2752
+ 0 171
= 2754 171
imp 3 2755
all 2756
+ 0 0
= 2758 0
ind 3
add0 0
law 2761
mp 2759 2760 2762
+ 0 6
= 2764 1
s 2
s 2686
= 2767 171
refl 2766
law 2769
subst 2768 2 1 255 2770
addS 0 1
law 2772
subst 2765 2766 171 2771 2773
intro 2774
gen 2775
mp 2757 2763 2776
mp 4 2753 2777"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n1)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n1) * n4) + n2) = n0) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n1)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n1) * n4) + n3) = n0) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n1))) ∧ (∃ n4 : Nat, ((((Nat.succ n1) * n4) + n2) = n0))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n1))) ∧ (∃ n4 : Nat, ((((Nat.succ n1) * n4) + n3) = n0))) → (n2 = n3))))))) :=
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
