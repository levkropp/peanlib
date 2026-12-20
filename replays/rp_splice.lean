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
v n3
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
v n4
= 20 21
imp 22 6
all 23
imp 24 6
imp 19 25
imp 14 26
all 27
v n2
s 29
+ 30 2
s 4
* 32 21
s 33
= 31 34
imp 35 6
all 36
imp 37 6
* 2 34
+ 39 29
= 10 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
v n5
= 31 48
imp 49 6
all 50
imp 51 6
s 10
+ 53 2
v n6
* 30 55
s 56
= 54 57
imp 58 6
all 59
imp 60 6
v n7
* 2 57
+ 63 10
= 62 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 61 69
imp 70 6
= 4 64
imp 72 6
all 73
imp 74 6
imp 75 6
imp 61 76
imp 77 6
imp 71 78
imp 52 79
all 80
all 81
imp 82 6
imp 47 83
imp 84 6
imp 85 6
all 86
imp 87 6
imp 19 88
imp 28 89
imp 9 90
all 91
all 92
all 93
all 94"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
+ 112 5
+ 146 1
= 147 18
imp 148 89
all 149
imp 150 89
imp 151 117
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 89
all 159
imp 160 89
imp 108 161
all 162
all 163
= 7 5
imp 165 89
all 166
imp 167 89
imp 168 89
all 169
= 157 5
imp 171 89
all 172
imp 173 89
imp 104 89
imp 174 175
all 176
all 177
= 1 0
imp 179 89
s 1
= 5 181
imp 182 89
all 183
imp 184 89
imp 180 185
all 186
imp 175 174
imp 108 188
all 189
all 190
+ 51 1
= 192 6
imp 193 89
all 194
imp 195 89
all 196
= 192 5
imp 198 89
all 199
imp 200 89
imp 201 185
all 202
* 5 5
* 5 204
s 205
= 58 206
imp 207 89
all 208
imp 209 89
imp 201 210
all 211
= 192 17
imp 213 89
all 214
imp 215 89
= 192 69
imp 217 89
all 218
imp 219 89
imp 201 220
imp 216 221
all 222
all 223
* 112 17
* 225 59
* 135 70
= 226 227
all 228
all 229
all 230
all 231
= 192 127
imp 233 89
all 234
imp 235 89
= 8 127
imp 237 89
all 238
imp 239 89
v n5
= 59 241
imp 242 89
all 243
imp 244 89
imp 240 245
imp 201 246
all 247
= 25 112
imp 249 89
all 250
imp 251 89
= 7 17
imp 253 89
all 254
imp 255 89
* 156 241
s 257
* 258 5
s 112
* 260 241
s 261
* 262 1
s 263
= 259 264
imp 265 89
all 266
imp 267 89
imp 268 89
all 269
imp 270 89
imp 256 271
imp 252 272
imp 248 273
imp 236 274
all 275
all 276
all 277
all 278
s 70
* 5 280
+ 281 1
* 17 282
s 283
s 69
* 285 280
= 284 286
all 287
all 288
all 289
* 112 1
= 291 17
imp 292 89
all 293
imp 294 89
= 291 69
imp 296 89
all 297
imp 298 89
imp 295 299
all 300
all 301
all 302
imp 161 108
all 304
all 305
= 8 17
imp 307 89
all 308
imp 309 89
= 59 112
imp 311 89
all 312
imp 313 89
imp 310 314
imp 201 315
all 316
= 7 112
imp 318 89
all 319
imp 320 89
* 6 127
s 322
* 323 1
* 260 127
s 325
* 326 17
s 327
= 324 328
imp 329 89
all 330
imp 331 89
imp 321 332
all 333
imp 334 89
all 335
imp 336 89
imp 317 337
imp 216 338
all 339
all 340
* 260 1
s 342
+ 225 5
* 343 344
+ 17 345
* 1 344
+ 347 17
* 348 260
+ 349 5
= 346 350
all 351
all 352
all 353
all 354
= 157 326
imp 356 89
all 357
imp 358 89
* 1 326
+ 360 17
= 241 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
* 326 1
= 369 5
imp 370 89
all 371
imp 372 89
+ 241 5
= 374 361
imp 375 89
all 376
imp 377 89
imp 378 89
imp 359 379
imp 380 89
imp 373 381
imp 368 382
all 383
all 384
all 385
all 386
all 387
= 7 127
imp 389 89
all 390
imp 391 89
* 6 241
s 393
* 394 1
s 127
* 396 241
s 397
* 398 17
s 399
= 395 400
imp 401 89
all 402
imp 403 89
imp 392 404
all 405
imp 406 89
all 407
= 8 112
imp 409 89
all 410
imp 411 89
= 59 127
imp 413 89
all 414
imp 415 89
imp 412 416
imp 201 417
all 418
= 192 112
imp 420 89
all 421
imp 422 89
imp 310 245
imp 201 424
all 425
v n6
* 6 427
s 428
* 429 1
* 260 427
s 431
* 432 17
s 433
= 430 434
imp 435 89
all 436
imp 437 89
imp 321 438
all 439
imp 440 89
all 441
imp 442 89
imp 426 443
imp 236 444
hyp
spec 340 17 446
spec 445 5 447
mp 423 448 446
mp 419 449 446
+ 260 1
= 451 398
imp 452 89
all 453
imp 454 89
* 1 398
+ 456 112
= 5 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 455 462
imp 463 89
= 157 427
imp 465 89
all 466
imp 467 89
v n7
* 156 469
s 470
= 7 471
imp 472 89
all 473
imp 474 89
v n8
* 1 471
+ 477 5
= 476 478
imp 479 89
all 480
imp 481 89
imp 482 89
imp 475 483
imp 484 89
= 112 478
imp 486 89
all 487
imp 488 89
imp 489 89
imp 475 490
imp 491 89
imp 485 492
imp 468 493
all 494
all 495
imp 496 89
imp 464 497
imp 498 89
imp 499 89
all 500
imp 501 89
* 326 5
s 503
* 325 241
+ 505 17
* 504 506
+ 241 507
= 508 361
imp 509 89
all 510
imp 511 89
imp 512 89
imp 359 513
imp 514 89
= 157 241
imp 516 89
all 517
imp 518 89
* 156 427
s 520
= 7 521
imp 522 89
all 523
imp 524 89
* 1 521
+ 526 5
= 469 527
imp 528 89
all 529
imp 530 89
imp 531 89
imp 525 532
imp 533 89
s 241
* 535 427
s 536
* 537 112
s 538
* 536 469
+ 540 127
* 539 541
+ 469 542
= 543 527
imp 544 89
all 545
imp 546 89
imp 547 89
imp 525 548
imp 549 89
imp 534 550
imp 519 551
all 552
all 553
imp 554 89
imp 515 555
imp 556 89
* 156 112
s 558
* 559 1
s 560
* 558 127
+ 562 5
* 561 563
+ 127 564
spec 500 565 446
= 25 325
imp 567 89
all 568
imp 569 89
= 451 6
imp 571 89
all 572
imp 573 89
imp 121 574
spec 163 5 446
spec 575 558 576
= 128 325
imp 578 89
all 579
imp 580 89
= 25 127
imp 582 89
all 583
imp 584 89
= 113 241
imp 586 89
all 587
imp 588 89
+ 241 1
= 590 5
imp 591 89
all 592
imp 593 89
imp 594 121
imp 589 595
= 128 17
imp 597 89
all 598
imp 599 89
= 128 5
imp 601 89
all 602
imp 603 89
imp 108 604
imp 600 605
all 606
spec 125 5 446
spec 607 112 608
spec 596 558 609
mp 585 610 446
* 51 127
+ 612 1
= 613 325
imp 614 89
all 615
imp 616 89
= 128 612
imp 618 89
all 619
imp 620 89
* 51 241
= 590 622
imp 623 89
all 624
imp 625 89
+ 622 1
= 627 5
imp 628 89
all 629
imp 630 89
imp 631 594
imp 626 632
+ 427 1
= 634 17
imp 635 89
all 636
imp 637 89
= 634 5
imp 639 89
all 640
imp 641 89
imp 108 642
imp 638 643
all 644
* 51 112
spec 125 112 446
spec 645 646 647
spec 633 558 648
= 112 646
= 127 1
imp 651 594
spec 110 112 446
spec 652 646 653
= 1 612
spec 56 112 446
refl 646
law 657
subst 655 646 112 656 658
mp 650 654 659
mp 621 649 660
= 128 127
imp 662 89
all 663
imp 664 89
= 192 260
imp 666 89
all 667
imp 668 89
= 192 396
imp 670 89
all 671
imp 672 89
* 396 5
= 627 674
imp 675 89
all 676
imp 677 89
imp 594 678
imp 673 679
= 192 535
imp 681 89
all 682
imp 683 89
* 51 17
+ 685 1
* 535 5
= 686 687
imp 688 89
all 689
imp 690 89
imp 108 691
imp 684 692
all 693
= 686 135
imp 695 89
all 696
imp 697 89
imp 108 698
imp 423 699
all 700
all 701
spec 144 51 446
spec 702 156 703
spec 694 112 704
spec 680 112 705
spec 196 17 446
mp 669 706 707
spec 92 112 446
mp 665 708 709
mp 617 661 710
mp 581 611 711
mp 570 577 712
mp 359 446 713
* 1 563
+ 715 127
* 716 559
+ 717 5
= 565 718
spec 510 716 446
s 369
* 721 506
+ 241 722
* 1 506
+ 724 241
* 725 326
+ 726 17
= 723 727
* 398 1
s 729
* 397 427
+ 731 5
* 730 732
+ 427 733
* 1 732
+ 735 427
* 736 398
+ 737 5
= 734 738
all 739
* 537 1
s 741
* 536 17
+ 743 5
* 742 744
+ 17 745
* 1 744
+ 747 17
* 748 537
+ 749 5
= 746 750
all 751
all 752
spec 354 558 446
spec 753 127 754
spec 740 5 755
spec 728 1 756
mp 719 720 757
intro 758
mp 512 714 759
intro 760
mp 515 446 761
* 521 1
= 763 542
imp 764 89
all 765
imp 766 89
* 260 469
s 768
= 157 769
imp 770 89
all 771
imp 772 89
* 1 769
+ 774 17
= 476 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 773 780
imp 781 89
* 769 1
= 783 5
imp 784 89
all 785
imp 786 89
+ 476 5
= 788 775
imp 789 89
all 790
imp 791 89
imp 792 89
imp 773 793
imp 794 89
imp 787 795
imp 782 796
+ 731 112
* 400 798
* 396 476
s 800
= 157 801
imp 802 89
all 803
imp 804 89
v n9
* 1 801
+ 807 17
= 806 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 805 813
imp 814 89
* 801 1
= 816 5
imp 817 89
all 818
imp 819 89
+ 806 5
= 821 808
imp 822 89
all 823
imp 824 89
imp 825 89
imp 805 826
imp 827 89
imp 820 828
imp 815 829
all 830
* 260 806
s 832
= 157 833
imp 834 89
all 835
imp 836 89
v n10
* 1 833
+ 839 17
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
* 833 1
= 848 5
imp 849 89
all 850
imp 851 89
+ 838 5
= 853 840
imp 854 89
all 855
imp 856 89
imp 857 89
imp 837 858
imp 859 89
imp 852 860
imp 847 861
all 862
all 863
v n11
= 865 361
imp 866 89
all 867
imp 868 89
imp 869 89
imp 359 870
imp 871 89
+ 865 5
= 873 361
imp 874 89
all 875
imp 876 89
imp 877 89
imp 359 878
imp 879 89
imp 373 880
imp 872 881
all 882
all 883
all 884
spec 387 427 446
spec 885 241 886
spec 864 5 887
spec 831 1 888
spec 797 799 889
mp 534 890 446
= 763 539
imp 892 89
all 893
imp 894 89
s 427
* 896 469
s 897
* 898 127
s 899
= 783 900
imp 901 89
all 902
imp 903 89
* 900 5
= 783 905
imp 906 89
all 907
imp 908 89
imp 904 909
= 816 17
imp 911 89
all 912
imp 913 89
= 816 69
imp 915 89
all 916
imp 917 89
imp 914 918
all 919
spec 302 394 446
spec 920 400 921
spec 910 798 922
= 7 427
imp 924 89
all 925
imp 926 89
* 6 469
s 928
* 929 1
= 930 900
imp 931 89
all 932
imp 933 89
imp 927 934
spec 935 5 446
mp 519 936 446
mp 895 923 937
mp 767 891 938
intro 939
intro 940
gen 941
gen 942
mp 554 762 943
intro 944
mp 557 566 945
intro 946
mp 502 446 947
intro 948
gen 949
mp 408 450 950
intro 951
dne 952
intro 953
intro 954
intro 955
gen 956
gen 957
gen 958
gen 959
intro 960
mp 359 446 446
intro 962
intro 963
mp 367 446 964
intro 965
dne 966
mp 359 446 967
mp 365 446 446
intro 969
intro 970
mp 367 446 971
intro 972
dne 973
+ 427 17
= 975 457
imp 976 89
all 977
imp 978 89
= 729 17
imp 980 89
all 981
+ 469 112
* 1 537
+ 984 127
= 983 985
imp 986 89
all 987
imp 988 89
* 8 398
+ 990 112
= 975 991
spec 987 8 446
+ 1 112
* 18 537
+ 995 127
= 994 996
* 5 398
+ 998 112
= 1 469
refl 427
law 1001
subst 1000 427 999 446 1002
* 17 537
+ 1004 127
+ 1005 1
= 1006 996
= 1 112
* 537 5
= 1 1009
refl 729
law 1011
subst 1010 729 17 446 1012
refl 17
law 1014
subst 1008 17 729 1013 1015
+ 1005 1009
= 1017 1
* 127 241
* 1 1019
* 1 241
* 5 1019
* 5 241
+ 1023 112
+ 1022 1024
+ 5 1025
+ 1021 1026
+ 1020 1027
+ 1 1028
= 1 996
= 996 1
+ 1022 1023
+ 5 1032
+ 1021 1033
+ 1020 1034
+ 1 1035
+ 1036 112
* 241 427
* 5 1038
* 5 427
* 17 1038
* 17 427
+ 1041 1042
+ 17 1043
+ 1040 1044
+ 1039 1045
+ 5 1046
+ 1047 127
= 1048 1
+ 1035 112
+ 1 1050
+ 1046 127
+ 5 1052
= 1053 8
= 1052 1
+ 1034 112
+ 1020 1056
+ 1045 127
+ 1039 1058
+ 1039 1
= 1059 1060
= 1058 1
+ 1033 112
+ 1021 1063
+ 1044 127
+ 1040 1065
+ 1040 1
= 1066 1067
= 1065 1
+ 1032 112
+ 5 1070
+ 1043 127
+ 17 1072
= 1073 25
+ 1043 1
+ 1042 1
+ 1041 1076
= 1075 1077
* 427 469
* 112 1079
+ 1080 5
+ 1081 1
+ 1080 8
= 1082 1083
all 1084
spec 23 1022 446
spec 1085 1023 1086
spec 1078 112 1087
refl 1071
law 1089
subst 1074 1070 1025 1088 1090
+ 1044 1
+ 17 1075
= 1092 1093
+ 112 8
= 147 1095
all 1096
spec 23 5 446
spec 1097 1032 1098
spec 1094 112 1099
subst 1069 1071 1026 1091 1100
refl 1064
law 1102
subst 1068 1063 1026 1101 1103
+ 1045 1
+ 1040 1092
= 1105 1106
* 17 469
+ 1108 5
+ 1109 1
+ 1108 8
= 1110 1111
all 1112
spec 23 1021 446
spec 1113 1033 1114
spec 1107 112 1115
subst 1062 1064 1027 1104 1116
refl 1057
law 1118
subst 1061 1056 1027 1117 1119
+ 1046 1
+ 1039 1105
= 1121 1122
* 17 1079
+ 1124 5
+ 1125 1
+ 1124 8
= 1126 1127
all 1128
spec 23 1020 446
spec 1129 1034 1130
spec 1123 112 1131
subst 1055 1057 1028 1120 1132
refl 1051
law 1134
subst 1054 1050 1028 1133 1135
+ 1047 1
+ 5 1121
= 1137 1138
spec 23 1 446
spec 22 1035 1140
spec 1139 112 1141
subst 1049 1051 1029 1136 1142
+ 1 127
= 996 1144
= 995 1
+ 1019 241
+ 51 1147
* 13 1148
+ 5 17
+ 1038 427
+ 51 1151
* 1150 1152
= 1153 1
+ 1020 1021
+ 1 1155
+ 1156 1033
+ 1039 1040
+ 5 1158
+ 1159 1044
= 1160 1
+ 1155 1033
+ 1 1162
+ 1158 1044
+ 5 1164
= 1165 8
+ 1158 1
+ 1039 1067
= 1167 1168
spec 1129 1021 1130
spec 1169 1033 1170
refl 1163
law 1172
subst 1166 1162 1035 1171 1173
+ 1159 1
+ 5 1167
= 1175 1176
spec 22 1155 1140
spec 1177 1033 1178
subst 1161 1163 1036 1174 1179
* 1 1148
* 5 1148
+ 1181 1182
* 5 1152
* 17 1152
+ 1184 1185
= 1186 1
+ 1156 1182
+ 1159 1185
= 1189 1175
= 1185 1
* 5 51
* 5 1147
+ 1192 1193
* 17 51
* 17 1151
+ 1195 1196
= 1197 1
+ 5 1193
+ 17 1196
= 1200 25
+ 1038 1
* 17 1202
+ 1041 70
= 1203 1204
* 112 8
+ 135 291
= 1206 1207
all 1208
spec 74 5 446
spec 1209 1019 1210
spec 1205 241 1211
refl 1199
law 1213
subst 1201 1193 1032 1212 1214
+ 1 1196
= 1197 1216
spec 53 5 446
refl 1194
law 1219
subst 1217 1192 5 1218 1220
subst 1198 1199 1033 1215 1221
* 17 192
+ 1195 70
= 1223 1224
spec 1209 51 1210
spec 1225 1147 1226
subst 1191 1194 1033 1222 1227
refl 1188
law 1229
subst 1190 1182 1033 1228 1230
+ 1 1185
= 1186 1232
= 1184 1
* 1 1147
+ 52 1235
* 5 1151
+ 1192 1237
= 1238 1
+ 1 1235
+ 5 1237
= 1241 8
* 5 1202
+ 1039 59
= 1243 1244
spec 74 1 446
spec 73 1019 1246
spec 1245 241 1247
refl 1240
law 1249
subst 1242 1235 1155 1248 1250
+ 1 1237
= 1238 1252
spec 53 1 446
refl 1236
law 1255
subst 1253 52 1 1254 1256
subst 1239 1240 1156 1251 1257
* 5 192
+ 1192 59
= 1259 1260
spec 73 51 1246
spec 1261 1147 1262
subst 1234 1236 1156 1258 1263
refl 1183
law 1265
subst 1233 1181 1156 1264 1266
subst 1187 1188 1157 1231 1267
* 1150 1
+ 59 70
= 1269 1270
spec 80 1 446
spec 79 5 1272
spec 1271 1148 1273
subst 1154 1183 1157 1268 1274
subst 1154 1157 1036 1180 1275
* 13 398
* 1150 537
= 1278 1269
= 537 1
+ 1147 51
+ 1151 51
= 1282 1
+ 51 241
+ 1019 1284
+ 1038 192
+ 51 1202
= 1286 1287
+ 1079 8
+ 1079 1
+ 5 1290
= 1289 1291
all 1292
spec 34 1019 446
spec 1293 51 1294
spec 1288 241 1295
+ 241 51
+ 1019 1297
+ 427 51
+ 1038 1299
= 1300 1202
+ 1 427
= 634 1302
spec 15 241 446
spec 1303 51 1304
refl 1298
law 1306
subst 1301 1297 1284 1305 1307
+ 1151 1
+ 1038 634
= 1309 1310
+ 1079 5
+ 1312 1
= 1313 1289
all 1314
spec 23 1019 446
spec 1315 241 1316
spec 1311 51 1317
subst 1283 1298 1285 1308 1318
subst 1283 1285 1148 1296 1319
s 1147
= 1 1282
+ 1147 0
s 1323
+ 1151 0
s 1325
= 1326 181
add0 1147
law 1328
refl 1324
law 1330
subst 1327 1323 1147 1329 1331
addS 1147 0
law 1333
subst 1283 1324 1321 1332 1334
refl 1281
law 1336
subst 1322 1281 1321 1335 1337
= 537 181
= 536 1
+ 51 127
* 1341 241
* 1284 427
= 1343 1
+ 241 1019
spec 1303 1019 1304
+ 622 1019
* 51 427
+ 1348 1038
+ 1 1038
= 1349 1350
spec 56 241 446
refl 1347
law 1353
subst 1351 622 241 1352 1354
* 1284 1
* 241 1
+ 55 1357
= 1356 1358
+ 51 5
* 1360 1
+ 55 59
= 1361 1362
all 1363
spec 80 51 446
spec 1364 127 1365
spec 1359 241 1366
subst 1344 1347 1345 1355 1367
subst 1344 1345 1147 1346 1368
* 1 427
= 536 1370
= 535 1
+ 127 51
+ 1 241
= 590 1374
spec 15 127 446
spec 1375 51 1376
= 1 1297
= 1297 1
+ 127 0
s 1380
+ 241 0
s 1382
= 1383 181
add0 127
law 1385
refl 1381
law 1387
subst 1384 1380 127 1386 1388
addS 127 0
law 1390
subst 1379 1381 396 1389 1391
refl 1373
law 1393
subst 1378 1373 396 1392 1394
subst 1372 1373 1341 1377 1395
refl 397
law 1397
subst 1371 396 1341 1396 1398
subst 1340 1342 1147 1369 1399
refl 398
law 1401
subst 1339 397 1147 1400 1402
subst 1280 1321 1281 1338 1403
subst 1280 1281 1148 1320 1404
refl 1277
law 1406
subst 1279 398 1148 1405 1407
= 995 984
= 25 42
spec 15 5 446
spec 1410 1 1411
refl 990
law 1413
subst 1409 8 13 1412 1414
subst 1146 1277 1149 1408 1415
subst 1146 1149 1036 1276 1416
refl 991
law 1418
subst 1145 990 1036 1417 1419
subst 1031 1037 1029 1143 1420
subst 1030 991 1029 1421 1419
+ 1026 1156
+ 1042 127
+ 1041 1424
+ 17 1425
+ 1426 1159
= 1427 1
+ 1021 1025
+ 1020 1429
+ 1 1430
+ 5 1431
+ 1040 1425
+ 1039 1433
+ 5 1434
+ 17 1435
= 1436 1
+ 5 1430
+ 1 1438
+ 17 1434
+ 5 1440
= 1441 8
= 1440 1
+ 5 1429
+ 1020 1444
+ 17 1433
+ 1039 1446
= 1447 1060
+ 17 1067
+ 1040 25
= 1449 1450
+ 5 113
= 1095 1452
all 1453
spec 34 5 446
spec 1454 1021 1455
spec 1451 1025 1456
refl 1445
law 1458
subst 1448 1444 1027 1457 1459
+ 17 1060
+ 1039 25
= 1461 1462
spec 1454 1020 1455
spec 1463 1429 1464
subst 1443 1445 1028 1460 1465
refl 1439
law 1467
subst 1442 1438 1028 1466 1468
spec 1454 1 1455
spec 32 1430 1470
subst 1437 1439 1029 1469 1471
+ 1025 1156
+ 5 1473
+ 1425 1159
+ 17 1475
= 1476 25
= 1475 1
+ 1021 1024
+ 1020 1479
+ 1 1480
+ 1022 1481
+ 1040 1424
+ 1039 1483
+ 5 1484
+ 1041 1485
= 1486 1
+ 1022 1480
+ 1 1488
+ 1041 1484
+ 5 1490
= 1491 8
= 1490 1
+ 1022 1479
+ 1020 1494
+ 1041 1483
+ 1039 1496
= 1497 1060
+ 1041 1067
+ 1041 1
+ 1040 1500
= 1499 1501
+ 1080 1
+ 5 1503
= 1083 1504
all 1505
spec 34 1022 446
spec 1506 1021 1507
spec 1502 1024 1508
refl 1495
law 1510
subst 1498 1494 1429 1509 1511
+ 1041 1060
+ 1039 1500
= 1513 1514
spec 1506 1020 1507
spec 1515 1479 1516
subst 1493 1495 1430 1512 1517
refl 1489
law 1519
subst 1492 1488 1430 1518 1520
+ 1041 8
+ 5 1500
= 1522 1523
spec 1506 1 1507
spec 1524 1480 1525
subst 1487 1489 1431 1521 1526
+ 1024 1156
+ 1022 1528
+ 1424 1159
+ 1041 1530
= 1531 1500
= 1530 1
+ 1021 112
+ 1020 1534
+ 1 1535
+ 1023 1536
+ 1040 127
+ 1039 1538
+ 5 1539
+ 1042 1540
= 1541 1
+ 1023 1535
+ 1 1543
+ 1042 1539
+ 5 1545
= 1546 8
= 1545 1
+ 1023 1534
+ 1020 1549
+ 1042 1538
+ 1039 1551
= 1552 1060
+ 1042 1067
+ 1040 1076
= 1554 1555
* 112 469
+ 1557 8
+ 1557 1
+ 5 1559
= 1558 1560
all 1561
spec 34 1023 446
spec 1562 1021 1563
spec 1556 112 1564
refl 1550
law 1566
subst 1553 1549 1479 1565 1567
+ 1042 1060
+ 1039 1076
= 1569 1570
spec 1562 1020 1563
spec 1571 1534 1572
subst 1548 1550 1480 1568 1573
refl 1544
law 1575
subst 1547 1543 1480 1574 1576
+ 1042 8
+ 5 1076
= 1578 1579
spec 1562 1 1563
spec 1580 1535 1581
subst 1542 1544 1481 1577 1582
+ 112 1156
+ 1023 1584
+ 127 1159
+ 1042 1586
= 1587 1076
= 1586 1
+ 112 1155
+ 1 1590
+ 127 1158
+ 5 1592
= 1593 8
= 1592 1
+ 112 1021
+ 1020 1596
+ 127 1040
+ 1039 1598
= 1599 1060
= 128 1144
spec 15 112 446
spec 1601 1021 1602
refl 1597
law 1604
subst 1600 1596 1534 1603 1605
+ 127 1060
+ 1039 128
= 1607 1608
+ 241 8
+ 5 590
= 1610 1611
all 1612
spec 34 112 446
spec 1613 1020 1614
spec 1609 1021 1615
subst 1595 1597 1535 1606 1616
refl 1591
law 1618
subst 1594 1590 1535 1617 1619
+ 127 8
+ 5 128
= 1621 1622
spec 1613 1 1614
spec 1623 1155 1624
subst 1589 1591 1536 1620 1625
refl 1585
law 1627
subst 1588 1584 1536 1626 1628
+ 1424 1
+ 1042 128
= 1630 1631
+ 1557 5
+ 1633 1
= 1634 1558
all 1635
spec 23 1023 446
spec 1636 112 1637
spec 1632 1156 1638
subst 1533 1585 1537 1629 1639
subst 1533 1537 1481 1583 1640
refl 1529
law 1642
subst 1532 1528 1481 1641 1643
+ 1425 1
+ 1041 1630
= 1645 1646
spec 1085 1024 1086
spec 1647 1156 1648
subst 1478 1529 1482 1644 1649
subst 1478 1482 1431 1527 1650
refl 1474
law 1652
subst 1477 1473 1431 1651 1653
+ 1426 1
+ 17 1645
= 1655 1656
spec 1097 1025 1098
spec 1657 1156 1658
subst 1428 1474 1432 1654 1659
subst 1428 1432 1029 1472 1660
+ 1026 729
+ 1426 1009
= 1663 1655
= 1009 1
* 1148 1
* 1152 5
= 1667 1
* 1147 1
+ 55 1669
* 51 5
* 1151 5
+ 1671 1672
= 1673 1
+ 1 1669
+ 5 1672
= 1676 8
= 1672 1
* 1019 1
+ 1679 1357
* 1038 5
* 427 5
+ 1681 1682
= 1683 1
+ 1020 1357
+ 1039 1682
= 1686 1060
* 427 1
= 1688 1370
spec 66 241 446
spec 1689 1 1690
refl 1685
law 1692
subst 1687 1357 1021 1691 1693
+ 1 1682
= 1683 1695
= 1681 1
* 127 1021
* 241 1040
= 1699 1
* 1 127
* 1701 241
* 1023 1
* 5 1357
= 1703 1704
spec 86 1 446
spec 85 127 1706
spec 1705 241 1707
* 127 1
* 1709 241
* 241 5
* 1711 427
= 1712 1370
= 1357 1021
spec 66 127 446
spec 1714 1 1715
refl 1710
law 1717
subst 1713 1709 1701 1716 1718
= 1 1712
* 1711 1
* 241 59
= 1721 1722
* 1682 1
* 427 59
= 1724 1725
all 1726
spec 86 127 446
spec 1727 1 1728
spec 1723 241 1729
subst 1720 1710 1698 1730 1718
subst 1700 1710 1702 1719 1731
subst 1700 1702 1020 1708 1732
* 127 1357
* 241 1682
= 1735 1357
refl 1734
law 1737
subst 1736 1357 1021 1691 1738
* 1038 1
* 241 1688
= 1740 1741
spec 1727 241 1728
spec 1742 1 1743
subst 1697 1734 1698 1739 1744
subst 1697 1698 1020 1733 1745
refl 1680
law 1747
subst 1696 1679 1020 1746 1748
subst 1684 1685 1155 1694 1749
* 1151 1
+ 1740 1688
= 1751 1752
* 1312 1
* 1079 1
+ 1755 59
= 1754 1756
all 1757
spec 80 1019 446
spec 1758 241 1759
spec 1753 1 1760
subst 1678 1680 1155 1750 1761
refl 1675
law 1763
subst 1677 1669 1155 1762 1764
+ 1 1672
= 1673 1766
spec 56 1 446
refl 1670
law 1769
subst 1767 55 1 1768 1770
subst 1674 1675 1156 1765 1771
* 1152 1
+ 55 1751
= 1773 1774
spec 1364 1147 1365
spec 1775 1 1776
subst 1668 1670 1156 1772 1777
= 1009 64
subst 1779 398 1148 1405 1012
subst 1665 1666 1156 1778 1780
refl 1662
law 1782
subst 1664 729 1156 1781 1783
+ 1 1009
= 1017 1785
= 1005 1
= 1005 1144
= 1004 1
= 1004 70
refl 998
law 1791
subst 1790 398 1148 1405 1792
subst 1789 1182 1033 1228 1793
refl 999
law 1795
subst 1788 998 1033 1794 1796
subst 1787 1063 1026 1101 1797
+ 999 729
refl 1799
law 1800
subst 1786 999 1026 1798 1801
subst 1018 1662 1423 1784 1802
subst 1018 1423 1029 1661 1803
subst 1018 1029 991 1422 1804
subst 1007 729 17 1016 1805
subst 997 999 427 1003 1806
mp 992 993 1807
intro 1808
mp 989 446 1809
intro 1810
gen 1811
mp 982 446 1812
intro 1813
dne 1814
mp 979 446 1815
intro 1816
gen 1817
mp 364 974 1818
intro 1819
dne 1820
mp 378 968 1821
intro 1822
intro 1823
intro 1824
gen 1825
gen 1826
gen 1827
gen 1828
gen 1829
mp 388 961 1830
intro 1831
s 674
* 127 112
+ 1834 17
* 1833 1835
+ 112 1836
= 1837 1
* 5 112
* 1 1839
* 17 112
* 1 1841
* 112 112
* 17 1843
* 1 1844
+ 17 1841
+ 5 1846
+ 1845 1847
+ 1842 1848
+ 1840 1849
+ 64 1850
* 5 1835
+ 1852 112
* 1853 396
+ 1854 17
= 1 1855
= 1855 1
+ 1845 1846
+ 1842 1858
+ 1840 1859
+ 64 1860
+ 1861 5
* 5 17
* 17 127
* 5 1864
* 112 127
* 5 1866
* 127 127
* 112 1868
* 5 1869
+ 112 1866
+ 1870 1871
+ 1867 1872
+ 1865 1873
+ 1863 1874
+ 1875 17
= 1876 1
+ 1860 5
+ 64 1878
+ 1874 17
+ 1863 1880
+ 1863 1
= 1881 1882
= 1880 1
+ 1859 5
+ 1840 1885
+ 1873 17
+ 1865 1887
+ 1865 1
= 1888 1889
= 1887 1
+ 1858 5
+ 1842 1892
+ 1872 17
+ 1867 1894
+ 1867 1
= 1895 1896
= 1894 1
+ 1846 5
+ 1845 1899
+ 1871 17
+ 1870 1901
+ 1870 1
= 1902 1903
= 1901 1
+ 5 1841
+ 17 1906
+ 112 25
+ 17 113
= 1908 1909
all 1623
spec 34 17 446
spec 1911 5 1912
spec 1910 1841 1913
+ 1841 5
+ 17 1915
+ 1866 17
+ 112 1917
= 1918 113
+ 1866 1
+ 1 1866
= 1920 1921
spec 15 1841 446
spec 1922 5 1923
refl 1916
law 1925
subst 1919 1915 1906 1924 1926
+ 1871 1
+ 112 1920
= 1928 1929
+ 127 5
+ 1931 1
= 1932 1621
all 1933
spec 23 17 446
spec 1934 1841 1935
spec 1930 5 1936
subst 1905 1916 1907 1927 1937
subst 1905 1907 1847 1914 1938
refl 1900
law 1940
subst 1904 1899 1847 1939 1941
+ 1872 1
+ 1870 1928
= 1943 1944
* 241 241
* 127 1946
* 17 1947
+ 1948 5
+ 1949 1
+ 1948 8
= 1950 1951
all 1952
spec 23 1845 446
spec 1953 1846 1954
spec 1945 5 1955
subst 1898 1900 1848 1942 1956
refl 1893
law 1958
subst 1897 1892 1848 1957 1959
+ 1873 1
+ 1867 1943
= 1961 1962
* 17 1019
+ 1964 5
+ 1965 1
+ 1964 8
= 1966 1967
all 1968
spec 23 1842 446
spec 1969 1858 1970
spec 1963 5 1971
subst 1891 1893 1849 1960 1972
refl 1886
law 1974
subst 1890 1885 1849 1973 1975
+ 1874 1
+ 1865 1961
= 1977 1978
* 112 241
* 17 1980
+ 1981 5
+ 1982 1
+ 1981 8
= 1983 1984
all 1985
spec 23 1840 446
spec 1986 1859 1987
spec 1979 5 1988
subst 1884 1886 1850 1976 1989
refl 1879
law 1991
subst 1883 1878 1850 1990 1992
+ 1875 1
+ 1863 1977
= 1994 1995
+ 1915 1
+ 1841 8
= 1997 1998
all 1999
spec 23 64 446
spec 2000 1860 2001
spec 1996 5 2002
subst 1877 1879 1851 1993 2003
= 1855 42
= 1854 1
+ 1842 17
+ 64 2007
+ 51 112
* 2008 2009
+ 1867 112
+ 1863 2011
* 2012 1341
= 2013 1
+ 64 1840
+ 2015 1859
+ 1863 1865
+ 2017 1
+ 1863 1889
= 2018 2019
spec 2000 1840 2001
spec 2020 1859 2021
* 64 2009
* 2007 2009
+ 2023 2024
* 1863 1341
* 2011 1341
+ 2026 2027
= 2028 1
+ 2015 2024
+ 2017 2027
= 2031 2018
= 2027 1
+ 1842 1845
+ 2034 1846
+ 1867 1870
+ 2036 1
+ 1867 1903
= 2037 2038
spec 1969 1845 1970
spec 2039 1846 2040
* 1842 2009
* 17 2009
+ 2042 2043
* 1867 1341
* 112 1341
+ 2045 2046
= 2047 1
+ 2034 2043
+ 2036 2046
= 2050 2037
= 2046 1
+ 1195 1841
* 112 51
+ 2054 1866
= 2055 1921
spec 53 17 446
refl 2053
law 2058
subst 2056 1195 17 2057 2059
* 112 192
+ 2054 291
= 2061 2062
* 127 8
* 127 5
+ 2065 1709
= 2064 2066
all 2067
spec 74 17 446
spec 2068 51 2069
spec 2063 112 2070
subst 2052 2053 1846 2060 2071
refl 2049
law 2073
subst 2051 2043 1846 2072 2074
+ 1 2046
= 2047 2076
= 2045 1
* 1842 51
* 1842 112
+ 2079 2080
* 1867 51
* 1867 127
+ 2082 2083
= 2084 1
+ 1842 2080
+ 1867 2083
= 2087 1896
= 2083 1
* 1841 112
* 1 2090
* 1866 127
* 5 2092
= 2093 59
* 1866 1
* 112 1709
= 2095 2096
* 2065 1
* 127 59
= 2098 2099
all 2100
spec 86 17 446
spec 2101 112 2102
spec 2097 112 2103
refl 2091
law 2105
subst 2094 2090 1844 2104 2106
* 1867 1
* 5 2095
= 2108 2109
spec 85 1841 1706
spec 2110 112 2111
subst 2089 2091 1845 2107 2112
refl 2086
law 2114
subst 2088 2080 1845 2113 2115
+ 1 2083
= 2084 2117
spec 53 1842 446
refl 2081
law 2120
subst 2118 2079 1842 2119 2121
subst 2085 2086 2034 2116 2122
* 1867 192
+ 2082 2108
= 2124 2125
* 1964 8
* 1964 5
* 1964 1
+ 2128 2129
= 2127 2130
all 2131
spec 74 1842 446
spec 2132 51 2133
spec 2126 112 2134
subst 2078 2081 2034 2123 2135
refl 2044
law 2137
subst 2077 2042 2034 2136 2138
subst 2048 2049 2035 2075 2139
* 2011 1
+ 2108 291
= 2141 2142
* 1965 1
+ 2129 59
= 2144 2145
all 2146
spec 80 1842 446
spec 2147 17 2148
spec 2143 2009 2149
subst 2033 2044 2035 2140 2150
subst 2033 2035 1859 2041 2151
refl 2030
law 2153
subst 2032 2024 1859 2152 2154
+ 1 2027
= 2028 2156
= 2026 1
* 64 51
* 64 112
+ 2159 2160
* 1863 51
* 1863 127
+ 2162 2163
= 2164 1
+ 64 2160
+ 1863 2163
= 2167 1882
* 1863 1
* 5 70
= 2169 2170
spec 85 5 1706
spec 2171 112 2172
refl 2166
law 2174
subst 2168 2160 1840 2173 2175
+ 1 2163
= 2164 2177
spec 53 64 446
refl 2161
law 2180
subst 2178 2159 64 2179 2181
subst 2165 2166 2015 2176 2182
* 1863 192
+ 2162 2169
= 2184 2185
* 1841 8
* 1841 5
* 1841 1
+ 2188 2189
= 2187 2190
all 2191
spec 74 64 446
spec 2192 51 2193
spec 2186 112 2194
subst 2158 2161 2015 2183 2195
refl 2025
law 2197
subst 2157 2023 2015 2196 2198
subst 2029 2030 2016 2155 2199
* 2012 1
+ 2169 2141
= 2201 2202
* 1915 1
+ 2189 59
= 2204 2205
all 2206
spec 80 64 446
spec 2207 2007 2208
spec 2203 2009 2209
subst 2014 2025 2016 2200 2210
subst 2014 2016 1861 2022 2211
* 2008 260
* 2012 396
= 2214 2201
= 396 1
+ 112 51
spec 1601 51 1602
= 1 1373
= 1373 1
+ 112 0
s 2221
= 1381 181
add0 112
law 2224
refl 2222
law 2226
subst 2223 2221 112 2225 2227
addS 112 0
law 2229
subst 2220 2222 260 2228 2230
refl 2217
law 2232
subst 2219 2217 260 2231 2233
subst 2216 2217 2009 2218 2234
refl 2213
law 2236
subst 2215 260 2009 2235 2237
* 1 396
= 1854 2239
= 1853 1
+ 64 1842
+ 2242 17
+ 1863 1867
+ 2244 1
+ 1863 1896
= 2245 2246
spec 2000 1842 2001
spec 2247 17 2248
= 1853 994
= 1852 1
* 1 1906
* 5 25
+ 1863 59
= 2253 2254
spec 73 5 1246
spec 2255 1841 2256
= 1852 59
= 1835 1
= 1835 42
= 1709 1701
spec 66 112 446
spec 2261 17 2262
refl 344
law 2264
subst 2260 225 1841 2263 2265
subst 2259 1915 1906 1924 2266
refl 347
law 2268
subst 2258 344 1906 2267 2269
subst 2251 2252 2242 2257 2270
refl 348
law 2272
subst 2250 347 2242 2271 2273
subst 2241 2243 2008 2249 2274
refl 349
law 2276
subst 2240 348 2008 2275 2277
subst 2006 2213 2010 2238 2278
subst 2006 2010 1861 2212 2279
refl 350
law 2281
subst 2005 349 1861 2280 2282
subst 1857 1862 1851 2004 2283
subst 1856 350 1851 2284 2282
+ 1845 1906
+ 1842 2286
+ 1840 2287
+ 64 2288
+ 17 2289
+ 17 1866
+ 1870 2291
+ 1867 2292
+ 1865 2293
+ 1863 2294
+ 112 2295
= 2296 1
+ 17 2288
+ 64 2298
+ 112 2294
+ 1863 2300
= 2301 1882
= 2300 1
+ 17 2287
+ 1840 2304
+ 112 2293
+ 1865 2306
= 2307 1889
= 2306 1
+ 17 2286
+ 1842 2310
+ 112 2292
+ 1867 2312
= 2313 1896
= 2312 1
+ 1845 1907
+ 112 2291
+ 1870 2317
= 2318 1903
refl 2316
law 2320
subst 2319 1907 1847 1914 2321
+ 112 1903
+ 1870 113
= 2323 2324
spec 1911 1845 1912
spec 2325 1906 2326
subst 2315 2316 1848 2322 2327
refl 2311
law 2329
subst 2314 2310 1848 2328 2330
+ 112 1896
+ 1867 113
= 2332 2333
spec 1911 1842 1912
spec 2334 2286 2335
subst 2309 2311 1849 2331 2336
refl 2305
law 2338
subst 2308 2304 1849 2337 2339
+ 112 1889
+ 1865 113
= 2341 2342
spec 1911 1840 1912
spec 2343 2287 2344
subst 2303 2305 1850 2340 2345
refl 2299
law 2347
subst 2302 2298 1850 2346 2348
+ 112 1882
+ 1863 113
= 2350 2351
spec 1911 64 1912
spec 2352 2288 2353
subst 2297 2299 1851 2349 2354
= 1837 113
= 1836 1
* 1 112
+ 1 2358
+ 51 2359
* 2360 1906
* 5 127
+ 5 2362
+ 51 2363
* 2364 2291
= 2365 1
+ 1840 2034
+ 64 2367
+ 1906 2368
+ 1865 2036
+ 1863 2370
+ 2291 2371
= 2372 1
+ 1845 1841
+ 1842 2374
+ 1840 2375
+ 64 2376
+ 5 2377
+ 1870 1866
+ 1867 2379
+ 1865 2380
+ 1863 2381
+ 17 2382
= 2383 1
+ 5 2376
+ 64 2385
+ 17 2381
+ 1863 2387
= 2388 1882
= 2387 1
+ 5 2375
+ 1840 2391
+ 17 2380
+ 1865 2393
= 2394 1889
= 2393 1
+ 5 2374
+ 1842 2397
+ 17 2379
+ 1867 2399
= 2400 1896
+ 17 1903
+ 1870 25
= 2402 2403
spec 1454 1845 1455
spec 2404 1841 2405
refl 2398
law 2407
subst 2401 2397 2286 2406 2408
+ 17 1896
+ 1867 25
= 2410 2411
spec 1454 1842 1455
spec 2412 2374 2413
subst 2396 2398 2287 2409 2414
refl 2392
law 2416
subst 2395 2391 2287 2415 2417
+ 17 1889
+ 1865 25
= 2419 2420
spec 1454 1840 1455
spec 2421 2375 2422
subst 2390 2392 2288 2418 2423
refl 2386
law 2425
subst 2389 2385 2288 2424 2426
+ 17 1882
+ 1863 25
= 2428 2429
spec 1454 64 1455
spec 2430 2376 2431
subst 2384 2386 2289 2427 2432
+ 1841 2368
+ 5 2434
+ 1866 2371
+ 17 2436
= 2437 25
= 2436 1
+ 1841 2367
+ 64 2440
+ 1866 2370
+ 1863 2442
= 2443 1882
= 2442 1
+ 1841 2034
+ 1840 2446
+ 1866 2036
+ 1865 2448
= 2449 1889
= 2448 1
+ 1841 1845
+ 1842 2452
+ 1866 1870
+ 1867 2454
= 2455 1896
spec 1922 1845 1923
refl 2453
law 2458
subst 2456 2452 2374 2457 2459
+ 1866 1896
+ 1867 1920
= 2461 2462
+ 1019 8
+ 1019 1
+ 5 2465
= 2464 2466
all 2467
spec 34 1841 446
spec 2468 1842 2469
spec 2463 1845 2470
subst 2451 2453 2375 2460 2471
refl 2447
law 2473
subst 2450 2446 2375 2472 2474
+ 1866 1889
+ 1865 1920
= 2476 2477
spec 2468 1840 2469
spec 2478 2034 2479
subst 2445 2447 2376 2475 2480
refl 2441
law 2482
subst 2444 2440 2376 2481 2483
+ 1866 1882
+ 1863 1920
= 2485 2486
spec 2468 64 2469
spec 2487 2367 2488
subst 2439 2441 2377 2484 2489
refl 2435
law 2491
subst 2438 2434 2377 2490 2492
+ 2291 1
+ 17 1920
= 2494 2495
spec 1097 1841 1098
spec 2496 2368 2497
subst 2373 2435 2378 2493 2498
subst 2373 2378 2289 2433 2499
* 51 1906
* 2359 1906
+ 2501 2502
* 51 2291
* 2363 2291
+ 2504 2505
= 2506 1
+ 1906 2502
+ 2291 2505
= 2509 2494
= 2505 1
+ 1840 1845
+ 2242 2512
+ 1865 1870
+ 2244 2514
= 2515 1
+ 1842 2512
+ 64 2517
+ 1867 2514
+ 1863 2519
= 2520 1882
+ 1867 1889
+ 1865 1896
= 2522 2523
+ 1964 1
+ 5 2525
= 1967 2526
all 2527
spec 34 1842 446
spec 2528 1840 2529
spec 2524 1845 2530
refl 2518
law 2532
subst 2521 2517 2367 2531 2533
spec 2247 2512 2248
subst 2516 2518 2368 2534 2535
* 2358 1906
+ 2252 2537
* 5 2291
* 2362 2291
+ 2539 2540
= 2541 1
+ 2242 2537
+ 2244 2540
= 2544 2245
= 2540 1
* 2358 5
* 2358 1841
+ 2547 2548
* 2362 17
* 2362 1866
+ 2550 2551
= 2552 1
+ 1840 2548
+ 1865 2551
= 2555 1889
= 2551 1
* 112 1841
* 1 2558
* 127 1866
* 5 2560
= 2561 59
= 2560 1
* 225 112
* 1834 127
= 2565 1701
refl 2564
law 2567
subst 2566 225 1841 2263 2568
= 1 2565
* 1834 1
* 127 291
= 2571 2572
all 1723
spec 86 112 446
spec 2574 17 2575
spec 2573 112 2576
subst 2570 2564 2558 2577 2568
subst 2563 2564 2090 2569 2578
subst 2563 2090 1844 2104 2579
refl 2559
law 2581
subst 2562 2558 1844 2580 2582
* 2362 1
* 5 1709
= 2584 2585
spec 85 112 1706
spec 2586 1841 2587
subst 2557 2559 1845 2583 2588
refl 2554
law 2590
subst 2556 2548 1845 2589 2591
+ 1 2551
= 2552 2593
= 2550 1
* 1 135
* 5 133
= 2597 59
spec 2261 5 2262
refl 2596
law 2600
subst 2598 135 1839 2599 2601
spec 2586 5 2587
subst 2595 2596 1840 2602 2603
refl 2549
law 2605
subst 2594 2547 1840 2604 2606
subst 2553 2554 2512 2592 2607
* 2362 25
+ 2550 2584
= 2609 2610
* 17 241
* 2612 8
* 2612 5
* 2612 1
+ 2614 2615
= 2613 2616
all 2617
spec 74 2358 446
spec 2618 5 2619
spec 2611 1841 2620
subst 2546 2549 2512 2608 2621
refl 2543
law 2623
subst 2545 2537 2512 2622 2624
+ 1 2540
= 2541 2626
refl 2538
law 2628
subst 2627 2252 2242 2257 2629
subst 2542 2543 2513 2625 2630
* 2363 1
+ 59 2584
= 2632 2633
spec 79 2358 1272
spec 2634 1906 2635
subst 2511 2538 2513 2631 2636
subst 2511 2513 2368 2536 2637
refl 2508
law 2639
subst 2510 2502 2368 2638 2640
+ 1 2505
= 2506 2642
= 2504 1
* 51 1841
+ 1671 2645
* 51 1866
+ 685 2647
= 2648 1
+ 5 2645
+ 17 2647
= 2651 25
spec 56 1841 446
refl 2650
law 2654
subst 2652 2645 1841 2653 2655
+ 1 2647
= 2648 2657
spec 56 5 446
refl 2646
law 2660
subst 2658 1671 5 2659 2661
subst 2649 2650 1906 2656 2662
* 51 25
+ 685 55
= 2664 2665
* 51 8
+ 1671 55
= 2667 2668
all 2669
spec 74 51 446
spec 2670 5 2671
spec 2666 1841 2672
subst 2644 2646 1906 2663 2673
refl 2503
law 2675
subst 2643 2501 1906 2674 2676
subst 2507 2508 2369 2641 2677
* 2364 1
+ 55 2632
= 2679 2680
spec 1364 2359 1365
spec 2681 1906 2682
subst 2366 2503 2369 2678 2683
subst 2366 2369 2289 2500 2684
* 2360 344
* 2364 1835
= 2687 2679
refl 2686
law 2689
subst 2688 344 1906 2267 2690
* 1 1835
= 1836 2692
= 1833 1
+ 2359 51
+ 2363 51
= 2696 1
+ 51 2358
+ 1 2698
+ 5 192
+ 51 8
= 2700 2701
spec 34 1 446
spec 33 51 2703
spec 2702 2358 2704
+ 2358 51
+ 1 2706
+ 2362 51
+ 5 2708
= 2709 8
+ 2362 1
+ 1 2362
= 2711 2712
spec 15 2358 446
spec 2713 51 2714
refl 2707
law 2716
subst 2710 2706 2698 2715 2717
+ 2363 1
+ 5 2711
= 2719 2720
spec 22 2358 1140
spec 2721 51 2722
subst 2697 2707 2699 2718 2723
subst 2697 2699 2360 2705 2724
s 2359
= 1 2696
+ 2359 0
s 2728
+ 2363 0
s 2730
= 2731 181
add0 2359
law 2733
refl 2729
law 2735
subst 2732 2728 2359 2734 2736
addS 2359 0
law 2738
subst 2697 2729 2726 2737 2739
refl 2695
law 2741
subst 2727 2695 2726 2740 2742
= 1833 181
= 674 1
* 2009 1
* 1341 5
= 2747 1
+ 55 291
+ 1671 2065
= 2750 1
+ 1 291
+ 5 2065
= 2753 8
spec 2261 1 2262
refl 2752
law 2756
subst 2754 291 2358 2755 2757
+ 1 2065
= 2750 2759
refl 2749
law 2761
subst 2760 55 1 1768 2762
subst 2751 2752 2359 2758 2763
* 1341 1
+ 55 1709
= 2765 2766
spec 1364 112 1365
spec 2767 1 2768
subst 2748 2749 2359 2764 2769
= 674 64
refl 342
law 2772
subst 2771 260 2009 2235 2773
subst 2745 2746 2359 2770 2774
refl 343
law 2776
subst 2744 342 2359 2775 2777
subst 2694 2726 2695 2743 2778
subst 2694 2695 2360 2725 2779
refl 345
law 2781
subst 2693 343 2360 2780 2782
subst 2357 2686 2361 2691 2783
subst 2357 2361 2289 2685 2784
refl 346
law 2786
subst 2356 345 2289 2785 2787
subst 1838 2290 1851 2355 2788
subst 1838 1851 350 2285 2789
gen 2790
gen 2791
gen 2792
gen 2793
mp 355 1832 2794
intro 2795
imp 321 404
all 2797
imp 2798 89
all 2799
imp 2800 89
imp 310 2801
all 2802
spec 2802 1 446
spec 92 1 446
mp 92 2804 2805
intro 2806
= 7 260
imp 2808 89
all 2809
imp 2810 89
imp 2811 404
all 2812
imp 2813 89
all 2814
imp 2815 89
imp 256 2816
imp 2802 2817
all 2818
= 7 0
imp 2820 89
all 2821
imp 2822 89
imp 2823 332
all 2824
imp 2825 89
all 2826
imp 2827 89
imp 97 2828
ind 2802
* 6 112
s 2831
* 2832 1
* 559 0
s 2834
= 2833 2835
imp 2836 89
all 2837
imp 2838 89
imp 2823 2839
all 2840
spec 2826 0 446
spec 169 1 446
= 157 0
imp 2844 89
all 2845
imp 2846 89
imp 97 174
imp 2847 2848
= 451 17
imp 2850 89
all 2851
imp 2852 89
= 451 5
imp 2854 89
all 2855
imp 2856 89
imp 108 2857
imp 2853 2858
all 2859
spec 125 181 446
spec 2860 0 2861
spec 2849 1 2862
mp 2823 2863 446
spec 97 1 446
mp 97 2864 2865
mp 168 2843 2866
intro 2867
dne 2868
intro 2869
gen 2870
mp 2841 2842 2871
intro 2872
intro 2873
mp 2829 2830 2874
= 25 156
imp 2876 89
all 2877
imp 2878 89
imp 174 108
imp 2879 2880
spec 125 1 446
spec 124 181 2882
spec 2881 5 2883
spec 102 1 446
mp 102 2884 2885
mp 256 2886 446
mp 310 446 2887
= 7 396
imp 2889 89
all 2890
imp 2891 89
* 537 17
s 2893
= 430 2894
imp 2895 89
all 2896
imp 2897 89
imp 2892 2898
all 2899
imp 2900 89
all 2901
imp 2902 89
* 262 5
= 2904 730
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
= 157 112
imp 2911 89
all 2912
imp 2913 89
= 113 112
imp 2915 89
all 2916
imp 2917 89
= 192 241
imp 2919 89
all 2920
imp 2921 89
= 8 241
imp 2923 89
all 2924
imp 2925 89
= 59 427
imp 2927 89
all 2928
imp 2929 89
imp 2926 2930
imp 201 2931
all 2932
* 521 5
= 2934 742
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 392 2941
imp 665 2942
imp 2933 2943
imp 2922 2944
= 192 427
imp 2946 89
all 2947
imp 2948 89
= 8 427
imp 2950 89
all 2951
imp 2952 89
= 59 469
imp 2954 89
all 2955
imp 2956 89
imp 2953 2957
imp 201 2958
all 2959
= 25 241
imp 2961 89
all 2962
imp 2963 89
* 471 5
s 783
= 2965 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 256 2973
imp 2964 2974
imp 2960 2975
imp 2949 2976
all 2977
= 192 469
imp 2979 89
all 2980
imp 2981 89
= 59 476
imp 2983 89
all 2984
imp 2985 89
imp 240 2986
imp 201 2987
all 2988
* 156 476
s 2990
* 2991 5
* 260 476
s 2993
* 2994 1
s 2995
= 2992 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 256 3003
imp 252 3004
imp 2989 3005
imp 2982 3006
all 3007
all 3008
spec 278 112 446
spec 3009 17 3010
spec 2978 17 3011
spec 2945 5 3012
mp 236 3013 446
mp 248 3014 446
spec 92 17 446
mp 2918 3015 3016
mp 2914 3017 446
= 7 535
imp 3019 89
all 3020
imp 3021 89
* 898 17
s 3023
= 930 3024
imp 3025 89
all 3026
imp 3027 89
imp 3022 3028
all 3029
imp 3030 89
all 3031
imp 3032 89
= 7 896
imp 3034 89
all 3035
imp 3036 89
* 6 476
s 3038
* 3039 1
s 469
* 3041 476
s 3042
* 3043 17
s 3044
= 3040 3045
imp 3046 89
all 3047
imp 3048 89
imp 3037 3049
all 3050
imp 3051 89
all 3052
imp 3053 89
* 127 3024
+ 3055 17
* 898 3056
s 3057
= 930 3058
imp 3059 89
all 3060
imp 3061 89
imp 3022 3062
all 3063
* 17 730
+ 3065 1
spec 3052 3066 446
* 2991 1
= 3068 5
imp 3069 89
all 3070
imp 3071 89
s 1009
* 539 3073
* 112 3073
+ 3075 5
* 537 3076
s 3077
= 1 3058
* 898 1
s 3080
* 127 3081
+ 3082 1
* 898 3083
s 3084
* 900 3081
= 3085 3086
* 3043 1
s 3088
* 5 3089
+ 3090 1
* 3043 3091
s 3092
* 3043 5
s 3094
* 3095 3089
= 3093 3096
all 3097
spec 289 537 446
spec 3098 112 3099
spec 3087 5 3100
refl 3078
law 3102
subst 3079 3078 3074 3101 3103
= 1 127
imp 3105 89
* 900 3024
= 930 3107
imp 3108 89
all 3109
imp 3110 89
* 3043 241
s 3112
= 3068 3113
imp 3114 89
all 3115
imp 3116 89
* 3113 5
= 3068 3118
imp 3119 89
all 3120
imp 3121 89
imp 3117 3122
= 848 17
imp 3124 89
all 3125
imp 3126 89
= 848 69
imp 3128 89
all 3129
imp 3130 89
imp 3127 3131
all 3132
* 181 427
s 3134
spec 302 3135 446
spec 3133 539 3136
spec 3123 3073 3137
= 7 241
imp 3139 89
all 3140
imp 3141 89
= 3040 3113
imp 3143 89
all 3144
imp 3145 89
imp 927 3146
spec 3147 1 446
spec 190 1 446
spec 189 127 3149
spec 305 1 446
spec 304 127 3151
mp 3022 3152 446
mp 2926 3150 3153
mp 3106 3154 446
mp 3142 3148 3155
mp 934 3138 3156
mp 3111 446 3157
intro 3158
* 3043 112
s 3160
* 3113 3161
= 3040 3162
imp 3163 89
all 3164
imp 3165 89
= 1 5
refl 1
law 3168
subst 3167 1 127 446 3169
* 896 476
s 3171
* 3172 1
= 3173 5
imp 3174 89
all 3175
imp 3176 89
* 3073 539
= 1 3107
* 900 1
* 1 900
= 3180 3181
spec 66 539 446
spec 3182 3073 3183
refl 3074
law 3185
subst 3179 3074 3178 3184 3186
* 535 469
s 3188
* 3189 1
= 3190 3024
imp 3191 89
all 3192
imp 3193 89
= 3173 3161
imp 3195 89
all 3196
imp 3197 89
* 3161 5
= 3173 3199
imp 3200 89
all 3201
imp 3202 89
imp 3198 3203
* 3041 806
s 3205
* 3206 1
= 3207 17
imp 3208 89
all 3209
imp 3210 89
= 3207 69
imp 3212 89
all 3213
imp 3214 89
imp 3211 3215
all 3216
* 396 427
s 3218
spec 302 3219 446
spec 3217 3073 3220
spec 3204 539 3221
* 3219 17
= 3223 3073
spec 3192 17 446
mp 3224 3225 446
intro 3226
mp 3194 3222 3227
subst 3177 3178 3074 3187 3228
subst 3166 127 1 3170 3229
mp 3111 446 3230
intro 3231
mp 3106 3159 3232
intro 3233
dne 3234
subst 3072 3074 3078 3104 3235
intro 3236
gen 3237
mp 3064 3067 3238
intro 3239
mp 3054 446 3240
intro 3241
gen 3242
mp 2907 446 3243
intro 3244
dne 3245
mp 3033 446 3246
intro 3247
gen 3248
mp 2910 3018 3249
intro 3250
dne 3251
mp 2903 446 3252
intro 3253
gen 3254
mp 2800 2888 3255
intro 3256
dne 3257
intro 3258
intro 3259
gen 3260
mp 2819 2875 3261
mp 2803 2807 3262
intro 3263
intro 3264
gen 3265
gen 3266
mp 341 2796 3267
intro 3268
+ 17 51
+ 3270 1
+ 5 51
= 3271 3272
imp 3273 89
all 3274
imp 3275 89
= 1932 18
imp 3277 89
all 3278
imp 3279 89
imp 3280 600
all 3281
spec 154 5 446
spec 3282 1 3283
spec 152 51 3284
= 157 3272
imp 3286 89
all 3287
imp 3288 89
= 3271 156
imp 3290 89
all 3291
imp 3292 89
+ 2217 1
= 3294 260
imp 3295 89
all 3296
imp 3297 89
= 3294 5
imp 3299 89
all 3300
imp 3301 89
imp 2857 3302
imp 3298 3303
+ 1 51
+ 1373 1
= 3306 17
imp 3307 89
all 3308
imp 3309 89
= 3306 5
imp 3311 89
all 3312
imp 3313 89
imp 108 3314
imp 3310 3315
all 3316
spec 125 3272 446
spec 3317 6 3318
spec 3304 3305 3319
= 3272 6
= 3270 1
imp 3322 3302
spec 110 3272 446
spec 3323 6 3324
= 1 156
= 156 1
spec 1410 51 1411
= 1 3270
+ 5 0
s 3330
+ 17 0
s 3332
= 3333 181
add0 5
law 3335
refl 3331
law 3337
subst 3334 3330 5 3336 3338
addS 5 0
law 3340
subst 3322 3331 6 3339 3341
refl 3272
law 3343
subst 3329 3272 6 3342 3344
subst 3327 3272 1360 3328 3345
refl 6
law 3347
subst 3326 6 1360 3346 3348
subst 3322 1360 6 3349 3328
mp 3321 3325 3350
mp 3293 3320 3351
= 7 3272
imp 3353 89
all 3354
imp 3355 89
= 451 156
imp 3357 89
all 3358
imp 3359 89
imp 174 2857
imp 3360 3361
+ 396 1
= 3363 17
imp 3364 89
all 3365
imp 3366 89
= 3363 5
imp 3368 89
all 3369
imp 3370 89
imp 108 3371
imp 3367 3372
all 3373
spec 125 6 446
spec 3374 181 3375
spec 3362 3305 3376
mp 161 3377 446
= 181 3305
= 6 1
imp 3380 174
spec 110 181 446
spec 3381 3305 3382
= 1 3272
spec 15 1 446
spec 14 51 3385
refl 3305
law 3387
subst 3384 3305 192 3386 3388
= 3272 1
+ 1 0
s 3391
= 3331 181
add0 1
law 3394
refl 3392
law 3396
subst 3393 3391 1 3395 3397
addS 1 0
law 3399
subst 3390 3392 181 3398 3400
subst 3384 3305 181 3401 3388
subst 3380 3305 192 3386 3402
subst 3380 192 3305 3389 3403
mp 3379 3383 3404
mp 3356 3378 3405
mp 3289 3352 3406
mp 3276 3285 3407
intro 3408
gen 3409
gen 3410
mp 306 3269 3411
intro 3412
= 1709 225
imp 3414 89
all 3415
imp 3416 89
* 112 64
= 3418 69
spec 3415 64 446
* 127 1863
= 3421 1
* 291 5
* 2065 17
* 1 17
= 3424 3425
refl 3423
law 3427
subst 3426 291 17 446 3428
= 1 3424
spec 2574 1 2575
spec 2100 5 3431
subst 3430 3423 3418 3432 3428
subst 3422 3423 69 3429 3433
mp 3419 3420 3434
intro 3435
mp 3417 446 3436
intro 3437
gen 3438
mp 294 446 3439
intro 3440
dne 3441
intro 3442
gen 3443
gen 3444
gen 3445
mp 303 3413 3446
intro 3447
s 135
* 17 3449
+ 3450 5
* 112 3451
s 3452
= 3453 1
* 17 17
* 5 3455
* 1 3456
+ 3425 1863
+ 3457 3458
+ 51 3459
s 225
* 3461 3449
= 1 3462
= 3462 1
+ 51 1863
+ 51 3425
* 3465 3466
+ 51 1841
+ 51 1839
* 3468 3469
= 3470 1
+ 3457 1863
+ 3466 3472
* 5 1844
+ 3474 1841
+ 3469 3475
= 3476 1
+ 3425 3472
+ 51 3478
+ 1839 3475
+ 51 3480
= 3481 192
+ 3474 1
+ 1839 3483
+ 1839 1
+ 3474 3485
= 3484 3486
+ 1864 8
+ 1864 1
+ 5 3489
= 3488 3490
all 3491
spec 34 3425 446
spec 3492 3457 3493
spec 3487 1863 3494
refl 3479
law 3496
subst 3482 3478 3459 3495 3497
+ 3469 1
+ 51 3485
= 3499 3500
+ 1360 1
= 3502 2701
all 3503
spec 23 51 446
spec 3504 3425 3505
spec 3501 3472 3506
subst 3477 3479 3460 3498 3507
* 51 3466
* 1863 3466
+ 3509 3510
* 51 3469
* 1841 3469
+ 3512 3513
= 3514 1
+ 3466 3510
+ 3469 3513
= 3517 3499
= 3513 1
+ 1863 3457
+ 1841 1
+ 1 1841
= 3521 3522
spec 15 1863 446
spec 3523 3457 3524
* 1863 3425
+ 2162 3526
* 1841 51
* 1841 1839
+ 3528 3529
= 3530 1
+ 1863 3526
+ 1841 3529
= 3533 3521
= 3529 1
* 1 3455
* 5 3536
* 5 1843
* 17 3538
= 3539 1
* 64 3455
spec 2171 3455 2172
* 59 3455
* 69 1843
* 1 1843
= 3544 3545
= 70 3425
spec 66 5 446
spec 3547 1 3548
refl 3543
law 3550
subst 3546 59 64 3549 3551
= 1 3544
* 135 1
* 112 59
= 3554 3555
all 3556
spec 86 5 446
spec 3557 1 3558
spec 84 3455 3559
subst 3553 3543 3537 3560 3551
subst 3540 3543 3541 3552 3561
subst 3540 3541 3457 3542 3562
* 17 3425
* 5 3564
* 112 1839
* 17 3566
= 3567 70
= 3566 1
* 3425 17
* 1839 1
* 5 291
= 3571 3572
spec 85 17 1706
spec 3573 17 3574
* 70 17
* 135 112
= 3577 2358
= 291 2358
spec 66 17 446
spec 3579 1 3580
refl 3576
law 3582
subst 3578 70 3425 3581 3583
= 1 3577
spec 2101 1 2102
spec 3556 17 3586
subst 3585 3576 3564 3587 3583
subst 3569 3576 3570 3584 3588
subst 3569 3570 3536 3575 3589
refl 3565
law 3591
subst 3568 3564 3536 3590 3592
* 17 291
= 2189 3594
spec 3557 17 3558
spec 3595 3425 3596
subst 3535 3565 3537 3593 3597
subst 3535 3537 3457 3563 3598
refl 3532
law 3600
subst 3534 3526 3457 3599 3601
+ 1 3529
= 3530 3603
spec 53 1863 446
refl 3527
law 3606
subst 3604 2162 1863 3605 3607
subst 3531 3532 3520 3602 3608
* 1841 192
+ 3528 2189
= 3610 3611
* 1866 8
* 1866 5
+ 3614 2095
= 3613 3615
all 3616
spec 74 1863 446
spec 3617 51 3618
spec 3612 3425 3619
subst 3519 3527 3520 3609 3620
subst 3519 3520 3472 3525 3621
refl 3516
law 3623
subst 3518 3510 3472 3622 3624
+ 1 3513
= 3514 3626
= 3512 1
* 51 51
* 51 3425
+ 3629 3630
* 51 1839
+ 3629 3632
= 3633 1
+ 51 3630
+ 51 3632
= 3636 192
spec 56 3425 446
refl 3635
law 3639
subst 3637 3630 3425 3638 3640
+ 1 3632
= 3633 3642
spec 56 51 446
refl 3631
law 3645
subst 3643 3629 51 3644 3646
subst 3634 3635 3466 3641 3647
* 51 192
+ 3629 55
= 3649 3650
spec 2670 51 2671
spec 3651 3425 3652
subst 3628 3631 3466 3648 3653
refl 3511
law 3655
subst 3627 3509 3466 3654 3656
subst 3515 3516 3473 3625 3657
* 3468 1
+ 55 2189
= 3659 3660
spec 1364 1863 1365
spec 3661 3466 3662
subst 3471 3511 3473 3658 3663
subst 3471 3473 3460 3508 3664
* 3465 280
* 3468 3449
= 3667 3659
= 3449 1
+ 3425 51
+ 1 1839
= 3485 3671
spec 15 3425 446
spec 3672 51 3673
s 3425
+ 1839 51
= 1 3676
= 3676 1
+ 3425 0
s 3679
+ 1839 0
s 3681
= 3682 181
add0 3425
law 3684
refl 3680
law 3686
subst 3683 3679 3425 3685 3687
addS 3425 0
law 3689
subst 3678 3680 3675 3688 3690
refl 3670
law 3692
subst 3677 3670 3675 3691 3693
= 3449 181
refl 280
law 3696
subst 3695 70 3425 3581 3697
subst 3669 3675 3670 3694 3698
subst 3669 3670 3466 3674 3699
refl 3666
law 3701
subst 3668 280 3466 3700 3702
* 1 3449
= 3462 3704
= 3461 1
+ 1863 51
spec 3523 51 3524
s 1863
+ 1841 51
= 1 3710
= 3710 1
+ 1863 0
s 3713
+ 1841 0
s 3715
= 3716 181
add0 1863
law 3718
refl 3714
law 3720
subst 3717 3713 1863 3719 3721
addS 1863 0
law 3723
subst 3712 3714 3709 3722 3724
refl 3707
law 3726
subst 3711 3707 3709 3725 3727
= 3461 181
spec 3579 5 3580
refl 285
law 3731
subst 3729 69 1863 3730 3732
subst 3706 3709 3707 3728 3733
subst 3706 3707 3465 3708 3734
refl 286
law 3736
subst 3705 285 3465 3735 3737
subst 3464 3666 3467 3703 3738
subst 3464 3467 3460 3665 3739
subst 3463 286 3460 3740 3737
+ 3459 51
+ 1839 1841
+ 3474 3743
+ 3744 51
= 3745 1
+ 51 3458
+ 3457 3747
+ 3474 192
+ 51 3483
= 3749 3750
* 17 1869
+ 3752 8
+ 3752 1
+ 5 3754
= 3753 3755
all 3756
spec 34 3457 446
spec 3757 51 3758
spec 3751 3458 3759
+ 3458 51
+ 3457 3761
+ 3743 51
+ 3474 3763
= 3764 3483
= 3763 1
+ 3425 3465
+ 1839 192
= 3768 3500
spec 3492 51 3493
spec 3769 1863 3770
+ 3425 3707
+ 1839 3710
= 3773 3485
refl 3772
law 3775
subst 3774 3707 3465 3708 3776
+ 3743 1
+ 1839 3521
= 3778 3779
+ 1864 5
+ 3781 1
= 3782 3488
all 3783
spec 23 3425 446
spec 3784 1863 3785
spec 3780 51 3786
subst 3766 3772 3767 3777 3787
subst 3766 3767 3747 3771 3788
refl 3762
law 3790
subst 3765 3761 3747 3789 3791
+ 3744 1
+ 3474 3778
= 3793 3794
+ 3752 5
+ 3796 1
= 3797 3753
all 3798
spec 23 3457 446
spec 3799 3458 3800
spec 3795 51 3801
subst 3746 3762 3748 3792 3802
subst 3746 3748 3460 3760 3803
s 3459
= 1 3745
+ 3459 0
s 3807
+ 3744 0
s 3809
= 3810 181
add0 3459
law 3812
refl 3808
law 3814
subst 3811 3807 3459 3813 3815
addS 3459 0
law 3817
subst 3746 3808 3805 3816 3818
refl 3742
law 3820
subst 3806 3742 3805 3819 3821
= 3453 181
= 3452 1
* 1 1863
+ 3825 5
+ 1 3826
* 17 3827
* 5 1841
+ 3829 17
+ 5 3830
* 112 3831
= 3832 1
* 17 3826
+ 70 3834
* 112 3830
+ 135 3836
= 3837 1
+ 3425 3834
+ 1839 3836
= 3840 3485
= 3836 1
* 17 3825
+ 3843 69
* 112 3829
+ 3845 225
= 3846 1
+ 3457 69
+ 3474 225
= 3849 3483
refl 3848
law 3851
subst 3850 69 1863 3730 3852
+ 1 225
= 3846 3854
= 3845 1
* 17 1863
* 1 3857
* 5 2558
= 3859 59
= 2558 1
* 1863 17
spec 3595 17 3596
* 69 17
= 2564 2358
refl 3864
law 3866
subst 3865 69 1863 3730 3867
= 1 2564
* 225 1
* 112 70
= 3870 3871
spec 2101 5 2102
spec 3872 17 3873
subst 3869 3864 3857 3874 3867
subst 3861 3864 3862 3868 3875
subst 3861 3862 3456 3863 3876
refl 3858
law 3878
subst 3860 3857 3456 3877 3879
* 3425 1863
spec 3573 1863 3574
* 70 1863
* 135 1841
= 3884 1842
refl 3883
law 3886
subst 3885 70 3425 3581 3887
= 1 3884
spec 3556 1863 3586
subst 3889 3883 3843 3890 3887
subst 3856 3883 3881 3888 3891
subst 3856 3881 3858 3882 3892
subst 3856 3858 3457 3880 3893
refl 3844
law 3895
subst 3855 3843 3457 3894 3896
subst 3847 3848 3472 3853 3897
+ 3829 1
* 112 3899
+ 3845 291
= 3900 3901
spec 2068 3825 2069
spec 3902 5 3903
subst 3842 3844 3472 3898 3904
refl 3839
law 3906
subst 3841 3834 3472 3905 3907
+ 1 3836
= 3837 3909
refl 3835
law 3911
subst 3910 70 3425 3581 3912
subst 3838 3839 3478 3908 3913
spec 2068 1 2069
spec 1208 3826 3915
subst 3833 3835 3478 3914 3916
subst 3833 3478 3459 3495 3917
= 3452 291
= 3451 1
+ 3826 1
+ 3830 5
= 3922 1
+ 3825 13
+ 3829 8
+ 5 3899
= 3925 3926
* 17 1866
+ 3928 8
+ 3928 1
+ 5 3930
= 3929 3931
all 3932
spec 34 3825 446
spec 3933 1 3934
spec 3927 5 3935
+ 3825 8
+ 3829 18
= 3938 3899
refl 3937
law 3940
subst 3939 8 13 1412 3941
+ 3830 1
+ 3829 25
= 3943 3944
+ 3928 5
+ 3946 1
= 3947 3929
all 3948
spec 23 3825 446
spec 3949 5 3950
spec 3945 1 3951
subst 3923 3937 3924 3942 3952
subst 3923 3924 3827 3936 3953
= 3451 13
= 3450 1
* 5 3466
* 17 3469
= 3958 1
+ 5 3825
spec 1410 3825 1411
* 5 3425
+ 1192 3962
* 17 1839
+ 1195 3964
= 3965 1
+ 5 3962
+ 17 3964
= 3968 25
= 3964 1
* 64 17
spec 2171 17 2172
* 59 17
* 69 112
= 3974 2358
refl 3973
law 3976
subst 3975 59 64 3549 3977
= 1 3974
spec 84 17 3559
subst 3979 3973 3962 3980 3977
subst 3970 3973 3971 3978 3981
subst 3970 3971 3825 3972 3982
refl 3967
law 3984
subst 3969 3962 3825 3983 3985
+ 1 3964
= 3965 3987
refl 3963
law 3989
subst 3988 1192 5 1218 3990
subst 3966 3967 3960 3986 3991
spec 1225 3425 1226
subst 3959 3963 3960 3992 3993
subst 3959 3960 3826 3961 3994
= 3450 70
refl 281
law 3997
subst 3996 280 3466 3700 3998
subst 3956 3957 3826 3995 3999
refl 282
law 4001
subst 3955 281 3826 4000 4002
subst 3920 3921 3827 3954 4003
refl 283
law 4005
subst 3919 282 3827 4004 4006
subst 3824 3828 3459 3918 4007
refl 284
law 4009
subst 3823 283 3459 4008 4010
subst 3454 3805 3742 3822 4011
subst 3454 3742 3460 3804 4012
subst 3454 3460 286 3741 4013
gen 4014
gen 4015
gen 4016
mp 290 3448 4017
intro 4018
* 432 5
* 3219 1
s 4021
= 4020 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
= 58 241
imp 4030 89
all 4031
spec 2932 181 446
spec 196 1 446
mp 196 4033 4034
= 113 127
imp 4036 89
all 4037
imp 4038 89
= 157 127
imp 4040 89
all 4041
imp 4042 89
imp 604 174
imp 4043 4044
spec 2860 17 2861
spec 4045 112 4046
+ 181 5
= 4048 17
spec 319 5 446
+ 6 17
= 4051 1
+ 51 13
+ 156 5
= 1 4054
= 4054 1
+ 51 17
+ 4057 5
= 4058 1
+ 51 18
= 4060 192
refl 2701
law 4062
subst 4061 8 13 1412 4063
+ 4057 1
+ 51 25
= 4065 4066
spec 3504 5 3505
spec 4067 1 4068
subst 4059 2701 4053 4064 4069
= 4054 13
refl 7
law 4072
subst 4071 6 1360 3346 4073
subst 4056 3502 4053 4070 4074
subst 4055 7 4053 4075 4073
+ 192 5
spec 3504 1 3505
spec 3503 5 4078
= 4051 42
refl 4048
law 4081
subst 4080 181 192 3403 4082
subst 4052 4077 4053 4079 4083
subst 4052 4053 7 4076 4084
subst 4052 7 17 446 4085
mp 4049 4050 4086
intro 4087
mp 321 4047 4088
mp 4039 4089 446
mp 392 4035 4090
* 396 469
s 4092
* 4093 5
s 3190
= 4094 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
* 432 1
* 431 431
* 431 4104
s 4105
= 4103 4106
imp 4107 89
all 4108
= 192 431
imp 4110 89
all 4111
imp 4112 89
spec 211 257 446
= 192 674
imp 4115 89
all 4116
imp 4117 89
imp 201 4118
imp 673 4119
spec 223 156 446
spec 4120 241 4121
mp 669 4122 707
mp 2949 4123 446
mp 4113 4114 4124
* 535 476
s 4126
* 4127 5
s 3173
= 4128 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
* 396 17
* 396 4092
* 4137 4138
+ 4139 5
* 4093 4140
= 4141 4095
imp 4142 89
all 4143
imp 4144 89
* 260 5
* 260 431
* 4146 4147
+ 4148 1
spec 4134 4149 446
* 432 4149
* 3219 4148
s 4152
= 4151 4153
spec 4143 4148 446
= 4141 1
* 432 4148
+ 4157 4103
* 4093 4139
+ 4159 4094
= 4160 1
+ 4157 4106
* 4092 4092
* 4092 4163
s 4164
+ 4159 4165
= 4166 1
* 520 4148
s 4168
+ 4157 4169
* 768 4139
s 4171
+ 4159 4172
= 4173 1
+ 432 520
* 4175 4148
s 4176
+ 4093 768
* 4178 4139
s 4179
* 1 4139
s 4181
= 4180 4182
= 1 3189
= 3189 1
+ 260 156
* 4186 427
s 4187
+ 396 260
* 4189 469
s 4190
= 4191 1
+ 431 520
s 4193
= 1 4178
+ 4093 1
+ 4092 1
s 4197
= 4196 4198
spec 11 431 446
spec 4199 520 4200
refl 4175
law 4202
subst 4195 4175 4194 4201 4203
= 4191 181
* 4189 1
* 396 1
+ 4207 342
= 4206 4208
+ 535 5
* 4210 1
* 535 1
+ 4212 59
= 4211 4213
all 4214
spec 80 260 446
spec 4215 156 4216
spec 4209 427 4217
refl 4188
law 4219
subst 4205 4187 4193 4218 4220
subst 4192 4194 4175 4204 4221
* 1 469
s 4223
= 3189 4224
+ 260 17
s 4226
= 1 4189
addS 260 17
law 4229
refl 4186
law 4231
subst 4228 4186 4227 4230 4232
= 535 181
+ 396 112
= 1 4235
refl 4226
law 4237
subst 4236 4226 127 446 4238
refl 396
law 4240
subst 4234 127 4226 4239 4241
subst 1372 4227 4186 4233 4242
refl 3219
law 4244
subst 4225 396 4186 4243 4245
subst 4185 4188 4175 4222 4246
subst 4184 3219 4175 4247 4245
refl 4177
law 4249
subst 4183 4175 3219 4248 4250
+ 4157 4168
s 4252
+ 4159 4171
s 4254
= 4255 181
= 1 4179
* 4178 1
* 4093 1
* 768 1
+ 4259 4260
= 4258 4261
+ 4127 5
* 4263 1
* 4127 1
+ 4265 59
= 4264 4266
all 4267
spec 80 432 446
spec 4268 520 4269
spec 4262 4148 4270
refl 4176
law 4272
subst 4257 4176 4252 4271 4273
refl 4253
law 4275
subst 4256 4252 4176 4274 4276
addS 4157 4168
law 4278
subst 4174 4253 4177 4277 4279
subst 4174 4177 4153 4251 4280
+ 4159 181
= 4166 4282
= 1 4171
= 4171 1
* 156 4146
* 427 4147
* 4286 4287
* 469 4138
* 1 4289
= 4290 4164
* 260 4137
= 1 4292
= 4292 1
* 156 5
* 260 4295
* 260 17
* 396 4297
= 4298 4207
refl 4296
law 4300
subst 4299 4295 427 446 4301
+ 3829 1839
+ 1863 4303
+ 5 4304
= 1 4298
= 4298 1
+ 5 1863
* 2009 4308
* 1341 1846
= 4310 1
+ 4308 4303
+ 1846 1
+ 17 3521
= 4313 4314
spec 1097 1863 1098
spec 4315 4303 4316
* 51 4308
* 112 4308
+ 4318 4319
* 51 1846
* 127 1846
+ 4321 4322
= 4323 1
+ 4308 4319
+ 1846 4322
= 4326 4313
= 4322 1
+ 1839 3829
+ 1 1864
= 3489 4330
spec 15 1839 446
spec 4331 3829 4332
* 112 1863
+ 135 4334
* 127 1841
+ 133 4336
= 4337 1
+ 1839 4334
+ 1864 4336
= 4340 3489
= 4336 1
* 5 225
* 17 1834
= 4344 70
refl 4343
law 4346
subst 4345 225 1841 2263 4347
* 1839 17
* 1864 1
* 17 1709
= 4350 4351
spec 3557 112 3558
spec 4352 17 4353
* 135 17
* 133 112
= 4356 2358
refl 4355
law 4358
subst 4357 135 1839 2599 4359
= 1 4356
* 133 1
* 127 70
= 4362 4363
spec 2574 5 2575
spec 4364 17 4365
subst 4361 4355 4334 4366 4359
subst 4342 4355 4349 4360 4367
subst 4342 4349 4343 4354 4368
subst 4342 4343 3829 4348 4369
refl 4339
law 4371
subst 4341 4334 3829 4370 4372
+ 1 4336
= 4337 4374
refl 4335
law 4376
subst 4375 135 1839 2599 4377
subst 4338 4339 4329 4373 4378
* 127 25
+ 133 1709
= 4380 4381
* 241 8
+ 1711 1357
= 4383 4384
all 4385
spec 74 112 446
spec 4386 5 4387
spec 4382 1863 4388
subst 4328 4335 4329 4379 4389
subst 4328 4329 4303 4333 4390
refl 4325
law 4392
subst 4327 4319 4303 4391 4393
+ 1 4322
= 4323 4395
= 4321 1
* 51 1863
+ 1671 4398
+ 685 2645
= 4400 1
+ 5 4398
+ 17 2645
= 4403 25
spec 56 1863 446
refl 4402
law 4406
subst 4404 4398 1863 4405 4407
+ 1 2645
= 4400 4409
refl 4399
law 4411
subst 4410 1671 5 2659 4412
subst 4401 4402 4308 4408 4413
spec 2666 1863 2672
subst 4397 4399 4308 4414 4415
refl 4320
law 4417
subst 4396 4318 4308 4416 4418
subst 4324 4325 4312 4394 4419
spec 2767 4308 2768
subst 4311 4320 4312 4420 4421
subst 4311 4312 4305 4317 4422
* 2009 4295
* 1341 4297
= 4425 2765
= 4297 1
* 4057 5
* 2009 17
= 4429 1
+ 1671 69
+ 685 225
= 4432 1
+ 5 69
+ 17 225
= 4435 25
refl 4434
law 4437
subst 4436 69 1863 3730 4438
= 4432 3854
refl 4431
law 4441
subst 4440 1671 5 2659 4442
subst 4433 4434 4308 4439 4443
= 2746 2749
spec 1364 17 1365
spec 4445 5 4446
subst 4430 4431 4308 4444 4447
= 4297 3425
= 260 1
= 113 994
spec 15 17 446
spec 4451 51 4452
= 1 2217
= 2217 1
= 2222 181
add0 17
law 4457
refl 3333
law 4459
subst 4456 3332 17 4458 4460
addS 17 0
law 4462
subst 4455 3333 156 4461 4463
refl 3270
law 4465
subst 4454 3270 156 4464 4466
subst 4450 3270 4057 4453 4467
refl 4295
law 4469
subst 4449 156 4057 4468 4470
subst 4427 4428 4308 4448 4471
refl 4424
law 4473
subst 4426 4295 4308 4472 4474
* 1 4297
= 4298 4476
subst 4477 260 2009 2235 4301
subst 4307 4424 4309 4475 4478
subst 4307 4309 4305 4423 4479
subst 4306 4296 4305 4480 4301
+ 5 1839
* 4057 4482
+ 17 1864
* 2009 4484
= 4485 1
+ 1863 3829
+ 4482 4487
+ 1841 3928
+ 4484 4489
= 4490 1
+ 1839 4487
+ 5 4492
+ 1864 4489
+ 17 4494
= 4495 25
= 4494 1
+ 1863 4329
+ 1864 3928
+ 1841 4499
= 4500 3521
refl 4498
law 4502
subst 4501 4329 4303 4333 4503
+ 1864 3521
+ 1841 3489
= 4505 4506
+ 1980 8
+ 1980 1
+ 5 4509
= 4508 4510
all 4511
spec 34 1839 446
spec 4512 1863 4513
spec 4507 3829 4514
subst 4497 4498 4304 4504 4515
refl 4493
law 4517
subst 4496 4492 4304 4516 4518
+ 4484 1
+ 17 3489
= 4520 4521
spec 1097 1839 1098
spec 4522 4487 4523
subst 4491 4493 4305 4519 4524
* 51 4482
* 17 4482
+ 4526 4527
* 51 4484
* 112 4484
+ 4529 4530
= 4531 1
+ 4482 4527
+ 4484 4530
= 4534 4520
= 4530 1
+ 69 3964
* 112 1864
+ 225 4538
= 4539 1
+ 1863 3964
+ 1841 4538
= 4542 3521
= 4538 1
* 1863 112
spec 3595 112 3596
* 225 127
= 4547 1701
refl 3974
law 4549
subst 4548 69 1863 3730 4550
= 1 4547
spec 3872 112 3873
subst 4552 3974 3964 4553 4550
subst 4544 3974 4545 4551 4554
subst 4544 4545 3829 4546 4555
refl 4541
law 4557
subst 4543 3964 3829 4556 4558
+ 1 4538
= 4539 4560
refl 4537
law 4562
subst 4561 69 1863 3730 4563
subst 4540 4541 4487 4559 4564
* 112 25
+ 225 291
= 4566 4567
spec 2068 5 2069
spec 4568 1839 4569
subst 4536 4537 4487 4565 4570
refl 4533
law 4572
subst 4535 4527 4487 4571 4573
+ 1 4530
= 4531 4575
= 4529 1
+ 1671 3632
* 51 1864
+ 685 4579
= 4580 1
+ 5 3632
+ 17 4579
= 4583 25
spec 56 1839 446
refl 4582
law 4586
subst 4584 3632 1839 4585 4587
+ 1 4579
= 4580 4589
refl 4578
law 4591
subst 4590 1671 5 2659 4592
subst 4581 4582 4482 4588 4593
spec 2666 1839 2672
subst 4577 4578 4482 4594 4595
refl 4528
law 4597
subst 4576 4526 4482 4596 4598
subst 4532 4533 4488 4574 4599
spec 4445 4482 4446
subst 4486 4528 4488 4600 4601
subst 4486 4488 4305 4525 4602
* 4057 4146
* 2009 4137
= 4605 2746
= 4137 1
* 2009 5
* 1341 17
= 4609 1
+ 1671 135
+ 685 133
= 4612 1
+ 5 135
+ 17 133
= 4615 25
refl 4614
law 4617
subst 4616 135 1839 2599 4618
+ 1 133
= 4612 4620
refl 4611
law 4622
subst 4621 1671 5 2659 4623
subst 4613 4614 4482 4619 4624
spec 2767 5 2768
subst 4610 4611 4482 4625 4626
= 4137 3425
refl 4146
law 4629
subst 4628 260 2009 2235 4630
subst 4607 4608 4482 4627 4631
refl 4604
law 4633
subst 4606 4146 4482 4632 4634
* 1 4137
= 4292 4636
refl 4286
law 4638
subst 4637 156 4057 4468 4639
subst 4294 4604 4483 4635 4640
subst 4294 4483 4305 4603 4641
subst 4294 4305 4296 4481 4642
subst 4294 4296 431 4302 4643
subst 4293 4286 431 4644 4639
* 4092 1
= 4646 4164
= 1 4289
= 4289 1
* 427 260
* 4650 431
* 469 396
* 4652 4092
* 1 4092
= 4653 4654
* 469 1
= 4656 4223
spec 66 427 446
spec 4657 260 4658
refl 4651
law 4660
subst 4655 4650 431 4659 4661
= 1 4653
* 4652 1
* 469 4207
= 4664 4665
* 476 5
* 4667 1
* 476 59
= 4668 4669
all 4670
spec 86 427 446
spec 4671 260 4672
spec 4666 431 4673
subst 4663 4651 4287 4674 4661
subst 4649 4651 4104 4662 4675
refl 4287
law 4677
subst 4648 4287 4104 4676 4678
refl 4105
law 4680
subst 4647 4104 4287 4679 4681
subst 4291 431 4286 4645 4682
* 4137 1
* 768 4684
* 4292 4656
= 4685 4686
* 800 59
* 476 1
* 674 4689
= 4688 4690
all 4691
* 535 17
* 4693 59
* 687 70
= 4694 4695
all 4696
all 4697
spec 231 156 446
spec 4698 427 4699
spec 4692 4146 4700
spec 4687 4147 4701
subst 4285 4288 4105 4683 4702
refl 4168
law 4704
subst 4284 4168 4105 4703 4705
refl 4162
law 4707
subst 4283 4105 4168 4706 4708
subst 4167 4170 4153 4281 4709
+ 4159 1
= 4160 4711
refl 4158
law 4713
subst 4712 4103 4106 446 4714
subst 4161 4162 4153 4710 4715
+ 4139 1
* 4093 4717
+ 4159 4259
= 4718 4719
* 4127 8
+ 4128 4265
= 4721 4722
all 4723
spec 74 432 446
spec 4724 4148 4725
spec 4720 1 4726
subst 4156 4158 4153 4716 4727
mp 4154 4155 4728
intro 4729
mp 4145 4150 4730
intro 4731
mp 4136 446 4732
intro 4733
gen 4734
mp 4109 4125 4735
intro 4736
dne 4737
mp 4102 446 4738
intro 4739
gen 4740
mp 4032 4091 4741
intro 4742
dne 4743
mp 4029 446 4744
intro 4745
gen 4746
mp 255 446 4747
intro 4748
dne 4749
intro 4750
intro 4751
intro 4752
intro 4753
gen 4754
gen 4755
gen 4756
gen 4757
mp 279 4019 4758
intro 4759
* 1834 69
= 4761 1
* 112 83
* 112 69
* 127 4764
= 4765 1
* 112 2170
* 133 135
= 1 4768
spec 4364 70 4365
refl 227
law 4771
subst 4769 227 4767 4770 4772
= 4765 1709
= 4764 1
* 17 135
= 1 4776
= 4776 1
= 4776 70
refl 2170
law 4780
subst 4779 70 3425 3581 4781
subst 4778 3962 3825 3983 4782
subst 4777 2170 3825 4783 4781
* 17 64
= 4334 1
* 1 69
= 4343 59
refl 4787
law 4789
subst 4788 69 1863 3730 4790
* 3425 5
spec 3573 5 3574
* 70 5
= 4355 3425
refl 4794
law 4796
subst 4795 70 3425 3581 4797
= 1 4355
spec 3556 5 3586
subst 4799 4794 4785 4800 4797
subst 4786 4794 4792 4798 4801
subst 4786 4792 4787 4793 4802
subst 4786 4787 3825 4791 4803
= 4764 291
refl 83
law 4806
subst 4805 59 64 3549 4807
subst 4775 4785 3825 4804 4808
subst 4775 3825 2170 4784 4809
refl 4763
law 4811
subst 4774 83 2170 4810 4812
subst 4766 4767 227 4773 4813
spec 2573 59 2576
subst 4762 4763 227 4814 4815
gen 4816
gen 4817
gen 4818
gen 4819
mp 232 4760 4820
intro 4821
+ 3629 1
= 4823 69
imp 4824 89
all 4825
imp 4826 89
= 192 3629
imp 4828 89
all 4829
imp 4830 89
= 4823 5
imp 4832 89
all 4833
imp 4834 89
imp 4835 201
imp 4831 4836
imp 108 201
imp 216 4838
all 4839
spec 125 51 446
spec 4840 3629 4841
spec 4837 59 4842
= 51 3629
= 51 1
imp 4845 201
spec 110 51 446
spec 4846 3629 4847
= 1 3629
refl 3629
law 4850
subst 4849 3629 51 3644 4851
mp 4844 4848 4852
mp 4831 4843 4853
= 4823 135
imp 4855 89
all 4856
imp 4857 89
imp 201 4858
imp 423 4859
= 686 2065
imp 4861 89
all 4862
imp 4863 89
imp 108 4864
imp 236 4865
all 4866
spec 702 5 703
spec 4867 51 4868
spec 4860 1 4869
mp 216 4870 446
mp 201 4871 446
mp 4827 4854 4872
intro 4873
intro 4874
gen 4875
gen 4876
mp 224 4822 4877
intro 4878
spec 202 1 446
mp 201 4880 446
* 156 1
* 17 3455
s 4883
= 4882 4884
imp 4885 89
all 4886
imp 4887 89
s 59
* 6 4889
= 4890 206
spec 4886 4889 446
s 64
* 181 4893
* 1 1
* 1 4895
s 4896
= 4894 4897
= 1 17
refl 5
law 4900
subst 4899 5 181 446 4901
s 6
* 6 5
s 4904
* 4903 4905
= 4906 1
+ 4895 4896
+ 4895 4908
+ 4895 4909
+ 1 4910
+ 1 4911
+ 1 4912
+ 51 4913
+ 51 4914
* 181 181
* 181 4916
s 4917
* 6 6
* 6 4919
s 4920
= 1 4921
= 4921 1
+ 4914 51
+ 204 205
+ 204 4925
+ 204 4926
+ 5 4927
+ 5 4928
+ 5 4929
+ 51 4930
+ 4931 51
= 4932 1
+ 4913 51
+ 51 4934
+ 4930 51
+ 51 4936
= 4937 192
= 4936 1
+ 51 4912
+ 1 4940
spec 2702 4912 2704
+ 4912 51
+ 1 4943
+ 4929 51
+ 5 4945
= 4946 8
= 4945 1
+ 51 4911
+ 1 4949
spec 2702 4911 2704
+ 4911 51
+ 1 4952
+ 4928 51
+ 5 4954
= 4955 8
= 4954 1
+ 51 4910
+ 1 4958
spec 2702 4910 2704
+ 4910 51
+ 1 4961
+ 4927 51
+ 5 4963
= 4964 8
= 4963 1
+ 51 4909
+ 4895 4967
+ 204 192
+ 204 1
+ 51 4970
= 4969 4971
+ 3455 8
+ 3455 1
+ 5 4974
= 4973 4975
all 4976
spec 34 4895 446
spec 4977 51 4978
spec 4972 4909 4979
+ 4909 51
+ 4895 4981
+ 4926 51
+ 204 4983
= 4984 4970
= 4983 1
+ 51 4908
+ 4895 4987
spec 4972 4908 4979
+ 4908 51
+ 4895 4990
+ 4925 51
+ 204 4992
= 4993 4970
= 4992 1
+ 51 4896
+ 4895 4996
spec 4972 4896 4979
+ 4896 51
+ 4895 4999
+ 205 51
+ 204 5001
= 5002 4970
+ 205 1
+ 1 205
= 5004 5005
spec 15 4896 446
spec 5006 51 5007
refl 5000
law 5009
subst 5003 4999 4996 5008 5010
+ 4925 1
+ 204 5004
= 5012 5013
+ 3455 5
+ 5015 1
= 5016 4973
all 5017
spec 23 4895 446
spec 5018 4896 5019
spec 5014 51 5020
subst 4995 5000 4997 5011 5021
subst 4995 4997 4987 4998 5022
refl 4991
law 5024
subst 4994 4990 4987 5023 5025
+ 4926 1
+ 204 5012
= 5027 5028
spec 5018 4908 5019
spec 5029 51 5030
subst 4986 4991 4988 5026 5031
subst 4986 4988 4967 4989 5032
refl 4982
law 5034
subst 4985 4981 4967 5033 5035
+ 4927 1
+ 204 5027
= 5037 5038
spec 5018 4909 5019
spec 5039 51 5040
subst 4966 4982 4968 5036 5041
subst 4966 4968 4958 4980 5042
refl 4962
law 5044
subst 4965 4961 4958 5043 5045
+ 4928 1
+ 5 5037
= 5047 5048
spec 22 4910 1140
spec 5049 51 5050
subst 4957 4962 4959 5046 5051
subst 4957 4959 4949 4960 5052
refl 4953
law 5054
subst 4956 4952 4949 5053 5055
+ 4929 1
+ 5 5047
= 5057 5058
spec 22 4911 1140
spec 5059 51 5060
subst 4948 4953 4950 5056 5061
subst 4948 4950 4940 4951 5062
refl 4944
law 5064
subst 4947 4943 4940 5063 5065
+ 4930 1
+ 5 5057
= 5067 5068
spec 22 4912 1140
spec 5069 51 5070
subst 4939 4944 4941 5066 5071
subst 4939 4941 4914 4942 5072
refl 4935
law 5074
subst 4938 4934 4914 5073 5075
+ 4931 1
+ 51 5067
= 5077 5078
spec 3504 4913 3505
spec 5079 51 5080
subst 4933 4935 4915 5076 5081
s 4914
= 1 4932
+ 4914 0
s 5085
+ 4931 0
s 5087
= 5088 181
add0 4914
law 5090
refl 5086
law 5092
subst 5089 5085 4914 5091 5093
addS 4914 0
law 5095
subst 4933 5086 5083 5094 5096
refl 4924
law 5098
subst 5084 4924 5083 5097 5099
= 4921 181
= 4920 1
+ 1 4895
+ 1 5103
+ 51 5104
* 192 5105
+ 5 204
+ 5 5107
+ 51 5108
* 1360 5109
= 5110 1
+ 1 4909
+ 5105 5112
+ 5 4926
+ 5109 5114
= 5115 1
+ 5104 5112
+ 51 5117
+ 5108 5114
+ 51 5119
= 5120 192
= 5119 1
+ 5103 5112
+ 1 5123
+ 5107 5114
+ 5 5125
= 5126 8
= 5125 1
+ 4895 5112
+ 1 5129
+ 204 5114
+ 5 5131
= 5132 8
+ 204 8
+ 5 4970
= 5134 5135
spec 4977 1 4978
spec 5136 4909 5137
refl 5130
law 5139
subst 5133 5129 4911 5138 5140
+ 5107 1
= 5142 5135
spec 22 4895 1140
spec 5143 5112 5144
subst 5128 5130 4912 5141 5145
refl 5124
law 5147
subst 5127 5123 4912 5146 5148
+ 5108 1
+ 5 5142
= 5150 5151
spec 22 5103 1140
spec 5152 5112 5153
subst 5122 5124 4913 5149 5154
refl 5118
law 5156
subst 5121 5117 4913 5155 5157
+ 5109 1
+ 51 5150
= 5159 5160
spec 3504 5104 3505
spec 5161 5112 5162
subst 5116 5118 4914 5158 5163
* 51 5105
* 1 5105
+ 5165 5166
* 51 5109
* 5 5109
+ 5168 5169
= 5170 1
+ 5105 5166
+ 5109 5169
= 5173 5159
= 5169 1
* 1 5104
+ 52 5176
* 5 5108
+ 1192 5178
= 5179 1
+ 1 5176
+ 5 5178
= 5182 8
= 5178 1
* 1 5103
+ 4895 5185
* 5 5107
+ 204 5187
= 5188 4970
* 5 8
+ 204 59
= 5190 5191
spec 73 1 1246
spec 5192 4895 5193
refl 5186
law 5195
subst 5189 5185 4908 5194 5196
spec 5192 5103 5193
subst 5184 5186 4909 5197 5198
refl 5181
law 5200
subst 5183 5176 4909 5199 5201
+ 1 5178
= 5179 5203
refl 5177
law 5205
subst 5204 52 1 1254 5206
subst 5180 5181 5112 5202 5207
spec 1261 5104 1262
subst 5175 5177 5112 5208 5209
refl 5172
law 5211
subst 5174 5166 5112 5210 5212
+ 1 5169
= 5170 5214
= 5168 1
* 51 5104
+ 3629 5217
* 51 5108
+ 3629 5219
= 5220 1
+ 51 5217
+ 51 5219
= 5223 192
= 5219 1
* 51 5103
+ 55 5226
* 51 5107
+ 1671 5228
= 5229 1
+ 1 5226
+ 5 5228
= 5232 8
= 5228 1
* 51 4895
+ 55 5235
* 51 204
+ 1671 5237
= 5238 1
+ 1 5235
+ 5 5237
= 5241 8
spec 56 4895 446
refl 5240
law 5244
subst 5242 5235 4895 5243 5245
+ 1 5237
= 5238 5247
refl 5236
law 5249
subst 5248 55 1 1768 5250
subst 5239 5240 5103 5246 5251
spec 2670 1 2671
spec 2669 4895 5253
subst 5234 5236 5103 5252 5254
refl 5231
law 5256
subst 5233 5226 5103 5255 5257
+ 1 5228
= 5229 5259
refl 5227
law 5261
subst 5260 55 1 1768 5262
subst 5230 5231 5104 5258 5263
spec 2669 5103 5253
subst 5225 5227 5104 5264 5265
refl 5222
law 5267
subst 5224 5217 5104 5266 5268
+ 1 5219
= 5220 5270
refl 5218
law 5272
subst 5271 3629 51 3644 5273
subst 5221 5222 5105 5269 5274
spec 3651 5104 3652
subst 5216 5218 5105 5275 5276
refl 5167
law 5278
subst 5215 5165 5105 5277 5279
subst 5171 5172 5113 5213 5280
spec 1364 1 1365
spec 1363 5105 5282
subst 5111 5167 5113 5281 5283
subst 5111 5113 4914 5164 5284
* 192 4916
* 1360 4919
= 5287 1361
= 4919 1
* 192 192
* 1360 1360
= 5291 1
+ 192 5103
spec 3503 5103 4078
* 1 192
+ 3649 5295
* 51 1360
* 5 1360
+ 5297 5298
= 5299 1
+ 192 5295
+ 1360 5298
= 5302 3502
= 5298 1
+ 52 4895
+ 1192 204
+ 1 204
= 5306 5307
refl 5305
law 5309
subst 5308 52 1 1254 5310
spec 1261 1 1262
subst 5304 5305 5103 5311 5312
refl 5301
law 5314
subst 5303 5295 5103 5313 5315
+ 1 5298
= 5299 5317
= 5297 1
+ 3629 1671
= 5320 1
+ 51 55
+ 51 1671
= 5323 192
refl 5322
law 5325
subst 5324 55 1 1768 5326
+ 1 1671
= 5320 5328
refl 3650
law 5330
subst 5329 3629 51 3644 5331
subst 5321 5322 192 5327 5332
spec 3651 1 3652
subst 5319 3650 192 5333 5334
refl 5296
law 5336
subst 5318 3649 192 5335 5337
subst 5300 5301 5293 5316 5338
spec 1363 192 5282
subst 5292 5296 5293 5339 5340
subst 5292 5293 5105 5294 5341
* 192 181
* 1360 6
= 5344 1361
refl 5343
law 5346
subst 5345 181 192 3403 5347
* 1 6
= 4919 5349
refl 4916
law 5351
subst 5350 181 192 3403 5352
subst 5289 5343 5290 5348 5353
subst 5289 5290 5105 5342 5354
refl 5286
law 5356
subst 5288 4916 5105 5355 5357
* 1 4919
= 4920 5359
refl 4917
law 5361
subst 5360 181 192 3403 5362
subst 5102 5286 5106 5358 5363
subst 5102 5106 4914 5285 5364
refl 4918
law 5366
subst 5101 4917 4914 5365 5367
subst 4923 5083 4924 5100 5368
subst 4923 4924 4915 5082 5369
subst 4922 4918 4915 5370 5367
+ 51 192
+ 51 5103
* 5372 5373
+ 51 1360
+ 51 5107
* 5375 5376
= 5377 1
+ 1 5112
+ 51 5379
+ 5373 5380
+ 5 5114
+ 51 5382
+ 5376 5383
= 5384 1
+ 5103 5380
+ 51 5386
+ 5107 5383
+ 51 5388
= 5389 192
= 5388 1
+ 4895 5380
+ 1 5392
+ 204 5383
+ 5 5394
= 5395 8
= 5394 1
+ 4895 5379
+ 51 5398
+ 204 5382
+ 51 5400
= 5401 192
= 5400 1
spec 5136 5112 5137
subst 5403 5130 4912 5141 5404
refl 5399
law 5406
subst 5402 5398 4912 5405 5407
spec 4972 5379 4979
subst 5397 5399 4940 5408 5409
refl 5393
law 5411
subst 5396 5392 4940 5410 5412
spec 5143 5380 5144
subst 5391 5393 4941 5413 5414
subst 5391 4941 4914 4942 5415
refl 5387
law 5417
subst 5390 5386 4914 5416 5418
+ 5376 1
+ 51 5142
= 5420 5421
spec 3504 5103 3505
spec 5422 5380 5423
subst 5385 5387 4915 5419 5424
* 51 5373
* 192 5373
+ 5426 5427
* 51 5376
* 1360 5376
+ 5429 5430
= 5431 1
+ 5373 5427
+ 5376 5430
= 5434 5420
= 5430 1
+ 1 4908
+ 5373 5437
+ 5 4925
+ 5376 5439
= 5440 1
+ 5103 5437
+ 51 5442
+ 5107 5439
+ 51 5444
= 5445 192
= 5444 1
+ 4895 5437
+ 1 5448
+ 204 5439
+ 5 5450
= 5451 8
spec 5136 4908 5137
refl 5449
law 5454
subst 5452 5448 5112 5453 5455
spec 5143 5437 5144
subst 5447 5449 5379 5456 5457
refl 5443
law 5459
subst 5446 5442 5379 5458 5460
spec 5422 5437 5423
subst 5441 5443 5380 5461 5462
* 1 5373
+ 5426 5464
* 5 5376
+ 5429 5466
= 5467 1
+ 5373 5464
+ 5376 5466
= 5470 5420
= 5466 1
+ 52 5185
+ 1192 5187
= 5474 1
+ 1 5185
+ 5 5187
= 5477 8
refl 5476
law 5479
subst 5478 5185 4908 5194 5480
+ 1 5187
= 5474 5482
refl 5473
law 5484
subst 5483 52 1 1254 5485
subst 5475 5476 5437 5481 5486
spec 1261 5103 1262
subst 5472 5473 5437 5487 5488
refl 5469
law 5490
subst 5471 5464 5437 5489 5491
+ 1 5466
= 5467 5493
= 5429 1
+ 3629 5226
+ 3629 5228
= 5497 1
+ 51 5226
+ 51 5228
= 5500 192
refl 5499
law 5502
subst 5501 5226 5103 5255 5503
= 5497 5259
refl 5496
law 5506
subst 5505 3629 51 3644 5507
subst 5498 5499 5373 5504 5508
spec 3651 5103 3652
subst 5495 5496 5373 5509 5510
refl 5465
law 5512
subst 5494 5426 5373 5511 5513
subst 5468 5469 5438 5492 5514
spec 1363 5373 5282
subst 5436 5465 5438 5515 5516
subst 5436 5438 5380 5463 5517
refl 5433
law 5519
subst 5435 5427 5380 5518 5520
+ 1 5430
= 5431 5522
refl 5428
law 5524
subst 5523 5426 5373 5511 5525
subst 5432 5433 5381 5521 5526
* 5375 1
+ 55 1361
= 5528 5529
spec 1364 192 1365
spec 5530 5373 5531
subst 5378 5428 5381 5527 5532
subst 5378 5381 4915 5425 5533
* 181 1
s 5535
* 5372 5536
* 5375 4905
= 5538 5528
= 4905 1
+ 5103 51
+ 5107 51
= 5542 1
+ 51 4895
+ 1 5544
spec 2702 4895 2704
+ 4895 51
+ 1 5547
+ 204 51
+ 5 5549
= 5550 8
= 4970 5307
spec 15 4895 446
spec 5552 51 5553
refl 5548
law 5555
subst 5551 5547 5544 5554 5556
spec 5143 51 5144
subst 5543 5548 5545 5557 5558
subst 5543 5545 5373 5546 5559
s 5103
= 1 5542
+ 5103 0
s 5563
+ 5107 0
s 5565
= 5566 181
add0 5103
law 5568
refl 5564
law 5570
subst 5567 5563 5103 5569 5571
addS 5103 0
law 5573
subst 5543 5564 5561 5572 5574
refl 5541
law 5576
subst 5562 5541 5561 5575 5577
= 4905 181
= 4904 1
* 192 1
* 1360 5
= 5582 1
+ 55 4895
+ 1671 204
= 5585 5307
refl 5584
law 5587
subst 5586 55 1 1768 5588
spec 1363 1 5282
subst 5583 5584 5103 5589 5590
= 4904 64
refl 5535
law 5593
subst 5592 181 192 3403 5594
subst 5580 5581 5103 5591 5595
refl 5536
law 5597
subst 5579 5535 5103 5596 5598
subst 5540 5561 5541 5578 5599
subst 5540 5541 5373 5560 5600
refl 5537
law 5602
subst 5539 5536 5373 5601 5603
* 1 4905
= 4906 5605
s 181
= 4903 1
+ 192 51
+ 1360 51
= 5610 1
+ 51 3305
+ 51 3272
= 5613 192
refl 5612
law 5615
subst 5614 3305 192 3386 5616
spec 3503 51 4078
subst 5611 5612 5372 5617 5618
s 192
= 1 5610
+ 192 0
s 5622
+ 1360 0
s 5624
= 5625 181
add0 192
law 5627
refl 5623
law 5629
subst 5626 5622 192 5628 5630
addS 192 0
law 5632
subst 5611 5623 5620 5631 5633
refl 5609
law 5635
subst 5621 5609 5620 5634 5636
= 4903 181
refl 5607
law 5639
subst 5638 181 192 3403 5640
subst 5608 5620 5609 5637 5641
subst 5608 5609 5372 5619 5642
* 5607 5536
refl 5644
law 5645
subst 5606 5607 5372 5643 5646
subst 4907 5537 5374 5604 5647
subst 4907 5374 4915 5534 5648
subst 4907 4915 4918 5371 5649
subst 4898 181 5 4902 5650
mp 4891 4892 5651
intro 5652
mp 4888 446 5653
intro 5654
gen 5655
mp 184 4881 5656
intro 5657
dne 5658
intro 5659
gen 5660
mp 212 4879 5661
intro 5662
spec 186 1 446
= 0 1
imp 5665 89
imp 201 5666
spec 177 0 446
spec 5667 1 5668
mp 201 5669 446
subst 3167 1 0 446 3169
mp 5665 5670 5671
intro 5672
mp 180 5664 5673
intro 5674
gen 5675
mp 203 5663 5676
intro 5677
imp 97 196
spec 163 0 446
spec 5679 1 5680
mp 97 5681 2865
gen 5682
mp 197 5678 5683
intro 5684
mp 180 5664 446
= 3363 112
imp 5687 89
all 5688
imp 5689 89
spec 5688 1 446
+ 396 5
= 5692 1
+ 127 17
= 1 5694
refl 146
law 5696
subst 5695 146 17 446 5697
subst 1008 17 146 5698 1015
= 5692 128
+ 51 994
+ 112 181
+ 127 6
= 1 5703
= 5703 1
+ 112 192
+ 127 1360
= 5707 1
+ 51 113
+ 51 1931
= 5710 192
spec 1601 1 1602
refl 5709
law 5713
subst 5711 113 994 5712 5714
+ 127 192
+ 51 128
= 5716 5717
spec 1613 51 1614
spec 5718 1 5719
subst 5708 5709 5701 5715 5720
= 5703 128
refl 5702
law 5723
subst 5722 181 192 3403 5724
subst 5705 5706 5701 5721 5725
subst 5704 5702 5701 5726 5724
+ 2009 1
+ 1341 5
= 5729 1
+ 1341 1
= 5731 5717
spec 3504 112 3505
spec 5732 1 5733
subst 5730 5709 5701 5715 5734
= 5692 13
refl 451
law 5737
subst 5736 260 2009 2235 5738
subst 5693 5728 5701 5735 5739
subst 5693 5701 5702 5727 5740
subst 5700 181 5 4902 5741
subst 5693 146 17 5699 5742
mp 2850 5691 5743
intro 5744
mp 5690 446 5745
intro 5746
gen 5747
mp 184 5686 5748
intro 5749
dne 5750
mp 2853 446 5751
intro 5752
= 112 1
= 112 113
= 1 2221
refl 3332
law 5757
subst 5756 3332 17 4458 5758
subst 5755 0 1 5671 5759
subst 5754 25 5 446 5760
mp 37 446 5761
intro 5762
dne 5763
mp 2853 446 5764
intro 5765
mp 180 5753 5766
intro 5767
dne 5768
mp 2853 446 5769
intro 5770
gen 5771
mp 107 446 5772
intro 5773
dne 5774
intro 5775
intro 5776
gen 5777
gen 5778
mp 191 5685 5779
intro 5780
= 181 0
imp 5782 89
= 6 181
imp 5784 89
all 5785
imp 5786 89
imp 5783 5787
imp 186 5788
all 5789
= 0 0
imp 5791 89
= 0 181
imp 5793 89
all 5794
imp 5795 89
imp 5792 5796
ind 186
refl 0
law 5799
mp 5791 446 5800
intro 5801
dne 5802
intro 5803
mp 5797 5798 5804
= 181 181
spec 5785 1 446
refl 181
law 5808
mp 5806 5807 5809
intro 5810
intro 5811
intro 5812
gen 5813
mp 5790 5805 5814
mp 187 5781 5815
intro 5816
= 157 17
imp 5818 89
all 5819
imp 5820 89
spec 169 5 446
spec 3374 1 3375
spec 2859 5 5823
mp 174 5824 446
spec 110 1 446
spec 109 5 5826
subst 4899 5 1 446 4901
mp 3167 5827 5828
mp 310 5825 5829
mp 5821 5822 5830
intro 5831
intro 5832
gen 5833
gen 5834
mp 178 5817 5835
intro 5836
nz 1
law 5838
+ 5 181
= 5840 3330
+ 1 6
= 5842 3391
= 6 0
imp 5843 5844
+ 1 156
= 5846 13
= 156 5
imp 5847 5848
all 5849
spec 46 181 446
spec 5850 0 5851
spec 5845 5 5852
+ 17 6
= 5854 1
= 1 3332
refl 3330
law 5857
subst 5856 3330 5 3336 5858
subst 4056 5 3330 5859 446
+ 17 1360
= 5861 1
+ 17 192
= 5863 4066
spec 1454 51 1455
spec 5864 1 5865
subst 5862 2701 4053 4064 5866
= 5854 25
refl 5840
law 5869
subst 5868 181 192 3403 5870
subst 5855 2700 4053 5867 5871
subst 5855 4053 7 4076 5872
subst 5855 7 3330 5860 5873
mp 5841 5853 5874
mp 5782 5839 5875
mp 89 446 5876
intro 5877
gen 5878
mp 167 446 5879
intro 5880
dne 5881
intro 5882
gen 5883
mp 170 5837 5884
intro 5885
spec 3358 1 446
+ 260 5
= 5888 181
= 1 146
refl 25
law 5891
subst 5890 25 5 446 5892
subst 4899 5 25 5893 4901
= 5888 1
+ 51 42
s 25
s 146
= 1 5898
= 5898 1
+ 42 51
+ 5 112
+ 5902 51
= 5903 1
+ 1 4057
spec 2702 17 2704
+ 1 3270
+ 5 2217
= 5908 8
refl 5907
law 5910
subst 5909 3270 4057 4453 5911
+ 5902 1
= 5913 1452
spec 22 17 1140
spec 5914 51 5915
subst 5904 5907 5905 5912 5916
subst 5904 5905 5896 5906 5917
s 42
= 1 5903
+ 42 0
s 5921
+ 5902 0
s 5923
= 5924 181
add0 42
law 5926
refl 5922
law 5928
subst 5925 5921 42 5927 5929
addS 42 0
law 5931
subst 5904 5922 5919 5930 5932
refl 5901
law 5934
subst 5920 5901 5919 5933 5935
= 5898 181
spec 4451 1 4452
refl 5897
law 5939
subst 5937 25 42 5938 5940
subst 5900 5919 5901 5936 5941
subst 5900 5901 5896 5918 5942
subst 5899 5897 5896 5943 5940
+ 2009 5
= 5945 1
+ 51 146
= 5947 192
refl 4066
law 5949
subst 5948 25 42 5938 5950
= 5728 5709
spec 3504 17 3505
spec 5952 1 5953
subst 5946 4066 5896 5951 5954
= 5888 13
refl 157
law 5957
subst 5956 156 4057 4468 5958
subst 5895 4065 5896 5955 5959
subst 5895 5896 5897 5944 5960
subst 5889 25 5 5894 5961
mp 158 5887 5962
intro 5963
mp 3360 446 5964
intro 5965
gen 5966
mp 107 446 5967
intro 5968
dne 5969
intro 5970
gen 5971
gen 5972
mp 164 5886 5973
intro 5974
spec 130 1 446
+ 113 5
= 5977 18
= 1932 113
= 1931 112
imp 5979 5980
+ 241 17
+ 5982 1
= 5983 8
= 5982 5
imp 5984 5985
all 5986
spec 40 113 446
spec 5987 17 5988
spec 5981 5 5989
+ 1931 17
= 5991 1
+ 1 5902
+ 5694 5
= 1 5994
= 5994 1
+ 17 127
+ 5997 5
= 5998 1
+ 5 994
spec 32 112 1470
+ 17 1931
= 6002 25
refl 1452
law 6004
subst 6003 113 994 5712 6005
+ 5997 1
+ 17 128
= 6007 6008
spec 1097 112 1098
spec 6009 1 6010
subst 5999 1452 6000 6006 6011
subst 5999 6000 5993 6001 6012
= 5994 13
spec 1601 5 1602
refl 147
law 6016
subst 6014 146 5902 6015 6017
subst 5996 5913 5993 6013 6018
subst 5995 147 5993 6019 6017
+ 994 5
+ 5 127
+ 6022 17
= 6023 1
+ 1 146
+ 5 5694
= 6026 8
refl 6025
law 6028
subst 6027 146 5902 6015 6029
+ 6022 1
= 6031 1622
spec 22 112 1140
spec 6032 5 6033
subst 6024 6025 5993 6030 6034
= 5991 42
refl 5977
law 6037
subst 6036 113 994 5712 6038
subst 5992 6021 5993 6035 6039
subst 5992 5993 147 6020 6040
subst 5992 147 18 446 6041
mp 5978 5990 6042
mp 114 5976 6043
intro 6044
mp 132 446 6045
intro 6046
gen 6047
mp 150 446 6048
intro 6049
dne 6050
intro 6051
gen 6052
gen 6053
gen 6054
mp 155 5975 6055
intro 6056
* 241 112
+ 6058 1
= 6059 133
imp 6060 89
all 6061
imp 6062 89
* 427 127
+ 6064 1
= 6065 6058
imp 6066 89
all 6067
imp 6068 89
+ 1839 1709
+ 6058 6070
= 6071 133
spec 6067 6070 446
+ 1864 64
+ 6064 6074
= 6075 2358
= 1 241
= 1 975
refl 374
law 6079
subst 6078 374 127 446 6080
refl 127
law 6082
subst 6077 127 374 6081 6083
* 975 5
+ 1864 6085
+ 6064 6086
* 975 1
= 6087 6088
= 1 1931
refl 113
law 6091
subst 6090 113 17 446 6092
subst 1008 17 113 6093 1015
= 6087 1
+ 1839 1980
+ 1021 6096
+ 64 6097
* 374 113
* 975 1931
= 1 6100
= 6100 1
+ 5 241
* 6103 994
+ 17 427
* 6105 6022
= 6106 1
+ 64 1839
+ 1021 1980
+ 6108 6109
+ 1863 1864
* 127 427
+ 1040 6112
+ 6111 6113
= 6114 1
+ 1839 6109
+ 64 6116
+ 1864 6113
+ 1863 6118
= 6119 1882
+ 1864 1067
+ 1040 3489
= 6121 6122
spec 4512 1021 4513
spec 6123 1980 6124
refl 6117
law 6126
subst 6120 6116 6097 6125 6127
+ 6111 1
+ 1863 3489
= 6129 6130
spec 2000 1839 2001
spec 6131 6109 6132
subst 6115 6117 6098 6128 6133
* 5 994
* 241 994
+ 6135 6136
* 17 6022
* 427 6022
+ 6138 6139
= 6140 1
+ 6108 6136
+ 6111 6139
= 6143 6129
= 6139 1
+ 1357 6058
+ 1682 6064
= 6147 1
+ 1021 6058
+ 1040 6064
= 6150 1067
spec 1689 112 1690
refl 6149
law 6153
subst 6151 6058 1980 6152 6154
+ 1 6064
= 6147 6156
refl 6146
law 6158
subst 6157 1357 1021 1691 6159
subst 6148 6149 6109 6155 6160
* 427 8
+ 1682 1688
= 6162 6163
* 469 8
* 469 5
+ 6166 4656
= 6165 6167
all 6168
spec 74 241 446
spec 6169 1 6170
spec 6164 112 6171
subst 6145 6146 6109 6161 6172
refl 6142
law 6174
subst 6144 6136 6109 6173 6175
+ 1 6139
= 6140 6177
= 6138 1
+ 59 1839
+ 69 1864
= 6181 4330
refl 6180
law 6183
subst 6182 59 64 3549 6184
spec 1209 1 1210
spec 72 112 6186
subst 6179 6180 6108 6185 6187
refl 6137
law 6189
subst 6178 6135 6108 6188 6190
subst 6141 6142 6110 6176 6191
* 6105 1
+ 70 1688
= 6193 6194
* 146 1
+ 291 59
= 6196 6197
all 6198
spec 80 5 446
spec 6199 241 6200
spec 6195 994 6201
subst 6107 6137 6110 6192 6202
subst 6107 6110 6098 6134 6203
* 6103 113
* 6105 1931
= 6206 6193
refl 6205
law 6208
subst 6207 113 994 5712 6209
* 1 1931
= 6100 6211
spec 1303 5 1304
refl 6099
law 6214
subst 6212 374 6103 6213 6215
subst 6102 6205 6104 6210 6216
subst 6102 6104 6098 6204 6217
subst 6101 6099 6098 6218 6215
+ 1021 1839
+ 64 6220
+ 1980 6221
+ 1040 1864
+ 1863 6223
+ 6112 6224
= 6225 1
+ 1980 6220
+ 64 6227
+ 6112 6223
+ 1863 6229
= 6230 1882
= 6229 1
+ 1980 1839
+ 1021 6233
+ 6112 1864
+ 1040 6235
= 6236 1067
+ 6112 1
+ 1 6112
= 6238 6239
spec 15 1980 446
spec 6240 1839 6241
refl 6234
law 6243
subst 6237 6233 6096 6242 6244
+ 6112 1067
+ 1040 6238
= 6246 6247
* 241 469
+ 6249 8
+ 6249 1
+ 5 6251
= 6250 6252
all 6253
spec 34 1980 446
spec 6254 1021 6255
spec 6248 1839 6256
subst 6232 6234 6097 6245 6257
refl 6228
law 6259
subst 6231 6227 6097 6258 6260
+ 6112 1882
+ 1863 6238
= 6262 6263
spec 6254 64 6255
spec 6264 6220 6265
subst 6226 6228 6098 6261 6266
* 374 1
+ 1839 6268
+ 1980 6269
+ 6112 6086
= 6271 6238
= 6086 1
+ 64 1021
+ 1839 6274
+ 1863 1040
+ 1864 6276
= 6277 1
+ 1839 1021
+ 64 6279
+ 1864 1040
+ 1863 6281
= 6282 1882
spec 4331 1021 4332
refl 6280
law 6285
subst 6283 6279 6220 6284 6286
+ 1864 1882
= 6288 6130
spec 4512 64 4513
spec 6289 1021 6290
subst 6278 6280 6221 6287 6291
= 6086 3489
= 6085 1
* 6103 1
* 6105 5
= 6296 1
+ 59 1357
+ 69 1682
= 6299 1
+ 64 1357
+ 1863 1682
= 6302 1882
refl 6301
law 6304
subst 6303 1357 1021 1691 6305
= 6299 1695
refl 6298
law 6308
subst 6307 59 64 3549 6309
subst 6300 6301 6274 6306 6310
spec 6195 1 6201
subst 6297 6298 6274 6311 6312
= 6085 64
refl 6268
law 6315
subst 6314 374 6103 6213 6316
subst 6294 6295 6274 6313 6317
refl 6269
law 6319
subst 6293 6268 6274 6318 6320
subst 6273 6275 6221 6292 6321
refl 6270
law 6323
subst 6272 6269 6221 6322 6324
+ 1 6086
= 6087 6326
+ 6058 6269
refl 6328
law 6329
subst 6327 6058 1980 6152 6330
subst 6095 6270 6222 6325 6331
subst 6095 6222 6098 6267 6332
subst 6095 6098 6099 6219 6333
subst 6089 113 17 6094 6334
subst 6076 374 127 6084 6335
mp 6072 6073 6336
intro 6337
mp 6069 446 6338
intro 6339
gen 6340
mp 116 446 6341
intro 6342
dne 6343
mp 6063 446 6344
intro 6345
gen 6346
mp 131 446 6347
intro 6348
dne 6349
intro 6350
intro 6351
gen 6352
gen 6353
gen 6354
gen 6355
mp 145 6057 6356
intro 6357
= 590 112
imp 6359 89
all 6360
imp 6361 89
= 1621 17
spec 6360 8 446
+ 241 18
= 6365 1
= 6365 13
= 1 5982
refl 1931
law 6369
subst 6368 1931 112 446 6370
refl 112
law 6372
subst 3105 112 1931 6371 6373
+ 1 6022
+ 5982 5
= 1 6376
= 6376 1
+ 17 241
+ 6379 5
= 6380 1
+ 5 1144
spec 32 127 1470
+ 17 374
= 6384 25
spec 1375 1 1376
refl 1622
law 6387
subst 6385 128 1144 6386 6388
+ 6379 1
+ 17 590
= 6390 6391
spec 1097 127 1098
spec 6392 1 6393
subst 6381 1622 6382 6389 6394
subst 6381 6382 6375 6383 6395
= 6376 13
spec 1375 5 1376
refl 1932
law 6399
subst 6397 1931 6022 6398 6400
subst 6378 6031 6375 6396 6401
subst 6377 1932 6375 6402 6400
+ 127 13
+ 241 1150
= 6405 1
+ 1 1931
+ 5 5982
= 6408 8
refl 6407
law 6410
subst 6409 1931 6022 6398 6411
+ 427 8
+ 5 634
= 6413 6414
all 6415
spec 34 127 446
spec 6416 1 6417
spec 1612 5 6418
subst 6406 6407 6375 6412 6419
= 6365 590
refl 1621
law 6422
subst 6421 8 13 1412 6423
subst 6366 6404 6375 6420 6424
subst 6366 6375 1932 6403 6425
subst 6367 1931 112 6374 6426
subst 6366 113 17 6094 6427
mp 6363 6364 6428
intro 6429
mp 6362 446 6430
intro 6431
gen 6432
mp 116 446 6433
intro 6434
dne 6435
mp 600 446 6436
intro 6437
gen 6438
mp 116 446 6439
intro 6440
dne 6441
intro 6442
intro 6443
gen 6444
gen 6445
gen 6446
mp 126 6358 6447
intro 6448
= 3330 1
spec 106 0 446
= 3332 1
subst 6452 5 1 446 3336
mp 6450 6451 6453
intro 6454
intro 6455
gen 6456
gen 6457
mp 111 6449 6458
intro 6459
= 3305 181
spec 100 51 446
= 1 6
subst 6463 181 192 3403 5809
subst 3390 192 181 6464 3386
mp 6461 6462 6465
intro 6466
gen 6467
mp 103 6460 6468
intro 6469
spec 95 1 446
spec 3 1 446
mp 3 6471 6472
intro 6473
gen 6474
mp 98 6470 6475
intro 6476
= 3391 1
spec 90 0 446
mp 6478 6479 3395
intro 6480
gen 6481
mp 93 6477 6482
intro 6483
* 69 181
* 5 181
* 17 6486
= 6485 6487
imp 84 6488
all 6489
* 59 0
* 1 0
* 5 6492
= 6491 6493
ind 84
* 69 0
= 6496 1
* 5 0
* 17 0
= 6499 70
= 1 6498
mul0 1
law 6502
refl 6492
law 6504
subst 6501 6492 0 6503 6505
refl 6498
law 6507
subst 6500 0 6492 6506 6508
= 1 6499
mul0 5
law 6511
subst 6510 6498 0 6512 6508
subst 5665 6498 6493 6509 6513
mul0 59
law 6515
subst 6497 0 6493 6514 6516
mp 6494 6495 6517
* 225 6
= 6519 1
+ 82 69
* 225 5
+ 6522 225
= 6523 1
+ 83 69
+ 4764 225
= 6526 1
+ 59 5
* 17 6528
+ 69 17
* 112 6530
= 6531 291
* 17 6
= 1 6533
mulS 5 1
law 6535
refl 6486
law 6537
subst 6534 6486 6528 6536 6538
refl 6529
law 6540
subst 6532 6528 6486 6539 6541
= 1 6531
+ 69 1
* 112 6544
+ 4764 291
= 6545 6546
spec 2068 59 2069
spec 6547 5 6548
subst 6543 6529 6525 6549 6541
subst 6527 6529 6487 6542 6550
= 6523 3854
refl 6521
law 6553
subst 6552 82 83 446 6554
subst 6524 6525 6487 6551 6555
mulS 69 1
law 6557
subst 6520 6521 6487 6556 6558
intro 6559
gen 6560
mp 6490 6518 6561
gen 6562
gen 6563
mp 87 6484 6564
intro 6565
+ 112 17
* 6567 5
= 6568 1
* 1 18
* 5 6567
= 6571 1
+ 3425 64
+ 1839 1863
= 6574 1
+ 70 64
+ 135 1863
+ 135 1
= 6577 6578
spec 66 1 446
spec 65 5 6580
refl 6576
law 6582
subst 6579 64 59 6581 6583
+ 1 1863
= 6574 6585
spec 65 17 6580
refl 6573
law 6588
subst 6586 3425 70 6587 6589
subst 6575 6576 77 6584 6590
* 5 113
+ 1839 59
= 6592 6593
spec 73 17 1246
spec 6594 5 6595
subst 6572 6573 77 6591 6596
* 6567 1
* 1 6567
= 6598 6599
spec 66 18 446
spec 6600 1 6601
subst 6569 6570 77 6597 6602
gen 6603
gen 6604
gen 6605
mp 81 6566 6606
intro 6607
* 17 5840
* 17 181
+ 69 6610
= 6609 6611
imp 72 6612
all 6613
* 5 3391
+ 59 6498
= 6615 6616
ind 72
* 17 3330
= 6619 1
= 69 1
+ 59 0
+ 69 0
= 6623 6544
refl 6622
law 6625
subst 6624 0 6498 6513 6626
= 1 6623
add0 59
law 6629
subst 6628 6622 59 6630 6626
subst 6621 6622 6616 6627 6631
= 6619 70
refl 6615
law 6634
subst 6633 3391 1 3395 6635
subst 6620 59 6616 6632 6636
mp 6617 6618 6637
* 112 5854
= 6639 1
* 17 9
s 18
* 112 6642
= 6643 1
+ 68 17
* 112 18
+ 6646 112
= 6647 1
+ 71 17
+ 225 135
+ 6650 112
= 6651 1
+ 70 17
+ 69 6653
+ 135 112
+ 225 6655
+ 225 1
= 6656 6657
* 112 6
= 1 6659
mulS 17 1
law 6661
refl 6610
law 6663
subst 6660 6610 6653 6662 6664
refl 6654
law 6666
subst 6658 6653 6610 6665 6667
+ 6650 1
+ 225 6578
= 6669 6670
+ 1834 5
+ 6672 1
+ 1834 8
= 6673 6674
all 6675
spec 23 69 446
spec 6676 70 6677
spec 6671 17 6678
subst 6652 6654 6611 6668 6679
= 6647 994
refl 6645
law 6682
subst 6681 68 71 446 6683
subst 6648 6649 6611 6680 6684
mulS 17 8
law 6686
subst 6644 6645 6611 6685 6687
= 6639 291
addS 5 1
law 6690
refl 6609
law 6692
subst 6689 5840 9 6691 6693
subst 6640 6641 6611 6688 6694
intro 6695
gen 6696
mp 6614 6638 6697
gen 6698
gen 6699
mp 75 6608 6700
intro 6701
* 181 5
= 6486 6703
imp 65 6704
all 6705
= 6492 48
ind 65
= 6498 1
* 0 5
= 1 6710
spec 49 1 446
refl 48
law 6713
subst 6711 48 0 6712 6714
subst 6709 0 48 6715 6503
mp 6707 6708 6716
= 6533 1
= 6530 1
+ 64 5
* 6 17
= 1 6721
spec 62 1 446
spec 61 5 6723
refl 6703
law 6725
subst 6722 6703 6720 6724 6726
= 6530 42
refl 6528
law 6729
subst 6728 59 64 446 6730
subst 6719 6720 6703 6727 6731
subst 6718 6528 6703 6732 6536
intro 6733
gen 6734
mp 6706 6717 6735
gen 6736
mp 67 6702 6737
intro 6738
* 6 181
+ 6486 181
= 6740 6741
imp 61 6742
all 6743
* 181 0
+ 6492 0
= 6745 6746
ind 61
* 6 0
= 6749 1
+ 6498 0
= 1 6751
add0 6492
law 6753
refl 6746
law 6755
subst 6752 6746 6492 6754 6756
subst 5665 6492 6746 6757 6506
mul0 181
law 6759
subst 6750 0 6746 6758 6760
mp 6747 6748 6761
* 156 6
= 6763 1
+ 58 6
+ 4295 156
= 6766 1
+ 60 6
+ 69 5
+ 6769 156
= 6770 1
+ 60 5
s 6772
+ 6769 17
s 6774
= 6775 1
+ 6528 1
s 6777
+ 6530 5
s 6779
= 6780 1
+ 6528 181
+ 6530 6
= 6783 5842
refl 6782
law 6785
subst 6784 6528 6486 6539 6786
= 1 6783
addS 6528 1
law 6789
subst 6788 6782 6778 6790 6786
subst 6781 6782 6741 6787 6791
= 6775 181
+ 6769 1
+ 6544 5
= 6794 6795
+ 344 1
+ 6657 5
= 6797 6798
all 6799
spec 29 59 446
spec 6800 1 6801
spec 6796 5 6802
refl 6773
law 6804
subst 6793 6772 6777 6803 6805
subst 6776 6778 6741 6792 6806
addS 60 5
law 6808
subst 6771 6773 6741 6807 6809
= 6766 5846
refl 6765
law 6812
subst 6811 58 60 446 6813
subst 6767 6768 6741 6810 6814
mulS 6 1
law 6816
subst 6764 6765 6741 6815 6817
intro 6818
gen 6819
mp 6744 6762 6820
gen 6821
mp 63 6739 6822
intro 6823
* 51 181
= 6825 181
imp 56 6826
all 6827
* 51 0
= 6829 0
ind 56
mul0 51
law 6832
mp 6830 6831 6833
* 51 6
= 6835 1
+ 55 51
+ 1671 51
= 6838 1
+ 55 0
s 6840
+ 1671 0
s 6842
= 6843 1
s 55
s 1671
= 6846 181
refl 6845
law 6848
subst 6847 55 1 446 6849
= 6843 181
add0 55
law 6852
refl 6841
law 6854
subst 6851 6840 55 6853 6855
subst 6844 6845 181 6850 6856
addS 55 0
law 6858
subst 6839 6841 181 6857 6859
mulS 51 1
law 6861
subst 6836 6837 181 6860 6862
intro 6863
gen 6864
mp 6828 6834 6865
mp 57 6824 6866
intro 6867
= 1192 1
+ 6492 1
+ 6498 5
= 6871 1
= 6871 13
refl 6870
law 6874
subst 6873 6492 0 6503 6875
subst 6872 2 1 6472 6876
mulS 1 0
law 6878
subst 6869 6870 1 6877 6879
gen 6880
mp 54 6868 6881
intro 6882
* 0 181
= 6884 0
imp 49 6885
all 6886
* 0 0
= 6888 0
ind 49
mul0 0
law 6891
mp 6889 6890 6892
* 0 6
= 6894 1
+ 48 0
+ 6710 0
= 6897 1
add0 48
law 6899
subst 6898 48 0 446 6900
mulS 0 1
law 6902
subst 6895 6896 0 6901 6903
intro 6904
gen 6905
mp 6887 6893 6906
mp 50 6883 6907
intro 6908
= 113 25
= 112 17
imp 6910 6911
= 128 8
= 127 5
imp 6913 6914
all 6915
spec 40 17 446
spec 6916 5 6917
spec 6912 1 6918
= 146 1
= 5902 1
spec 14 5 3385
subst 6921 13 8 6922 446
subst 6920 42 8 6923 5938
mp 36 6919 6924
intro 6925
gen 6926
gen 6927
gen 6928
mp 47 6909 6929
intro 6930
+ 17 181
= 6932 5840
imp 6933 37
imp 38 6934
all 6935
= 3330 3391
imp 6937 104
ind 38
= 17 1
subst 6452 3391 1 3395 446
subst 6940 3330 1 6941 5859
intro 6942
mp 6938 6939 6943
= 5897 9
inj 25 8
law 6946
+ 112 6
= 6948 1
subst 6949 5840 9 6691 446
= 1 6948
addS 17 1
law 6952
refl 6932
law 6954
subst 6951 6932 5897 6953 6955
subst 5900 6932 9 6950 6956
mp 6945 6947 6957
mp 36 446 6958
intro 6959
intro 6960
gen 6961
mp 6936 6944 6962
gen 6963
gen 6964
mp 41 6931 6965
intro 6966
+ 112 18
= 6968 1
+ 6567 5
= 6970 1
+ 1150 1
+ 17 112
+ 6973 1
= 6974 1909
spec 1097 17 1098
spec 6975 1 6976
= 6970 13
spec 4451 5 4452
refl 19
law 6980
subst 6978 18 1150 6979 6981
subst 6971 6972 31 6977 6982
= 1 6970
+ 6567 1
= 6985 1908
spec 1934 5 1935
spec 6986 1 6987
subst 6984 19 20 6988 6981
subst 6969 19 31 6983 6989
gen 6990
gen 6991
gen 6992
mp 35 6967 6993
intro 6994
+ 17 13
+ 146 17
= 1 6997
spec 1934 1 1935
spec 1096 5 6999
refl 26
law 7001
subst 6998 26 6996 7000 7002
= 6968 113
refl 20
law 7005
subst 7004 8 13 1412 7006
subst 6969 6996 26 7003 7007
subst 6971 20 26 7008 6988
gen 7009
gen 7010
gen 7011
mp 30 6995 7012
intro 7013
+ 18 181
+ 17 5840
= 7015 7016
imp 21 7017
all 7018
+ 8 0
+ 5 3391
= 7020 7021
ind 21
+ 18 0
= 7024 1
= 18 25
= 1 3330
refl 3391
law 7028
subst 7027 3391 1 3395 7029
refl 8
law 7031
subst 7026 1 3391 7030 7032
add0 8
law 7034
subst 7025 8 7021 7033 7035
mp 7022 7023 7036
+ 6567 6
= 7038 1
s 19
s 6970
= 7041 1
s 20
s 6968
= 7044 1
+ 17 9
+ 112 6642
= 7047 113
= 1 5854
subst 7049 5840 9 6691 5870
refl 7046
law 7051
subst 7048 9 5840 7050 7052
= 1 7047
addS 17 8
law 7055
subst 7054 7046 7043 7056 7052
subst 7045 7046 7016 7053 7057
= 7041 181
refl 7040
law 7060
subst 7059 19 20 446 7061
subst 7042 7043 7016 7058 7062
addS 18 1
law 7064
subst 7039 7040 7016 7063 7065
intro 7066
gen 7067
mp 7019 7037 7068
gen 7069
gen 7070
mp 24 7014 7071
intro 7072
= 5840 4048
imp 14 7074
all 7075
= 3391 2
ind 14
+ 0 5
= 1 7079
refl 2
law 7081
subst 7080 2 1 6472 7082
subst 6450 1 2 7083 3395
mp 7077 7078 7084
= 6642 1
s 13
= 1 4051
spec 11 1 446
spec 10 5 7089
subst 7088 4048 7087 7090 4082
= 6642 181
refl 9
law 7093
subst 7092 8 13 446 7094
subst 7086 7087 4048 7091 7095
subst 5855 9 4048 7096 6691
intro 7097
gen 7098
mp 7076 7085 7099
gen 7100
mp 16 7073 7101
intro 7102
+ 6 181
s 5840
= 7104 7105
imp 10 7106
all 7107
+ 181 0
= 7109 3392
ind 10
+ 6 0
= 7112 1
subst 5784 1 3391 7030 5809
add0 181
law 7115
subst 7113 181 3392 7114 7116
mp 7110 7111 7117
+ 156 6
= 7119 1
s 7
s 4054
= 7122 1
s 9
s 6642
= 7125 181
refl 7124
law 7127
subst 7126 9 5840 7050 7128
= 7122 181
refl 7121
law 7131
subst 7130 7 9 446 7132
subst 7123 7124 7105 7129 7133
addS 6 1
law 7135
subst 7120 7121 7105 7134 7136
intro 7137
gen 7138
mp 7108 7118 7139
gen 7140
mp 12 7103 7141
intro 7142
+ 0 181
= 7144 181
imp 3 7145
all 7146
+ 0 0
= 7148 0
ind 3
add0 0
law 7151
mp 7149 7150 7152
+ 0 6
= 7154 1
s 2
s 7079
= 7157 181
refl 7156
law 7159
subst 7158 2 1 446 7160
addS 0 1
law 7162
subst 7155 7156 181 7161 7163
intro 7164
gen 7165
mp 7147 7153 7166
mp 4 7143 7167"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 1 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False)))) → (((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n4 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, ((n4 + n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n1))))) → ((∃ n4 : Nat, ((n3 + n4) = n1)) → (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n4 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6))))))))))))))))) :=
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
