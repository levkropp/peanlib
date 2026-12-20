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
v n0
+ 0 1
* 0 0
= 2 3
bot
imp 4 5
all 6
imp 7 5
all 8"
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
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 2 5
imp 73 68
all 74
imp 75 68
all 76
= 5 1
= 25 5
imp 79 68
all 80
imp 81 68
imp 78 82
all 83
all 84
v n3
+ 86 1
= 87 17
imp 88 68
all 89
imp 90 68
= 87 5
imp 92 68
all 93
imp 94 68
imp 82 95
imp 91 96
all 97
all 98
all 99
v n4
+ 101 1
= 102 86
imp 103 68
all 104
imp 105 68
* 101 17
+ 107 1
* 86 5
= 108 109
imp 110 68
all 111
imp 112 68
imp 82 113
imp 106 114
all 115
all 116
all 117
all 118
= 1 0
imp 120 68
s 1
= 5 122
imp 123 68
all 124
imp 125 68
imp 121 126
all 127
imp 78 68
s 17
+ 130 1
= 131 5
imp 132 68
all 133
imp 134 68
imp 129 135
imp 82 136
all 137
all 138
* 5 5
= 8 140
imp 141 68
all 142
imp 143 68
hyp
* 5 39
+ 146 1
= 147 140
imp 148 68
all 149
imp 150 68
= 8 146
imp 152 68
all 153
imp 154 68
* 17 39
= 25 156
imp 157 68
all 158
imp 159 68
+ 156 1
= 161 5
imp 162 68
all 163
imp 164 68
imp 165 82
imp 160 166
* 1 1
spec 99 1 145
spec 98 40 169
spec 167 168 170
= 1 40
spec 84 1 145
spec 83 40 173
= 1 146
spec 41 1 145
refl 40
law 177
subst 175 40 1 176 178
mp 172 174 179
mp 155 171 180
+ 140 1
= 182 140
imp 183 68
all 184
imp 185 68
* 17 17
= 161 187
imp 188 68
all 189
imp 190 68
+ 187 1
= 192 5
imp 193 68
all 194
imp 195 68
imp 196 165
imp 191 197
* 86 39
+ 199 1
= 200 17
imp 201 68
all 202
imp 203 68
= 200 5
imp 205 68
all 206
imp 207 68
imp 82 208
imp 204 209
all 210
spec 99 40 145
spec 211 168 212
spec 198 168 213
+ 39 1
= 215 5
imp 216 68
all 217
imp 218 68
= 25 17
imp 220 68
all 221
imp 222 68
= 161 54
imp 224 68
all 225
imp 226 68
imp 219 227
imp 223 228
= 87 86
imp 230 68
all 231
imp 232 68
* 86 17
+ 234 1
= 235 109
imp 236 68
all 237
imp 238 68
imp 82 239
imp 233 240
all 241
spec 118 1 145
spec 117 1 243
spec 242 39 244
spec 229 1 245
spec 71 1 145
mp 71 246 247
= 0 1
imp 249 68
imp 250 219
imp 76 251
spec 138 0 145
spec 252 1 253
spec 76 1 145
mp 76 254 255
refl 0
law 257
subst 120 0 1 145 258
mp 120 145 259
intro 260
mp 250 256 261
mp 219 248 262
mp 151 214 263
= 168 168
= 140 1
imp 266 196
spec 84 168 145
spec 267 168 268
refl 168
law 270
mp 265 269 271
mp 186 264 272
mp 151 181 273
mp 144 145 274
intro 275
= 1 168
spec 83 168 173
= 1 5
refl 1
law 280
subst 279 1 0 145 281
* 0 0
= 1 283
mul0 0
law 285
refl 283
law 287
subst 284 283 0 286 288
subst 277 0 1 282 289
mp 277 278 290
mp 144 145 291
intro 292
mp 121 276 293
intro 294
dne 295
gen 296
intro 297
s 86
+ 299 1
= 300 17
imp 301 68
all 302
imp 303 68
spec 127 1 145
mp 121 305 145
s 101
+ 307 1
= 308 86
imp 309 68
all 310
imp 311 68
spec 310 1 145
+ 307 5
= 314 1
+ 86 5
= 1 86
+ 101 17
= 1 318
refl 316
law 320
subst 319 316 17 145 321
refl 17
law 323
subst 317 17 316 322 324
= 314 102
= 1 17
refl 5
law 328
subst 327 5 122 145 329
+ 1 86
+ 39 331
+ 86 122
+ 101 6
= 1 334
= 334 1
+ 86 215
+ 39 5
+ 101 338
= 339 1
+ 39 87
+ 101 5
+ 39 342
= 343 215
+ 1 101
= 102 345
spec 15 86 145
spec 346 1 347
refl 341
law 349
subst 344 87 331 348 350
+ 101 215
+ 39 102
= 352 353
v n5
+ 355 8
+ 355 1
+ 5 357
= 356 358
all 359
spec 34 86 145
spec 360 39 361
spec 354 1 362
subst 340 341 332 351 363
= 334 102
= 6 1
+ 1 39
spec 15 1 145
spec 14 39 368
+ 5 39
= 1 370
= 370 1
+ 1 0
s 373
+ 5 0
s 375
= 376 122
add0 1
law 378
refl 374
law 380
subst 377 373 1 379 381
addS 1 0
law 383
subst 372 374 122 382 384
refl 367
law 386
subst 371 367 122 385 387
subst 366 367 215 369 388
refl 333
law 390
subst 365 122 215 389 391
subst 336 337 332 364 392
subst 335 333 332 393 391
+ 39 86
+ 395 1
+ 39 101
+ 397 5
= 398 1
+ 397 1
= 400 353
+ 338 1
+ 39 8
= 402 403
all 404
spec 23 39 145
spec 405 86 406
spec 401 1 407
subst 399 341 332 351 408
= 314 13
= 307 1
+ 86 39
spec 346 39 347
+ 101 39
= 1 414
= 414 1
+ 86 0
s 417
+ 101 0
s 419
= 420 122
add0 86
law 422
refl 418
law 424
subst 421 417 86 423 425
addS 86 0
law 427
subst 416 418 299 426 428
refl 412
law 430
subst 415 412 299 429 431
subst 411 412 395 413 432
refl 300
law 434
subst 410 299 395 433 435
subst 315 396 332 409 436
subst 315 332 333 394 437
subst 326 122 5 330 438
subst 315 316 17 325 439
mp 301 313 440
intro 441
mp 312 145 442
intro 443
gen 444
mp 125 306 445
intro 446
dne 447
mp 304 145 448
intro 449
= 17 5
= 86 1
= 86 87
= 1 417
+ 17 0
add0 17
law 456
refl 455
law 458
subst 454 455 17 457 459
subst 453 0 1 282 460
subst 452 25 5 145 461
mp 451 145 462
intro 463
dne 464
mp 304 145 465
intro 466
mp 121 450 467
intro 468
dne 469
mp 304 145 470
intro 471
gen 472
mp 81 145 473
intro 474
dne 475
intro 476
intro 477
gen 478
gen 479
mp 139 298 480
intro 481
= 122 0
imp 483 68
= 6 122
imp 485 68
all 486
imp 487 68
imp 484 488
imp 127 489
all 490
= 0 0
imp 492 68
= 0 122
imp 494 68
all 495
imp 496 68
imp 493 497
ind 127
mp 492 145 258
intro 500
dne 501
intro 502
mp 498 499 503
= 122 122
spec 486 1 145
refl 122
law 507
mp 505 506 508
intro 509
intro 510
intro 511
gen 512
mp 491 504 513
mp 128 482 514
intro 515
* 355 86
+ 517 1
= 518 107
imp 519 68
all 520
imp 521 68
v n6
* 523 101
+ 524 1
= 525 517
imp 526 68
all 527
imp 528 68
* 5 86
* 101 1
+ 530 531
+ 517 532
= 533 107
spec 527 532 145
* 17 101
+ 536 49
+ 524 537
* 1 86
= 538 539
+ 355 5
= 1 355
+ 523 17
= 1 543
refl 541
law 545
subst 544 541 101 145 546
refl 101
law 548
subst 542 101 541 547 549
* 543 5
+ 536 551
+ 524 552
* 543 1
= 553 554
= 1 342
refl 87
law 557
subst 556 87 17 145 558
subst 317 17 87 559 324
= 553 1
* 1 355
* 86 355
+ 530 563
+ 562 564
+ 49 565
* 541 87
* 543 342
= 1 568
= 568 1
+ 5 355
* 571 331
+ 17 523
+ 5 101
* 573 574
= 575 1
+ 49 530
+ 562 563
+ 577 578
* 5 17
+ 580 536
* 5 523
* 101 523
+ 582 583
+ 581 584
= 585 1
+ 530 578
+ 49 587
+ 536 584
+ 580 589
+ 580 1
= 590 591
+ 582 1
+ 536 593
+ 536 1
+ 582 595
= 594 596
+ 563 8
+ 563 1
+ 5 599
= 598 600
all 601
spec 34 530 145
spec 602 562 603
spec 597 563 604
refl 588
law 606
subst 592 587 565 605 607
+ 581 1
+ 580 595
= 609 610
* 17 86
+ 612 5
+ 613 1
+ 612 8
= 614 615
all 616
spec 23 49 145
spec 617 530 618
spec 611 578 619
subst 586 588 566 608 620
* 5 331
* 355 331
+ 622 623
* 17 574
* 523 574
+ 625 626
= 627 1
+ 577 623
+ 581 626
= 630 609
= 626 1
* 355 1
+ 633 517
* 523 5
+ 635 524
= 636 1
+ 562 517
+ 582 524
= 639 593
* 523 1
* 1 523
= 641 642
spec 51 355 145
spec 643 86 644
refl 638
law 646
subst 640 517 563 645 647
+ 1 524
= 636 649
spec 643 1 644
refl 634
law 652
subst 650 633 562 651 653
subst 637 638 578 648 654
* 523 8
+ 635 641
= 656 657
v n7
* 659 8
* 659 5
* 659 1
+ 661 662
= 660 663
all 664
spec 59 355 145
spec 665 1 666
spec 658 86 667
subst 632 634 578 655 668
refl 629
law 670
subst 631 623 578 669 671
+ 1 626
= 627 673
= 625 1
+ 44 530
+ 54 536
+ 1 536
= 677 678
* 1 17
= 55 680
spec 51 5 145
spec 681 1 682
refl 676
law 684
subst 679 44 49 683 685
* 86 8
* 86 1
+ 109 688
= 687 689
all 690
spec 59 5 145
spec 691 1 692
spec 57 86 693
subst 675 676 577 686 694
refl 624
law 696
subst 674 622 577 695 697
subst 628 629 579 672 698
* 573 1
+ 55 641
= 700 701
* 316 1
+ 688 44
= 703 704
all 705
spec 65 5 145
spec 706 355 707
spec 702 331 708
subst 576 624 579 699 709
subst 576 579 566 621 710
* 571 87
* 573 342
= 713 700
refl 712
law 715
subst 714 87 331 348 716
* 1 342
= 568 718
+ 523 1
+ 1 523
= 720 721
spec 15 355 145
spec 722 5 723
refl 567
law 725
subst 719 541 571 724 726
subst 570 712 572 717 727
subst 570 572 566 711 728
subst 569 567 566 729 726
+ 562 530
+ 49 731
+ 563 732
+ 582 536
+ 580 734
+ 583 735
= 736 1
+ 563 731
+ 49 738
+ 583 734
+ 580 740
= 741 591
= 740 1
+ 563 530
+ 562 744
+ 583 536
+ 582 746
= 747 593
+ 583 1
+ 1 583
= 749 750
spec 15 563 145
spec 751 530 752
refl 745
law 754
subst 748 744 564 753 755
+ 583 593
+ 582 749
= 757 758
* 355 659
+ 760 8
+ 760 1
+ 5 762
= 761 763
all 764
spec 34 563 145
spec 765 562 766
spec 759 530 767
subst 743 745 565 756 768
refl 739
law 770
subst 742 738 565 769 771
+ 583 591
+ 580 749
= 773 774
spec 765 49 766
spec 775 731 776
subst 737 739 566 772 777
* 541 1
+ 530 779
+ 563 780
+ 583 552
= 782 749
= 552 1
+ 49 562
+ 530 785
+ 580 582
+ 536 787
= 788 1
+ 530 562
+ 49 790
+ 536 582
+ 580 792
= 793 591
= 595 678
spec 15 530 145
spec 795 562 796
refl 791
law 798
subst 794 790 731 797 799
+ 536 591
= 801 610
spec 602 49 603
spec 802 562 803
subst 789 791 732 800 804
= 552 595
= 551 1
* 571 1
* 573 5
= 809 1
+ 44 633
+ 54 635
= 812 1
+ 49 633
+ 580 635
= 815 591
refl 814
law 817
subst 816 633 562 651 818
+ 1 635
= 812 820
refl 811
law 822
subst 821 44 49 683 823
subst 813 814 785 819 824
spec 702 1 708
subst 810 811 785 825 826
= 551 49
refl 779
law 829
subst 828 541 571 724 830
subst 807 808 785 827 831
refl 780
law 833
subst 806 779 785 832 834
subst 784 786 732 805 835
refl 781
law 837
subst 783 780 732 836 838
+ 1 552
= 553 840
+ 517 780
refl 842
law 843
subst 841 517 563 645 844
subst 561 781 733 839 845
subst 561 733 566 778 846
subst 561 566 567 730 847
subst 555 87 17 560 848
subst 540 541 101 550 849
mp 534 535 850
intro 851
mp 529 145 852
intro 853
gen 854
mp 90 145 855
intro 856
dne 857
mp 522 145 858
intro 859
gen 860
mp 105 145 861
intro 862
dne 863
intro 864
intro 865
gen 866
gen 867
gen 868
gen 869
mp 119 516 870
intro 871
= 102 17
imp 873 68
all 874
imp 875 68
= 357 86
imp 877 68
all 878
imp 879 68
+ 101 8
= 881 17
spec 878 8 145
+ 355 18
= 884 1
= 884 13
= 1 101
+ 355 17
= 1 888
refl 342
law 890
subst 889 342 86 145 891
refl 86
law 893
subst 887 86 342 892 894
+ 1 574
+ 342 1
+ 888 5
= 1 898
= 898 1
+ 574 1
+ 17 355
+ 902 5
= 903 1
+ 5 345
+ 86 8
+ 5 87
= 906 907
all 908
spec 34 5 145
spec 909 1 910
spec 32 101 911
+ 5 102
+ 17 541
= 914 25
+ 1 355
= 357 916
spec 15 101 145
spec 917 1 918
refl 913
law 920
subst 915 102 345 919 921
+ 902 1
+ 17 357
= 923 924
+ 316 1
= 926 906
all 927
spec 23 5 145
spec 928 101 929
spec 925 1 930
subst 904 913 905 922 931
subst 904 905 896 912 932
= 898 13
spec 917 5 918
refl 897
law 936
subst 934 342 574 935 937
subst 900 901 896 933 938
subst 899 897 896 939 937
+ 101 13
+ 5 17
+ 355 942
= 943 1
+ 1 342
+ 5 888
= 946 8
refl 945
law 948
subst 947 342 574 935 949
+ 523 8
+ 5 720
= 951 952
all 953
spec 34 101 145
spec 954 1 955
spec 359 5 956
subst 944 945 896 950 957
= 884 357
+ 1 17
= 25 960
spec 15 5 145
spec 961 1 962
refl 881
law 964
subst 959 8 13 963 965
subst 885 941 896 958 966
subst 885 896 897 940 967
subst 886 342 86 895 968
subst 885 87 17 560 969
mp 882 883 970
intro 971
mp 880 145 972
intro 973
gen 974
mp 90 145 975
intro 976
dne 977
mp 876 145 978
intro 979
gen 980
mp 90 145 981
intro 982
dne 983
intro 984
intro 985
gen 986
gen 987
gen 988
mp 100 872 989
intro 990
= 375 1
spec 80 0 145
= 455 1
add0 5
law 995
subst 994 5 1 145 996
mp 992 993 997
intro 998
intro 999
gen 1000
gen 1001
mp 85 991 1002
intro 1003
spec 74 1 145
spec 3 1 145
mp 3 1005 1006
intro 1007
gen 1008
mp 77 1004 1009
intro 1010
= 373 1
spec 69 0 145
mp 1012 1013 379
intro 1014
gen 1015
mp 72 1011 1016
intro 1017
+ 86 17
* 1019 5
= 1020 1
* 1 18
* 5 1019
= 1023 1
+ 680 49
+ 530 580
= 1026 1
+ 55 49
+ 109 580
+ 109 1
= 1029 1030
spec 51 1 145
spec 50 5 1032
refl 1028
law 1034
subst 1031 49 44 1033 1035
+ 1 580
= 1026 1037
spec 50 17 1032
refl 1025
law 1040
subst 1038 680 55 1039 1041
subst 1027 1028 62 1036 1042
* 5 87
+ 530 44
= 1044 1045
spec 59 1 145
spec 58 17 1047
spec 1046 5 1048
subst 1024 1025 62 1043 1049
* 1019 1
* 1 1019
= 1051 1052
spec 51 18 145
spec 1053 1 1054
subst 1021 1022 62 1050 1055
gen 1056
gen 1057
gen 1058
mp 66 1018 1059
intro 1060
+ 5 122
* 17 1062
* 17 122
+ 54 1064
= 1063 1065
imp 57 1066
all 1067
* 5 373
* 5 0
+ 44 1070
= 1069 1071
ind 57
* 17 375
= 1074 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1078 1079
* 17 0
= 1 1081
mul0 5
law 1083
refl 1070
law 1085
subst 1082 1070 0 1084 1086
refl 1077
law 1088
subst 1080 0 1070 1087 1089
= 1 1078
add0 44
law 1092
subst 1091 1077 44 1093 1089
subst 1076 1077 1071 1090 1094
= 1074 55
refl 1069
law 1097
subst 1096 373 1 379 1098
subst 1075 44 1071 1095 1099
mp 1072 1073 1100
+ 17 6
* 86 1102
= 1103 1
* 17 9
s 18
* 86 1106
= 1107 1
+ 53 17
* 86 18
+ 1110 86
= 1111 1
+ 56 17
+ 234 109
+ 1114 86
= 1115 1
+ 55 17
+ 54 1117
+ 109 86
+ 234 1119
= 1120 235
* 86 6
= 1 1122
mulS 17 1
law 1124
refl 1064
law 1126
subst 1123 1064 1117 1125 1127
refl 1118
law 1129
subst 1121 1117 1064 1128 1130
+ 1114 1
+ 234 1030
= 1132 1133
* 101 86
+ 1135 5
+ 1136 1
+ 1135 8
= 1137 1138
all 1139
spec 23 54 145
spec 1140 55 1141
spec 1134 17 1142
subst 1116 1118 1065 1131 1143
= 1111 331
refl 1109
law 1146
subst 1145 53 56 145 1147
subst 1112 1113 1065 1144 1148
mulS 17 8
law 1150
subst 1108 1109 1065 1149 1151
= 1103 688
addS 5 1
law 1154
refl 1063
law 1156
subst 1153 1062 9 1155 1157
subst 1104 1105 1065 1152 1158
intro 1159
gen 1160
mp 1068 1101 1161
gen 1162
gen 1163
mp 60 1061 1164
intro 1165
* 5 122
* 122 5
= 1167 1168
imp 50 1169
all 1170
* 1 0
= 1172 36
ind 50
= 1070 1
* 0 5
= 1 1176
spec 37 1 145
refl 36
law 1179
subst 1177 36 0 1178 1180
mul0 1
law 1182
subst 1175 0 36 1181 1183
mp 1173 1174 1184
* 17 6
= 1186 1
+ 44 5
+ 54 17
= 1189 1
+ 49 5
* 6 17
= 1 1192
spec 47 1 145
spec 46 5 1194
refl 1168
law 1196
subst 1193 1168 1191 1195 1197
= 1189 960
refl 1188
law 1200
subst 1199 44 49 145 1201
subst 1190 1191 1168 1198 1202
mulS 5 1
law 1204
subst 1187 1188 1168 1203 1205
intro 1206
gen 1207
mp 1171 1185 1208
gen 1209
mp 52 1166 1210
intro 1211
* 6 122
+ 1167 122
= 1213 1214
imp 46 1215
all 1216
* 122 0
+ 1172 0
= 1218 1219
ind 46
* 6 0
= 1222 1
+ 1070 0
= 1 1224
add0 1172
law 1226
refl 1219
law 1228
subst 1225 1219 1172 1227 1229
= 1 1070
refl 1172
law 1232
subst 1231 1172 0 1183 1233
subst 249 1172 1219 1230 1234
mul0 122
law 1236
subst 1223 0 1219 1235 1237
mp 1220 1221 1238
* 130 6
= 1240 1
+ 43 6
* 130 5
+ 1243 130
= 1244 1
+ 45 6
+ 54 5
+ 1247 130
= 1248 1
+ 45 5
s 1250
+ 1247 17
s 1252
= 1253 1
+ 1188 1
s 1255
+ 1189 5
s 1257
= 1258 1
+ 1188 122
+ 1189 6
+ 1 6
= 1261 1262
= 1 1186
refl 1167
law 1265
subst 1264 1167 1188 1205 1266
refl 1260
law 1268
subst 1263 1188 1167 1267 1269
= 1 1261
addS 1188 1
law 1272
subst 1271 1260 1256 1273 1269
subst 1259 1260 1214 1270 1274
= 1253 122
+ 1247 1
+ 1079 5
= 1277 1278
+ 234 5
+ 1280 1
+ 235 5
= 1281 1282
all 1283
spec 29 44 145
spec 1284 1 1285
spec 1279 5 1286
refl 1251
law 1288
subst 1276 1250 1255 1287 1289
subst 1254 1256 1214 1275 1290
addS 45 5
law 1292
subst 1249 1251 1214 1291 1293
+ 1 130
= 1244 1295
refl 1242
law 1297
subst 1296 43 45 145 1298
subst 1245 1246 1214 1294 1299
mulS 6 1
law 1301
subst 1241 1242 1214 1300 1302
intro 1303
gen 1304
mp 1217 1239 1305
gen 1306
mp 48 1212 1307
intro 1308
= 146 1
+ 1172 1
+ 1070 5
= 1312 1
= 1312 13
refl 1311
law 1315
subst 1314 1172 0 1183 1316
subst 1313 2 1 1006 1317
mulS 1 0
law 1319
subst 1310 1311 1 1318 1320
gen 1321
mp 42 1309 1322
intro 1323
* 0 122
= 1325 0
imp 37 1326
all 1327
= 283 0
ind 37
mp 1329 1330 286
* 0 6
= 1332 1
+ 36 0
+ 1176 0
= 1335 1
add0 36
law 1337
subst 1336 36 0 145 1338
mulS 0 1
law 1340
subst 1333 1334 0 1339 1341
intro 1342
gen 1343
mp 1328 1331 1344
mp 38 1324 1345
intro 1346
+ 86 18
= 1348 1
+ 1019 5
= 1350 1
+ 942 1
+ 17 86
+ 1353 1
+ 17 87
= 1354 1355
spec 928 17 929
spec 1356 1 1357
= 1350 13
= 87 331
spec 15 17 145
spec 1360 5 1361
refl 19
law 1363
subst 1359 18 942 1362 1364
subst 1351 1352 31 1358 1365
= 1 1350
+ 1019 1
+ 86 25
= 1368 1369
= 897 881
all 1371
spec 23 17 145
spec 1372 5 1373
spec 1370 1 1374
subst 1367 19 20 1375 1364
subst 1349 19 31 1366 1376
gen 1377
gen 1378
gen 1379
mp 35 1347 1380
intro 1381
+ 17 13
+ 316 17
= 1 1384
spec 1372 1 1373
spec 927 5 1386
refl 26
law 1388
subst 1385 26 1383 1387 1389
= 1348 87
refl 20
law 1392
subst 1391 8 13 963 1393
subst 1349 1383 26 1390 1394
subst 1351 20 26 1395 1375
gen 1396
gen 1397
gen 1398
mp 30 1382 1399
intro 1400
+ 18 122
+ 17 1062
= 1402 1403
imp 21 1404
all 1405
+ 8 0
+ 5 373
= 1407 1408
ind 21
+ 18 0
= 1411 1
= 18 25
= 1 375
refl 373
law 1415
subst 1414 373 1 379 1416
refl 8
law 1418
subst 1413 1 373 1417 1419
add0 8
law 1421
subst 1412 8 1408 1420 1422
mp 1409 1410 1423
+ 1019 6
= 1425 1
s 19
s 1350
= 1428 1
s 20
s 1348
= 1431 1
+ 17 9
+ 86 1106
= 1434 87
= 1 1102
refl 1062
law 1437
subst 1436 1062 9 1155 1438
refl 1433
law 1440
subst 1435 9 1062 1439 1441
= 1 1434
addS 17 8
law 1444
subst 1443 1433 1430 1445 1441
subst 1432 1433 1403 1442 1446
= 1428 122
refl 1427
law 1449
subst 1448 19 20 145 1450
subst 1429 1430 1403 1447 1451
addS 18 1
law 1453
subst 1426 1427 1403 1452 1454
intro 1455
gen 1456
mp 1406 1424 1457
gen 1458
gen 1459
mp 24 1401 1460
intro 1461
+ 122 5
= 1062 1463
imp 14 1464
all 1465
= 373 2
ind 14
+ 0 5
= 1 1469
refl 2
law 1471
subst 1470 2 1 1006 1472
subst 992 1 2 1473 379
mp 1467 1468 1474
= 1102 1
= 1106 1
s 13
+ 6 17
= 1 1479
spec 11 1 145
spec 10 5 1481
refl 1463
law 1483
subst 1480 1463 1478 1482 1484
= 1106 122
refl 9
law 1487
subst 1486 8 13 145 1488
subst 1477 1478 1463 1485 1489
subst 1476 9 1463 1490 1155
intro 1491
gen 1492
mp 1466 1475 1493
gen 1494
mp 16 1462 1495
intro 1496
+ 6 122
s 1062
= 1498 1499
imp 10 1500
all 1501
+ 122 0
= 1503 374
ind 10
+ 6 0
= 1506 1
subst 485 1 373 1417 508
add0 122
law 1509
subst 1507 122 374 1508 1510
mp 1504 1505 1511
+ 130 6
= 1513 1
s 7
+ 130 5
s 1516
= 1517 1
s 9
s 1106
= 1520 122
refl 1519
law 1522
subst 1521 9 1062 1439 1523
= 1517 122
refl 1515
law 1526
subst 1525 7 9 145 1527
subst 1518 1519 1499 1524 1528
addS 6 1
law 1530
subst 1514 1515 1499 1529 1531
intro 1532
gen 1533
mp 1502 1512 1534
gen 1535
mp 12 1497 1536
intro 1537
+ 0 122
= 1539 122
imp 3 1540
all 1541
+ 0 0
= 1543 0
ind 3
add0 0
law 1546
mp 1544 1545 1547
+ 0 6
= 1549 1
s 2
s 1469
= 1552 122
refl 1551
law 1554
subst 1553 2 1 145 1555
addS 0 1
law 1557
subst 1550 1551 122 1556 1558
intro 1559
gen 1560
mp 1542 1548 1561
mp 4 1538 1562"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((n0 + n1) = (n0 * n0)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, ((n0 + n1) = (n0 * n0)))) :=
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
