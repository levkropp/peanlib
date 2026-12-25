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
* 0 1
z
= 2 3
v n5
v n3
+ 5 6
+ 7 1
v n4
v n2
+ 9 10
+ 11 0
= 8 12
bot
imp 13 14
imp 4 15
imp 16 14
imp 17 14
all 18
imp 19 14
imp 20 14
all 21
imp 22 14
all 23
all 24
all 25
all 26"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
* 0 1
= 39 1
all 40
* 1 0
= 42 1
all 43
s 1
* 0 45
= 46 0
all 47
* 45 0
= 49 0
all 50
* 9 0
* 8 0
+ 53 0
= 52 54
all 55
all 56
* 0 8
= 53 58
all 59
all 60
* 20 11
* 20 8
* 20 0
+ 63 64
= 62 65
all 66
all 67
all 68
* 21 0
+ 64 53
= 70 71
all 72
all 73
all 74
* 63 0
* 20 53
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 28 8
imp 88 83
all 89
imp 90 83
s 20
+ 92 0
= 93 9
imp 94 83
all 95
imp 96 83
imp 91 97
all 98
all 99
= 0 1
imp 101 83
s 0
= 8 103
imp 104 83
all 105
imp 106 83
imp 102 107
all 108
imp 91 83
= 11 20
imp 111 83
all 112
imp 113 83
imp 110 114
all 115
all 116
= 53 1
v n3
+ 119 0
= 120 21
imp 121 83
imp 118 122
imp 123 83
imp 124 83
all 125
imp 126 83
imp 127 83
all 128
imp 129 83
all 130
all 131
v n6
v n4
+ 133 134
+ 135 0
= 136 21
imp 137 83
imp 118 138
imp 139 83
imp 140 83
all 141
imp 142 83
imp 143 83
all 144
imp 145 83
+ 119 8
hyp
spec 131 147 148
spec 146 28 149
gen 150
gen 151
gen 152
gen 153
intro 154
imp 114 83
+ 134 0
= 157 147
imp 158 83
imp 118 159
imp 160 83
imp 161 83
all 162
imp 163 83
imp 164 83
all 165
imp 166 83
+ 20 1
= 120 168
imp 169 83
imp 43 170
imp 171 83
imp 172 83
all 173
imp 174 83
spec 165 1 148
+ 8 1
= 28 177
imp 178 83
imp 43 179
imp 180 83
spec 173 0 148
spec 43 0 148
mp 43 148 183
= 147 0
= 0 168
spec 3 8 148
refl 177
law 188
subst 186 177 8 187 189
subst 185 8 177 190 148
mp 178 184 191
intro 192
mp 181 182 193
intro 194
mp 175 176 195
intro 196
mp 167 148 197
mp 83 148 198
intro 199
gen 200
mp 90 148 201
intro 202
dne 203
intro 204
spec 116 0 148
spec 115 8 206
mp 156 207 148
mp 91 205 208
intro 209
spec 165 0 148
= 168 11
imp 212 83
imp 40 213
imp 214 83
spec 125 1 148
spec 40 0 148
mp 40 148 217
+ 119 1
= 219 0
= 0 21
refl 11
law 222
subst 221 11 20 148 223
spec 3 20 148
subst 220 20 11 224 225
mp 212 218 226
intro 227
mp 215 216 228
intro 229
mp 127 211 230
intro 231
mp 167 148 232
mp 83 148 233
intro 234
gen 235
mp 113 148 236
intro 237
dne 238
intro 239
mp 156 210 240
intro 241
dne 242
gen 243
gen 244
mp 132 155 245
intro 246
= 93 8
imp 248 83
all 249
imp 250 83
imp 251 83
= 11 92
imp 253 83
all 254
imp 255 83
imp 252 256
all 257
imp 116 258
all 259
imp 86 83
= 11 1
imp 262 83
all 263
imp 264 83
imp 261 265
all 266
ind 116
spec 86 0 148
mp 86 148 269
intro 270
dne 271
intro 272
gen 273
mp 267 268 274
spec 108 0 148
mp 102 276 148
s 119
= 28 278
imp 279 83
all 280
imp 281 83
s 134
= 11 283
imp 284 83
all 285
imp 286 83
= 0 20
refl 8
law 289
subst 288 8 103 148 290
= 11 119
imp 292 83
all 293
imp 294 83
spec 99 0 148
spec 98 20 296
= 120 8
imp 298 83
all 299
imp 300 83
imp 301 83
= 157 8
imp 303 83
all 304
imp 305 83
imp 306 83
= 11 134
imp 308 83
all 309
imp 310 83
imp 307 311
spec 312 0 148
+ 278 0
= 314 20
imp 315 83
all 316
imp 317 83
+ 283 0
= 319 8
imp 320 83
all 321
imp 322 83
= 319 9
imp 324 83
all 325
imp 326 83
imp 306 327
spec 99 20 148
spec 328 0 329
mp 301 330 148
subst 323 103 8 291 331
mp 318 148 332
intro 333
mp 302 313 334
mp 295 297 335
subst 287 103 8 291 336
mp 282 148 337
intro 338
gen 339
mp 106 277 340
intro 341
dne 342
mp 256 148 343
intro 344
= 11 278
imp 346 83
all 347
imp 348 83
= 0 8
refl 0
law 351
subst 350 0 1 148 352
spec 86 9 148
subst 349 1 0 353 354
mp 256 148 355
intro 356
mp 102 345 357
intro 358
dne 359
intro 360
gen 361
intro 362
gen 363
mp 260 275 364
mp 117 247 365
intro 366
= 103 1
imp 368 83
= 9 103
imp 370 83
all 371
imp 372 83
imp 369 373
imp 108 374
all 375
= 1 1
imp 377 83
= 1 103
imp 379 83
all 380
imp 381 83
imp 378 382
ind 108
refl 1
law 385
mp 377 148 386
intro 387
dne 388
intro 389
mp 383 384 390
= 103 103
spec 371 0 148
refl 103
law 394
mp 392 393 395
intro 396
intro 397
intro 398
gen 399
mp 376 391 400
mp 109 367 401
intro 402
= 314 92
imp 404 83
all 405
imp 406 83
spec 405 0 148
+ 278 8
= 409 103
= 0 147
refl 28
law 412
subst 411 28 8 148 413
subst 288 8 28 414 290
= 409 0
+ 0 20
+ 45 417
s 28
s 147
= 0 420
= 420 0
+ 417 45
+ 8 119
+ 424 45
= 425 0
+ 45 20
+ 0 427
+ 45 0
+ 8 429
+ 45 11
= 430 431
spec 37 0 148
spec 36 45 433
spec 432 20 434
+ 20 45
+ 0 436
+ 119 45
+ 8 438
= 439 11
+ 0 119
= 120 441
spec 18 20 148
spec 442 45 443
refl 437
law 445
subst 440 436 427 444 446
+ 424 0
+ 8 120
= 448 449
spec 26 0 148
spec 25 20 451
spec 450 45 452
subst 426 437 428 447 453
subst 426 428 418 435 454
s 417
= 0 425
+ 417 1
s 458
+ 424 1
s 460
= 461 103
add0 417
law 463
refl 459
law 465
subst 462 458 417 464 466
addS 417 1
law 468
subst 426 459 456 467 469
refl 423
law 471
subst 457 423 456 470 472
= 420 103
spec 442 0 443
refl 419
law 476
subst 474 28 417 475 477
subst 422 456 423 473 478
subst 422 423 418 455 479
subst 421 419 418 480 477
+ 427 0
+ 45 119
+ 483 8
= 484 0
+ 45 28
+ 45 147
= 487 429
refl 486
law 489
subst 488 28 417 475 490
+ 483 0
+ 45 120
= 492 493
+ 45 8
+ 495 0
= 496 431
all 497
spec 26 45 148
spec 498 20 499
spec 494 0 500
subst 485 486 418 491 501
= 409 16
= 278 0
= 0 438
= 438 0
s 168
s 219
= 508 103
add0 20
law 510
refl 507
law 512
subst 509 168 20 511 513
addS 20 1
law 515
subst 506 507 92 514 516
refl 436
law 518
subst 505 436 92 517 519
subst 504 436 427 444 520
refl 93
law 522
subst 503 92 427 521 523
subst 416 482 418 502 524
subst 416 418 419 481 525
subst 410 28 8 415 526
mp 94 408 527
intro 528
mp 407 148 529
intro 530
gen 531
mp 90 148 532
intro 533
dne 534
intro 535
gen 536
gen 537
mp 100 403 538
intro 539
spec 84 0 148
spec 6 0 148
mp 6 541 542
intro 543
gen 544
mp 87 540 545
intro 546
* 63 103
* 8 103
* 20 549
= 548 550
imp 78 551
all 552
* 53 1
* 8 39
= 554 555
ind 78
* 63 1
= 558 0
= 1 0
* 8 1
* 20 1
= 562 64
= 0 561
mul0 0
law 565
refl 39
law 567
subst 564 39 1 566 568
refl 561
law 570
subst 563 1 39 569 571
= 0 562
mul0 8
law 574
subst 573 561 1 575 571
subst 560 561 555 572 576
mul0 53
law 578
subst 559 1 555 577 579
mp 556 557 580
* 119 20
* 582 9
= 583 0
+ 76 63
* 582 8
+ 586 582
= 587 0
+ 77 63
* 119 63
+ 590 582
= 591 0
+ 53 8
* 20 593
+ 63 20
* 119 595
* 119 0
= 596 597
* 20 9
= 0 599
mulS 8 0
law 601
refl 549
law 603
subst 600 549 593 602 604
refl 594
law 606
subst 598 593 549 605 607
= 0 596
+ 63 0
* 119 610
+ 590 597
= 611 612
* 134 11
* 134 8
* 134 0
+ 615 616
= 614 617
all 618
spec 68 20 148
spec 619 53 620
spec 613 8 621
subst 609 594 589 622 607
subst 592 594 550 608 623
+ 0 582
= 587 625
refl 585
law 627
subst 626 76 77 148 628
subst 588 589 550 624 629
mulS 63 0
law 631
subst 584 585 550 630 632
intro 633
gen 634
mp 553 581 635
gen 636
gen 637
mp 81 547 638
intro 639
+ 119 20
* 641 8
= 642 0
* 0 21
* 8 641
= 645 0
* 0 20
+ 647 58
* 8 119
* 8 20
+ 649 650
= 651 0
+ 64 58
* 119 8
+ 654 650
+ 654 0
= 655 656
spec 60 0 148
spec 59 8 658
refl 653
law 660
subst 657 58 53 659 661
+ 0 650
= 651 663
spec 59 20 658
refl 648
law 666
subst 664 647 64 665 667
subst 652 653 71 662 668
* 8 120
+ 649 53
= 670 671
spec 68 0 148
spec 67 20 673
spec 672 8 674
subst 646 648 71 669 675
* 641 0
* 0 641
= 677 678
spec 60 21 148
spec 679 0 680
subst 643 644 71 676 681
gen 682
gen 683
gen 684
mp 75 640 685
intro 686
+ 8 103
* 20 688
* 20 103
+ 63 690
= 689 691
imp 66 692
all 693
* 8 2
+ 53 561
= 695 696
ind 66
* 20 177
= 699 0
= 63 0
+ 53 1
+ 63 1
= 703 610
refl 702
law 705
subst 704 1 561 576 706
= 0 703
add0 53
law 709
subst 708 702 53 710 706
subst 701 702 696 707 711
= 699 64
add0 0
law 714
refl 695
law 716
subst 713 2 0 715 717
subst 700 53 696 712 718
mp 697 698 719
+ 20 9
* 119 721
= 722 0
* 20 12
s 21
* 119 725
= 726 0
+ 62 20
* 119 21
+ 729 119
= 730 0
+ 65 20
+ 582 654
+ 733 119
= 734 0
+ 64 20
+ 63 736
+ 654 119
+ 582 738
+ 582 0
= 739 740
* 119 9
= 0 742
mulS 20 0
law 744
refl 690
law 746
subst 743 690 736 745 747
refl 737
law 749
subst 741 736 690 748 750
+ 733 0
+ 582 656
= 752 753
* 134 119
+ 755 8
+ 756 0
+ 755 11
= 757 758
all 759
spec 26 63 148
spec 760 64 761
spec 754 20 762
subst 735 737 691 751 763
= 730 441
refl 728
law 766
subst 765 62 65 148 767
subst 731 732 691 764 768
mulS 20 11
law 770
subst 727 728 691 769 771
= 722 597
addS 8 0
law 774
refl 689
law 776
subst 773 688 12 775 777
subst 723 724 691 772 778
intro 779
gen 780
mp 694 720 781
gen 782
gen 783
mp 69 687 784
intro 785
* 103 8
= 549 787
imp 59 788
all 789
= 39 42
ind 59
= 561 0
* 1 8
= 0 794
refl 42
law 796
subst 795 42 1 183 797
subst 793 1 42 798 566
mp 791 792 799
= 599 0
= 595 0
+ 58 8
* 9 20
= 0 804
spec 56 0 148
spec 55 8 806
refl 787
law 808
subst 805 787 803 807 809
= 595 417
refl 593
law 812
subst 811 53 58 148 813
subst 802 803 787 810 814
subst 801 593 787 815 602
intro 816
gen 817
mp 790 800 818
gen 819
mp 61 786 820
intro 821
* 9 103
+ 549 103
= 823 824
imp 55 825
all 826
* 103 1
+ 39 1
= 828 829
ind 55
* 9 1
= 832 0
+ 561 1
= 0 834
add0 39
law 836
refl 829
law 838
subst 835 829 39 837 839
subst 560 39 829 840 569
mul0 103
law 842
subst 833 1 829 841 843
mp 830 831 844
* 92 9
= 846 0
+ 52 9
* 92 8
+ 849 92
= 850 0
+ 54 9
+ 63 8
+ 853 92
= 854 0
+ 54 8
s 856
+ 853 20
s 858
= 859 0
+ 593 0
s 861
+ 595 8
s 863
= 864 0
+ 593 103
+ 595 9
+ 0 9
= 867 868
refl 866
law 870
subst 869 593 549 605 871
= 0 867
addS 593 0
law 874
subst 873 866 862 875 871
subst 865 866 824 872 876
= 859 103
+ 853 0
+ 610 8
= 879 880
+ 582 8
+ 882 0
+ 740 8
= 883 884
all 885
spec 32 53 148
spec 886 0 887
spec 881 8 888
refl 857
law 890
subst 878 856 861 889 891
subst 860 862 824 877 892
addS 54 8
law 894
subst 855 857 824 893 895
+ 0 92
= 850 897
refl 848
law 899
subst 898 52 54 148 900
subst 851 852 824 896 901
mulS 9 0
law 903
subst 847 848 824 902 904
intro 905
gen 906
mp 827 845 907
gen 908
mp 57 822 909
intro 910
* 45 103
= 912 103
imp 50 913
all 914
* 45 1
= 916 1
ind 50
mul0 45
law 919
mp 917 918 920
* 45 9
= 922 0
+ 49 45
* 45 8
+ 925 45
= 926 0
+ 49 1
s 928
+ 925 1
s 930
= 931 0
s 49
s 925
= 934 103
refl 933
law 936
subst 935 49 0 148 937
= 931 103
add0 49
law 940
refl 929
law 942
subst 939 928 49 941 943
subst 932 933 103 938 944
addS 49 1
law 946
subst 927 929 103 945 947
mulS 45 0
law 949
subst 923 924 103 948 950
intro 951
gen 952
mp 915 921 953
mp 51 911 954
intro 955
* 8 45
= 957 0
+ 39 0
+ 561 8
= 960 0
= 960 16
refl 959
law 963
subst 962 39 1 566 964
subst 961 5 0 542 965
mulS 0 1
law 967
subst 958 959 0 966 968
gen 969
mp 48 956 970
intro 971
* 1 103
= 973 1
imp 43 974
all 975
* 1 1
= 977 1
ind 43
mul0 1
law 980
mp 978 979 981
* 1 9
= 983 0
+ 42 1
+ 794 1
= 986 0
add0 42
law 988
subst 987 42 1 148 989
mulS 1 0
law 991
subst 984 985 1 990 992
intro 993
gen 994
mp 976 982 995
mp 44 972 996
intro 997
gen 566
mp 41 998 999
intro 1000
+ 119 21
= 1002 0
+ 641 8
= 1004 0
+ 8 20
+ 1006 0
+ 20 119
+ 1008 0
+ 20 120
= 1009 1010
+ 147 0
+ 119 11
= 1012 1013
all 1014
spec 26 8 148
spec 1015 20 1016
spec 1011 0 1017
= 1004 16
spec 442 8 443
refl 22
law 1021
subst 1019 21 1006 1020 1022
subst 1005 1007 34 1018 1023
= 0 1004
+ 641 0
+ 119 28
= 1026 1027
+ 134 8
+ 1029 0
+ 134 11
= 1030 1031
all 1032
spec 26 20 148
spec 1033 8 1034
spec 1028 0 1035
subst 1025 22 23 1036 1022
subst 1003 22 34 1024 1037
gen 1038
gen 1039
gen 1040
mp 38 1001 1041
intro 1042
+ 20 16
+ 147 20
= 0 1045
spec 1033 0 1034
spec 1014 8 1047
refl 29
law 1049
subst 1046 29 1044 1048 1050
= 1002 120
= 28 417
spec 18 8 148
spec 1053 0 1054
refl 23
law 1056
subst 1052 11 16 1055 1057
subst 1003 1044 29 1051 1058
subst 1005 23 29 1059 1036
gen 1060
gen 1061
gen 1062
mp 33 1043 1063
intro 1064
+ 21 103
+ 20 688
= 1066 1067
imp 24 1068
all 1069
+ 11 1
+ 8 2
= 1071 1072
ind 24
+ 21 1
= 1075 0
= 21 28
= 0 177
refl 2
law 1079
subst 1078 2 0 715 1080
subst 1077 0 2 1081 223
add0 11
law 1083
subst 1076 11 1072 1082 1084
mp 1073 1074 1085
+ 641 9
= 1087 0
s 22
s 1004
= 1090 0
s 23
s 1002
= 1093 0
+ 20 12
+ 119 725
= 1096 120
= 0 721
refl 688
law 1099
subst 1098 688 12 775 1100
refl 1095
law 1102
subst 1097 12 688 1101 1103
= 0 1096
addS 20 11
law 1106
subst 1105 1095 1092 1107 1103
subst 1094 1095 1067 1104 1108
= 1090 103
refl 1089
law 1111
subst 1110 22 23 148 1112
subst 1091 1092 1067 1109 1113
addS 21 0
law 1115
subst 1088 1089 1067 1114 1116
intro 1117
gen 1118
mp 1070 1086 1119
gen 1120
gen 1121
mp 27 1065 1122
intro 1123
+ 103 8
= 688 1125
imp 17 1126
all 1127
= 2 5
ind 17
= 177 0
+ 1 8
= 0 1132
refl 5
law 1134
subst 1133 5 0 542 1135
subst 1131 0 5 1136 715
mp 1129 1130 1137
= 721 0
= 725 0
s 16
+ 9 20
= 0 1142
spec 14 0 148
spec 13 8 1144
refl 1125
law 1146
subst 1143 1125 1141 1145 1147
= 725 103
refl 12
law 1150
subst 1149 11 16 148 1151
subst 1140 1141 1125 1148 1152
subst 1139 12 1125 1153 775
intro 1154
gen 1155
mp 1128 1138 1156
gen 1157
mp 19 1124 1158
intro 1159
+ 9 103
s 688
= 1161 1162
imp 13 1163
all 1164
+ 103 1
s 2
= 1166 1167
ind 13
+ 9 1
= 1170 0
subst 370 0 2 1081 395
add0 103
law 1173
subst 1171 103 1167 1172 1174
mp 1168 1169 1175
+ 92 9
= 1177 0
s 10
+ 92 8
s 1180
= 1181 0
s 12
s 725
= 1184 103
refl 1183
law 1186
subst 1185 12 688 1101 1187
= 1181 103
refl 1179
law 1190
subst 1189 10 12 148 1191
subst 1182 1183 1162 1188 1192
addS 9 0
law 1194
subst 1178 1179 1162 1193 1195
intro 1196
gen 1197
mp 1165 1176 1198
gen 1199
mp 15 1160 1200
intro 1201
+ 1 103
= 1203 103
imp 6 1204
all 1205
+ 1 1
= 1207 1
ind 6
add0 1
law 1210
mp 1208 1209 1211
+ 1 9
= 1213 0
s 5
s 1132
= 1216 103
refl 1215
law 1218
subst 1217 5 0 148 1219
addS 1 0
law 1221
subst 1214 1215 103 1220 1222
intro 1223
gen 1224
mp 1206 1212 1225
mp 7 1202 1226
intro 1227
gen 715
mp 4 1228 1229"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((n4 * n5) = 0) → ((((n0 + n2) + n5) = ((n1 + n3) + n4)) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n4 * n5) = 0) ∧ (((n0 + n2) + n5) = ((n1 + n3) + n4))))))))) :=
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
