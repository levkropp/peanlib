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
= 1 3
bot
imp 5 6
= 0 3
imp 7 8
imp 4 9
all 10
all 11"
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
= 25 5
imp 94 89
all 95
imp 96 89
s 17
+ 98 1
= 99 6
imp 100 89
all 101
imp 102 89
imp 97 103
all 104
all 105
= 1 0
imp 107 89
s 1
= 5 109
imp 110 89
all 111
imp 112 89
imp 108 113
all 114
imp 97 89
= 8 17
imp 117 89
all 118
imp 119 89
imp 116 120
all 121
all 122
= 8 0
imp 124 107
all 125
all 126
v n3
+ 128 1
= 129 17
imp 130 89
all 131
imp 132 89
* 17 109
* 5 109
= 134 135
imp 136 37
imp 133 137
all 138
all 139
all 140
all 137
all 142
all 143
hyp
spec 114 1 145
mp 108 146 145
= 17 0
* 0 109
= 134 149
* 128 109
= 151 149
= 128 0
imp 152 153
v n4
* 155 109
= 156 135
= 155 5
imp 157 158
all 159
spec 143 17 145
spec 160 0 161
spec 154 1 162
mp 150 163 145
intro 164
* 128 6
= 166 1
* 128 17
= 168 1
* 0 6
= 1 170
spec 49 109 145
refl 149
law 173
subst 171 149 0 172 174
subst 169 0 149 175 145
* 128 1
= 166 177
= 1 17
refl 5
law 180
subst 179 5 109 145 181
refl 134
law 183
subst 178 109 5 182 184
subst 167 69 149 176 185
mp 150 165 186
mp 148 145 187
intro 188
gen 189
mp 112 147 190
intro 191
dne 192
intro 193
intro 194
gen 195
gen 196
intro 197
imp 133 89
= 135 134
= 25 128
imp 201 89
all 202
imp 203 89
= 129 155
imp 205 89
all 206
imp 207 89
= 134 151
= 17 128
imp 209 210
imp 208 211
+ 155 1
= 213 17
imp 214 89
all 215
imp 216 89
= 151 135
= 128 5
imp 218 219
imp 217 220
all 221
spec 140 5 145
spec 222 17 223
spec 212 1 224
= 213 5
imp 226 89
all 227
imp 228 89
imp 229 89
= 8 155
imp 231 89
all 232
imp 233 89
imp 230 234
spec 122 17 145
spec 235 5 236
mp 199 237 145
mp 204 225 238
= 1 166
subst 240 134 135 145 184
mp 200 239 241
subst 179 5 17 242 181
mp 37 145 243
intro 244
= 213 128
imp 246 89
all 247
imp 248 89
= 151 134
= 128 17
imp 250 251
imp 249 252
v n5
+ 254 1
= 255 17
imp 256 89
all 257
imp 258 89
imp 259 159
all 260
spec 140 17 145
spec 261 5 262
spec 253 1 263
mp 133 264 145
mp 136 265 145
mp 37 145 266
intro 267
mp 199 245 268
intro 269
dne 270
intro 271
gen 272
gen 273
gen 274
mp 144 198 275
intro 276
* 1 6
= 278 0
= 155 1
= 155 213
= 1 5
refl 1
law 283
subst 282 1 0 145 284
+ 155 0
= 1 286
+ 128 0
add0 128
law 289
refl 288
law 291
subst 287 288 128 290 292
subst 281 0 1 285 293
subst 280 129 17 145 294
intro 295
+ 64 1
= 297 0
* 5 17
+ 299 1
= 300 0
imp 301 107
spec 126 64 145
spec 302 1 303
+ 299 5
= 305 1
* 5 98
= 1 307
mulS 1 5
law 309
refl 278
law 311
subst 308 278 297 310 312
subst 306 278 0 145 313
mp 298 304 314
mp 107 296 315
intro 316
+ 166 278
+ 166 0
= 318 319
+ 1 307
+ 1 0
= 321 322
= 307 0
imp 323 324
s 128
* 17 326
+ 1 327
= 328 13
= 327 5
imp 329 330
all 331
spec 46 278 145
spec 332 0 333
spec 325 166 334
* 155 98
+ 336 307
= 337 1
* 129 6
+ 155 5
* 340 98
= 341 1
* 17 6
* 128 98
= 344 1
+ 336 0
= 1 346
add0 166
law 348
refl 319
law 350
subst 347 319 166 349 351
= 1 336
refl 166
law 354
subst 353 166 343 145 355
subst 345 166 319 352 356
* 1 98
= 341 358
refl 339
law 360
subst 359 129 17 145 361
subst 342 343 319 357 362
* 5 128
+ 364 128
+ 64 365
+ 1 366
= 1 341
+ 1 128
+ 51 5
* 369 370
+ 5 155
+ 51 17
* 372 373
= 374 1
+ 1 64
+ 376 365
+ 5 299
+ 378 1
+ 5 300
= 379 380
spec 23 1 145
spec 22 64 382
spec 381 365 383
* 1 370
* 128 370
+ 385 386
* 5 373
* 155 373
+ 388 389
= 390 1
+ 376 386
+ 378 389
= 393 379
= 389 1
+ 128 364
+ 1 155
= 213 397
spec 15 128 145
spec 398 364 399
* 128 51
* 128 5
+ 401 402
* 155 51
* 155 17
+ 404 405
= 406 1
+ 128 402
+ 155 405
= 409 213
* 155 1
* 1 155
= 411 412
spec 66 128 145
spec 413 5 414
refl 408
law 416
subst 410 402 364 415 417
+ 1 405
= 406 419
spec 53 128 145
refl 403
law 422
subst 420 401 128 421 423
subst 407 408 396 418 424
+ 51 1
* 155 426
+ 404 411
= 427 428
* 254 8
* 254 5
* 254 1
+ 431 432
= 430 433
all 434
spec 74 128 145
spec 435 51 436
spec 429 5 437
subst 395 403 396 425 438
subst 395 396 365 400 439
refl 392
law 441
subst 394 386 365 440 442
+ 1 389
= 390 444
= 388 1
+ 52 64
* 5 51
+ 448 299
+ 1 299
= 449 450
spec 53 1 145
refl 447
law 453
subst 451 52 1 452 454
* 5 426
+ 448 59
= 456 457
spec 74 1 145
spec 73 51 459
spec 458 5 460
subst 446 447 376 455 461
refl 387
law 463
subst 445 385 376 462 464
subst 391 392 377 443 465
* 372 1
+ 59 411
= 467 468
spec 80 1 145
spec 79 128 470
spec 469 370 471
subst 375 387 377 466 472
subst 375 377 367 384 473
* 369 6
* 372 98
= 476 467
= 98 1
+ 5 51
= 25 42
spec 15 5 145
spec 480 51 481
+ 17 51
= 1 483
= 483 1
+ 5 0
s 486
+ 17 0
s 488
= 489 109
add0 5
law 491
refl 487
law 493
subst 490 486 5 492 494
addS 5 0
law 496
subst 485 487 6 495 497
refl 479
law 499
subst 484 479 6 498 500
subst 478 479 370 482 501
refl 475
law 503
subst 477 6 370 502 504
spec 398 1 399
subst 359 129 369 506 361
subst 342 475 371 505 507
subst 342 371 367 474 508
subst 368 339 367 509 361
+ 365 376
* 17 155
+ 512 155
+ 513 378
= 514 1
+ 64 128
+ 1 516
+ 364 517
+ 299 155
+ 5 519
+ 512 520
= 521 1
+ 364 516
+ 1 523
+ 512 519
+ 5 525
= 526 8
+ 512 300
+ 512 1
+ 299 529
= 528 530
* 128 254
+ 532 8
+ 532 1
+ 5 534
= 533 535
all 536
spec 34 364 145
spec 537 64 538
spec 531 128 539
refl 524
law 541
subst 527 523 366 540 542
+ 512 8
+ 5 529
= 544 545
spec 537 1 538
spec 546 516 547
subst 522 524 367 543 548
+ 128 376
+ 364 550
+ 155 378
+ 512 552
= 553 529
= 552 1
+ 128 64
+ 1 556
+ 155 299
+ 5 558
= 559 8
spec 398 64 399
refl 557
law 562
subst 560 556 516 561 563
+ 155 8
+ 5 213
= 565 566
+ 254 8
+ 5 255
= 568 569
all 570
spec 34 128 145
spec 571 1 572
spec 567 64 573
subst 555 557 517 564 574
refl 551
law 576
subst 554 550 517 575 577
+ 513 1
+ 512 213
= 579 580
+ 532 5
+ 582 1
= 583 533
all 584
spec 23 364 145
spec 585 128 586
spec 581 376 587
subst 515 551 518 578 588
subst 515 518 367 549 589
+ 365 278
+ 513 307
= 592 579
= 307 1
= 307 59
subst 595 6 370 502 312
subst 594 385 376 462 596
refl 591
law 598
subst 593 278 376 597 599
= 337 321
= 336 1
= 336 411
subst 603 6 370 502 355
subst 602 386 365 440 604
refl 318
law 606
subst 601 166 365 605 607
subst 338 591 511 600 608
subst 338 511 367 590 609
subst 338 367 339 510 610
subst 338 339 319 363 611
mp 320 335 612
mp 279 317 613
mp 251 145 614
intro 615
gen 616
mp 132 145 617
intro 618
dne 619
intro 620
intro 621
gen 622
gen 623
gen 624
mp 141 277 625
intro 626
+ 5 109
= 628 0
= 109 0
imp 629 630
imp 125 631
all 632
= 322 0
= 0 0
imp 634 635
ind 125
refl 0
law 638
intro 639
mp 636 637 640
= 9 0
nz 8
law 643
s 18
= 645 1
+ 17 6
= 1 647
addS 5 1
law 649
refl 628
law 651
subst 648 628 9 650 652
subst 646 628 0 145 653
mp 642 644 654
intro 655
dne 656
intro 657
intro 658
gen 659
mp 633 641 660
gen 661
mp 127 627 662
intro 663
= 99 5
imp 665 89
all 666
imp 667 89
imp 668 89
= 8 98
imp 670 89
all 671
imp 672 89
imp 669 673
all 674
imp 122 675
all 676
imp 92 89
imp 124 89
all 679
imp 680 89
imp 678 681
all 682
ind 122
spec 92 1 145
mp 92 145 685
intro 686
dne 687
intro 688
gen 689
mp 683 684 690
= 25 326
imp 692 89
all 693
imp 694 89
s 155
= 8 696
imp 697 89
all 698
imp 699 89
= 8 128
imp 701 89
all 702
imp 703 89
spec 105 1 145
spec 104 17 705
= 129 5
imp 707 89
all 708
imp 709 89
imp 710 89
spec 235 1 145
+ 326 1
= 713 17
imp 714 89
all 715
imp 716 89
+ 696 1
= 718 5
imp 719 89
all 720
imp 721 89
= 718 6
imp 723 89
all 724
imp 725 89
imp 229 726
spec 105 17 145
spec 727 1 728
mp 710 729 145
subst 722 109 5 182 730
mp 717 145 731
intro 732
mp 711 712 733
mp 704 706 734
subst 700 109 5 182 735
mp 695 145 736
intro 737
gen 738
mp 112 147 739
intro 740
dne 741
mp 673 145 742
intro 743
= 8 326
imp 745 89
all 746
imp 747 89
spec 92 6 145
subst 748 0 1 285 749
mp 673 145 750
intro 751
mp 108 744 752
intro 753
dne 754
intro 755
gen 756
intro 757
gen 758
mp 677 691 759
mp 123 664 760
intro 761
imp 630 89
= 6 109
imp 764 89
all 765
imp 766 89
imp 763 767
imp 114 768
all 769
imp 635 89
= 0 109
imp 772 89
all 773
imp 774 89
imp 771 775
ind 114
mp 635 145 639
intro 778
dne 779
intro 780
mp 776 777 781
= 109 109
spec 765 1 145
refl 109
law 785
mp 783 784 786
intro 787
intro 788
intro 789
gen 790
mp 770 782 791
mp 115 762 792
intro 793
= 713 98
imp 795 89
all 796
imp 797 89
spec 796 1 145
+ 326 5
= 800 109
+ 128 5
= 1 802
refl 25
law 804
subst 803 25 5 145 805
subst 179 5 25 806 181
= 800 1
+ 51 42
s 25
s 802
= 1 811
= 811 1
+ 42 51
+ 5 128
+ 815 51
= 816 1
+ 1 373
+ 5 426
+ 51 8
= 819 820
spec 34 1 145
spec 33 51 822
spec 821 17 823
+ 1 483
+ 128 51
+ 5 826
= 827 8
= 129 369
spec 15 17 145
spec 829 51 830
refl 825
law 832
subst 828 483 373 831 833
+ 815 1
+ 5 129
= 835 836
spec 22 17 382
spec 837 51 838
subst 817 825 818 834 839
subst 817 818 809 824 840
s 42
= 1 816
+ 42 0
s 844
+ 815 0
s 846
= 847 109
add0 42
law 849
refl 845
law 851
subst 848 844 42 850 852
addS 42 0
law 854
subst 817 845 842 853 855
refl 814
law 857
subst 843 814 842 856 858
= 811 109
spec 829 1 830
refl 810
law 862
subst 860 25 42 861 863
subst 813 842 814 859 864
subst 813 814 809 841 865
subst 812 810 809 866 863
+ 373 1
+ 51 128
+ 869 5
= 870 1
+ 51 25
+ 51 802
= 873 426
refl 872
law 875
subst 874 25 42 861 876
+ 869 1
+ 51 129
= 878 879
+ 370 1
= 881 820
all 882
spec 23 51 145
spec 883 17 884
spec 880 1 885
subst 871 872 809 877 886
= 800 13
= 326 1
= 1 826
= 826 1
s 288
= 892 109
add0 17
law 894
refl 489
law 896
subst 893 488 17 895 897
addS 17 0
law 899
subst 891 489 98 898 900
refl 483
law 902
subst 890 483 98 901 903
subst 889 483 373 831 904
refl 99
law 906
subst 888 98 373 905 907
subst 808 868 809 887 908
subst 808 809 810 867 909
subst 801 25 5 807 910
mp 100 799 911
intro 912
mp 798 145 913
intro 914
gen 915
mp 96 145 916
intro 917
dne 918
intro 919
gen 920
gen 921
mp 106 794 922
intro 923
spec 90 1 145
spec 3 1 145
mp 3 925 926
intro 927
gen 928
mp 93 924 929
intro 930
* 69 109
* 17 135
= 932 933
imp 84 934
all 935
* 59 0
* 1 0
* 5 938
= 937 939
ind 84
* 69 0
= 942 1
= 0 1
* 5 0
* 17 0
= 946 70
= 1 945
mul0 1
law 949
refl 938
law 951
subst 948 938 0 950 952
refl 945
law 954
subst 947 0 938 953 955
= 1 946
mul0 5
law 958
subst 957 945 0 959 955
subst 944 945 939 956 960
mul0 59
law 962
subst 943 0 939 961 963
mp 940 941 964
* 168 6
= 966 1
+ 82 69
* 168 5
+ 969 168
= 970 1
+ 83 69
* 128 69
+ 973 168
= 974 1
+ 59 5
* 17 976
+ 69 17
* 128 978
= 979 177
= 1 343
mulS 5 1
law 982
refl 135
law 984
subst 981 135 976 983 985
refl 977
law 987
subst 980 976 135 986 988
= 1 979
+ 69 1
* 128 991
+ 973 177
= 992 993
* 155 8
* 155 5
+ 996 411
= 995 997
all 998
spec 74 17 145
spec 999 59 1000
spec 994 5 1001
subst 990 977 972 1002 988
subst 975 977 933 989 1003
+ 1 168
= 970 1005
refl 968
law 1007
subst 1006 82 83 145 1008
subst 971 972 933 1004 1009
mulS 69 1
law 1011
subst 967 968 933 1010 1012
intro 1013
gen 1014
mp 936 965 1015
gen 1016
gen 1017
mp 87 931 1018
intro 1019
+ 128 17
* 1021 5
= 1022 1
* 1 18
* 5 1021
= 1025 1
* 1 17
+ 1027 64
+ 364 299
= 1029 1
+ 70 64
+ 402 299
+ 402 1
= 1032 1033
spec 66 1 145
spec 65 5 1035
refl 1031
law 1037
subst 1034 64 59 1036 1038
= 1029 450
spec 65 17 1035
refl 1028
law 1042
subst 1040 1027 70 1041 1043
subst 1030 1031 77 1039 1044
* 5 129
+ 364 59
= 1046 1047
spec 73 17 459
spec 1048 5 1049
subst 1026 1028 77 1045 1050
* 1021 1
* 1 1021
= 1052 1053
spec 66 18 145
spec 1054 1 1055
subst 1023 1024 77 1051 1056
gen 1057
gen 1058
gen 1059
mp 81 1020 1060
intro 1061
* 17 628
+ 69 134
= 1063 1064
imp 72 1065
all 1066
* 5 322
+ 59 945
= 1068 1069
ind 72
* 17 486
= 1072 1
= 69 1
+ 59 0
+ 69 0
= 1076 991
refl 1075
law 1078
subst 1077 0 945 960 1079
= 1 1076
add0 59
law 1082
subst 1081 1075 59 1083 1079
subst 1074 1075 1069 1080 1084
= 1072 70
add0 1
law 1087
refl 1068
law 1089
subst 1086 322 1 1088 1090
subst 1073 59 1069 1085 1091
mp 1070 1071 1092
* 128 647
= 1094 1
* 17 9
* 128 645
= 1097 1
+ 68 17
* 128 18
+ 1100 128
= 1101 1
+ 71 17
+ 168 402
+ 1104 128
= 1105 1
+ 70 17
+ 69 1107
+ 402 128
+ 168 1109
+ 168 1
= 1110 1111
mulS 17 1
law 1113
subst 240 134 1107 1114 184
refl 1108
law 1116
subst 1112 1107 134 1115 1117
+ 1104 1
+ 168 1033
= 1119 1120
* 155 128
+ 1122 5
+ 1123 1
+ 1122 8
= 1124 1125
all 1126
spec 23 69 145
spec 1127 70 1128
spec 1121 17 1129
subst 1106 1108 1064 1118 1130
= 1101 369
refl 1099
law 1133
subst 1132 68 71 145 1134
subst 1102 1103 1064 1131 1135
mulS 17 8
law 1137
subst 1098 1099 1064 1136 1138
= 1094 177
refl 1063
law 1141
subst 1140 628 9 650 1142
subst 1095 1096 1064 1139 1143
intro 1144
gen 1145
mp 1067 1093 1146
gen 1147
gen 1148
mp 75 1062 1149
intro 1150
* 109 5
= 135 1152
imp 65 1153
all 1154
= 938 48
ind 65
= 945 1
* 0 5
= 1 1159
spec 49 1 145
refl 48
law 1162
subst 1160 48 0 1161 1163
subst 1158 0 48 1164 950
mp 1156 1157 1165
= 343 1
= 978 1
+ 64 5
* 6 17
= 1 1170
spec 62 1 145
spec 61 5 1172
refl 1152
law 1174
subst 1171 1152 1169 1173 1175
= 978 42
refl 976
law 1178
subst 1177 59 64 145 1179
subst 1168 1169 1152 1176 1180
subst 1167 976 1152 1181 983
intro 1182
gen 1183
mp 1155 1166 1184
gen 1185
mp 67 1151 1186
intro 1187
* 6 109
+ 135 109
= 1189 1190
imp 61 1191
all 1192
* 109 0
+ 938 0
= 1194 1195
ind 61
* 6 0
= 1198 1
+ 945 0
= 1 1200
add0 938
law 1202
refl 1195
law 1204
subst 1201 1195 938 1203 1205
subst 944 938 1195 1206 953
mul0 109
law 1208
subst 1199 0 1195 1207 1209
mp 1196 1197 1210
* 98 6
= 1212 1
+ 58 6
* 98 5
+ 1215 98
= 1216 1
+ 60 6
+ 69 5
+ 1219 98
= 1220 1
+ 60 5
s 1222
+ 1219 17
s 1224
= 1225 1
+ 976 1
s 1227
+ 978 5
s 1229
= 1230 1
+ 976 109
+ 978 6
+ 1 6
= 1233 1234
refl 1232
law 1236
subst 1235 976 135 986 1237
= 1 1233
addS 976 1
law 1240
subst 1239 1232 1228 1241 1237
subst 1231 1232 1190 1238 1242
= 1225 109
+ 1219 1
+ 991 5
= 1245 1246
+ 168 5
+ 1248 1
+ 1111 5
= 1249 1250
all 1251
spec 29 59 145
spec 1252 1 1253
spec 1247 5 1254
refl 1223
law 1256
subst 1244 1222 1227 1255 1257
subst 1226 1228 1190 1243 1258
addS 60 5
law 1260
subst 1221 1223 1190 1259 1261
+ 1 98
= 1216 1263
refl 1214
law 1265
subst 1264 58 60 145 1266
subst 1217 1218 1190 1262 1267
mulS 6 1
law 1269
subst 1213 1214 1190 1268 1270
intro 1271
gen 1272
mp 1193 1211 1273
gen 1274
mp 63 1188 1275
intro 1276
* 51 109
= 1278 109
imp 56 1279
all 1280
* 51 0
= 1282 0
ind 56
mul0 51
law 1285
mp 1283 1284 1286
* 51 6
= 1288 1
+ 55 51
* 51 5
+ 1291 51
= 1292 1
+ 55 0
s 1294
+ 1291 0
s 1296
= 1297 1
s 55
s 1291
= 1300 109
refl 1299
law 1302
subst 1301 55 1 145 1303
= 1297 109
add0 55
law 1306
refl 1295
law 1308
subst 1305 1294 55 1307 1309
subst 1298 1299 109 1304 1310
addS 55 0
law 1312
subst 1293 1295 109 1311 1313
mulS 51 1
law 1315
subst 1289 1290 109 1314 1316
intro 1317
gen 1318
mp 1281 1287 1319
mp 57 1277 1320
intro 1321
= 448 1
+ 938 1
+ 945 5
= 1325 1
= 1325 13
refl 1324
law 1328
subst 1327 938 0 950 1329
subst 1326 2 1 926 1330
mulS 1 0
law 1332
subst 1323 1324 1 1331 1333
gen 1334
mp 54 1322 1335
intro 1336
= 149 0
imp 49 1338
all 1339
* 0 0
= 1341 0
ind 49
mul0 0
law 1344
mp 1342 1343 1345
= 170 1
+ 48 0
+ 1159 0
= 1349 1
add0 48
law 1351
subst 1350 48 0 145 1352
mulS 0 1
law 1354
subst 1347 1348 0 1353 1355
intro 1356
gen 1357
mp 1340 1346 1358
mp 50 1337 1359
intro 1360
= 129 25
imp 1362 251
= 213 8
imp 1364 158
all 1365
spec 40 17 145
spec 1366 5 1367
spec 1363 1 1368
= 802 1
= 815 1
spec 15 1 145
spec 14 5 1372
subst 1371 13 8 1373 145
subst 1370 42 8 1374 861
mp 36 1369 1375
intro 1376
gen 1377
gen 1378
gen 1379
mp 47 1361 1380
intro 1381
+ 17 109
= 1383 628
imp 1384 37
imp 38 1385
all 1386
= 486 322
= 5 1
imp 1388 1389
ind 38
= 17 1
= 488 1
subst 1393 322 1 1088 145
= 1 488
refl 486
law 1396
subst 1395 486 5 492 1397
subst 1392 486 1 1394 1398
intro 1399
mp 1390 1391 1400
= 810 9
inj 25 8
law 1403
+ 128 6
= 1405 1
subst 1406 628 9 650 145
= 1 1405
addS 17 1
law 1409
refl 1383
law 1411
subst 1408 1383 810 1410 1412
subst 813 1383 9 1407 1413
mp 1402 1404 1414
mp 36 145 1415
intro 1416
intro 1417
gen 1418
mp 1387 1401 1419
gen 1420
gen 1421
mp 41 1382 1422
intro 1423
+ 128 18
= 1425 1
+ 1021 5
= 1427 1
+ 5 17
+ 1429 1
+ 17 128
+ 1431 1
+ 17 129
= 1432 1433
+ 802 1
+ 128 8
= 1435 1436
all 1437
spec 23 5 145
spec 1438 17 1439
spec 1434 1 1440
= 1427 13
spec 829 5 830
refl 19
law 1444
subst 1442 18 1429 1443 1445
subst 1428 1430 31 1441 1446
= 1 1427
+ 1021 1
+ 128 25
= 1449 1450
+ 340 1
= 1452 565
all 1453
spec 23 17 145
spec 1454 5 1455
spec 1451 1 1456
subst 1448 19 20 1457 1445
subst 1426 19 31 1447 1458
gen 1459
gen 1460
gen 1461
mp 35 1424 1462
intro 1463
+ 17 13
+ 802 17
= 1 1466
spec 1454 1 1455
spec 1437 5 1468
refl 26
law 1470
subst 1467 26 1465 1469 1471
= 1425 129
spec 480 1 481
refl 20
law 1475
subst 1473 8 13 1474 1476
subst 1426 1465 26 1472 1477
subst 1428 20 26 1478 1457
gen 1479
gen 1480
gen 1481
mp 30 1464 1482
intro 1483
+ 18 109
+ 17 628
= 1485 1486
imp 21 1487
all 1488
+ 8 0
+ 5 322
= 1490 1491
ind 21
+ 18 0
= 1494 1
= 18 25
= 1 486
refl 322
law 1498
subst 1497 322 1 1088 1499
refl 8
law 1501
subst 1496 1 322 1500 1502
add0 8
law 1504
subst 1495 8 1491 1503 1505
mp 1492 1493 1506
+ 1021 6
= 1508 1
s 19
s 1427
= 1511 1
s 20
s 1425
= 1514 1
+ 17 9
+ 128 645
= 1517 129
refl 1516
law 1519
subst 1518 9 628 653 1520
= 1 1517
addS 17 8
law 1523
subst 1522 1516 1513 1524 1520
subst 1515 1516 1486 1521 1525
= 1511 109
refl 1510
law 1528
subst 1527 19 20 145 1529
subst 1512 1513 1486 1526 1530
addS 18 1
law 1532
subst 1509 1510 1486 1531 1533
intro 1534
gen 1535
mp 1489 1507 1536
gen 1537
gen 1538
mp 24 1484 1539
intro 1540
+ 109 5
= 628 1542
imp 14 1543
all 1544
= 322 2
ind 14
= 486 1
+ 0 5
= 1 1549
refl 2
law 1551
subst 1550 2 1 926 1552
subst 1548 1 2 1553 1088
mp 1546 1547 1554
= 647 1
s 13
+ 6 17
= 1 1558
spec 11 1 145
spec 10 5 1560
refl 1542
law 1562
subst 1559 1542 1557 1561 1563
= 645 109
refl 9
law 1566
subst 1565 8 13 145 1567
subst 646 1557 1542 1564 1568
subst 1556 9 1542 1569 650
intro 1570
gen 1571
mp 1545 1555 1572
gen 1573
mp 16 1541 1574
intro 1575
+ 6 109
s 628
= 1577 1578
imp 10 1579
all 1580
+ 109 0
s 322
= 1582 1583
ind 10
+ 6 0
= 1586 1
subst 764 1 322 1500 786
add0 109
law 1589
subst 1587 109 1583 1588 1590
mp 1584 1585 1591
+ 98 6
= 1593 1
s 7
+ 98 5
s 1596
= 1597 1
s 9
s 645
= 1600 109
refl 1599
law 1602
subst 1601 9 628 653 1603
= 1597 109
refl 1595
law 1606
subst 1605 7 9 145 1607
subst 1598 1599 1578 1604 1608
addS 6 1
law 1610
subst 1594 1595 1578 1609 1611
intro 1612
gen 1613
mp 1581 1592 1614
gen 1615
mp 12 1576 1616
intro 1617
+ 0 109
= 1619 109
imp 3 1620
all 1621
+ 0 0
= 1623 0
ind 3
add0 0
law 1626
mp 1624 1625 1627
+ 0 6
= 1629 1
s 2
s 1549
= 1632 109
refl 1631
law 1634
subst 1633 2 1 145 1635
addS 0 1
law 1637
subst 1630 1631 109 1636 1638
intro 1639
gen 1640
mp 1622 1628 1641
mp 4 1618 1642"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n1 = 0) → False) → (n0 = 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((n1 = 0) → False) → (n0 = 0))))) :=
  exportedNegative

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
