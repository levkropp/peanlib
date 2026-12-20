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
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n5
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
= 2 14
imp 38 5
all 39
imp 40 5
z
s 42
+ 43 1
= 44 9
imp 45 5
all 46
imp 47 5
s 14
+ 49 1
= 50 3
imp 51 5
all 52
imp 53 5
v n6
* 55 0
* 16 14
+ 56 57
* 16 1
+ 9 59
= 58 60
imp 61 5
all 62
imp 63 5
imp 64 5
all 65
imp 66 5
imp 67 5
imp 54 68
imp 69 5
imp 70 5
all 71
imp 72 5
imp 48 73
imp 41 74
imp 37 75
all 76
all 77
all 78
all 79"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
= 25 69
imp 226 89
all 227
imp 228 89
imp 225 229
all 230
all 231
= 70 5
imp 233 89
all 234
imp 235 89
imp 197 113
imp 236 237
all 238
all 239
= 48 5
imp 241 89
all 242
imp 243 89
imp 244 196
all 245
= 59 17
imp 247 89
all 248
imp 249 89
imp 250 109
imp 236 251
all 252
all 253
= 70 132
imp 255 89
all 256
imp 257 89
= 70 117
imp 259 89
all 260
imp 261 89
v n5
= 59 263
imp 264 89
all 265
imp 266 89
= 59 132
imp 268 89
all 269
imp 270 89
= 59 117
imp 272 89
all 273
imp 274 89
imp 271 275
imp 267 276
all 277
imp 278 89
imp 262 279
imp 280 89
imp 281 89
imp 258 282
imp 283 89
imp 271 250
imp 267 285
all 286
imp 287 89
imp 275 288
imp 289 89
imp 290 89
imp 271 291
imp 292 89
imp 293 109
imp 284 294
all 295
all 296
all 297
all 298
= 8 0
imp 300 89
all 301
imp 302 89
imp 303 196
all 304
imp 250 250
imp 97 306
all 307
imp 308 89
imp 92 309
imp 310 89
imp 311 89
imp 97 312
imp 313 89
all 314
imp 225 202
all 316
= 221 6
imp 318 89
all 319
imp 320 89
all 321
s 117
= 7 323
imp 324 89
all 325
imp 326 89
* 323 1
+ 328 5
= 329 17
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
imp 336 89
all 337
imp 338 89
all 339
all 340
= 7 117
imp 342 89
all 343
imp 344 89
+ 69 1
= 346 117
imp 347 89
imp 345 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 225 356
all 357
all 358
= 17 0
= 1 117
imp 360 361
= 221 117
imp 363 89
all 364
imp 365 89
* 117 1
+ 367 5
= 368 132
imp 369 89
all 370
imp 371 89
imp 372 89
imp 345 373
imp 374 89
imp 366 375
imp 376 89
imp 362 377
imp 378 89
imp 350 379
all 380
all 381
all 382
all 383
= 5 0
= 1 17
imp 385 386
= 221 17
imp 388 89
all 389
imp 390 89
= 7 17
imp 392 89
all 393
imp 394 89
+ 70 5
= 396 117
imp 397 89
all 398
imp 399 89
imp 400 89
imp 395 401
imp 402 89
imp 391 403
imp 404 89
imp 387 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
imp 178 113
all 413
all 414
= 367 17
imp 416 89
all 417
imp 418 89
= 367 18
imp 420 89
all 421
imp 422 89
= 367 5
imp 424 89
all 425
imp 426 89
imp 423 427
imp 419 428
all 429
all 430
all 431
imp 423 419
imp 427 433
all 434
all 435
all 436
+ 17 153
+ 0 367
= 438 439
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 236
all 447
all 448
* 263 5
+ 132 450
* 263 1
+ 117 452
= 451 453
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
+ 117 450
+ 17 452
= 461 462
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
= 451 462
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
imp 469 476
imp 460 477
all 478
all 479
all 480
all 481
* 132 5
+ 117 483
* 132 1
+ 17 485
= 484 486
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
+ 17 483
+ 117 485
= 494 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 493 502
all 503
all 504
all 505
= 485 117
imp 507 89
all 508
imp 509 89
imp 493 469
imp 510 511
all 512
all 513
all 514
all 515
imp 236 446
all 517
all 518
imp 267 250
imp 271 520
all 521
imp 522 89
imp 271 523
imp 524 89
imp 525 89
imp 275 526
imp 527 89
imp 275 520
all 529
imp 530 89
imp 271 531
imp 532 89
imp 533 89
imp 250 534
imp 535 89
imp 528 536
imp 460 537
all 538
all 539
all 540
all 541
imp 360 385
= 7 132
imp 544 89
all 545
imp 546 89
* 117 17
+ 548 1
= 549 132
imp 550 89
imp 547 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 366 556
imp 557 89
imp 543 558
imp 559 89
imp 350 560
all 561
all 562
all 563
all 564
imp 385 196
imp 391 353
imp 567 89
imp 566 568
imp 569 89
imp 570 89
all 571
imp 572 89
all 573
all 574
imp 205 395
all 576
all 577
s 132
+ 579 1
s 263
= 580 581
imp 582 89
all 583
imp 584 89
* 579 5
+ 586 117
= 587 263
* 579 1
+ 589 17
= 590 263
imp 591 209
imp 588 592
imp 585 593
all 594
all 595
all 596
all 597
all 598
all 599
+ 323 1
= 601 263
imp 602 89
all 603
imp 604 89
* 132 117
+ 606 17
= 607 263
imp 608 89
imp 605 609
imp 610 89
= 7 263
imp 612 89
all 613
imp 614 89
+ 483 1
= 616 263
imp 617 89
imp 615 618
imp 619 89
= 117 5
= 17 1
imp 622 89
imp 621 623
imp 624 89
imp 620 625
imp 611 626
all 627
all 628
all 629
all 630
all 631
all 632
imp 379 350
imp 560 634
imp 366 635
all 636
all 637
all 638
all 639
imp 379 347
imp 560 641
all 642
all 643
all 644
all 645
+ 132 367
= 438 647
imp 648 89
all 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 407 654
all 655
all 656
all 657
imp 275 250
imp 271 659
all 660
imp 661 89
imp 250 662
imp 663 89
imp 664 89
imp 275 665
imp 666 89
imp 275 285
all 668
imp 669 89
imp 275 670
imp 671 89
imp 672 89
imp 250 673
imp 674 89
imp 667 675
all 676
all 677
all 678
v n8
* 680 263
+ 681 132
v n7
= 682 683
* 680 17
+ 606 685
* 680 1
+ 483 687
v n6
+ 688 689
= 686 690
+ 17 450
* 680 692
* 683 117
+ 693 694
* 263 117
+ 1 696
* 680 697
* 683 5
+ 698 699
+ 700 689
= 695 701
imp 691 702
imp 684 703
all 704
all 705
all 706
all 707
all 708
all 709
all 710
all 711
all 712
= 118 132
imp 714 89
all 715
imp 716 89
* 689 117
* 263 17
+ 718 719
* 689 5
+ 721 452
+ 722 132
= 720 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 730 89
all 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 667 736
imp 717 737
all 738
all 739
all 740
all 741
all 737
all 743
all 744
+ 719 483
= 746 495
imp 747 89
all 748
imp 749 89
imp 750 89
all 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 391 756
imp 667 757
all 758
all 759
all 760
* 17 132
+ 762 450
* 17 117
+ 764 452
= 763 765
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 460 772
all 773
all 774
all 775
all 776
+ 151 450
+ 548 452
= 778 779
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 460 786
all 787
all 788
all 789
all 790
hyp
* 683 17
+ 793 721
* 689 1
+ 132 795
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 89
imp 615 804
imp 805 89
imp 806 89
all 807
imp 808 89
+ 263 795
= 794 810
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
= 221 132
imp 820 89
all 821
imp 822 89
= 367 263
imp 824 89
all 825
imp 826 89
= 367 132
imp 828 89
all 829
imp 830 89
= 59 689
imp 832 89
all 833
imp 834 89
imp 267 271
imp 835 836
all 837
imp 838 89
imp 831 839
imp 840 89
imp 841 89
imp 827 842
imp 843 89
= 59 683
imp 845 89
all 846
imp 847 89
imp 835 250
imp 848 849
all 850
imp 851 89
imp 267 852
imp 853 89
imp 854 89
imp 835 855
imp 856 89
= 221 263
imp 858 89
all 859
imp 860 89
+ 685 699
* 683 1
+ 117 863
= 862 864
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
imp 873 89
imp 861 874
imp 857 875
= 59 680
imp 877 89
all 878
imp 879 89
imp 880 659
all 881
imp 882 89
imp 250 883
imp 884 89
imp 885 89
imp 848 886
imp 887 89
v n9
* 889 17
+ 890 483
= 891 495
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 391 901
imp 888 902
all 903
spec 760 132 792
spec 904 117 905
spec 876 17 906
mp 844 907 792
mp 823 908 792
= 7 689
imp 910 89
all 911
imp 912 89
+ 263 863
= 862 914
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
imp 913 922
imp 923 89
imp 924 89
all 925
imp 926 89
= 263 0
* 5 17
= 1 929
imp 928 930
= 221 689
imp 932 89
all 933
imp 934 89
+ 795 5
= 936 764
imp 937 89
all 938
imp 939 89
imp 940 89
imp 913 941
imp 942 89
imp 935 943
imp 944 89
imp 931 945
imp 946 89
imp 947 89
all 948
= 1 764
imp 385 950
* 117 132
= 396 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 395 957
imp 958 89
imp 391 959
imp 960 89
imp 951 961
imp 962 89
imp 963 89
all 964
imp 965 89
spec 411 64 792
spec 966 132 967
= 7 683
imp 969 89
all 970
imp 971 89
* 680 5
+ 890 973
+ 689 687
= 974 975
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
imp 972 983
imp 984 89
imp 985 89
all 986
imp 987 89
spec 986 1 792
mp 944 792 792
intro 990
intro 991
mp 946 792 992
intro 993
dne 994
mp 935 995 792
mp 913 792 792
intro 997
intro 998
mp 942 996 999
intro 1000
dne 1001
mp 913 792 1002
* 680 952
+ 1004 699
= 1005 914
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
+ 1004 863
= 862 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
* 889 117
+ 1021 973
* 132 263
* 889 1023
+ 1024 687
= 1022 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
+ 1024 973
+ 17 687
= 1033 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 1022 1034
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1041 1048
imp 1032 1049
v n10
* 1051 132
* 889 5
+ 1052 1053
* 889 1
+ 117 1055
= 1054 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
+ 117 1053
+ 17 1055
= 1064 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
= 1054 1065
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1072 1079
imp 1063 1080
all 1081
* 689 929
* 1051 5
+ 132 1084
* 1051 1
+ 117 1086
= 1085 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
+ 117 1084
+ 17 1086
= 1095 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
= 1085 1096
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1103 1110
imp 1094 1111
all 1112
all 1113
spec 481 263 792
spec 1114 795 1115
spec 1082 1083 1116
spec 1050 117 1117
+ 17 699
+ 952 863
= 1119 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
+ 117 973
+ 1023 687
= 1128 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
+ 764 973
* 17 1023
+ 1138 687
= 1137 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1136 1146
+ 132 1053
= 1148 1056
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
+ 762 1053
+ 764 1055
= 1156 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1155 1164
all 1165
+ 762 1084
+ 764 1086
= 1167 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1094 1175
all 1176
all 1177
spec 776 263 792
spec 1178 1 1179
spec 1166 929 1180
spec 1147 689 1181
= 689 0
imp 1183 950
= 221 683
imp 1185 89
all 1186
imp 1187 89
+ 863 5
= 1189 952
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 972 1194
imp 1195 89
imp 1188 1196
imp 1197 89
imp 1184 1198
imp 1199 89
+ 17 973
= 1201 1129
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1200 1208
= 1 952
imp 385 1210
= 396 1023
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 395 1216
imp 1217 89
imp 391 1218
imp 1219 89
imp 1211 1220
imp 1221 89
* 263 689
+ 1223 367
= 438 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1222 1231
all 1232
spec 657 929 792
spec 1233 263 1234
spec 1209 1 1235
mp 947 1236 792
mp 1127 1182 1237
mp 1020 1118 1238
* 683 263
+ 1240 687
= 1201 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
* 721 17
* 793 117
= 1250 1
* 17 689
* 5 1252
* 683 764
= 1 1254
= 1254 1
* 689 17
* 5 1257
* 17 694
= 1259 70
* 1 683
= 863 1261
spec 66 689 792
spec 1262 17 1263
refl 1258
law 1265
subst 1260 1257 1252 1264 1266
* 5 689
* 1268 17
* 17 683
* 1270 1
* 17 863
= 1271 1272
* 153 1
* 117 59
= 1274 1275
all 1276
spec 86 5 792
spec 1277 689 1278
spec 1273 17 1279
* 1 117
= 1250 1281
spec 1262 5 1263
refl 1249
law 1284
subst 1282 721 1268 1283 1285
= 1 1250
* 793 1
* 683 70
= 1288 1289
* 973 1
* 680 59
= 1291 1292
all 1293
spec 86 689 792
spec 1294 5 1295
spec 1290 17 1296
subst 1287 1249 1083 1297 1285
subst 1256 1249 1269 1286 1298
subst 1256 1269 1258 1280 1299
subst 1256 1258 1253 1267 1300
refl 1083
law 1302
subst 1255 1083 1253 1301 1303
* 1270 117
= 1305 1
subst 1306 1258 1253 1267 1280
subst 1251 1269 1253 1307 1286
subst 1251 1253 1083 1304 1308
* 680 117
+ 1310 699
+ 689 863
= 1311 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
* 889 132
+ 1320 973
+ 683 687
= 1321 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
* 1320 17
+ 1330 973
+ 793 687
= 1331 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1329 1339
* 1051 263
+ 1341 1053
= 1342 1056
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
* 1341 17
+ 1350 1053
+ 548 1055
= 1351 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1349 1359
all 1360
+ 151 1084
+ 548 1086
= 1362 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1094 1370
all 1371
all 1372
spec 790 263 792
spec 1373 721 1374
spec 1361 132 1375
spec 1340 17 1376
mp 1319 1377 792
subst 1248 1249 1083 1309 1378
subst 1041 151 117 792 1379
mp 1012 1239 1380
mp 921 1003 1381
intro 1382
mp 924 989 1383
intro 1384
mp 988 792 1385
intro 1386
gen 1387
mp 949 968 1388
intro 1389
dne 1390
mp 927 792 1391
intro 1392
gen 1393
mp 819 909 1394
intro 1395
dne 1396
mp 809 792 1397
intro 1398
gen 1399
mp 235 792 1400
intro 1401
dne 1402
intro 1403
intro 1404
intro 1405
gen 1406
gen 1407
gen 1408
gen 1409
intro 1410
+ 696 721
+ 606 795
= 1412 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
* 689 132
+ 1421 699
* 263 132
+ 1423 863
= 1422 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
* 689 548
+ 696 1432
= 1433 1413
imp 1434 89
all 1435
imp 1436 89
spec 1429 69 792
* 263 69
+ 151 1439
* 263 70
+ 548 1441
= 1440 1442
spec 1435 70 792
= 1433 1
* 451 17
+ 263 1257
* 1447 117
= 1448 1
* 453 17
+ 132 721
* 1451 117
= 1452 1
* 17 263
* 1 1454
+ 1455 764
* 689 153
+ 606 1457
= 1 1458
= 1458 1
+ 764 1455
+ 952 1
+ 1 952
= 1462 1463
spec 15 764 792
spec 1464 1455 1465
+ 764 1441
+ 952 1457
= 1468 1462
= 1457 1
* 1 17
* 263 1471
* 5 117
* 689 1473
= 1474 1
* 1 719
* 5 718
= 1477 59
* 1 689
= 795 1479
spec 66 263 792
spec 1480 17 1481
refl 1476
law 1483
subst 1478 719 1454 1482 1484
* 1 263
* 1486 17
* 1268 1
* 5 795
= 1488 1489
spec 86 1 792
spec 85 263 1491
spec 1490 17 1492
* 452 17
* 721 117
= 1495 1281
spec 1480 1 1481
refl 1494
law 1498
subst 1496 452 1486 1497 1499
= 1 1495
* 721 1
* 689 59
= 1502 1503
* 699 1
* 683 59
= 1505 1506
all 1507
spec 86 263 792
spec 1508 1 1509
spec 1504 17 1510
subst 1501 1494 1472 1511 1499
subst 1475 1494 1487 1500 1512
subst 1475 1487 1476 1493 1513
subst 1475 1476 1455 1485 1514
= 1457 795
= 367 1281
spec 66 17 792
spec 1517 1 1518
refl 1441
law 1520
subst 1516 70 1471 1519 1521
subst 1470 1472 1455 1515 1522
refl 1467
law 1524
subst 1469 1441 1455 1523 1525
+ 1 1457
= 1458 1527
* 1 132
= 485 1529
spec 66 117 792
spec 1530 17 1531
refl 1442
law 1533
subst 1528 548 764 1532 1534
subst 1460 1467 1461 1526 1535
subst 1460 1461 1456 1466 1536
subst 1459 1442 1456 1537 1534
+ 1486 117
* 1539 17
+ 1268 132
* 1541 117
= 1542 1
+ 1487 548
* 1268 117
+ 1545 606
= 1546 1
+ 1455 548
* 117 689
* 5 1549
+ 1550 606
+ 1550 1
= 1551 1552
refl 1548
law 1554
subst 1553 548 764 1532 1555
+ 1 606
= 1546 1557
= 1545 1
subst 1559 1476 1455 1485 1493
refl 1544
law 1561
subst 1558 1487 1455 1560 1562
subst 1547 1548 1456 1556 1563
* 1541 1
+ 1488 485
= 1565 1566
+ 1270 5
* 1568 1
+ 1271 59
= 1569 1570
all 1571
spec 80 1486 792
spec 1572 117 1573
spec 1567 17 1574
subst 1543 1544 1456 1564 1575
= 1452 1281
= 1451 1
+ 117 1486
+ 1 132
= 133 1580
spec 15 117 792
spec 1581 1486 1582
= 1451 133
refl 453
law 1585
subst 1584 452 1486 1497 1586
subst 1578 1579 1539 1583 1587
refl 1450
law 1589
subst 1577 453 1539 1588 1590
subst 1453 1540 1456 1576 1591
subst 1453 1456 1442 1538 1592
= 1448 1281
refl 1446
law 1595
subst 1594 451 453 792 1596
subst 1449 1450 1442 1593 1597
* 5 1454
+ 1599 762
= 1 1448
* 5 263
+ 1602 132
* 1603 17
+ 1252 263
* 1605 117
= 1606 1
* 1602 17
+ 1608 151
* 1252 117
+ 1610 696
= 1611 1
+ 1599 151
* 17 1549
+ 1614 696
+ 1614 1
= 1615 1616
= 452 1486
spec 66 132 792
spec 1618 17 1619
refl 1613
law 1621
subst 1617 151 762 1620 1622
= 1611 697
= 1610 1
* 5 719
* 17 718
= 1627 70
refl 1626
law 1629
subst 1628 719 1454 1482 1630
* 1252 1
* 17 795
= 1632 1633
spec 1277 263 1278
spec 1634 17 1635
subst 1625 1626 1599 1631 1636
refl 1609
law 1638
subst 1624 1608 1599 1637 1639
subst 1612 1613 1600 1623 1640
* 1605 1
+ 1632 452
= 1642 1643
* 117 683
+ 1645 5
* 1646 1
* 1645 1
+ 1648 59
= 1647 1649
all 1650
spec 80 1602 792
spec 1651 132 1652
spec 1644 17 1653
subst 1607 1609 1600 1641 1654
= 1447 1
+ 132 1602
+ 263 1
+ 1 263
= 1658 1659
spec 15 132 792
spec 1660 1602 1661
= 1447 1658
spec 1480 5 1481
refl 451
law 1665
subst 1663 450 1602 1664 1666
subst 1656 1657 1603 1662 1667
subst 1594 451 1603 1668 1596
subst 1449 1604 1600 1655 1669
subst 1601 1446 1600 1670 1596
+ 762 1599
* 117 263
+ 1673 1
+ 1 1673
= 1674 1675
spec 15 762 792
spec 1676 1599 1677
+ 762 1439
+ 1673 1432
= 1680 1674
= 1432 1
* 263 929
* 689 764
= 1684 1
* 450 17
* 1257 117
= 1687 1281
refl 1686
law 1689
subst 1688 450 1602 1664 1690
= 1 1687
* 1257 1
* 689 70
= 1693 1694
spec 1508 5 1509
spec 1695 17 1696
subst 1692 1686 1683 1697 1690
subst 1685 1686 1608 1691 1698
subst 1685 1608 1626 1636 1699
subst 1685 1626 1599 1631 1700
= 1432 795
spec 1517 5 1518
refl 1439
law 1704
subst 1702 69 929 1703 1705
subst 1682 1683 1599 1701 1706
refl 1679
law 1708
subst 1681 1439 1599 1707 1709
+ 1 1432
= 1433 1711
refl 1440
law 1713
subst 1712 151 762 1620 1714
subst 1445 1679 1672 1710 1715
subst 1445 1672 1600 1678 1716
subst 1445 1600 1446 1671 1717
subst 1445 1446 1442 1598 1718
mp 1443 1444 1719
intro 1720
mp 1437 1438 1721
intro 1722
mp 1431 792 1723
intro 1724
gen 1725
mp 456 792 1726
intro 1727
dne 1728
mp 1420 792 1729
intro 1730
gen 1731
mp 459 792 1732
intro 1733
dne 1734
intro 1735
gen 1736
gen 1737
gen 1738
gen 1739
mp 791 1411 1740
intro 1741
+ 1673 721
+ 952 795
= 1743 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
* 132 689
+ 1752 699
+ 1023 863
= 1753 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
= 1680 1744
imp 1762 89
all 1763
imp 1764 89
spec 1759 69 792
= 1679 1467
spec 1763 70 792
= 1680 1
* 17 451
* 117 1447
= 1771 1
* 17 453
* 117 1451
= 1774 1
= 1 1468
= 1468 1
subst 1777 1461 1456 1466 1526
subst 1776 1467 1456 1778 1525
* 17 1539
* 117 1541
= 1781 1
* 17 1486
+ 1783 764
* 117 1268
+ 1785 952
= 1786 1463
= 1785 1
* 1471 263
* 1473 1
* 5 367
= 1790 1791
spec 85 17 1491
spec 1792 263 1793
* 70 263
* 153 689
= 1796 1479
refl 1795
law 1798
subst 1797 70 1471 1519 1799
= 1 1796
* 483 1
* 132 59
= 1802 1803
all 1804
spec 86 17 792
spec 1805 1 1806
spec 1276 263 1807
subst 1801 1795 1783 1808 1799
subst 1788 1795 1789 1800 1809
subst 1788 1789 1455 1794 1810
refl 1784
law 1812
subst 1787 1783 1455 1811 1813
+ 1268 1
* 117 1815
+ 1785 367
= 1816 1817
* 132 8
+ 483 485
= 1819 1820
all 1821
spec 74 17 792
spec 1822 1486 1823
spec 1818 117 1824
subst 1782 1784 1456 1814 1825
= 1774 367
refl 1773
law 1828
subst 1827 453 1539 1588 1829
subst 1775 1780 1456 1826 1830
subst 1775 1456 1467 1779 1831
= 1771 367
refl 1770
law 1834
subst 1833 451 453 792 1835
subst 1772 1773 1467 1832 1836
= 1 1771
* 17 1603
* 117 1605
= 1840 1
* 17 1602
+ 1842 762
* 117 1252
+ 1844 1673
= 1845 1675
= 1844 1
* 929 263
* 764 1
* 17 367
= 1849 1850
spec 1277 17 1278
spec 1851 263 1852
* 69 263
* 548 689
= 1855 1479
refl 1854
law 1857
subst 1856 69 929 1703 1858
= 1 1855
* 548 1
* 117 70
= 1861 1862
spec 1805 5 1806
spec 1863 263 1864
subst 1860 1854 1842 1865 1858
subst 1847 1854 1848 1859 1866
subst 1847 1848 1599 1853 1867
refl 1843
law 1869
subst 1846 1842 1599 1868 1870
+ 1252 1
* 117 1872
+ 1844 367
= 1873 1874
spec 1822 1602 1823
spec 1875 132 1876
subst 1841 1843 1600 1871 1877
subst 1833 451 1603 1668 1835
subst 1772 1839 1600 1878 1879
subst 1838 1770 1600 1880 1835
subst 1769 1672 1600 1678 1710
subst 1769 1600 1770 1881 1882
subst 1769 1770 1467 1837 1883
mp 1767 1768 1884
intro 1885
mp 1765 1766 1886
intro 1887
mp 1761 792 1888
intro 1889
gen 1890
mp 456 792 1891
intro 1892
dne 1893
mp 1751 792 1894
intro 1895
gen 1896
mp 459 792 1897
intro 1898
dne 1899
intro 1900
gen 1901
gen 1902
gen 1903
gen 1904
mp 777 1742 1905
intro 1906
+ 694 1257
+ 699 795
+ 1909 132
= 1908 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 293 1923
imp 835 659
all 1925
imp 1926 89
imp 250 1927
imp 1928 89
imp 1929 89
imp 267 1930
imp 1931 89
+ 1310 719
+ 973 452
+ 1934 132
= 1933 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1932 1948
all 1949
spec 744 17 792
spec 1950 5 1951
spec 1924 1 1952
mp 667 1953 792
+ 1257 450
+ 132 452
= 1955 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 819 89
= 862 1312
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
= 974 1322
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
= 689 198
imp 1988 89
all 1989
spec 316 263 792
mp 935 1991 792
* 1051 17
+ 1993 1053
+ 680 1055
= 1994 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
+ 689 762
* 889 2006
+ 2007 973
= 2008 1322
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
+ 132 1471
spec 2003 2016 792
+ 263 1473
* 680 2018
* 683 132
+ 2019 2020
= 2021 1312
imp 2022 89
all 2023
imp 2024 89
spec 2013 117 792
* 683 2016
+ 2027 718
+ 793 5
* 689 2029
+ 263 2030
= 2028 2031
spec 2023 2029 792
= 2021 1
+ 2020 718
* 863 17
+ 2035 2036
+ 681 2020
* 973 117
+ 2038 2039
= 2040 1
+ 794 263
+ 2042 2036
+ 1310 1471
+ 2044 689
+ 2045 2039
+ 1310 17
* 1 2047
+ 689 2048
= 2046 2049
= 1 683
refl 689
law 2052
subst 2051 689 198 792 2053
* 6 17
+ 1310 2055
+ 2056 689
+ 2057 2039
= 2058 1
* 1 1270
+ 1270 263
+ 5 2061
+ 2060 2062
+ 64 2063
* 198 2029
+ 263 2065
* 6 2047
+ 689 2067
= 1 2068
= 2068 1
+ 5 1270
+ 2060 2071
+ 64 2072
+ 263 2073
* 117 680
* 5 2075
+ 17 2075
+ 2076 2077
+ 929 2078
+ 689 2079
= 2080 1
+ 263 2072
+ 64 2082
+ 689 2078
+ 929 2084
+ 929 1
= 2085 2086
= 2084 1
+ 263 2071
+ 2060 2089
+ 689 2077
+ 2076 2091
+ 2076 1
= 2092 2093
= 2091 1
+ 263 1270
+ 5 2096
+ 689 2075
+ 17 2098
= 2099 25
+ 689 1
+ 1 689
= 2101 2102
spec 15 263 792
spec 2103 1270 2104
refl 2097
law 2106
subst 2100 2096 2061 2105 2107
+ 689 25
+ 17 2101
= 2109 2110
+ 683 8
+ 683 1
+ 5 2113
= 2112 2114
all 2115
spec 34 263 792
spec 2116 5 2117
spec 2111 1270 2118
subst 2095 2097 2062 2108 2119
refl 2090
law 2121
subst 2094 2089 2062 2120 2122
+ 689 2093
+ 2076 2101
= 2124 2125
spec 2116 2060 2117
spec 2126 2071 2127
subst 2088 2090 2063 2123 2128
refl 2083
law 2130
subst 2087 2082 2063 2129 2131
+ 689 2086
+ 929 2101
= 2133 2134
spec 2116 64 2117
spec 2135 2072 2136
subst 2081 2083 2064 2132 2137
= 2068 2101
= 2067 1
* 221 2071
+ 51 5
* 2142 2077
= 2143 1
+ 64 2060
+ 2071 2145
+ 929 2076
+ 2077 2147
= 2148 1
+ 2060 1270
+ 64 2150
+ 5 2151
+ 2076 2075
+ 929 2153
+ 17 2154
= 2155 1
+ 5 2150
+ 64 2157
+ 17 2153
+ 929 2159
= 2160 2086
+ 17 2093
+ 2076 25
= 2162 2163
+ 117 8
+ 5 118
= 2165 2166
all 2167
spec 34 5 792
spec 2168 2060 2169
spec 2164 1270 2170
refl 2158
law 2172
subst 2161 2157 2072 2171 2173
+ 17 2086
+ 929 25
= 2175 2176
spec 2168 64 2169
spec 2177 2150 2178
subst 2156 2158 2073 2174 2179
+ 1270 2145
+ 5 2181
+ 2075 2147
+ 17 2183
= 2184 25
= 2183 1
+ 1270 2060
+ 64 2187
+ 2075 2076
+ 929 2189
= 2190 2086
+ 2075 1
+ 1 2075
= 2192 2193
spec 15 1270 792
spec 2194 2060 2195
refl 2188
law 2197
subst 2191 2187 2150 2196 2198
+ 2075 2086
+ 929 2192
= 2200 2201
* 132 889
+ 2203 8
+ 2203 1
+ 5 2205
= 2204 2206
all 2207
spec 34 1270 792
spec 2208 64 2209
spec 2202 2060 2210
subst 2186 2188 2151 2199 2211
refl 2182
law 2213
subst 2185 2181 2151 2212 2214
+ 2077 1
+ 17 2192
= 2216 2217
= 164 2165
all 2219
spec 23 5 792
spec 2220 1270 2221
spec 2218 2145 2222
subst 2149 2182 2152 2215 2223
subst 2149 2152 2073 2180 2224
* 51 2071
* 1 2071
+ 2226 2227
* 51 2077
* 5 2077
+ 2229 2230
= 2231 1
+ 2071 2227
+ 2077 2230
= 2234 2216
* 5 25
+ 929 59
= 2236 2237
spec 74 1 792
spec 73 5 2239
spec 2238 1270 2240
refl 2233
law 2242
subst 2235 2227 2145 2241 2243
+ 1 2230
= 2231 2245
= 2229 1
* 51 5
* 51 1270
+ 2248 2249
* 51 17
* 51 2075
+ 2251 2252
= 2253 1
+ 5 2249
+ 17 2252
= 2256 25
spec 56 1270 792
refl 2255
law 2259
subst 2257 2249 1270 2258 2260
+ 1 2252
= 2253 2262
spec 56 5 792
refl 2250
law 2265
subst 2263 2248 5 2264 2266
subst 2254 2255 2071 2261 2267
* 51 25
+ 2251 55
= 2269 2270
* 51 8
+ 2248 55
= 2272 2273
all 2274
spec 74 51 792
spec 2275 5 2276
spec 2271 1270 2277
subst 2247 2250 2071 2268 2278
refl 2228
law 2280
subst 2246 2226 2071 2279 2281
subst 2232 2233 2146 2244 2282
* 2142 1
+ 55 59
= 2284 2285
all 2286
spec 80 51 792
spec 2287 1 2288
spec 2286 2071 2289
subst 2144 2228 2146 2283 2290
subst 2144 2146 2073 2225 2291
* 221 2029
* 2142 2047
= 2294 2284
= 2047 1
spec 2194 5 2195
= 2047 42
* 1 680
= 687 2299
spec 66 683 792
spec 2300 17 2301
refl 2029
law 2303
subst 2298 793 1270 2302 2304
subst 2296 1568 2071 2297 2305
refl 2293
law 2307
subst 2295 2029 2071 2306 2308
= 2067 2048
= 6 1
+ 1 51
spec 15 1 792
spec 14 51 2313
+ 5 51
= 1 2315
= 2315 1
+ 1 0
s 2318
+ 5 0
s 2320
= 2321 198
add0 1
law 2323
refl 2319
law 2325
subst 2322 2318 1 2324 2326
addS 1 0
law 2328
subst 2317 2319 198 2327 2329
refl 2312
law 2331
subst 2316 2312 198 2330 2332
subst 2311 2312 221 2314 2333
refl 2065
law 2335
subst 2310 198 221 2334 2336
subst 2140 2293 2141 2309 2337
subst 2140 2141 2073 2292 2338
refl 2066
law 2340
subst 2139 2065 2073 2339 2341
subst 2070 2074 2064 2138 2342
subst 2069 2066 2064 2343 2341
+ 64 2062
+ 2345 2060
+ 2075 689
+ 17 2347
+ 929 2348
+ 2349 2076
= 2350 1
+ 2062 2060
+ 64 2352
+ 2348 2076
+ 929 2354
= 2355 2086
= 2354 1
+ 2060 2061
+ 5 2358
spec 2164 2061 2170
+ 2061 2060
+ 5 2361
+ 2347 2076
+ 17 2363
= 2364 25
= 2363 1
+ 2060 263
+ 1270 2367
+ 2075 2093
+ 2076 2192
= 2369 2370
spec 2208 2060 2209
spec 2371 263 2372
+ 263 2060
+ 1270 2374
+ 689 2076
+ 2075 2376
= 2377 2192
spec 2103 2060 2104
refl 2375
law 2380
subst 2378 2374 2367 2379 2381
+ 2347 1
+ 2075 2101
= 2383 2384
+ 2203 5
+ 2386 1
= 2387 2204
all 2388
spec 23 1270 792
spec 2389 263 2390
spec 2385 2060 2391
subst 2366 2375 2368 2382 2392
subst 2366 2368 2358 2373 2393
refl 2362
law 2395
subst 2365 2361 2358 2394 2396
+ 2348 1
+ 17 2383
= 2398 2399
spec 2220 2061 2221
spec 2400 2060 2401
subst 2357 2362 2359 2397 2402
subst 2357 2359 2063 2360 2403
refl 2353
law 2405
subst 2356 2352 2063 2404 2406
+ 2349 1
+ 929 2398
= 2408 2409
+ 764 5
+ 2411 1
+ 764 8
= 2412 2413
all 2414
spec 23 64 792
spec 2415 2062 2416
spec 2410 2060 2417
subst 2351 2353 2064 2407 2418
+ 2345 2036
+ 2349 2039
= 2421 2408
= 2039 1
* 1261 17
* 5 680
* 2425 117
= 2426 1
* 1 793
* 5 1310
= 2429 59
refl 2428
law 2431
subst 2430 793 1270 2302 2432
* 2425 1
* 5 687
= 2434 2435
spec 85 683 1491
spec 2436 17 2437
subst 2427 2428 2060 2433 2438
= 2039 1281
spec 2300 1 2301
refl 2036
law 2442
subst 2440 863 1261 2441 2443
subst 2423 2424 2060 2439 2444
refl 2420
law 2446
subst 2422 2036 2060 2445 2447
+ 1 2039
= 2058 2449
* 198 5
+ 793 2451
+ 2452 263
= 2057 1
+ 64 2071
+ 2455 263
+ 929 2077
+ 2457 689
= 2458 1
+ 2071 263
+ 64 2460
+ 2077 689
+ 929 2462
= 2463 2086
spec 2218 263 2222
refl 2461
law 2466
subst 2464 2460 2062 2465 2467
+ 2457 1
+ 929 2216
= 2469 2470
spec 2415 2071 2416
spec 2471 263 2472
subst 2459 2461 2345 2468 2473
= 2057 2102
= 2056 1
+ 64 5
+ 1270 2477
+ 929 17
+ 2075 2479
= 2480 1
+ 64 1568
+ 2075 17
+ 929 2483
= 2484 2086
refl 2482
law 2486
subst 2485 1568 2071 2297 2487
spec 2202 5 2210
subst 2481 2482 2455 2488 2489
+ 1270 2451
+ 2075 2055
= 2492 2192
= 2055 1
* 221 5
* 2142 17
= 2496 1
+ 5 64
= 25 42
spec 15 5 792
spec 2499 64 2500
+ 2248 64
+ 2251 929
+ 1 929
= 2503 2504
refl 2502
law 2506
subst 2505 2248 5 2264 2507
spec 2286 5 2289
subst 2497 2502 2498 2508 2509
subst 2497 2498 2477 2501 2510
= 2055 1471
refl 2451
law 2513
subst 2512 198 221 2334 2514
subst 2494 2495 2477 2511 2515
refl 2491
law 2517
subst 2493 2451 2477 2516 2518
+ 1 2055
= 2056 2520
refl 2452
law 2522
subst 2521 793 1270 2302 2523
subst 2476 2491 2478 2519 2524
subst 2476 2478 2455 2490 2525
refl 2453
law 2527
subst 2475 2452 2455 2526 2528
subst 2454 2456 2345 2474 2529
+ 2453 2036
refl 2531
law 2532
subst 2450 2453 2345 2530 2533
subst 2059 2420 2346 2448 2534
subst 2059 2346 2064 2419 2535
subst 2059 2064 2066 2344 2536
subst 2050 198 689 2054 2537
= 2040 2449
refl 2037
law 2540
subst 2539 2035 2042 792 2541
subst 2041 2043 2031 2538 2542
* 132 683
+ 1549 2544
+ 2060 2545
= 1 2040
+ 2545 2060
* 263 680
+ 2544 2549
+ 2550 2076
= 2551 1
+ 2060 2544
+ 1549 2553
+ 2544 2093
+ 2544 1
+ 2076 2556
= 2555 2557
+ 2549 8
+ 2549 1
+ 5 2560
= 2559 2561
all 2562
spec 34 1549 792
spec 2563 2060 2564
spec 2558 2544 2565
+ 2544 2060
+ 1549 2567
+ 2549 2076
+ 2544 2569
= 2570 2556
+ 1 2549
= 2560 2572
spec 15 2544 792
spec 2573 2060 2574
refl 2568
law 2576
subst 2571 2567 2553 2575 2577
+ 2550 1
+ 2544 2560
= 2579 2580
+ 2549 5
+ 2582 1
= 2583 2559
all 2584
spec 23 1549 792
spec 2585 2544 2586
spec 2581 2060 2587
subst 2552 2568 2554 2578 2588
subst 2552 2554 2546 2566 2589
+ 2545 2036
+ 2550 2039
= 2592 2579
refl 2591
law 2594
subst 2593 2036 2060 2445 2595
= 2038 1
+ 2544 1549
spec 2573 1549 2574
+ 2544 718
+ 2549 2020
= 2601 2560
spec 1262 117 1263
refl 2600
law 2604
subst 2602 718 1549 2603 2605
+ 1 2020
= 2038 2607
spec 2300 132 2301
refl 2035
law 2610
subst 2608 2020 2544 2609 2611
subst 2597 2600 2598 2606 2612
subst 2597 2598 2545 2599 2613
subst 2539 2035 2545 2614 2541
subst 2041 2591 2548 2596 2615
subst 2041 2548 2546 2590 2616
subst 2547 2037 2546 2617 2541
+ 2553 1549
+ 2076 2549
+ 2620 2544
= 2621 1
+ 2060 2598
+ 2549 2544
+ 2076 2624
= 2625 2093
refl 2623
law 2627
subst 2626 2598 2545 2599 2628
+ 2620 1
+ 2076 2560
= 2630 2631
* 17 2203
+ 2633 5
+ 2634 1
+ 2633 8
= 2635 2636
all 2637
spec 23 2060 792
spec 2638 2544 2639
spec 2632 1549 2640
subst 2622 2623 2546 2629 2641
+ 2553 718
+ 2620 2020
= 2644 2630
refl 2643
law 2646
subst 2645 718 1549 2603 2647
= 2021 2607
= 2019 1
+ 1471 132
* 683 2651
+ 1473 263
* 680 2653
= 2654 1
* 683 1471
+ 2656 2020
* 680 1473
+ 2658 681
= 2659 1
+ 2060 2020
+ 2076 681
= 2662 2093
refl 2661
law 2664
subst 2663 2020 2544 2609 2665
+ 1 681
= 2659 2667
= 2658 1
= 1 2039
* 1053 1
* 889 59
= 2671 2672
all 2673
spec 86 683 792
spec 2674 1 2675
spec 1293 17 2676
subst 2670 2036 2656 2677 2443
subst 2669 2036 2424 2444 2678
subst 2669 2424 2428 2438 2679
subst 2669 2428 2060 2433 2680
refl 2657
law 2682
subst 2668 2656 2060 2681 2683
subst 2660 2661 2553 2666 2684
+ 1473 1
* 680 2686
+ 2658 687
= 2687 2688
* 889 8
+ 1053 1055
= 2690 2691
all 2692
spec 74 683 792
spec 2693 1471 2694
spec 2689 132 2695
subst 2655 2657 2553 2685 2696
= 2019 687
spec 1660 1471 1661
refl 2027
law 2700
subst 2698 2016 2651 2699 2701
subst 2650 2652 2553 2697 2702
refl 2028
law 2704
subst 2649 2027 2553 2703 2705
subst 2034 2643 2619 2648 2706
subst 2034 2619 2546 2642 2707
subst 2034 2546 2037 2618 2708
subst 2034 2037 2031 2543 2709
mp 2032 2033 2710
intro 2711
mp 2025 2026 2712
intro 2713
mp 2015 2017 2714
intro 2715
mp 2005 792 2716
intro 2717
gen 2718
mp 1990 1992 2719
intro 2720
dne 2721
mp 1987 792 2722
intro 2723
gen 2724
mp 726 792 2725
intro 2726
dne 2727
mp 1977 792 2728
intro 2729
gen 2730
mp 729 792 2731
intro 2732
dne 2733
mp 1967 792 2734
intro 2735
gen 2736
mp 732 792 2737
intro 2738
dne 2739
mp 1966 792 2740
intro 2741
gen 2742
mp 735 1954 2743
intro 2744
dne 2745
intro 2746
intro 2747
gen 2748
gen 2749
gen 2750
mp 761 1907 2751
intro 2752
= 118 117
imp 2754 89
all 2755
imp 2756 89
= 133 132
imp 2758 89
all 2759
imp 2760 89
imp 2761 1924
= 1658 263
imp 2763 89
all 2764
imp 2765 89
imp 2766 1949
all 2767
= 118 689
imp 2769 89
all 2770
imp 2771 89
imp 2772 737
all 2773
all 2774
spec 741 17 792
spec 2775 17 2776
spec 2768 5 2777
spec 2762 1 2778
spec 102 17 792
mp 2757 2779 2780
mp 667 2781 792
intro 2782
gen 2783
gen 2784
gen 2785
mp 745 2753 2786
intro 2787
= 118 579
imp 2789 89
all 2790
imp 2791 89
imp 2792 737
all 2793
all 2794
all 2795
imp 741 2796
all 2797
= 118 0
imp 2799 89
all 2800
imp 2801 89
imp 2802 737
all 2803
all 2804
all 2805
ind 741
* 263 0
+ 2808 151
+ 450 485
+ 2810 117
= 2809 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
spec 734 0 792
* 132 0
* 117 51
+ 2823 2824
+ 483 367
+ 2826 17
= 2825 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
spec 2819 51 792
* 117 0
* 17 51
+ 2836 2837
+ 2836 70
+ 2839 5
= 2838 2840
imp 2841 89
all 2842
imp 2843 89
spec 2832 0 792
* 17 0
* 5 51
+ 2846 2847
* 5 0
+ 2846 2849
+ 2850 1
= 2848 2851
spec 2842 0 792
+ 2836 2846
+ 2854 1
= 2838 2855
= 1 5
= 70 17
imp 2858 89
all 2859
imp 2860 89
imp 275 275
imp 271 2862
all 2863
imp 2864 89
imp 2861 2865
imp 2866 89
imp 2867 89
imp 262 2868
imp 2869 89
= 70 263
imp 2871 89
all 2872
imp 2873 89
imp 267 275
imp 835 2875
all 2876
imp 2877 89
imp 258 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
imp 835 520
all 2884
imp 2885 89
imp 271 2886
imp 2887 89
imp 2888 89
imp 267 2889
imp 2890 89
imp 2891 109
imp 2883 2892
all 2893
= 70 689
imp 2895 89
all 2896
imp 2897 89
imp 848 276
all 2899
imp 2900 89
imp 262 2901
imp 2902 89
imp 2903 89
imp 2898 2904
imp 2905 89
imp 848 285
all 2907
imp 2908 89
imp 275 2909
imp 2910 89
imp 2911 89
imp 835 2912
imp 2913 89
imp 2914 109
imp 2906 2915
all 2916
all 2917
spec 298 17 792
spec 2918 5 2919
spec 2894 1 2920
spec 295 5 2921
mp 667 2922 792
= 367 117
imp 2924 89
all 2925
imp 2926 89
imp 271 271
imp 250 2928
all 2929
imp 2930 89
imp 2927 2931
imp 2932 89
imp 2933 89
imp 427 2934
imp 2935 89
spec 304 17 792
mp 2802 2937 792
refl 17
law 2939
subst 361 17 0 2938 2940
spec 314 5 792
subst 2936 0 17 2941 2942
mp 2870 2923 2943
refl 1
law 2945
subst 2857 1 5 2944 2946
= 2838 1
+ 2850 5
+ 2854 17
= 1 2950
= 2950 1
+ 0 5
spec 3 5 792
= 2950 42
= 2854 1
+ 0 0
add0 0
law 2958
+ 0 2849
+ 0 2846
= 2961 2
mul0 5
law 2963
refl 2960
law 2965
subst 2962 2849 0 2964 2966
+ 1 2846
= 2854 2968
mul0 17
law 2970
refl 2850
law 2972
subst 2969 2846 0 2971 2973
subst 2956 2960 2957 2967 2974
subst 2956 2957 0 2959 2975
refl 2949
law 2977
subst 2955 2850 0 2976 2978
subst 2952 2953 5 2954 2979
subst 2951 2949 5 2980 2978
+ 0 2847
+ 0 2837
= 2983 2
spec 53 5 792
refl 2982
law 2986
subst 2984 2847 5 2985 2987
+ 1 2837
= 2838 2989
refl 2848
law 2991
subst 2990 2846 0 2971 2992
subst 2948 2982 2953 2988 2993
subst 2948 2953 5 2954 2994
subst 2948 5 2949 2981 2995
subst 2856 5 1 2947 2996
mp 2852 2853 2997
intro 2998
mp 2844 2845 2999
intro 3000
mp 2834 2835 3001
intro 3002
mp 2821 2822 3003
intro 3004
intro 3005
intro 3006
gen 3007
gen 3008
gen 3009
mp 2806 2807 3010
imp 360 89
= 117 0
imp 3013 386
+ 485 5
= 3015 117
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 547 3020
imp 3021 89
imp 823 3022
imp 3023 89
imp 3014 3024
imp 3025 89
imp 3026 89
all 3027
imp 385 361
= 396 132
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 395 3034
imp 3035 89
imp 391 3036
imp 3037 89
imp 3029 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
spec 411 5 792
spec 3043 17 3044
+ 1909 263
= 1908 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
+ 1310 793
+ 973 863
+ 3061 689
= 3060 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
= 174 263
imp 3076 89
all 3077
imp 3078 89
imp 3079 3017
imp 3080 89
+ 696 685
+ 450 687
+ 3083 689
= 3082 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 835 271
imp 275 3097
all 3098
imp 3099 89
imp 827 3100
imp 3101 89
imp 3102 89
imp 419 3103
imp 3104 89
= 25 689
imp 3106 89
all 3107
imp 3108 89
= 118 683
imp 3110 89
all 3111
imp 3112 89
imp 848 250
imp 271 3114
all 3115
imp 3116 89
imp 835 3117
imp 3118 89
imp 3119 89
imp 275 3120
imp 3121 89
+ 718 890
+ 721 1055
+ 3124 132
= 3123 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3122 3138
imp 3113 3139
= 133 680
imp 3141 89
all 3142
imp 3143 89
imp 267 659
all 3145
imp 3146 89
imp 250 3147
imp 3148 89
imp 3149 89
imp 271 3150
imp 3151 89
+ 694 719
+ 699 452
+ 3154 132
= 3153 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3152 3168
imp 3144 3169
all 3170
= 118 889
imp 3172 89
all 3173
imp 3174 89
imp 3175 737
all 3176
all 3177
spec 3178 5 792
spec 3171 132 3179
spec 3140 17 3180
s 689
= 174 3182
imp 3183 89
all 3184
imp 3185 89
= 601 6
imp 3187 89
all 3188
imp 3189 89
imp 3190 126
spec 414 5 792
spec 3191 263 3192
= 1658 3182
imp 3194 89
all 3195
imp 3196 89
= 601 689
imp 3198 89
all 3199
imp 3200 89
= 2101 5
imp 3202 89
all 3203
imp 3204 89
= 601 5
imp 3206 89
all 3207
imp 3208 89
imp 3205 3209
imp 3201 3210
= 580 17
imp 3212 89
all 3213
imp 3214 89
= 580 5
imp 3216 89
all 3217
imp 3218 89
imp 113 3219
imp 3215 3220
all 3221
spec 130 6 792
spec 3222 132 3223
spec 3211 581 3224
mp 3079 3225 792
mp 3197 3226 792
mp 3186 3193 3227
mp 3109 3181 3228
imp 267 3097
all 3230
imp 3231 89
imp 827 3232
imp 3233 89
imp 3234 89
imp 831 3235
imp 3236 89
+ 263 721
+ 117 795
= 3238 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
+ 689 699
+ 132 863
= 3247 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 835 3114
all 3256
imp 3257 89
imp 835 3258
imp 3259 89
imp 3260 89
imp 267 3261
imp 3262 89
imp 3263 3122
imp 3255 3264
+ 683 973
+ 117 687
= 3266 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 880 250
imp 848 3275
all 3276
imp 3277 89
imp 848 3278
imp 3279 89
imp 3280 89
imp 835 3281
imp 3282 89
imp 275 3275
all 3284
imp 3285 89
imp 848 3286
imp 3287 89
imp 3288 89
imp 250 3289
imp 3290 89
imp 3283 3291
imp 3274 3292
all 3293
= 59 889
imp 3295 89
all 3296
imp 3297 89
imp 3298 250
imp 271 3299
all 3300
imp 3301 89
imp 880 3302
imp 3303 89
imp 3304 89
imp 275 3305
imp 3306 89
imp 275 3299
all 3308
imp 3309 89
imp 880 3310
imp 3311 89
imp 3312 89
imp 250 3313
imp 3314 89
imp 3307 3315
imp 1155 3316
all 3317
all 3318
spec 541 132 792
spec 3319 117 3320
spec 3294 5 3321
spec 3265 17 3322
+ 117 721
= 3324 810
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
+ 132 699
+ 17 863
= 3332 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
= 1119 3248
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3340 3347
= 1128 1034
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
= 1201 3267
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3355 3362
all 3363
spec 505 132 792
spec 3364 5 3365
spec 3348 117 3366
= 132 0
= 5 117
imp 3368 3369
+ 452 17
= 3371 132
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3079 3376
imp 3377 89
imp 861 3378
imp 3379 89
imp 3370 3380
imp 3381 89
= 1 132
imp 928 3383
= 936 263
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 913 3389
imp 3390 89
imp 935 3391
imp 3392 89
imp 3384 3393
imp 3394 89
= 1119 1312
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3395 3402
= 1 263
imp 385 3404
= 396 689
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 395 3410
imp 3411 89
imp 391 3412
imp 3413 89
imp 3405 3414
imp 3415 89
+ 683 367
= 438 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3416 3424
all 3425
spec 657 117 792
spec 3426 132 3427
spec 3403 5 3428
mp 3382 3429 792
mp 3331 3367 3430
mp 3246 3323 3431
imp 857 3263
imp 888 3291
all 3434
spec 678 132 792
spec 3435 117 3436
spec 3433 17 3437
mp 844 3438 792
mp 3237 3432 3439
mp 3105 3229 3440
+ 1021 685
+ 1053 687
+ 3443 683
= 3442 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
* 1051 117
+ 3458 890
+ 1084 1055
+ 3460 680
= 3459 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
v n11
* 3475 117
+ 3476 1993
* 3475 5
+ 3478 1086
+ 3479 889
= 3477 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
v n12
* 3494 117
* 3475 17
+ 3495 3496
* 3494 5
* 3475 1
+ 3498 3499
+ 3500 1051
= 3497 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
+ 263 2020
* 3475 3515
+ 3516 1993
= 3517 3480
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
spec 3512 494 792
+ 132 718
* 1051 3529
* 889 263
+ 3530 3531
= 3532 3461
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
spec 3525 117 792
+ 117 719
* 889 3541
* 680 132
+ 3542 3543
+ 5 1423
* 889 3545
+ 3546 687
+ 3547 683
= 3544 3548
imp 3549 89
all 3550
imp 3551 89
spec 3537 1557 792
* 680 494
+ 3554 694
* 680 1557
+ 3556 699
+ 3557 689
= 3555 3558
spec 3550 5 792
+ 3543 263
= 3561 683
+ 3531 689
= 3563 680
+ 1421 1021
+ 1257 1055
+ 3566 683
= 3565 3567
+ 1 1423
* 889 3569
+ 3570 685
+ 3571 683
= 3544 3572
imp 3568 3573
imp 3564 3574
* 1051 689
+ 3576 683
= 3577 889
+ 1240 1052
+ 699 1086
+ 3580 680
= 3579 3581
* 1051 1451
+ 3583 3531
* 689 263
+ 1 3585
* 1051 3586
+ 3587 1053
+ 3588 680
= 3584 3589
imp 3582 3590
imp 3578 3591
all 3592
* 3475 683
+ 3594 680
= 3595 1051
* 680 689
+ 3597 3496
+ 973 3499
+ 3599 889
= 3598 3600
* 3475 1119
+ 3602 3576
* 683 689
+ 1 3604
* 3475 3605
+ 3606 1084
+ 3607 889
= 3603 3608
imp 3601 3609
imp 3596 3610
all 3611
all 3612
* 3494 680
+ 3614 889
= 3615 3475
* 3494 17
+ 1021 3617
* 3494 1
+ 1053 3619
+ 3620 1051
= 3618 3621
* 3494 1201
+ 3623 3476
+ 1 1310
* 3494 3625
+ 3626 3478
+ 3627 1051
= 3624 3628
imp 3622 3629
imp 3616 3630
all 3631
all 3632
all 3633
v n13
* 3635 889
+ 3636 132
= 3637 3494
* 3635 17
+ 606 3639
* 3635 1
+ 483 3641
+ 3642 3475
= 3640 3643
+ 17 1053
* 3635 3645
+ 3646 3495
+ 1 1021
* 3635 3648
+ 3649 3498
+ 3650 3475
= 3647 3651
imp 3644 3652
imp 3638 3653
all 3654
all 3655
all 3656
all 3657
v n14
* 3659 263
+ 3660 132
= 3661 3635
* 3659 17
+ 606 3663
* 3659 1
+ 483 3665
+ 3666 3494
= 3664 3667
* 3659 692
* 3635 117
+ 3669 3670
* 3659 697
* 3635 5
+ 3672 3673
+ 3674 3494
= 3671 3675
imp 3668 3676
imp 3662 3677
all 3678
all 3679
all 3680
all 3681
all 3682
v n15
* 3684 263
+ 3685 132
= 3686 3659
* 3684 17
+ 606 3688
* 3684 1
+ 483 3690
+ 3691 689
= 3689 3692
* 3684 692
* 3659 117
+ 3694 3695
* 3684 697
* 3659 5
+ 3697 3698
+ 3699 689
= 3696 3700
imp 3693 3701
imp 3687 3702
all 3703
all 3704
all 3705
all 3706
all 3707
all 3708
v n16
* 3710 263
+ 3711 132
= 3712 683
* 3710 17
+ 606 3714
* 3710 1
+ 483 3716
+ 3717 689
= 3715 3718
* 3710 692
+ 3720 694
* 3710 697
+ 3722 699
+ 3723 689
= 3721 3724
imp 3719 3725
imp 3713 3726
all 3727
all 3728
all 3729
all 3730
all 3731
all 3732
all 3733
spec 712 680 792
spec 3734 683 3735
spec 3709 689 3736
spec 3683 132 3737
spec 3658 263 3738
spec 3634 117 3739
spec 3613 17 3740
spec 3593 5 3741
spec 3575 1 3742
mp 3562 3743 792
mp 3085 3744 792
mp 3559 3560 3745
intro 3746
mp 3552 3553 3747
intro 3748
mp 3539 3540 3749
intro 3750
mp 3527 3528 3751
intro 3752
mp 3514 792 3753
intro 3754
gen 3755
mp 3087 792 3756
intro 3757
dne 3758
mp 3493 792 3759
intro 3760
gen 3761
mp 3090 792 3762
intro 3763
dne 3764
mp 3474 792 3765
intro 3766
gen 3767
mp 3093 792 3768
intro 3769
dne 3770
mp 3457 792 3771
intro 3772
gen 3773
mp 3096 3441 3774
intro 3775
dne 3776
intro 3777
mp 3079 792 792
mp 3016 3779 792
intro 3780
mp 3081 3778 3781
mp 3075 792 3782
intro 3783
gen 3784
mp 3018 792 3785
intro 3786
dne 3787
intro 3788
mp 3019 792 792
intro 3790
intro 3791
mp 3021 792 3792
intro 3793
dne 3794
mp 3019 3789 3795
intro 3796
mp 547 792 792
intro 3798
intro 3799
mp 3021 792 3800
intro 3801
dne 3802
mp 547 3797 3803
intro 3804
mp 3023 792 792
intro 3806
intro 3807
mp 3025 792 3808
intro 3809
dne 3810
= 0 117
imp 3812 89
= 2 132
imp 3814 89
all 3815
imp 3816 89
= 0 1
imp 3818 89
imp 3819 225
imp 107 3820
spec 215 0 792
spec 3821 117 3822
spec 107 117 792
mp 3817 3823 3824
refl 0
law 3826
subst 196 0 117 792 3827
mp 3013 792 3828
intro 3829
mp 3813 3825 3830
mp 823 3811 3831
mp 3022 3805 3832
mp 3059 792 3833
intro 3834
gen 3835
mp 3028 3045 3836
intro 3837
dne 3838
mp 736 792 3839
intro 3840
subst 361 17 0 792 2940
subst 2936 0 17 3842 2942
mp 2870 2923 3843
subst 2857 1 5 3844 2946
subst 2856 5 1 3845 2996
mp 2852 2853 3846
intro 3847
mp 2844 2845 3848
intro 3849
mp 2834 2835 3850
intro 3851
mp 2821 2822 3852
intro 3853
mp 736 792 3854
intro 3855
mp 3012 3841 3856
intro 3857
dne 3858
intro 3859
intro 3860
gen 3861
gen 3862
gen 3863
intro 3864
gen 3865
mp 2798 3011 3866
mp 742 2788 3867
intro 3868
+ 117 1257
* 889 3870
+ 3871 1529
+ 5 1421
* 889 3873
+ 3874 1471
+ 3875 683
= 3872 3876
= 1 680
* 889 689
+ 3879 263
= 1 3880
refl 682
law 3882
subst 3881 682 683 792 3883
refl 683
law 3885
subst 3878 683 682 3884 3886
* 3880 132
+ 3871 3888
= 3889 1
* 681 140
+ 686 3891
* 682 5
+ 698 3893
+ 3894 689
+ 1423 1021
* 3879 138
+ 3896 3897
= 3898 1
+ 690 3891
+ 719 1053
+ 3901 683
+ 3902 3897
= 3903 1
* 5 132
* 5 2549
* 117 2549
+ 3907 689
+ 3906 3908
+ 3905 3909
+ 2299 3910
* 3880 17
+ 3874 3912
+ 3913 683
= 1 3914
= 3914 1
+ 3906 3907
+ 3905 3917
+ 2299 3918
+ 3919 689
* 5 889
* 689 889
* 17 3922
* 132 3922
+ 3923 3924
+ 1454 3925
+ 3921 3926
+ 3927 683
= 3928 1
+ 3918 689
+ 2299 3930
+ 3926 683
+ 3921 3932
+ 3921 1
= 3933 3934
= 3932 1
+ 3917 689
+ 3905 3937
+ 3925 683
+ 1454 3939
+ 1454 1
= 3940 3941
+ 3925 1
+ 3924 1
+ 3923 3944
= 3943 3945
* 683 1051
* 117 3947
+ 3948 5
+ 3949 1
+ 3948 8
= 3950 3951
all 3952
spec 23 3906 792
spec 3953 3907 3954
spec 3946 689 3955
refl 3938
law 3957
subst 3942 3937 3909 3956 3958
+ 3926 1
+ 1454 3943
= 3960 3961
+ 1549 5
+ 3963 1
+ 1549 8
= 3964 3965
all 3966
spec 23 3905 792
spec 3967 3917 3968
spec 3962 689 3969
subst 3936 3938 3910 3959 3970
refl 3931
law 3972
subst 3935 3930 3910 3971 3973
+ 3927 1
+ 3921 3960
= 3975 3976
* 17 1051
+ 3978 5
+ 3979 1
+ 3978 8
= 3980 3981
all 3982
spec 23 2299 792
spec 3983 3918 3984
spec 3977 689 3985
subst 3929 3931 3911 3974 3986
+ 1 683
= 3914 3988
= 3913 1
+ 2299 3907
+ 3905 3906
+ 3991 3992
+ 3921 3924
+ 1454 3923
+ 3994 3995
= 3996 1
+ 3907 3992
+ 2299 3998
+ 3924 3995
+ 3921 4000
= 4001 3934
= 4000 1
+ 3907 3906
+ 3905 4004
+ 3924 3923
+ 1454 4006
= 4007 3941
+ 1 3924
= 3944 4009
spec 15 3907 792
spec 4010 3906 4011
refl 4005
law 4013
subst 4008 4004 3917 4012 4014
+ 3924 3941
+ 1454 3944
= 4016 4017
* 263 3947
+ 4019 8
+ 4019 1
+ 5 4021
= 4020 4022
all 4023
spec 34 3907 792
spec 4024 3905 4025
spec 4018 3906 4026
subst 4003 4005 3918 4015 4027
refl 3999
law 4029
subst 4002 3998 3918 4028 4030
+ 3994 1
+ 3921 3944
= 4032 4033
spec 3983 3907 3984
spec 4034 3992 4035
subst 3997 3999 3919 4031 4036
+ 3991 3893
+ 3994 3912
= 4039 4032
= 3912 1
+ 132 2549
* 4042 5
+ 263 3922
* 4044 17
= 4045 1
* 2549 5
+ 483 4047
* 3922 17
+ 719 4049
= 4050 1
+ 3905 4047
+ 1454 4049
= 4053 3941
= 4049 1
* 263 2425
* 17 889
* 689 4057
= 4058 1
* 1602 680
spec 1634 680 1635
* 450 680
* 1257 889
* 1 889
= 4063 4064
refl 4062
law 4066
subst 4065 450 1602 1664 4067
= 1 4063
spec 1695 680 1696
subst 4069 4062 4056 4070 4067
subst 4059 4062 4060 4068 4071
subst 4059 4060 3906 4061 4072
* 263 973
* 689 890
= 4075 795
= 1055 4064
spec 66 680 792
spec 4077 5 4078
refl 4074
law 4080
subst 4076 973 2425 4079 4081
* 3922 1
* 689 1055
= 4083 4084
spec 1508 680 1509
spec 4085 5 4086
subst 4055 4074 4056 4082 4087
subst 4055 4056 3906 4073 4088
refl 4052
law 4090
subst 4054 4047 3906 4089 4091
+ 1 4049
= 4050 4093
spec 1618 5 1619
refl 4048
law 4096
subst 4094 483 3905 4095 4097
subst 4051 4052 3992 4092 4098
* 4044 1
+ 452 4083
= 4100 4101
+ 689 5
* 4103 1
+ 795 59
= 4104 4105
all 4106
spec 80 132 792
spec 4107 2549 4108
spec 4102 5 4109
subst 4046 4048 3992 4099 4110
= 3912 1471
= 3880 1
+ 2549 132
+ 3922 1
+ 1 3922
= 4115 4116
spec 15 2549 792
spec 4117 132 4118
= 3880 1659
spec 4077 263 4078
subst 4120 681 2549 4121 3883
subst 4113 4114 4042 4119 4122
refl 3893
law 4124
subst 4112 682 4042 4123 4125
subst 4041 4043 3992 4111 4126
refl 4038
law 4128
subst 4040 3893 3992 4127 4129
+ 1 3912
= 3913 4131
= 3874 1
* 680 1675
+ 5 1752
* 889 4135
= 4136 1
* 680 1673
+ 687 4138
* 889 1752
+ 1053 4140
= 4141 1
+ 2299 4138
+ 3921 4140
= 4144 3934
= 4140 1
* 117 681
* 132 3879
= 4148 485
refl 4147
law 4150
subst 4149 681 2549 4121 4151
* 2075 263
* 2203 1
* 132 1055
= 4154 4155
* 450 1
* 263 59
= 4157 4158
all 4159
spec 86 117 792
spec 4160 680 4161
spec 4156 263 4162
* 1310 263
* 1320 689
= 4165 1479
spec 4077 117 4078
refl 4164
law 4168
subst 4166 1310 2075 4167 4169
= 1 4165
* 1320 1
* 889 485
= 4172 4173
* 1084 1
* 1051 59
= 4175 4176
all 4177
spec 86 680 792
spec 4178 117 4179
spec 4174 263 4180
subst 4171 4164 4138 4181 4169
subst 4146 4164 4153 4170 4182
subst 4146 4153 4147 4163 4183
subst 4146 4147 3907 4152 4184
refl 4143
law 4186
subst 4145 4138 3907 4185 4187
+ 1 4140
= 4141 4189
spec 4077 1 4078
refl 4139
law 4192
subst 4190 687 2299 4191 4193
subst 4142 4143 3991 4188 4194
* 1051 8
+ 1084 1086
= 4196 4197
all 4198
spec 74 680 792
spec 4199 1 4200
spec 2692 1673 4201
subst 4137 4139 3991 4195 4202
= 3874 1055
= 3873 8
spec 1480 117 1481
refl 697
law 4207
subst 4205 696 1673 4206 4208
refl 698
law 4210
subst 4204 697 1675 4209 4211
subst 4133 4134 3991 4203 4212
refl 3894
law 4214
subst 4132 698 3991 4213 4215
subst 3990 4038 3993 4130 4216
subst 3990 3993 3919 4037 4217
refl 3895
law 4219
subst 3989 3894 3919 4218 4220
subst 3916 3920 3911 3987 4221
subst 3915 3895 3911 4222 4220
+ 3905 689
+ 2299 4224
+ 4225 3917
+ 1454 683
+ 3921 4227
+ 4228 3925
= 4229 1
+ 4224 3917
+ 2299 4231
+ 4227 3925
+ 3921 4233
= 4234 3934
= 4233 1
+ 689 3917
+ 3905 4237
+ 683 3925
+ 1454 4239
= 4240 3941
= 4239 1
+ 689 3907
+ 3906 4243
+ 683 3924
+ 3923 4245
+ 3923 1
= 4246 4247
= 2113 3988
spec 15 689 792
spec 4249 3907 4250
refl 4244
law 4252
subst 4248 4243 3908 4251 4253
+ 683 4247
+ 3923 2113
= 4255 4256
+ 680 8
+ 680 1
+ 5 4259
= 4258 4260
all 4261
spec 34 689 792
spec 4262 3906 4263
spec 4257 3907 4264
subst 4242 4244 3909 4254 4265
refl 4238
law 4267
subst 4241 4237 3909 4266 4268
+ 4227 1
+ 1454 2113
= 4270 4271
spec 3967 689 3968
spec 4272 3917 4273
subst 4236 4238 3910 4269 4274
refl 4232
law 4276
subst 4235 4231 3910 4275 4277
+ 4228 1
+ 3921 4270
= 4279 4280
spec 3983 4224 3984
spec 4281 3917 4282
subst 4230 4232 3911 4278 4283
+ 4225 3891
+ 4228 3897
= 4286 4279
= 3897 1
+ 5 117
* 2549 4289
+ 17 132
* 3922 4291
= 4292 1
* 2549 117
+ 4047 4294
* 3922 132
+ 4049 4296
= 4297 1
+ 3906 4294
+ 3923 4296
= 4300 4247
= 4296 1
* 263 2075
* 689 2203
= 4304 1
* 1673 680
* 1752 1
* 132 795
= 4307 4308
spec 4160 263 4161
spec 4309 680 4310
* 696 680
* 1421 889
= 4313 4064
refl 4312
law 4315
subst 4314 696 1673 4206 4316
= 1 4313
* 1421 1
* 689 485
= 4319 4320
spec 1508 117 1509
spec 4321 680 4322
subst 4318 4312 4303 4323 4316
subst 4305 4312 4306 4317 4324
subst 4305 4306 3907 4311 4325
* 263 1310
* 689 1320
= 4328 795
refl 4327
law 4330
subst 4329 1310 2075 4167 4331
spec 4085 117 4086
subst 4302 4327 4303 4332 4333
subst 4302 4303 3907 4326 4334
refl 4299
law 4336
subst 4301 4294 3907 4335 4337
+ 1 4296
= 4297 4339
refl 4295
law 4341
subst 4340 4047 3906 4089 4342
subst 4298 4299 3917 4338 4343
* 3922 25
+ 4049 4083
= 4345 4346
* 3947 8
* 3947 5
* 3947 1
+ 4349 4350
= 4348 4351
all 4352
spec 74 2549 792
spec 4353 5 4354
spec 4347 117 4355
subst 4293 4295 3917 4344 4356
* 2549 140
* 3922 138
= 4359 4083
spec 1581 5 1582
refl 4358
law 4362
subst 4360 140 4289 4361 4363
* 1 138
= 3897 4365
refl 3891
law 4367
subst 4366 681 2549 4121 4368
subst 4288 4358 4290 4364 4369
subst 4288 4290 3917 4357 4370
refl 4285
law 4372
subst 4287 3891 3917 4371 4373
+ 1 3897
= 3903 4375
= 3902 1
+ 2299 3905
+ 4378 689
+ 3921 1454
+ 4380 1
+ 3921 3941
= 4381 4382
spec 3983 3905 3984
spec 4383 689 4384
= 3902 3988
= 3901 1
+ 3905 2299
+ 1 1454
= 3941 4389
spec 15 3905 792
spec 4390 2299 4391
+ 3905 687
+ 1454 1053
= 4394 3941
refl 4393
law 4396
subst 4395 687 2299 4191 4397
+ 1 1053
= 3901 4399
refl 688
law 4401
subst 4400 483 3905 4095 4402
subst 4387 4393 4388 4398 4403
subst 4387 4388 4378 4392 4404
refl 690
law 4406
subst 4386 688 4378 4405 4407
subst 4377 4379 4225 4385 4408
refl 3900
law 4410
subst 4376 690 4225 4409 4411
subst 3904 4285 4226 4374 4412
subst 3904 4226 3911 4284 4413
subst 3904 3911 3895 4223 4414
= 3898 4375
refl 3892
law 4417
subst 4416 686 690 792 4418
subst 3899 3900 3895 4415 4419
* 17 680
+ 952 3907
+ 4421 4422
+ 3906 4423
= 1 3898
+ 4421 952
+ 4426 3917
* 117 889
+ 4428 1023
+ 4429 3925
= 4430 1
+ 3906 4422
+ 4421 4432
+ 4428 4247
+ 4428 1
+ 3923 4435
= 4434 4436
* 132 1051
+ 4438 8
+ 4438 1
+ 5 4440
= 4439 4441
all 4442
spec 34 4421 792
spec 4443 3906 4444
spec 4437 4422 4445
+ 952 3917
+ 4421 4447
+ 1023 3925
+ 4428 4449
= 4450 4435
+ 1023 4247
+ 1023 1
+ 3923 4453
= 4452 4454
+ 1223 8
+ 1223 1
+ 5 4457
= 4456 4458
all 4459
spec 34 952 792
spec 4460 3906 4461
spec 4455 3907 4462
refl 4448
law 4464
subst 4451 4447 4432 4463 4465
+ 4429 1
+ 4428 4453
= 4467 4468
+ 4438 5
+ 4470 1
= 4471 4439
all 4472
spec 23 4421 792
spec 4473 952 4474
spec 4469 3917 4475
subst 4431 4448 4433 4466 4476
subst 4431 4433 4424 4446 4477
+ 4426 3891
+ 4429 3897
= 4480 4467
refl 4479
law 4482
subst 4481 3891 3917 4371 4483
= 3896 1
+ 952 4421
+ 1 1023
= 4453 4487
spec 15 952 792
spec 4488 4421 4489
+ 952 685
+ 1023 1021
= 4492 4453
spec 4077 17 4078
refl 4491
law 4495
subst 4493 685 4421 4494 4496
= 3896 3648
spec 1618 117 1619
refl 686
law 4500
subst 4498 606 952 4499 4501
subst 4485 4491 4486 4497 4502
subst 4485 4486 4426 4490 4503
subst 4416 686 4426 4504 4418
subst 3899 4479 4427 4484 4505
subst 3899 4427 4424 4478 4506
subst 4425 3892 4424 4507 4418
+ 3906 4421
+ 4509 4422
+ 3923 4428
+ 4511 1
= 4512 4436
spec 3953 4421 3954
spec 4513 4422 4514
* 682 117
+ 4509 4516
+ 4511 3888
= 4518 4512
= 3888 1
* 4042 117
* 4044 132
= 4522 1
+ 606 4294
+ 1423 4296
= 4525 1
+ 952 4294
+ 1023 4296
= 4528 4453
refl 4527
law 4530
subst 4529 4294 3907 4335 4531
= 4525 4339
refl 4524
law 4534
subst 4533 606 952 4499 4535
subst 4526 4527 4422 4532 4536
spec 4102 117 4109
subst 4523 4524 4422 4537 4538
= 3888 1529
refl 4516
law 4541
subst 4540 682 4042 4123 4542
subst 4520 4521 4422 4539 4543
refl 4517
law 4545
subst 4519 4516 4422 4544 4546
+ 1 3888
= 3889 4548
= 3871 1
+ 1602 17
* 680 4551
+ 1252 117
* 889 4553
= 4554 1
* 680 1602
+ 4556 685
* 889 1252
+ 4558 1021
= 4559 1
+ 3906 685
+ 3923 1021
= 4562 4247
refl 4561
law 4564
subst 4563 685 4421 4494 4565
= 4559 3648
= 4558 1
* 5 681
* 17 3879
= 4570 70
refl 4569
law 4572
subst 4571 681 2549 4121 4573
* 2425 263
* 4057 1
* 17 1055
= 4576 4577
spec 1277 680 1278
spec 4578 263 4579
* 973 263
* 890 689
= 4582 1479
refl 4581
law 4584
subst 4583 973 2425 4079 4585
= 1 4582
* 890 1
* 889 70
= 4588 4589
spec 4178 5 4179
spec 4590 263 4591
subst 4587 4581 4556 4592 4585
subst 4568 4581 4575 4586 4593
subst 4568 4575 4569 4580 4594
subst 4568 4569 3906 4574 4595
refl 4557
law 4597
subst 4567 4556 3906 4596 4598
subst 4560 4561 4509 4566 4599
* 889 1872
+ 4558 1055
= 4601 4602
spec 4199 1602 4200
spec 4603 17 4604
subst 4555 4557 4509 4600 4605
= 3871 1055
= 3870 1
+ 17 1602
+ 1 117
= 118 4610
spec 15 17 792
spec 4611 1602 4612
= 3870 118
refl 692
law 4615
subst 4614 450 1602 1664 4616
subst 4608 4609 4551 4613 4617
refl 693
law 4619
subst 4607 692 4551 4618 4620
subst 4550 4552 4509 4606 4621
+ 693 4516
refl 4623
law 4624
subst 4549 693 4509 4622 4625
subst 3890 4517 4510 4547 4626
subst 3890 4510 4424 4515 4627
subst 3890 4424 3892 4508 4628
subst 3890 3892 3895 4420 4629
subst 3877 682 683 3887 4630
intro 4631
intro 4632
gen 4633
gen 4634
gen 4635
gen 4636
gen 4637
gen 4638
gen 4639
gen 4640
gen 4641
mp 713 3869 4642
intro 4643
mp 664 792 792
intro 4645
intro 4646
mp 666 792 4647
intro 4648
dne 4649
mp 250 792 792
intro 4651
intro 4652
mp 663 4650 4653
intro 4654
dne 4655
mp 250 792 4656
mp 275 792 792
intro 4658
intro 4659
mp 666 792 4660
intro 4661
dne 4662
mp 275 792 4663
mp 281 792 792
intro 4665
intro 4666
mp 283 792 4667
intro 4668
dne 4669
mp 278 792 792
intro 4671
intro 4672
mp 280 4670 4673
intro 4674
dne 4675
spec 277 1 4676
mp 271 4677 792
mp 275 4678 792
intro 4679
intro 4680
gen 4681
mp 669 4664 4682
intro 4683
mp 672 4657 4684
intro 4685
intro 4686
gen 4687
gen 4688
gen 4689
mp 679 4644 4690
intro 4691
imp 360 196
+ 153 1
= 4694 132
imp 4695 89
imp 547 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 366 4701
imp 4702 89
imp 4693 4703
imp 4704 89
imp 4705 89
all 4706
= 346 263
imp 4708 89
imp 345 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 391 4714
imp 4715 89
imp 566 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
spec 574 17 792
spec 4721 5 4722
+ 263 485
= 484 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
spec 4729 1 792
+ 5 70
+ 117 2846
= 4733 4734
spec 649 0 792
= 438 1
+ 153 17
= 4738 1
+ 132 2836
= 1 4740
= 4740 1
+ 117 0
add0 117
law 4744
= 4740 133
refl 4734
law 4747
subst 4746 2846 0 2971 4748
subst 4742 4743 117 4745 4749
subst 4741 4734 117 4750 4748
imp 360 3369
= 174 117
imp 4753 89
all 4754
imp 4755 89
+ 367 17
= 4757 132
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4756 4762
imp 4763 89
imp 366 4764
imp 4765 89
imp 4752 4766
imp 4767 89
imp 3013 385
= 152 263
imp 4770 89
imp 615 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 823 4776
imp 4777 89
imp 4769 4778
imp 4779 89
imp 3013 3383
= 3015 263
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 547 4786
imp 4787 89
imp 823 4788
imp 4789 89
imp 4781 4790
imp 4791 89
imp 4792 4695
imp 4780 4793
imp 3368 385
+ 719 1
= 4796 689
imp 4797 89
imp 913 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 861 4803
imp 4804 89
imp 4795 4805
imp 4806 89
imp 3368 3404
+ 452 5
= 4809 689
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 615 4814
imp 4815 89
imp 861 4816
imp 4817 89
imp 4808 4818
imp 4819 89
imp 4820 617
imp 4807 4821
all 4822
= 549 683
imp 4824 89
imp 547 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 366 4830
imp 4831 89
imp 543 4832
imp 4833 89
= 1 689
imp 360 4835
= 368 683
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 345 4841
imp 4842 89
imp 366 4843
imp 4844 89
imp 4836 4845
imp 4846 89
= 346 689
imp 4847 4848
imp 4834 4849
all 4850
all 4851
spec 645 117 792
spec 4852 17 4853
spec 4823 1 4854
spec 4794 5 4855
mp 4705 4856 792
mp 4768 4857 792
subst 4739 117 4734 4751 4858
+ 1471 5
= 1 4738
= 4738 42
refl 396
law 4863
subst 4862 70 1471 1519 4864
subst 4861 396 4860 4865 4864
+ 5 1471
spec 2499 1471 2500
= 438 25
refl 4733
law 4870
subst 4869 70 1471 1519 4871
subst 4737 4867 4860 4868 4872
subst 4737 4860 396 4866 4873
subst 4737 396 4734 4859 4874
mp 4735 4736 4875
intro 4876
mp 651 4732 4877
intro 4878
mp 4731 792 4879
intro 4880
gen 4881
mp 4707 4723 4882
intro 4883
dne 4884
intro 4885
gen 4886
gen 4887
gen 4888
mp 658 4692 4889
intro 4890
imp 3013 360
+ 606 1
= 4893 263
imp 4894 89
imp 615 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 823 4900
imp 4901 89
imp 4892 4902
imp 4903 89
imp 4792 553
imp 4904 4905
imp 823 4906
imp 4820 620
imp 4807 4908
imp 861 4909
all 4910
imp 4848 89
imp 345 4912
imp 4913 89
imp 4847 4914
imp 4834 4915
imp 366 4916
all 4917
all 4918
spec 639 117 792
spec 4919 17 4920
spec 4911 5 4921
spec 4907 1 4922
= 0 17
imp 4924 89
= 2 117
imp 4926 89
all 4927
imp 4928 89
spec 3821 17 3822
spec 107 17 792
mp 4929 4930 4931
subst 196 0 17 792 3827
mp 360 792 4933
intro 4934
mp 4925 4932 4935
mp 366 4923 4936
mp 560 4937 792
mp 379 4938 792
mp 347 792 792
intro 4940
intro 4941
mp 349 4939 4942
intro 4943
dne 4944
mp 347 792 4945
intro 4946
+ 548 5
= 4948 1
mp 362 792 792
intro 4950
intro 4951
mp 378 792 4952
intro 4953
dne 4954
mp 360 4955 792
spec 3 1 792
= 4948 13
= 548 1
* 0 5
spec 49 5 792
= 548 1471
refl 69
law 4963
subst 4962 17 0 792 4964
subst 4959 4960 0 4961 4965
refl 346
law 4967
subst 4958 69 0 4966 4968
subst 4949 2 1 4957 4969
subst 4949 1 117 4956 4970
mp 347 792 4971
intro 4972
mp 3012 4947 4973
intro 4974
dne 4975
intro 4976
intro 4977
gen 4978
gen 4979
gen 4980
gen 4981
mp 646 4891 4982
intro 4983
mp 557 792 792
intro 4985
intro 4986
mp 559 792 4987
intro 4988
dne 4989
mp 366 4990 792
= 174 132
imp 4992 89
all 4993
imp 4994 89
= 4948 132
imp 4996 89
imp 4995 4997
imp 4998 89
+ 485 17
= 5000 263
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4995 5005
imp 5006 89
imp 605 5002
imp 5008 89
+ 1423 1
= 5010 689
imp 5011 89
imp 913 5012
imp 5013 89
= 117 1
= 5 17
imp 5016 89
imp 5015 5017
+ 606 5
= 5019 263
imp 5020 89
imp 3079 5021
imp 5022 89
+ 1423 17
= 5024 689
imp 5025 89
imp 3201 5026
imp 5027 89
+ 450 1
= 5029 689
imp 5030 89
imp 913 5031
imp 5032 89
= 132 5
imp 5034 623
imp 5035 89
imp 5033 5036
imp 5028 5037
= 580 683
imp 5039 89
all 5040
imp 5041 89
+ 3585 117
= 5043 683
imp 5044 89
imp 5042 5045
imp 5046 89
+ 721 1
= 5048 683
imp 5049 89
imp 972 5050
imp 5051 89
= 263 5
imp 5015 89
imp 5053 5054
imp 5055 89
imp 5052 5056
imp 5047 5057
all 5058
= 601 680
imp 5060 89
all 5061
imp 5062 89
+ 3604 17
= 5064 680
imp 5065 89
imp 5063 5066
imp 5067 89
= 7 680
imp 5069 89
all 5070
imp 5071 89
+ 699 1
= 5073 680
imp 5074 89
imp 5072 5075
imp 5076 89
= 689 5
imp 5078 623
imp 5079 89
imp 5077 5080
imp 5068 5081
all 5082
all 5083
= 601 889
imp 5085 89
all 5086
imp 5087 89
= 2047 889
imp 5089 89
imp 5088 5090
imp 5091 89
= 7 889
imp 5093 89
all 5094
imp 5095 89
+ 973 1
= 5097 889
imp 5098 89
imp 5096 5099
imp 5100 89
imp 5101 625
imp 5092 5102
all 5103
all 5104
all 5105
= 607 1051
imp 5107 89
imp 605 5108
imp 5109 89
= 616 1051
imp 5111 89
imp 615 5112
imp 5113 89
imp 5114 625
imp 5110 5115
all 5116
all 5117
all 5118
all 5119
spec 632 263 792
spec 5120 132 5121
spec 5106 117 5122
spec 5084 5 5123
spec 5059 1 5124
spec 5038 17 5125
mp 5023 5126 792
mp 5009 5127 792
mp 5016 792 792
intro 5129
intro 5130
mp 5018 5128 5131
intro 5132
dne 5133
subst 5014 5 17 5134 792
intro 5135
mp 605 792 792
mp 5001 5137 792
intro 5138
mp 5009 5136 5139
mp 611 792 5140
intro 5141
gen 5142
mp 5003 792 5143
intro 5144
dne 5145
intro 5146
mp 5004 792 792
intro 5148
intro 5149
mp 5006 792 5150
intro 5151
dne 5152
mp 5004 5147 5153
intro 5154
mp 4995 792 792
intro 5156
intro 5157
mp 5006 792 5158
intro 5159
dne 5160
mp 4995 5155 5161
intro 5162
= 5 132
imp 3013 5164
imp 823 5007
imp 5166 89
imp 5165 5167
mp 5166 792 792
intro 5169
intro 5170
mp 5168 792 5171
intro 5172
dne 5173
mp 823 5174 792
mp 5007 5163 5175
intro 5176
mp 550 792 792
intro 5178
intro 5179
mp 552 792 5180
intro 5181
dne 5182
mp 550 5177 5183
intro 5184
mp 552 792 3800
intro 5186
dne 5187
mp 547 5185 5188
intro 5189
mp 553 5190 792
mp 4999 792 5191
intro 5192
gen 5193
mp 555 4991 5194
intro 5195
dne 5196
intro 5197
intro 5198
intro 5199
gen 5200
gen 5201
gen 5202
gen 5203
mp 640 4984 5204
intro 5205
= 263 198
imp 5207 89
all 5208
spec 316 132 792
= 221 323
imp 5211 89
all 5212
imp 5213 89
= 221 579
imp 5215 89
all 5216
imp 5217 89
imp 3219 225
imp 5218 5219
imp 113 225
imp 391 5221
all 5222
spec 130 51 792
spec 5223 173 5224
spec 5220 132 5225
imp 107 321
spec 180 0 792
spec 5227 17 5228
mp 4929 5229 4931
mp 5214 5226 5230
intro 5137
intro 5232
mp 610 792 5233
intro 5234
dne 5235
mp 605 5231 5236
mp 861 5210 5237
= 132 17
imp 621 89
imp 5239 5240
imp 5241 89
= 580 6
imp 5243 89
all 5244
imp 5245 89
* 198 132
+ 5247 117
= 5248 689
imp 5249 89
imp 5246 5250
imp 5251 89
* 198 17
+ 5253 5
= 5254 689
imp 5255 89
imp 178 5256
imp 5257 89
= 118 263
imp 5259 89
all 5260
imp 5261 89
= 1658 117
imp 5263 89
all 5264
imp 5265 89
= 8 689
imp 5267 89
all 5268
imp 5269 89
= 263 1
imp 5270 5271
imp 3205 5272
spec 219 132 792
spec 5273 17 5274
= 601 173
imp 5276 89
all 5277
imp 5278 89
* 6 117
+ 5280 17
= 5281 683
+ 58 132
= 5283 683
= 8 132
imp 5285 89
all 5286
imp 5287 89
imp 5284 5288
imp 5282 5289
imp 5279 5290
= 580 323
imp 5292 89
all 5293
imp 5294 89
* 173 5
+ 5296 117
= 5297 680
* 173 1
+ 5299 263
= 5300 680
imp 5301 209
imp 5298 5302
imp 5295 5303
all 5304
+ 581 1
= 5306 579
imp 5307 89
all 5308
imp 5309 89
* 323 5
+ 5311 132
= 5312 889
+ 328 17
= 5314 889
imp 5315 209
imp 5313 5316
imp 5310 5317
all 5318
all 5319
= 587 1051
= 590 1051
imp 5322 209
imp 5321 5323
imp 585 5324
all 5325
all 5326
all 5327
= 587 3475
= 590 3475
imp 5330 209
imp 5329 5331
imp 585 5332
all 5333
all 5334
all 5335
all 5336
spec 599 689 792
spec 5337 1 5338
spec 5328 5 5339
spec 5320 117 5340
spec 5305 17 5341
spec 5291 132 5342
mp 178 5343 792
mp 5255 5344 792
mp 5249 5345 792
mp 5266 5275 5346
= 5306 173
imp 5348 89
all 5349
imp 5350 89
* 6 263
+ 5352 132
= 5353 683
+ 58 17
= 5355 683
imp 5356 5270
imp 5354 5357
imp 5351 5358
+ 3182 1
= 5360 323
imp 5361 89
all 5362
imp 5363 89
+ 5296 263
= 5365 680
+ 5299 117
= 5367 680
imp 5368 209
imp 5366 5369
imp 5364 5370
all 5371
s 683
+ 5373 1
= 5374 579
imp 5375 89
all 5376
imp 5377 89
+ 5311 689
= 5379 889
imp 5380 5316
imp 5378 5381
all 5382
all 5383
spec 5328 117 5339
spec 5384 5 5385
spec 5372 132 5386
spec 5359 17 5387
mp 5246 5388 792
mp 5249 5389 792
mp 5255 5390 792
mp 5262 5347 5391
mp 5239 792 5392
+ 5247 5
= 5248 5394
= 1580 42
imp 5396 5239
= 1659 13
imp 5398 5053
all 5399
spec 46 117 792
spec 5400 5 5401
spec 5397 5247 5402
= 5353 1
= 683 1
= 5281 5355
refl 132
law 5407
subst 3404 132 17 5392 5408
refl 5254
law 5410
subst 5406 17 132 5409 5411
= 1 5281
subst 5413 5254 689 792 5411
subst 5405 5254 5394 5412 5414
subst 5404 689 5394 5415 792
mp 5395 5403 5416
mp 621 5393 5417
intro 5418
intro 5419
mp 5255 792 792
intro 5421
intro 5422
mp 5257 792 5423
intro 5424
dne 5425
mp 5255 5420 5426
intro 5427
mp 178 792 792
intro 5429
intro 5430
mp 5257 792 5431
intro 5432
dne 5433
mp 178 5428 5434
intro 5435
+ 1281 17
= 5437 683
imp 5438 89
imp 3209 5439
imp 5440 89
subst 5441 263 198 792 792
mp 5258 5436 5442
intro 5443
mp 5249 792 792
intro 5445
intro 5446
mp 5251 792 5447
intro 5448
dne 5449
mp 5249 5444 5450
intro 5451
mp 5246 792 792
intro 5453
intro 5454
mp 5251 792 5455
intro 5456
dne 5457
mp 5246 5452 5458
intro 5459
= 5306 5
imp 5461 89
all 5462
imp 5463 89
+ 1486 132
= 5465 683
imp 5466 89
imp 5464 5467
imp 5468 89
subst 5469 263 198 792 792
mp 5252 5460 5470
mp 5242 792 5471
intro 5472
gen 5473
mp 5209 5238 5474
intro 5475
dne 5476
intro 5477
intro 5478
gen 5479
gen 5480
gen 5481
gen 5482
gen 5483
gen 5484
mp 633 5206 5485
intro 5486
* 581 17
+ 5488 132
s 5489
+ 5490 1
= 5491 5489
imp 5492 89
all 5493
imp 5494 89
spec 186 587 792
* 581 5
+ 5497 117
+ 5498 1
= 5499 5489
imp 5500 89
all 5501
imp 5502 89
= 5491 5498
imp 5504 89
all 5505
imp 5506 89
* 3182 117
+ 5508 263
s 5509
+ 5510 1
* 3182 17
+ 5512 132
= 5511 5513
imp 5514 89
all 5515
imp 5516 89
+ 5513 1
= 5518 5
imp 5519 89
all 5520
imp 5521 89
= 5511 5
imp 5523 89
all 5524
imp 5525 89
imp 5522 5526
imp 5517 5527
* 5373 132
+ 5529 689
s 5530
+ 5531 1
= 5532 17
imp 5533 89
all 5534
imp 5535 89
= 5532 5
imp 5537 89
all 5538
imp 5539 89
imp 113 5540
imp 5536 5541
all 5542
s 587
spec 130 5544 792
spec 5543 590 5545
spec 5528 587 5546
+ 5488 581
+ 5548 1
= 5549 5498
imp 5550 89
all 5551
imp 5552 89
= 5491 5548
imp 5554 89
all 5555
imp 5556 89
+ 5508 3182
= 5511 5558
imp 5559 89
all 5560
imp 5561 89
+ 5558 1
= 5563 5
imp 5564 89
all 5565
imp 5566 89
imp 5567 5526
imp 5562 5568
+ 586 579
spec 5543 5570 5545
spec 5569 590 5571
+ 5488 579
+ 5573 1
= 5574 5548
imp 5575 89
all 5576
imp 5577 89
= 5491 5573
imp 5579 89
all 5580
imp 5581 89
+ 5508 581
= 5511 5583
imp 5584 89
all 5585
imp 5586 89
+ 5583 1
= 5588 5
imp 5589 89
all 5590
imp 5591 89
imp 5592 5526
imp 5587 5593
+ 586 323
spec 5543 5595 5545
spec 5594 5570 5596
= 5544 5595
= 5490 1
imp 5599 5526
spec 115 5544 792
spec 5600 5595 5601
= 1 5573
addS 586 117
law 5604
refl 5595
law 5606
subst 5603 5595 5544 5605 5607
mp 5598 5602 5608
mp 5582 5597 5609
+ 5488 1
= 5611 5488
imp 5612 89
all 5613
imp 5614 89
+ 5508 1
= 5616 5508
imp 5617 89
all 5618
imp 5619 89
+ 5508 5
= 5588 5621
imp 5622 89
all 5623
imp 5624 89
imp 5464 5625
imp 5620 5626
+ 5529 1
= 5628 5529
imp 5629 89
all 5630
imp 5631 89
+ 5529 17
+ 5633 1
+ 5529 5
= 5634 5635
imp 5636 89
all 5637
imp 5638 89
imp 113 5639
imp 5632 5640
all 5641
s 680
* 5643 263
+ 5644 1
= 5645 117
imp 5646 89
all 5647
imp 5648 89
+ 5644 17
+ 5650 1
= 5651 140
imp 5652 89
all 5653
imp 5654 89
imp 113 5655
imp 5649 5656
all 5657
all 5658
spec 149 586 792
spec 5659 586 5660
spec 5642 323 5661
spec 5627 579 5662
spec 102 586 792
mp 5615 5663 5664
mp 585 5665 792
mp 5578 5610 5666
mp 5557 5572 5667
+ 5497 1
= 5669 5498
imp 5670 89
all 5671
imp 5672 89
= 5549 5497
imp 5674 89
all 5675
imp 5676 89
= 5563 5512
imp 5678 89
all 5679
imp 5680 89
+ 5512 1
= 5682 5
imp 5683 89
all 5684
imp 5685 89
imp 5686 5567
imp 5681 5687
+ 5529 5373
+ 5689 1
= 5690 17
imp 5691 89
all 5692
imp 5693 89
= 5690 5
imp 5695 89
all 5696
imp 5697 89
imp 113 5698
imp 5694 5699
all 5700
spec 130 5570 792
spec 5701 589 5702
spec 5688 590 5703
* 581 173
+ 5705 1
= 5706 5497
imp 5707 89
all 5708
imp 5709 89
= 5549 5705
imp 5711 89
all 5712
imp 5713 89
* 3182 323
= 5563 5715
imp 5716 89
all 5717
imp 5718 89
+ 5715 1
= 5720 5
imp 5721 89
all 5722
imp 5723 89
imp 5724 5567
imp 5719 5725
* 579 6
spec 5701 5727 5702
spec 5726 589 5728
= 5570 5727
= 5548 1
imp 5731 5567
spec 115 5570 792
spec 5732 5727 5733
= 1 5705
mulS 579 5
law 5736
refl 5727
law 5738
subst 5735 5727 5570 5737 5739
mp 5730 5734 5740
mp 5714 5729 5741
= 5306 581
imp 5743 89
all 5744
imp 5745 89
= 5360 3182
imp 5747 89
all 5748
imp 5749 89
* 3182 5
= 5720 5751
imp 5752 89
all 5753
imp 5754 89
imp 3209 5755
imp 5750 5756
= 5374 5373
imp 5758 89
all 5759
imp 5760 89
* 5373 17
+ 5762 1
* 5373 5
= 5763 5764
imp 5765 89
all 5766
imp 5767 89
imp 113 5768
imp 5761 5769
all 5770
+ 5643 1
= 5772 117
imp 5773 89
all 5774
imp 5775 89
* 5643 17
+ 5777 1
= 5778 153
imp 5779 89
all 5780
imp 5781 89
imp 113 5782
imp 5776 5783
all 5784
all 5785
spec 162 579 792
spec 5786 579 5787
spec 5771 6 5788
spec 5757 1 5789
spec 102 579 792
mp 5746 5790 5791
mp 191 5792 792
mp 5710 5742 5793
mp 5677 5704 5794
= 590 590
spec 5671 17 792
refl 590
law 5798
mp 5796 5797 5799
intro 5800
mp 5673 5795 5801
mp 5553 5668 5802
mp 5507 5547 5803
= 590 587
= 5498 1
imp 5806 5522
spec 115 590 792
spec 5807 587 5808
= 1 5489
refl 587
law 5811
subst 5810 587 263 792 5812
subst 5806 263 587 5813 792
mp 5805 5809 5814
mp 5503 5804 5815
mp 5495 5496 5816
intro 5817
imp 209 89
spec 577 1 792
spec 576 5 5820
mp 5819 5821 792
mp 191 5818 5822
intro 5823
dne 5824
intro 5825
intro 5826
intro 5827
gen 5828
gen 5829
gen 5830
gen 5831
gen 5832
gen 5833
mp 600 5487 5834
intro 5835
imp 2857 89
spec 215 1 792
spec 214 5 5838
imp 126 89
= 8 117
imp 5841 89
all 5842
imp 5843 89
imp 5840 5844
spec 211 5 792
spec 5845 1 5846
mp 205 5847 792
mp 209 5839 5848
imp 622 126
spec 115 5 792
spec 5850 1 5851
subst 2857 1 5 792 2946
mp 109 5852 5853
mp 113 792 5854
intro 5855
mp 5837 5849 5856
intro 5857
gen 5858
gen 5859
mp 578 5836 5860
intro 5861
= 346 132
imp 5863 89
imp 345 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 225 5872
spec 358 5 792
spec 5873 1 5874
spec 3821 1 3822
spec 107 1 792
mp 107 5876 5877
subst 196 0 1 792 3827
mp 196 792 5879
intro 5880
mp 3819 5878 5881
mp 225 5875 5882
imp 4707 89
imp 3013 196
imp 620 89
all 5886
imp 5887 89
imp 823 5888
imp 5889 89
imp 5885 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
spec 5893 5 792
imp 553 4904
imp 620 4807
all 5898
imp 4914 4834
all 5900
all 5901
spec 564 117 792
spec 5902 17 5903
spec 5899 5 5904
spec 5897 1 5905
mp 350 5906 792
mp 560 5896 5907
intro 5908
mp 5895 792 5909
intro 5910
gen 5911
mp 352 792 5912
intro 5913
dne 5914
mp 5884 792 5915
intro 5916
gen 5917
mp 355 5883 5918
intro 5919
dne 5920
mp 573 792 5921
intro 5922
= 0 0
imp 196 5924
+ 2849 1
= 5926 17
imp 5927 89
imp 395 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 225 5933
imp 5934 89
imp 5925 5935
imp 5936 89
spec 571 0 792
intro 3827
mp 5925 792 5939
imp 225 3819
spec 194 0 792
spec 5941 1 5942
mp 225 5943 792
subst 2857 1 0 792 2946
mp 3818 5944 5945
intro 5946
dne 5947
intro 5948
mp 5934 5940 5949
intro 5950
mp 5937 5938 5951
intro 5952
mp 573 792 5953
intro 5954
mp 197 5923 5955
intro 5956
dne 5957
gen 5958
gen 5959
mp 575 5862 5960
intro 5961
spec 5941 17 5942
= 221 173
imp 5964 89
all 5965
imp 5966 89
imp 191 225
imp 5967 5968
spec 5223 198 5224
spec 5969 17 5970
spec 5227 1 5228
mp 107 5972 5877
mp 321 5971 5973
mp 345 792 792
intro 5975
intro 5976
mp 349 792 5977
intro 5978
dne 5979
mp 345 5974 5980
mp 366 5963 5981
mp 4924 5982 3842
intro 5983
dne 5984
intro 5985
mp 543 792 5986
spec 554 1 792
mp 350 5988 792
intro 5989
intro 5990
mp 557 5987 5991
intro 5992
intro 5993
gen 5994
gen 5995
gen 5996
gen 5997
mp 565 5962 5998
intro 5999
+ 117 69
+ 0 70
= 6001 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
spec 448 1 792
spec 447 5 6010
+ 132 69
= 6012 6002
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
+ 132 70
= 6001 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
+ 132 153
+ 263 367
= 6028 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
+ 263 153
+ 17 367
= 6037 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
= 6028 6038
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6045 6052
imp 6036 6053
+ 263 483
= 6055 495
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
= 6055 486
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 493 6069
imp 6062 6070
all 6071
spec 481 1 792
spec 480 5 6073
spec 6072 17 6074
spec 6054 0 6075
+ 117 70
= 6012 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
= 438 6029
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6045 6091
spec 505 1 792
spec 504 17 6093
spec 6092 5 6094
+ 17 795
= 3238 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 6045
imp 2874 6104
= 367 689
imp 6106 89
all 6107
imp 6108 89
+ 117 699
= 6110 3333
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 493
imp 6109 6118
all 6119
spec 515 1 792
spec 514 117 6121
spec 6120 17 6122
spec 6105 5 6123
mp 525 792 792
intro 6125
intro 6126
mp 527 792 6127
intro 6128
dne 6129
mp 271 792 792
intro 6131
intro 6132
mp 524 6130 6133
intro 6134
dne 6135
mp 271 6124 6136
mp 460 6137 792
mp 6084 6095 6138
mp 6027 6076 6139
spec 518 1 792
spec 517 17 6141
mp 527 792 4660
intro 6143
dne 6144
mp 275 6142 6145
mp 6019 6140 6146
mp 6009 6011 6147
mp 250 792 6148
mp 271 792 6136
imp 835 275
imp 267 6151
all 6152
imp 6153 89
imp 2874 6154
imp 6155 89
imp 6156 89
imp 258 6157
mp 6156 792 792
intro 6159
intro 6160
mp 6158 792 6161
intro 6162
dne 6163
mp 6153 792 792
intro 6165
intro 6166
mp 6155 6164 6167
intro 6168
dne 6169
spec 6152 1 6170
+ 263 69
= 6172 6002
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
spec 447 117 6010
= 6172 6020
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
+ 689 153
= 6188 6029
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
= 6188 6038
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6045 6202
imp 6195 6203
+ 683 483
= 6205 495
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
= 6205 486
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 493 6219
imp 6212 6220
all 6221
spec 480 117 6073
spec 6222 17 6223
spec 6204 0 6224
+ 263 70
= 6012 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
spec 6092 117 6094
= 1451 810
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
+ 263 699
= 6242 3333
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 6045
imp 2898 6250
= 367 683
imp 6252 89
all 6253
imp 6254 89
imp 3355 493
imp 6255 6256
all 6257
spec 514 132 6121
spec 6258 17 6259
spec 6251 117 6260
mp 267 6261 792
= 3238 796
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
= 3247 3333
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 3402
spec 3364 117 3365
spec 6277 17 6278
mp 6269 6279 792
mp 6241 6262 6280
mp 6233 6234 6281
mp 6187 6225 6282
mp 275 6142 792
mp 6019 6283 6284
mp 6179 6180 6285
mp 271 6171 6286
mp 267 6287 792
intro 6288
intro 6289
gen 6290
mp 530 6150 6291
intro 6292
mp 533 6149 6293
intro 6294
intro 6295
intro 6296
gen 6297
gen 6298
gen 6299
gen 6300
mp 542 6000 6301
intro 6302
+ 0 485
= 484 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
+ 17 2836
= 6312 439
imp 6313 89
all 6314
imp 6315 89
spec 6309 0 792
+ 5 2846
= 6318 6002
spec 6314 1 792
= 6312 1
= 153 1
+ 0 153
= 1 6323
= 6323 1
+ 0 1471
spec 3 1471 792
= 6323 2
refl 6002
law 6329
subst 6328 70 1471 1519 6330
subst 6325 6326 1471 6327 6331
subst 6324 6002 1471 6332 6330
subst 6322 1471 6002 6333 1519
= 1 153
refl 70
law 6336
subst 6335 70 5 792 6337
subst 622 70 6002 6334 6338
add0 5
law 6340
= 6312 25
refl 6318
law 6343
subst 6342 2846 0 2971 6344
subst 6321 2320 5 6341 6345
subst 6321 5 6002 6339 6346
mp 6319 6320 6347
intro 6348
mp 6316 6317 6349
intro 6350
mp 6311 792 6351
intro 6352
gen 6353
mp 235 792 6354
intro 6355
dne 6356
intro 6357
gen 6358
gen 6359
mp 519 6303 6360
intro 6361
= 1451 3239
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
= 6242 3248
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
+ 689 973
+ 263 687
= 6377 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
* 683 548
+ 263 6386
= 6387 3248
imp 6388 89
all 6389
imp 6390 89
spec 6383 69 792
* 689 69
+ 132 6393
+ 117 1694
= 6394 6395
spec 6389 70 792
= 6387 1
* 1257 5
+ 132 6399
* 694 17
+ 263 6401
= 6402 1
+ 117 1693
* 694 5
+ 132 6405
= 6406 1
* 1 1252
+ 6408 117
* 683 153
+ 132 6410
= 1 6411
= 6411 1
+ 117 6408
spec 1581 6408 1582
= 6411 133
= 6410 1
* 689 1471
* 683 1473
= 6419 1
* 1 1257
* 5 694
= 6422 59
refl 6421
law 6424
subst 6423 1257 1252 1264 6425
* 1479 17
* 5 683
* 6428 1
* 5 863
= 6429 6430
spec 85 689 1491
spec 6431 17 6432
* 795 17
* 699 117
= 6435 1281
spec 1262 1 1263
refl 6434
law 6438
subst 6436 795 1479 6437 6439
= 1 6435
spec 1294 1 1295
spec 1507 17 6442
subst 6441 6434 6418 6443 6439
subst 6420 6434 6427 6440 6444
subst 6420 6427 6421 6433 6445
subst 6420 6421 6408 6426 6446
= 6410 863
refl 1694
law 6449
subst 6448 70 1471 1519 6450
subst 6417 6418 6408 6447 6451
refl 6395
law 6453
subst 6416 1694 6408 6452 6454
subst 6413 6414 6409 6415 6455
subst 6412 6395 6409 6456 6454
= 6406 133
= 6405 1
* 1645 5
= 6460 1
* 17 1479
* 117 6428
= 6463 1
* 1471 689
spec 1792 689 1793
* 70 689
* 153 683
= 6468 1261
refl 6467
law 6470
subst 6469 70 1471 1519 6471
= 1 6468
spec 1276 689 1807
subst 6473 6467 6462 6474 6471
subst 6464 6467 6465 6472 6475
subst 6464 6465 6408 6466 6476
* 117 699
= 6478 367
refl 1633
law 6480
subst 6479 795 1479 6437 6481
* 117 863
= 1648 6483
spec 1805 689 1806
spec 6484 1 6485
subst 6461 1633 6462 6482 6486
subst 6461 6462 6408 6477 6487
= 6405 64
refl 1693
law 6490
subst 6489 1257 1252 1264 6491
subst 6459 1632 6408 6488 6492
refl 6404
law 6494
subst 6458 1693 6408 6493 6495
subst 6407 6414 6409 6415 6496
subst 6407 6409 6395 6457 6497
+ 132 64
= 1451 6499
= 1 694
refl 1257
law 6502
subst 6501 1257 263 792 6503
subst 6500 263 1257 6504 1586
subst 1578 6404 6395 6498 6505
subst 1656 453 6395 6506 792
+ 263 1471
= 6402 6508
refl 6400
law 6510
subst 6509 1257 263 792 6511
subst 6403 451 6395 6507 6512
+ 1253 132
= 1 6402
+ 132 1253
spec 1660 1253 1661
= 6402 1658
= 6401 1
* 1252 5
* 1645 17
= 6521 1
* 17 1268
* 117 1270
= 6524 1
* 929 689
spec 1851 689 1852
* 69 689
* 548 683
= 6529 1261
refl 6528
law 6531
subst 6530 69 929 1703 6532
= 1 6529
spec 1863 689 1864
subst 6534 6528 6523 6535 6532
subst 6525 6528 6526 6533 6536
subst 6525 6526 1253 6527 6537
* 17 721
* 117 793
= 6540 367
refl 6539
law 6542
subst 6541 721 1268 1283 6543
spec 6484 5 6485
subst 6522 6539 6523 6544 6545
subst 6522 6523 1253 6538 6546
= 6401 1471
refl 6399
law 6549
subst 6548 1257 1252 1264 6550
subst 6519 6520 1253 6547 6551
subst 6518 6399 1253 6552 6511
subst 6403 6516 6514 6517 6553
subst 6515 6400 6514 6554 6511
= 6387 1658
= 6386 1
= 6386 863
refl 6393
law 6559
subst 6558 69 929 1703 6560
subst 6557 1083 1253 1301 6561
refl 6394
law 6563
subst 6556 6393 1253 6562 6564
subst 6398 6516 6514 6517 6565
subst 6398 6514 6400 6555 6566
subst 6398 6400 6395 6513 6567
mp 6396 6397 6568
intro 6569
mp 6391 6392 6570
intro 6571
mp 6385 792 6572
intro 6573
gen 6574
mp 456 792 6575
intro 6576
dne 6577
mp 6376 792 6578
intro 6579
gen 6580
mp 459 792 6581
intro 6582
dne 6583
mp 6369 792 6584
intro 6585
gen 6586
mp 509 792 6587
intro 6588
dne 6589
intro 6590
intro 6591
gen 6592
gen 6593
gen 6594
gen 6595
mp 516 6362 6596
intro 6597
= 461 1956
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
spec 6239 1 792
= 486 484
spec 6600 5 792
+ 132 719
= 1 6609
refl 484
law 6611
subst 6610 484 486 792 6612
mp 6607 6608 6613
intro 6614
mp 6602 6606 6615
intro 6616
mp 6241 792 6617
intro 6618
gen 6619
mp 489 792 6620
intro 6621
dne 6622
mp 6605 792 6623
intro 6624
gen 6625
mp 492 792 6626
intro 6627
dne 6628
intro 6629
gen 6630
gen 6631
gen 6632
mp 506 6598 6633
intro 6634
= 3266 6378
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
+ 680 1053
+ 689 1055
= 6643 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
* 680 138
+ 683 6652
= 6653 6378
imp 6654 89
all 6655
imp 6656 89
spec 6649 140 792
* 683 140
+ 689 6659
* 683 25
+ 132 6661
= 6660 6662
spec 6655 25 792
= 6653 1
+ 689 694
+ 6666 699
+ 683 3543
+ 6668 685
= 6669 1
+ 263 793
+ 6671 699
+ 689 1310
+ 6673 685
= 6674 1
+ 6242 793
+ 689 685
+ 6677 1310
= 6678 1
+ 3248 793
+ 263 973
+ 6681 1310
= 6682 1
+ 1270 132
+ 1261 6684
* 680 140
+ 263 6686
= 1 6687
= 6687 1
+ 1261 1270
+ 132 6690
+ 2425 2075
+ 263 6692
= 6693 1
+ 132 1270
+ 1261 6695
+ 263 2075
+ 2425 6697
+ 2425 1
= 6698 6699
spec 1660 1270 1661
refl 6696
law 6702
subst 6700 6695 6684 6701 6703
+ 263 6699
+ 2425 1658
= 6705 6706
+ 689 8
+ 5 2101
= 6708 6709
all 6710
spec 34 132 792
spec 6711 1261 6712
spec 6707 1270 6713
subst 6694 6696 6685 6704 6714
= 6687 1658
= 6686 1
* 683 42
* 680 4289
= 6719 1
+ 863 793
+ 973 1310
= 6722 1
+ 1261 793
+ 2425 1310
= 6725 6699
refl 6724
law 6727
subst 6726 793 1270 2302 6728
= 6722 3625
refl 6721
law 6731
subst 6730 863 1261 2441 6732
subst 6723 6724 6690 6729 6733
* 680 8
+ 973 687
= 6735 6736
spec 2693 1 2694
spec 6737 17 6738
subst 6720 6721 6690 6734 6739
= 6686 687
spec 4611 1 4612
refl 6661
law 6743
subst 6741 25 42 6742 6744
subst 6717 6718 6690 6740 6745
refl 6662
law 6747
subst 6716 6661 6690 6746 6748
subst 6689 6691 6685 6715 6749
subst 6688 6662 6685 6750 6748
+ 1261 132
+ 6752 1270
+ 2425 263
+ 6754 2075
= 6755 1
+ 6754 1
= 6757 6706
+ 4057 5
+ 6759 1
+ 4057 8
= 6760 6761
all 6762
spec 23 1261 792
spec 6763 132 6764
spec 6758 1270 6765
subst 6756 6696 6685 6704 6766
+ 6752 793
+ 6754 1310
= 6769 6757
refl 6768
law 6771
subst 6770 793 1270 2302 6772
= 6682 3625
= 6681 1
+ 132 1261
spec 1660 1261 1661
= 6681 1658
refl 3248
law 6779
subst 6778 863 1261 2441 6780
subst 6775 6776 6752 6777 6781
refl 6680
law 6783
subst 6774 3248 6752 6782 6784
subst 6683 6768 6753 6773 6785
subst 6683 6753 6685 6767 6786
subst 6683 6685 6662 6751 6787
= 6678 3625
refl 6676
law 6790
subst 6789 6242 3248 792 6791
subst 6679 6680 6662 6788 6792
+ 6428 2061
= 1 6678
+ 6428 263
+ 6796 1270
+ 4421 689
+ 6798 2075
= 6799 1
+ 6428 2096
+ 4421 2098
+ 4421 1
= 6802 6803
refl 6801
law 6805
subst 6804 2096 2061 2105 6806
+ 6798 1
+ 4421 2101
= 6808 6809
+ 4428 5
+ 6811 1
+ 4428 8
= 6812 6813
all 6814
spec 23 6428 792
spec 6815 263 6816
spec 6810 1270 6817
subst 6800 6801 6794 6807 6818
+ 6796 793
+ 6798 1310
= 6821 6808
refl 6820
law 6823
subst 6822 793 1270 2302 6824
= 6677 1
+ 263 6428
spec 2103 6428 2104
= 6677 2101
spec 2300 5 2301
refl 6242
law 6831
subst 6829 699 6428 6830 6832
subst 6826 6827 6796 6828 6833
subst 6789 6242 6796 6834 6791
subst 6679 6820 6797 6825 6835
subst 6679 6797 6794 6819 6836
subst 6795 6676 6794 6837 6791
+ 2061 6428
+ 2347 4421
= 6840 1
+ 1270 6796
+ 2075 6803
+ 4421 2192
= 6843 6844
spec 2208 6428 2209
spec 6845 263 6846
+ 1270 6827
+ 689 4421
+ 2075 6849
= 6850 2192
refl 6848
law 6852
subst 6851 6827 6796 6828 6853
spec 2385 6428 2391
subst 6841 6848 6842 6854 6855
subst 6841 6842 6794 6847 6856
+ 2061 699
+ 2347 685
= 6859 2383
refl 6858
law 6861
subst 6860 699 6428 6830 6862
+ 1 685
= 6674 6864
= 6673 1
= 6673 2101
refl 6671
law 6868
subst 6867 793 1270 2302 6869
subst 6866 2096 2061 2105 6870
refl 6672
law 6872
subst 6865 6671 2061 6871 6873
subst 6675 6858 6839 6863 6874
subst 6675 6839 6794 6857 6875
subst 6675 6794 6676 6838 6876
subst 6675 6676 6662 6793 6877
= 6669 6864
refl 6667
law 6880
subst 6879 6666 6671 792 6881
subst 6670 6672 6662 6878 6882
+ 1645 689
+ 6428 6884
= 1 6669
+ 6884 6428
* 132 680
+ 6888 683
+ 6889 4421
= 6890 1
+ 6428 689
+ 1645 6892
+ 6888 6803
+ 6888 1
+ 4421 6895
= 6894 6896
* 263 889
+ 6898 8
+ 6898 1
+ 5 6900
= 6899 6901
all 6902
spec 34 1645 792
spec 6903 6428 6904
spec 6897 689 6905
+ 689 6428
+ 1645 6907
+ 683 4421
+ 6888 6909
= 6910 6895
spec 4249 6428 4250
refl 6908
law 6913
subst 6911 6907 6892 6912 6914
+ 6889 1
+ 6888 2113
= 6916 6917
+ 6898 5
+ 6919 1
= 6920 6899
all 6921
spec 23 1645 792
spec 6922 689 6923
spec 6918 6428 6924
subst 6891 6908 6893 6915 6925
subst 6891 6893 6885 6906 6926
+ 6884 699
+ 6889 685
= 6929 6916
refl 6928
law 6931
subst 6930 699 6428 6830 6932
= 6668 1
+ 689 1645
spec 4249 1645 4250
= 6668 2113
spec 2300 117 2301
refl 6666
law 6939
subst 6937 694 1645 6938 6940
subst 6934 6935 6884 6936 6941
subst 6879 6666 6884 6942 6881
subst 6670 6928 6887 6933 6943
subst 6670 6887 6885 6927 6944
subst 6886 6667 6885 6945 6881
+ 6428 1645
+ 689 6947
+ 4421 6888
+ 683 6949
= 6950 1
+ 6428 6935
+ 683 6888
+ 4421 6953
= 6954 6803
refl 6952
law 6956
subst 6955 6935 6884 6936 6957
+ 683 6803
+ 4421 2113
= 6959 6960
spec 4262 6428 4263
spec 6961 1645 6962
subst 6951 6952 6885 6958 6963
= 6653 2113
= 6652 1
* 683 4289
* 680 4291
= 6968 1
+ 699 694
+ 685 3543
= 6971 1
+ 6428 694
+ 4421 3543
= 6974 6803
refl 6973
law 6976
subst 6975 694 1645 6938 6977
+ 1 3543
= 6971 6979
refl 6970
law 6981
subst 6980 699 6428 6830 6982
subst 6972 6973 6947 6978 6983
* 680 25
+ 685 687
= 6985 6986
spec 2693 5 2694
spec 6987 117 6988
subst 6969 6970 6947 6984 6989
= 6652 687
refl 6659
law 6992
subst 6991 140 4289 4361 6993
subst 6966 6967 6947 6990 6994
refl 6660
law 6996
subst 6965 6659 6947 6995 6997
subst 6665 6948 6885 6964 6998
subst 6665 6885 6667 6946 6999
subst 6665 6667 6662 6883 7000
mp 6663 6664 7001
intro 7002
mp 6657 6658 7003
intro 7004
mp 6651 792 7005
intro 7006
gen 7007
mp 6372 792 7008
intro 7009
dne 7010
mp 6642 792 7011
intro 7012
gen 7013
mp 6375 792 7014
intro 7015
dne 7016
mp 3255 792 7017
intro 7018
gen 7019
mp 456 792 7020
intro 7021
dne 7022
mp 3246 792 7023
intro 7024
gen 7025
mp 459 792 7026
intro 7027
dne 7028
intro 7029
intro 7030
gen 7031
gen 7032
gen 7033
gen 7034
mp 482 6635 7035
intro 7036
+ 117 151
= 485 7038
imp 7039 89
all 7040
imp 7041 89
= 485 151
imp 7043 89
all 7044
imp 7045 89
= 452 5
imp 7047 89
all 7048
imp 7049 89
+ 132 5
= 452 7051
imp 7052 89
all 7053
imp 7054 89
= 452 132
imp 7056 89
all 7057
imp 7058 89
imp 7055 7059
imp 7050 7060
= 795 5
imp 7062 89
all 7063
imp 7064 89
= 795 18
imp 7066 89
all 7067
imp 7068 89
= 795 17
imp 7070 89
all 7071
imp 7072 89
imp 7069 7073
imp 7065 7074
all 7075
spec 436 117 792
spec 7076 17 7077
spec 7061 153 7078
= 153 153
spec 7044 5 792
refl 153
law 7082
mp 7080 7081 7083
intro 7084
mp 7046 7079 7085
= 367 438
spec 7040 1 792
= 483 1
= 1 7038
refl 438
law 7091
subst 7090 438 439 792 7092
+ 0 483
= 1 7094
= 7094 1
+ 0 1281
spec 3 1281 792
= 7094 2
spec 1530 1 1531
refl 439
law 7101
subst 7099 367 1281 7100 7102
subst 7096 7097 1281 7098 7103
subst 7095 439 1281 7104 7102
subst 7089 1281 439 7105 7100
subst 7089 439 438 7093 7106
mp 7087 7088 7107
intro 7108
mp 7042 7086 7109
mp 510 792 7110
intro 7111
gen 7112
mp 442 792 7113
intro 7114
dne 7115
mp 419 792 7116
intro 7117
gen 7118
mp 445 792 7119
intro 7120
dne 7121
intro 7122
gen 7123
gen 7124
mp 449 7037 7125
intro 7126
+ 5 17
= 367 7128
imp 7129 89
all 7130
imp 7131 89
= 485 17
imp 7133 89
all 7134
imp 7135 89
= 485 18
imp 7137 89
all 7138
imp 7139 89
= 485 5
imp 7141 89
all 7142
imp 7143 89
imp 7140 7144
imp 7136 7145
= 452 17
imp 7147 89
all 7148
imp 7149 89
= 452 18
imp 7151 89
all 7152
imp 7153 89
imp 7154 7050
imp 7150 7155
all 7156
spec 431 17 792
spec 7157 1 7158
spec 7146 5 7159
mp 427 7160 792
spec 2499 1 2500
subst 7144 8 13 7162 792
mp 7132 7161 7163
intro 7164
intro 7165
gen 7166
gen 7167
gen 7168
mp 437 7127 7169
intro 7170
+ 117 17
= 485 7172
imp 7173 89
all 7174
= 452 117
imp 7176 89
all 7177
imp 7178 89
+ 132 117
+ 7180 1
= 7181 132
imp 7182 89
all 7183
imp 7184 89
spec 97 132 792
subst 7065 0 17 3842 7186
intro 7187
+ 117 132
+ 7189 1
+ 0 132
= 7190 7191
imp 7192 89
all 7193
imp 7194 89
+ 7051 1
= 7196 2953
imp 7197 89
all 7198
imp 7199 89
= 133 0
imp 7201 89
all 7202
imp 7203 89
imp 7200 7204
+ 263 5
+ 7206 1
= 7207 18
imp 7208 89
all 7209
imp 7210 89
= 1658 17
imp 7212 89
all 7213
imp 7214 89
imp 7211 7215
all 7216
spec 171 17 792
spec 7217 0 7218
spec 7205 117 7219
= 7181 7191
imp 7221 89
all 7222
imp 7223 89
= 7190 7180
imp 7225 89
all 7226
imp 7227 89
+ 132 263
+ 7229 1
+ 263 132
= 7230 7231
imp 7232 89
all 7233
imp 7234 89
+ 7231 1
= 7236 5
imp 7237 89
all 7238
imp 7239 89
= 7230 5
imp 7241 89
all 7242
imp 7243 89
imp 7240 7244
imp 7235 7245
+ 0 117
+ 263 689
+ 7248 1
= 7249 17
imp 7250 89
all 7251
imp 7252 89
= 7249 5
imp 7254 89
all 7255
imp 7256 89
imp 113 7257
imp 7253 7258
all 7259
+ 17 117
spec 130 7261 792
spec 7260 7172 7262
spec 7246 7247 7263
= 7261 7172
= 7189 1
imp 7266 7244
spec 115 7261 792
spec 7267 7172 7268
= 1 7180
spec 1581 17 1582
refl 7172
law 7272
subst 7270 7172 7261 7271 7273
mp 7265 7269 7274
mp 7228 7264 7275
= 133 7191
imp 7277 89
all 7278
imp 7279 89
= 7236 263
imp 7281 89
all 7282
imp 7283 89
= 1658 5
imp 7285 89
all 7286
imp 7287 89
imp 7288 7240
imp 7284 7289
+ 689 263
+ 7291 1
= 7292 17
imp 7293 89
all 7294
imp 7295 89
= 7292 5
imp 7297 89
all 7298
imp 7299 89
imp 113 7300
imp 7296 7301
all 7302
spec 130 7172 792
spec 7303 117 7304
spec 7290 7247 7305
mp 7185 7306 792
= 117 7247
= 132 1
imp 7309 7288
spec 115 117 792
spec 7310 7247 7311
= 1 7191
spec 3 117 792
refl 7247
law 7315
subst 7313 7247 117 7314 7316
mp 7308 7312 7317
mp 7280 7307 7318
mp 7224 7276 7319
mp 7195 7220 7320
mp 2802 2937 7321
mp 360 7188 7322
intro 7323
= 5029 132
imp 7325 89
all 7326
imp 7327 89
= 7181 450
imp 7329 89
all 7330
imp 7331 89
= 7236 1257
imp 7333 89
all 7334
imp 7335 89
+ 1257 1
= 7337 5
imp 7338 89
all 7339
imp 7340 89
imp 7341 7240
imp 7336 7342
spec 7303 485 7304
spec 7343 117 7344
= 7172 485
= 7180 1
imp 7347 7240
spec 115 7172 792
spec 7348 485 7349
= 1 450
refl 485
law 7352
subst 7351 485 7172 792 7353
mp 7346 7350 7354
mp 7332 7345 7355
= 4796 132
imp 7357 89
all 7358
imp 7359 89
= 5029 719
imp 7361 89
all 7362
imp 7363 89
= 7337 718
imp 7365 89
all 7366
imp 7367 89
+ 718 1
= 7369 5
imp 7370 89
all 7371
imp 7372 89
imp 7373 7341
imp 7368 7374
+ 694 1
= 7376 17
imp 7377 89
all 7378
imp 7379 89
= 7376 5
imp 7381 89
all 7382
imp 7383 89
imp 113 7384
imp 7380 7385
all 7386
spec 130 485 792
spec 7387 483 7388
spec 7375 117 7389
= 2101 689
imp 7391 89
all 7392
imp 7393 89
= 7337 721
imp 7395 89
all 7396
imp 7397 89
imp 113 7398
imp 7394 7399
= 2113 683
imp 7401 89
all 7402
imp 7403 89
+ 793 1
= 7405 699
imp 7406 89
all 7407
imp 7408 89
imp 113 7409
imp 7404 7410
all 7411
= 4259 117
imp 7413 89
all 7414
imp 7415 89
+ 685 1
= 7417 153
imp 7418 89
all 7419
imp 7420 89
imp 113 7421
imp 7416 7422
all 7423
all 7424
spec 162 132 792
spec 7425 132 7426
spec 7412 1 7427
spec 7400 5 7428
spec 102 132 792
mp 2766 7429 7430
mp 209 7431 5848
mp 7364 7390 7432
= 483 117
= 719 1
imp 7435 7373
spec 115 483 792
spec 7436 117 7437
mp 7434 7438 792
mp 7360 7433 7439
mp 7328 7356 7440
mp 7185 7324 7441
mp 7179 792 7442
intro 7443
= 795 132
imp 7445 89
all 7446
imp 7447 89
spec 7446 1 792
= 1956 7180
+ 1 721
= 7451 1580
= 721 132
imp 7452 7453
+ 1 793
= 7455 13
= 793 5
imp 7456 7457
all 7458
spec 46 452 792
spec 7459 117 7460
spec 7454 132 7461
= 3238 1
+ 719 452
+ 718 721
= 7465 1
* 263 25
* 689 140
= 7468 1
= 7468 795
refl 7467
law 7471
subst 7470 25 5 792 7472
subst 7469 450 7180 792 7473
= 1 7468
* 689 118
+ 718 795
= 7476 7477
* 683 8
+ 699 863
= 7479 7480
all 7481
spec 74 263 792
spec 7482 17 7483
spec 7478 1 7484
subst 7475 7467 7464 7485 7472
subst 7466 7467 7180 7474 7486
= 3238 7451
= 1 718
refl 719
law 7490
subst 7489 719 132 792 7491
refl 1956
law 7493
subst 7488 132 719 7492 7494
subst 7463 7464 7180 7487 7495
mp 7450 7462 7496
mp 7176 7449 7497
intro 7498
mp 7448 792 7499
intro 7500
gen 7501
mp 112 792 7502
intro 7503
dne 7504
mp 7179 792 7505
intro 7506
mp 205 7444 7507
intro 7508
dne 7509
mp 7179 792 7510
intro 7511
gen 7512
mp 7175 792 7513
intro 7514
dne 7515
mp 7136 792 7516
intro 7517
gen 7518
mp 418 792 7519
intro 7520
dne 7521
intro 7522
intro 7523
gen 7524
gen 7525
gen 7526
mp 432 7171 7527
intro 7528
+ 17 51
+ 7530 1
= 7531 2315
imp 7532 89
all 7533
imp 7534 89
= 7196 18
imp 7536 89
all 7537
imp 7538 89
= 133 17
imp 7540 89
all 7541
imp 7542 89
imp 7539 7543
all 7544
spec 171 5 792
spec 7545 1 7546
spec 169 51 7547
= 174 2315
imp 7549 89
all 7550
imp 7551 89
= 7531 173
imp 7553 89
all 7554
imp 7555 89
+ 117 51
+ 7557 1
= 7558 323
imp 7559 89
all 7560
imp 7561 89
= 7558 5
imp 7563 89
all 7564
imp 7565 89
imp 3209 7566
imp 7562 7567
+ 132 51
+ 7569 1
= 7570 17
imp 7571 89
all 7572
imp 7573 89
= 7570 5
imp 7575 89
all 7576
imp 7577 89
imp 113 7578
imp 7574 7579
all 7580
spec 130 2315 792
spec 7581 6 7582
spec 7568 2312 7583
= 2315 6
= 7530 1
imp 7586 7566
spec 115 2315 792
spec 7587 6 7588
= 1 173
= 173 1
spec 2499 51 2500
= 1 7530
+ 17 0
s 7594
= 7595 198
refl 2321
law 7597
subst 7596 2320 5 6341 7598
addS 5 0
law 7600
subst 7586 2321 6 7599 7601
refl 2315
law 7603
subst 7593 2315 6 7602 7604
subst 7591 2315 2142 7592 7605
refl 6
law 7607
subst 7590 6 2142 7606 7608
subst 7586 2142 6 7609 7592
mp 7585 7589 7610
mp 7556 7584 7611
= 7 2315
imp 7613 89
all 7614
imp 7615 89
imp 191 3209
imp 5279 7617
spec 3222 198 3223
spec 7618 2312 7619
mp 178 7620 792
= 198 2312
imp 2311 191
spec 115 198 792
spec 7623 2312 7624
subst 2316 2312 221 2314 2332
subst 2311 221 2312 7626 2334
mp 7622 7625 7627
mp 7616 7621 7628
mp 7552 7612 7629
mp 7535 7548 7630
intro 7631
gen 7632
gen 7633
mp 415 7529 7634
intro 7635
imp 379 89
all 7637
imp 7638 89
imp 4792 89
all 7640
imp 7641 89
spec 7640 1 792
imp 553 4792
imp 620 4820
all 7645
imp 4914 4847
all 7647
all 7648
spec 383 117 792
spec 7649 17 7650
spec 7646 5 7651
spec 7644 1 7652
mp 350 7653 792
mp 379 7643 7654
intro 7655
mp 7642 792 7656
intro 7657
gen 7658
mp 352 792 7659
intro 7660
dne 7661
mp 7639 792 7662
intro 7663
gen 7664
mp 355 5883 7665
intro 7666
dne 7667
mp 410 792 7668
intro 7669
= 5 5
imp 196 7671
+ 59 17
= 7673 17
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 191 7678
imp 7679 89
imp 225 7680
imp 7681 89
imp 7672 7682
imp 7683 89
spec 408 5 792
refl 5
law 7686
intro 7687
mp 7672 792 7688
mp 7681 7689 5949
intro 7690
mp 7684 7685 7691
intro 7692
mp 410 792 7693
intro 7694
mp 197 7670 7695
intro 7696
dne 7697
gen 7698
gen 7699
mp 412 7636 7700
intro 7701
mp 362 792 5986
mp 345 792 5980
spec 370 5 792
mp 349 792 4942
intro 7706
dne 7707
mp 347 7705 7708
intro 7709
mp 372 7704 7710
intro 7711
intro 7712
mp 376 7703 7713
intro 7714
intro 7715
gen 7716
gen 7717
gen 7718
gen 7719
mp 384 7702 7720
intro 7721
spec 316 1 792
mp 225 7723 792
imp 4701 89
all 7725
imp 7726 89
imp 4714 89
all 7728
imp 7729 89
subst 386 5 198 792 7687
= 7 173
imp 7732 89
all 7733
imp 7734 89
+ 5299 5
= 7736 132
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 89
all 7744
spec 340 1 792
spec 339 17 7746
= 7 579
imp 7748 89
all 7749
imp 7750 89
+ 5311 1
= 7752 263
imp 7753 89
imp 7751 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
= 7 581
imp 7763 89
all 7764
imp 7765 89
+ 586 1
= 7767 689
imp 7768 89
imp 7766 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
spec 7775 1 792
= 174 323
imp 7779 89
all 7780
imp 7781 89
imp 7782 7738
imp 7783 89
spec 7757 5 792
mp 7782 792 792
mp 7737 7786 792
intro 7787
mp 7784 7785 7788
intro 7789
mp 7759 7778 7790
intro 7791
mp 7777 792 7792
intro 7793
gen 7794
mp 7739 792 7795
intro 7796
dne 7797
intro 7798
mp 7740 792 792
intro 7800
intro 7801
mp 7742 792 7802
intro 7803
dne 7804
mp 7740 7799 7805
intro 7806
mp 7735 792 792
intro 7808
intro 7809
mp 7742 792 7810
intro 7811
dne 7812
mp 7735 7807 7813
intro 7814
mp 7743 7815 792
mp 7762 792 7816
intro 7817
gen 7818
mp 7745 7747 7819
intro 7820
dne 7821
subst 7730 198 5 7731 7822
mp 7727 792 7823
intro 7824
gen 7825
mp 201 7724 7826
intro 7827
dne 7828
intro 7829
gen 7830
gen 7831
mp 359 7722 7832
intro 7833
= 329 173
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 327 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 339 7844
all 7845
= 7736 0
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7735 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
ind 339
+ 58 0
= 7858 0
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 321 7863
imp 7864 89
spec 7854 0 792
spec 321 1 792
mp 321 792 7867
* 198 0
+ 7869 0
= 7870 0
spec 7860 0 792
* 6 0
+ 7873 0
= 7874 1
mul0 198
law 7876
add0 7869
law 7878
subst 7875 7869 0 7877 7879
mp 7871 7872 7880
intro 7881
mp 7862 7868 7882
intro 7883
mp 7865 7866 7884
intro 7885
mp 7856 7857 7886
+ 589 5
= 7888 323
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7751 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
mp 333 792 792
intro 7899
intro 7900
mp 335 792 7901
intro 7902
dne 7903
* 581 1
+ 7905 5
= 7906 579
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7766 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
= 6 323
imp 7917 89
s 173
+ 7919 1
= 7920 579
imp 7921 89
all 7922
imp 7923 89
+ 589 173
= 7925 323
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7924 7930
imp 7931 89
spec 7914 6 792
= 174 579
imp 7934 89
all 7935
imp 7936 89
imp 7591 89
s 323
+ 7939 1
= 7940 5
imp 7941 89
all 7942
imp 7943 89
imp 7938 7944
imp 3209 7945
spec 215 6 792
spec 7946 323 7947
mp 7937 7948 792
mp 7918 7949 792
mp 7924 792 7950
+ 328 6
= 7952 173
spec 7927 1 792
+ 586 173
= 7955 1
s 329
+ 586 17
s 7958
= 7959 198
refl 7957
law 7961
subst 7960 329 17 792 7962
addS 328 5
law 7964
subst 7956 7957 173 7963 7965
mp 7953 7954 7966
intro 7967
mp 7929 7951 7968
intro 7969
mp 7932 7933 7970
intro 7971
mp 7916 792 7972
intro 7973
+ 589 0
= 7975 323
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 5218 7980
imp 7981 89
spec 7914 0 792
spec 321 117 792
mp 5218 792 7984
* 323 198
+ 7986 0
= 7987 173
spec 7977 198 792
+ 5727 0
= 7990 1
+ 328 323
= 5570 1
+ 64 1
+ 64 173
= 7994 7995
= 1 579
subst 7590 6 323 792 7608
refl 323
law 7999
subst 7997 323 6 7998 8000
+ 58 6
refl 8002
law 8003
subst 7996 6 323 8001 8004
subst 7993 7952 173 7966 8005
mulS 323 1
law 8007
add0 7986
law 8009
subst 7991 7986 7992 8008 8010
subst 7991 7992 173 8006 8011
mp 7988 7989 8012
intro 8013
mp 7979 7985 8014
intro 8015
mp 7982 7983 8016
intro 8017
mp 7916 792 8018
intro 8019
mp 7918 7974 8020
intro 8021
dne 8022
mp 7916 792 8023
intro 8024
gen 8025
mp 332 7904 8026
intro 8027
dne 8028
intro 8029
mp 327 792 792
intro 8031
intro 8032
mp 335 792 8033
intro 8034
dne 8035
mp 327 8030 8036
mp 7898 792 8037
intro 8038
gen 8039
mp 338 792 8040
intro 8041
dne 8042
intro 8043
gen 8044
mp 7846 7887 8045
gen 8046
mp 341 7834 8047
intro 8048
gen 5973
mp 322 8049 8050
intro 8051
spec 203 1 792
mp 197 8053 5947
intro 8054
gen 8055
mp 317 8052 8056
intro 8057
spec 97 1 792
mp 97 792 8059
spec 92 1 792
mp 92 792 8061
intro 792
intro 8063
gen 8064
mp 308 8062 8065
intro 8066
mp 311 8060 8067
intro 8068
gen 8069
mp 315 8058 8070
intro 8071
spec 219 1 792
spec 218 0 8073
mp 303 8074 792
mp 107 8075 5877
intro 8076
gen 8077
mp 305 8072 8078
intro 8079
imp 275 622
imp 427 8081
spec 253 5 792
spec 8082 1 8083
mp 290 792 792
intro 8085
intro 8086
mp 292 792 8087
intro 8088
dne 8089
mp 287 792 792
intro 8091
intro 8092
mp 289 8090 8093
intro 8094
dne 8095
spec 286 5 8096
mp 258 792 792
intro 8098
intro 8099
mp 283 792 8100
intro 8101
dne 8102
mp 258 8097 8103
mp 262 792 792
intro 8105
intro 8106
mp 280 4670 8107
intro 8108
dne 8109
mp 262 8104 8110
mp 236 8084 8111
mp 292 792 6133
intro 8113
dne 8114
mp 271 4677 8115
mp 289 8090 4660
intro 8117
dne 8118
mp 275 8116 8119
mp 250 8112 8120
intro 8121
intro 8122
gen 8123
gen 8124
gen 8125
gen 8126
mp 299 8080 8127
intro 8128
imp 385 89
imp 5844 622
imp 126 8131
spec 219 5 792
spec 8132 1 8133
imp 197 126
imp 427 8135
spec 239 5 792
spec 8136 1 8137
mp 236 8138 792
mp 197 8139 792
mp 113 8134 8140
spec 239 1 792
spec 238 5 8142
mp 250 8143 792
mp 8130 8144 792
mp 209 8141 8145
mp 109 792 8146
intro 8147
subst 386 5 0 792 7687
subst 109 0 5 8149 792
intro 8150
= 48 17
imp 8152 89
all 8153
imp 8154 89
spec 245 5 792
subst 275 1 0 792 792
mp 8155 8156 8157
mp 385 8151 8158
subst 2857 1 5 8159 2946
mp 109 792 8160
intro 8161
mp 197 8148 8162
intro 8163
dne 8164
mp 109 792 8165
intro 8166
subst 622 0 1 5945 792
intro 8168
spec 245 1 792
subst 250 5 0 792 792
mp 244 8170 8171
mp 196 8169 8172
mp 109 792 8173
intro 8174
mp 8130 8167 8175
intro 8176
dne 8177
intro 8178
intro 8179
gen 8180
gen 8181
mp 254 8129 8182
intro 8183
spec 49 1 792
= 1 4960
refl 48
law 8187
subst 8186 48 5 792 8188
subst 622 48 0 8185 8189
mp 385 792 8190
intro 8191
gen 8192
mp 243 792 8193
intro 8194
dne 8195
intro 8196
gen 8197
mp 246 8184 8198
intro 8199
= 4694 17
imp 8201 89
all 8202
imp 8203 89
= 118 153
imp 8205 89
all 8206
imp 8207 89
= 133 151
imp 8209 89
all 8210
imp 8211 89
= 152 5
imp 8213 89
all 8214
imp 8215 89
= 133 5
imp 8217 89
all 8218
imp 8219 89
imp 8216 8220
imp 8212 8221
imp 113 7288
imp 7215 8223
all 8224
spec 130 17 792
spec 8225 70 8226
spec 8222 5 8227
= 133 483
imp 8229 89
all 8230
imp 8231 89
imp 225 8232
spec 231 17 792
spec 8233 1 8234
mp 225 8235 5882
mp 8208 8228 8236
imp 6322 8216
spec 115 70 792
spec 8238 5 8239
mp 233 8240 792
mp 8204 8237 8241
intro 8242
= 153 367
subst 8244 1 0 792 6337
subst 6322 2846 0 2971 8245
subst 622 70 0 8246 6338
mp 385 792 8247
intro 8248
mp 197 8243 8249
mp 122 792 8250
intro 8251
gen 8252
mp 235 792 8253
intro 8254
dne 8255
intro 8256
intro 8257
gen 8258
gen 8259
mp 240 8200 8260
intro 8261
+ 2837 1
= 8263 69
imp 8264 89
all 8265
imp 8266 89
= 25 2837
imp 8268 89
all 8269
imp 8270 89
= 118 2824
imp 8272 89
all 8273
imp 8274 89
+ 2824 1
= 8276 5
imp 8277 89
all 8278
imp 8279 89
imp 8280 126
imp 8275 8281
imp 113 8220
imp 7543 8283
all 8284
spec 130 5 792
spec 8285 2847 8286
spec 8282 59 8287
= 5 2847
spec 5850 2847 5851
= 1 2837
refl 2847
law 8292
subst 8291 2847 5 2985 8293
mp 8289 8290 8294
mp 8271 8288 8295
= 25 17
imp 8297 89
all 8298
imp 8299 89
= 8276 153
imp 8301 89
all 8302
imp 8303 89
imp 225 8304
imp 2757 8305
= 152 483
imp 8307 89
all 8308
imp 8309 89
imp 113 8310
imp 2761 8311
all 8312
= 4796 153
imp 8314 89
all 8315
imp 8316 89
imp 113 8317
imp 5266 8318
all 8319
all 8320
spec 162 5 792
spec 8321 5 8322
spec 8313 51 8323
spec 8306 1 8324
spec 102 5 792
mp 8300 8325 8326
mp 225 8327 792
mp 8267 8296 8328
intro 8329
gen 8330
gen 8331
mp 232 8262 8332
intro 8333
= 174 17
imp 8335 89
all 8336
imp 8337 89
spec 186 5 792
= 601 17
imp 8340 89
all 8341
imp 8342 89
imp 113 3209
imp 8343 8344
spec 3222 1 3223
spec 8345 5 8346
imp 623 3209
imp 126 8348
spec 215 5 792
spec 8349 1 8350
mp 113 8351 792
mp 192 8352 792
mp 191 8347 8353
mp 209 8354 792
mp 8338 8339 8355
intro 8356
dne 8357
intro 8358
intro 8359
gen 8360
gen 8361
mp 220 8334 8362
intro 8363
mp 197 8053 792
= 580 117
imp 8366 89
all 8367
imp 8368 89
spec 8367 1 792
+ 579 5
= 8371 1
= 1 138
refl 140
law 8374
subst 8373 140 17 792 8375
subst 361 17 140 8376 2940
= 8371 133
+ 51 4610
+ 117 198
+ 132 6
= 1 8381
= 8381 1
+ 117 221
+ 132 2142
= 8385 1
+ 51 118
+ 51 7051
= 8388 221
spec 1581 1 1582
refl 8387
law 8391
subst 8389 118 4610 8390 8392
+ 132 221
+ 51 133
= 8394 8395
+ 263 8
+ 5 1658
= 8397 8398
all 8399
spec 34 117 792
spec 8400 51 8401
spec 8396 1 8402
subst 8386 8387 8379 8393 8403
= 8381 133
refl 8380
law 8406
subst 8405 198 221 2334 8407
subst 8383 8384 8379 8404 8408
subst 8382 8380 8379 8409 8407
+ 51 117
+ 8411 1
+ 51 132
+ 8413 5
= 8414 1
+ 8413 1
= 8416 8395
+ 2142 1
+ 51 8
= 8418 8419
all 8420
spec 23 51 792
spec 8421 117 8422
spec 8417 1 8423
subst 8415 8387 8379 8393 8424
= 8371 13
= 579 1
spec 1581 51 1582
= 1 7569
= 7569 1
s 4743
+ 132 0
s 8432
= 8433 198
refl 8431
law 8435
subst 8434 4743 117 4745 8436
addS 117 0
law 8438
subst 8430 8431 323 8437 8439
refl 7557
law 8441
subst 8429 7557 323 8440 8442
subst 8427 7557 8411 8428 8443
refl 601
law 8445
subst 8426 323 8411 8444 8446
subst 8372 8412 8379 8425 8447
subst 8372 8379 8380 8410 8448
subst 8378 198 5 7731 8449
subst 8372 140 17 8377 8450
mp 8340 8370 8451
intro 8452
mp 8369 792 8453
intro 8454
gen 8455
mp 201 8365 8456
intro 8457
dne 8458
mp 8343 792 8459
intro 8460
= 117 118
= 1 4743
add0 17
law 8464
refl 7594
law 8466
subst 8463 7594 17 8465 8467
subst 8462 0 1 5945 8468
subst 5015 25 5 792 8469
mp 37 792 8470
intro 8471
dne 8472
mp 8343 792 8473
intro 8474
mp 197 8461 8475
intro 8476
dne 8477
mp 8343 792 8478
intro 8479
gen 8480
mp 112 792 8481
intro 8482
dne 8483
intro 8484
intro 8485
gen 8486
gen 8487
mp 216 8364 8488
intro 8489
imp 191 89
= 8 173
imp 8492 89
all 8493
imp 8494 89
imp 8491 8495
all 8496
imp 211 8497
all 8498
imp 107 89
imp 8500 303
all 8501
ind 211
mp 107 792 5877
intro 8504
dne 8505
intro 8506
gen 8507
mp 8502 8503 8508
= 25 323
imp 8510 89
all 8511
imp 8512 89
= 8 579
imp 8514 89
all 8515
imp 8516 89
spec 180 1 792
spec 179 17 8518
imp 8220 89
imp 8520 5288
spec 8521 1 792
imp 8220 5246
spec 180 17 792
spec 8523 1 8524
mp 126 8525 792
subst 3219 198 5 7731 8526
mp 8343 792 8527
intro 8528
mp 5840 8522 8529
mp 5844 8519 8530
subst 8517 198 5 7731 8531
mp 8513 792 8532
intro 8533
gen 8534
mp 201 8365 8535
intro 8536
dne 8537
mp 8495 792 8538
intro 8539
= 8 323
imp 8541 89
all 8542
imp 8543 89
spec 107 6 792
subst 8544 0 1 5945 8545
mp 8495 792 8546
intro 8547
mp 197 8540 8548
intro 8549
dne 8550
intro 8551
gen 8552
intro 8553
gen 8554
mp 8499 8509 8555
mp 212 8490 8556
intro 8557
= 198 0
imp 8559 89
= 6 198
imp 8561 89
all 8562
imp 8563 89
imp 8560 8564
imp 203 8565
all 8566
imp 5924 89
= 0 198
imp 8569 89
all 8570
imp 8571 89
imp 8568 8572
ind 203
mp 5924 792 3827
intro 8575
dne 8576
intro 8577
mp 8573 8574 8578
= 198 198
spec 8562 1 792
refl 198
law 8582
mp 8580 8581 8583
intro 8584
intro 8585
intro 8586
gen 8587
mp 8567 8579 8588
mp 204 8558 8589
intro 8590
mp 191 8347 792
spec 115 1 792
spec 114 5 8593
subst 386 5 1 792 7687
mp 2857 8594 8595
mp 209 8592 8596
mp 8338 8339 8597
intro 8598
intro 8599
gen 8600
gen 8601
mp 195 8591 8602
intro 8603
nz 1
law 8605
+ 5 198
= 8607 2320
+ 1 6
= 8609 2318
= 6 0
imp 8610 8611
+ 1 173
= 8613 13
= 173 5
imp 8614 8615
all 8616
spec 46 198 792
spec 8617 0 8618
spec 8612 5 8619
+ 17 6
= 8621 1
+ 173 5
= 8623 1
= 1 7594
refl 2320
law 8626
subst 8625 2320 5 6341 8627
subst 8624 5 2320 8628 792
+ 51 13
= 1 8623
+ 51 17
+ 8632 5
= 8633 1
+ 51 18
= 8635 221
refl 8419
law 8637
subst 8636 8 13 7162 8638
+ 8632 1
+ 51 25
= 8640 8641
spec 8421 5 8422
spec 8642 1 8643
subst 8634 8419 8630 8639 8644
= 8623 13
refl 7
law 8647
subst 8646 6 2142 7606 8648
subst 8624 8418 8630 8645 8649
subst 8631 7 8630 8650 8648
+ 5 221
+ 17 2142
= 8653 1
+ 17 221
= 8655 8641
spec 2168 51 2169
spec 8656 1 8657
subst 8654 8419 8630 8639 8658
= 8621 25
refl 8607
law 8661
subst 8660 198 221 2334 8662
subst 8622 8652 8630 8659 8663
subst 8622 8630 7 8651 8664
subst 8622 7 2320 8629 8665
mp 8608 8620 8666
mp 8559 8606 8667
mp 89 792 8668
intro 8669
gen 8670
mp 184 792 8671
intro 8672
dne 8673
intro 8674
gen 8675
mp 187 8604 8676
intro 8677
spec 5277 1 792
+ 323 5
= 8680 198
= 1 140
refl 25
law 8683
subst 8682 25 5 792 8684
subst 386 5 25 8685 7687
= 8680 1
+ 51 42
s 25
s 140
= 1 8690
= 8690 1
+ 42 51
+ 4289 51
= 8694 1
+ 1 8632
= 8652 8419
spec 34 1 792
spec 33 51 8698
spec 8697 17 8699
+ 1 7530
+ 5 7557
= 8702 8
spec 4611 51 4612
refl 8701
law 8705
subst 8703 7530 8632 8704 8706
+ 4289 1
= 8708 2166
spec 23 1 792
spec 22 17 8710
spec 8709 51 8711
subst 8695 8701 8696 8707 8712
subst 8695 8696 8688 8700 8713
s 42
= 1 8694
+ 42 0
s 8717
+ 4289 0
s 8719
= 8720 198
add0 42
law 8722
refl 8718
law 8724
subst 8721 8717 42 8723 8725
addS 42 0
law 8727
subst 8695 8718 8715 8726 8728
refl 8693
law 8730
subst 8716 8693 8715 8729 8731
= 8690 198
refl 8689
law 8734
subst 8733 25 42 6742 8735
subst 8692 8715 8693 8732 8736
subst 8692 8693 8688 8714 8737
subst 8691 8689 8688 8738 8735
+ 8411 5
= 8740 1
+ 51 140
= 8742 221
refl 8641
law 8744
subst 8743 25 42 6742 8745
= 8412 8387
spec 8421 17 8422
spec 8747 1 8748
subst 8741 8641 8688 8746 8749
= 8680 13
= 323 1
= 1 7557
= 7557 1
= 8431 198
refl 7595
law 8756
subst 8755 7594 17 8465 8757
addS 17 0
law 8759
subst 8754 7595 173 8758 8760
refl 7530
law 8762
subst 8753 7530 173 8761 8763
subst 8752 7530 8632 8704 8764
refl 174
law 8766
subst 8751 173 8632 8765 8767
subst 8687 8640 8688 8750 8768
subst 8687 8688 8689 8739 8769
subst 8681 25 5 8686 8770
mp 175 8679 8771
intro 8772
mp 5279 792 8773
intro 8774
gen 8775
mp 112 792 8776
intro 8777
dne 8778
intro 8779
gen 8780
gen 8781
mp 181 8678 8782
intro 8783
spec 135 1 792
+ 118 5
= 8786 18
= 7196 118
= 7051 117
imp 8788 8789
+ 263 17
+ 8791 1
= 8792 8
= 8791 5
imp 8793 8794
all 8795
spec 40 118 792
spec 8796 17 8797
spec 8790 5 8798
+ 7051 17
= 8800 1
+ 1 4289
+ 138 5
= 1 8803
= 8803 1
+ 4291 5
= 8806 1
+ 5 4610
spec 2168 1 2169
spec 32 117 8809
+ 17 7051
= 8811 25
refl 2166
law 8813
subst 8812 118 4610 8390 8814
+ 4291 1
+ 17 133
= 8816 8817
spec 2220 117 2221
spec 8818 1 8819
subst 8807 2166 8808 8815 8820
subst 8807 8808 8802 8810 8821
= 8803 13
refl 164
law 8824
subst 8823 140 4289 4361 8825
subst 8805 8708 8802 8822 8826
subst 8804 164 8802 8827 8825
+ 4610 5
+ 5 132
+ 8830 17
= 8831 1
+ 1 140
+ 5 138
= 8834 8
refl 8833
law 8836
subst 8835 140 4289 4361 8837
+ 8830 1
+ 5 133
= 8839 8840
spec 22 117 8710
spec 8841 5 8842
subst 8832 8833 8802 8838 8843
= 8800 42
refl 8786
law 8846
subst 8845 118 4610 8390 8847
subst 8801 8829 8802 8844 8848
subst 8801 8802 164 8828 8849
subst 8801 164 18 792 8850
mp 8787 8799 8851
mp 119 8785 8852
intro 8853
mp 137 792 8854
intro 8855
gen 8856
mp 167 792 8857
intro 8858
dne 8859
intro 8860
gen 8861
gen 8862
gen 8863
mp 172 8784 8864
intro 8865
+ 696 1
= 8867 151
imp 8868 89
all 8869
imp 8870 89
+ 1421 1
= 8872 696
imp 8873 89
all 8874
imp 8875 89
+ 1473 485
+ 696 8877
= 8878 151
spec 8874 8877 792
+ 762 64
+ 1421 8881
= 8882 1281
+ 689 17
= 1 8884
refl 7206
law 8886
subst 8885 7206 132 792 8887
subst 3404 132 7206 8888 5408
* 8884 5
+ 762 8890
+ 1421 8891
* 8884 1
= 8892 8893
= 1 7051
refl 118
law 8896
subst 8895 118 17 792 8897
subst 361 17 118 8898 2940
= 8892 1
+ 1473 1673
+ 1486 8901
+ 64 8902
* 7206 118
* 8884 7051
= 1 8905
= 8905 1
+ 5 263
* 8908 4610
+ 17 689
* 8910 8830
= 8911 1
+ 64 1473
+ 1486 1673
+ 8913 8914
+ 929 762
+ 1268 1752
+ 8916 8917
= 8918 1
+ 1473 8914
+ 64 8920
+ 762 8917
+ 929 8922
= 8923 2086
+ 762 1815
+ 762 1
+ 1268 8926
= 8925 8927
+ 1673 8
+ 5 1674
= 8929 8930
all 8931
spec 34 1473 792
spec 8932 1486 8933
spec 8928 1673 8934
refl 8921
law 8936
subst 8924 8920 8902 8935 8937
+ 8916 1
+ 929 8926
= 8939 8940
spec 2415 1473 2416
spec 8941 8914 8942
subst 8919 8921 8903 8938 8943
* 5 4610
* 263 4610
+ 8945 8946
* 17 8830
* 689 8830
+ 8948 8949
= 8950 1
+ 8913 8946
+ 8916 8949
= 8953 8939
= 8949 1
+ 452 696
+ 721 1421
= 8957 1
+ 1486 696
+ 1268 1421
= 8960 1815
refl 8959
law 8962
subst 8961 696 1673 4206 8963
+ 1 1421
= 8957 8965
refl 8956
law 8967
subst 8966 452 1486 1497 8968
subst 8958 8959 8914 8964 8969
* 689 8
+ 721 795
= 8971 8972
spec 7482 1 7483
spec 8973 117 8974
subst 8955 8956 8914 8970 8975
refl 8952
law 8977
subst 8954 8946 8914 8976 8978
+ 1 8949
= 8950 8980
= 8948 1
+ 59 1473
+ 69 762
+ 1 762
= 8984 8985
= 70 1471
spec 66 5 792
spec 8987 1 8988
refl 8983
law 8990
subst 8986 59 64 8989 8991
* 117 8
+ 153 367
= 8993 8994
all 8995
spec 74 5 792
spec 8996 1 8997
spec 72 117 8998
subst 8982 8983 8913 8992 8999
refl 8947
law 9001
subst 8981 8945 8913 9000 9002
subst 8951 8952 8915 8979 9003
* 8910 1
+ 70 795
= 9005 9006
* 140 1
+ 367 59
= 9008 9009
all 9010
spec 80 5 792
spec 9011 263 9012
spec 9007 4610 9013
subst 8912 8947 8915 9004 9014
subst 8912 8915 8903 8944 9015
* 8908 118
* 8910 7051
= 9018 9005
refl 9017
law 9020
subst 9019 118 4610 8390 9021
* 1 7051
= 8905 9023
spec 2103 5 2104
refl 8904
law 9026
subst 9024 7206 8908 9025 9027
subst 8907 9017 8909 9022 9028
subst 8907 8909 8903 9016 9029
subst 8906 8904 8903 9030 9027
+ 1486 1473
+ 64 9032
+ 1673 9033
+ 1268 762
+ 929 9035
+ 1752 9036
= 9037 1
+ 1673 9032
+ 64 9039
+ 1752 9035
+ 929 9041
= 9042 2086
= 9041 1
+ 1673 1473
+ 1486 9045
+ 1752 762
+ 1268 9047
= 9048 1815
+ 1752 1
+ 1 1752
= 9050 9051
spec 15 1673 792
spec 9052 1473 9053
refl 9046
law 9055
subst 9049 9045 8901 9054 9056
+ 1752 1815
+ 1268 9050
= 9058 9059
* 263 683
+ 9061 8
+ 9061 1
+ 5 9063
= 9062 9064
all 9065
spec 34 1673 792
spec 9066 1486 9067
spec 9060 1473 9068
subst 9044 9046 8902 9057 9069
refl 9040
law 9071
subst 9043 9039 8902 9070 9072
+ 1752 2086
+ 929 9050
= 9074 9075
spec 9066 64 9067
spec 9076 9032 9077
subst 9038 9040 8903 9073 9078
* 7206 1
+ 1473 9080
+ 1673 9081
+ 1752 8891
= 9083 9050
= 8891 1
+ 64 1486
+ 1473 9086
+ 929 1268
+ 762 9088
= 9089 1
+ 1473 1486
+ 64 9091
+ 762 1268
+ 929 9093
= 9094 2086
= 8926 8985
spec 15 1473 792
spec 9096 1486 9097
refl 9092
law 9099
subst 9095 9091 9032 9098 9100
+ 762 2086
= 9102 8940
spec 8932 64 8933
spec 9103 1486 9104
subst 9090 9092 9033 9101 9105
= 8891 8926
= 8890 1
* 8908 1
* 8910 5
= 9110 1
+ 59 452
+ 69 721
= 9113 1
+ 64 452
+ 929 721
= 9116 2086
refl 9115
law 9118
subst 9117 452 1486 1497 9119
= 9113 7451
refl 9112
law 9122
subst 9121 59 64 8989 9123
subst 9114 9115 9086 9120 9124
spec 9007 1 9013
subst 9111 9112 9086 9125 9126
= 8890 64
refl 9080
law 9129
subst 9128 7206 8908 9025 9130
subst 9108 9109 9086 9127 9131
refl 9081
law 9133
subst 9107 9080 9086 9132 9134
subst 9085 9087 9033 9106 9135
refl 9082
law 9137
subst 9084 9081 9033 9136 9138
+ 1 8891
= 8892 9140
+ 696 9081
refl 9142
law 9143
subst 9141 696 1673 4206 9144
subst 8900 9082 9034 9139 9145
subst 8900 9034 8903 9079 9146
subst 8900 8903 8904 9031 9147
subst 8894 118 17 8899 9148
subst 8883 7206 132 8889 9149
mp 8879 8880 9150
intro 9151
mp 8876 792 9152
intro 9153
gen 9154
mp 121 792 9155
intro 9156
dne 9157
mp 8871 792 9158
intro 9159
gen 9160
mp 136 792 9161
intro 9162
dne 9163
intro 9164
intro 9165
gen 9166
gen 9167
gen 9168
gen 9169
mp 163 8866 9170
intro 9171
+ 263 117
+ 9173 1
= 9174 138
imp 9175 89
all 9176
imp 9177 89
+ 689 132
+ 9179 1
= 9180 9173
imp 9181 89
all 9182
imp 9183 89
+ 9173 8
= 9185 138
spec 9182 8 792
+ 9179 18
= 9188 4610
+ 8884 1
= 9188 9190
= 9188 1
+ 117 263
+ 5 9193
+ 1 9194
+ 7206 118
+ 8884 7051
= 1 9197
= 9197 1
+ 8908 4610
+ 8910 8830
= 9201 1
+ 1 9193
+ 5 9203
spec 32 9193 8809
+ 263 4610
+ 5 9206
+ 689 8830
+ 17 9208
= 9209 25
= 9208 1
+ 1 9173
+ 5 9179
= 9213 8
spec 2103 117 2104
refl 9212
law 9216
subst 9214 9173 9193 9215 9217
spec 2116 1 2117
spec 6710 117 9219
subst 9211 9212 9203 9218 9220
refl 9207
law 9222
subst 9210 9206 9203 9221 9223
+ 8910 1
= 9225 2110
spec 2220 263 2221
spec 9226 4610 9227
subst 9202 9207 9204 9224 9228
subst 9202 9204 9195 9205 9229
+ 8908 118
+ 8910 7051
= 9232 9225
refl 9231
law 9234
subst 9233 118 4610 8390 9235
+ 1 7051
= 9197 9237
refl 9196
law 9239
subst 9238 7206 8908 9025 9240
subst 9199 9231 9200 9236 9241
subst 9199 9200 9195 9230 9242
subst 9198 9196 9195 9243 9240
+ 9193 13
+ 132 689
+ 9246 7128
= 9247 1
+ 1 8908
+ 117 9249
+ 5 8910
+ 132 9251
= 9252 1
+ 117 8908
+ 1 9254
+ 132 8910
+ 5 9256
= 9257 8
+ 132 25
= 9259 8817
spec 8400 5 8401
spec 9260 263 9261
refl 9255
law 9263
subst 9258 9254 9194 9262 9264
+ 132 8
= 9266 8840
spec 8400 1 8401
spec 9267 8908 9268
subst 9253 9255 9195 9265 9269
+ 263 13
+ 117 9271
+ 689 7128
+ 132 9273
= 9274 133
= 9273 1
+ 1 7206
+ 5 8884
= 9278 8
refl 9277
law 9280
subst 9279 7206 8908 9025 9281
spec 6710 5 9219
subst 9276 9277 9249 9282 9283
refl 9272
law 9285
subst 9275 9271 9249 9284 9286
+ 9246 1
+ 132 2101
= 9288 9289
= 7207 8397
all 9291
spec 23 117 792
spec 9292 263 9293
spec 9290 13 9294
subst 9248 9272 9250 9287 9295
subst 9248 9250 9195 9270 9296
+ 9193 8
+ 9246 18
= 9299 9288
refl 9298
law 9301
subst 9300 8 13 7162 9302
+ 1 18
= 9188 9304
refl 9185
law 9306
subst 9305 9173 9193 9215 9307
subst 9192 9298 9245 9303 9308
subst 9192 9245 9195 9297 9309
subst 9192 9195 9196 9244 9310
subst 9191 118 17 8899 9311
subst 9189 7206 132 8889 9312
mp 9186 9187 9313
intro 9314
mp 9184 792 9315
intro 9316
gen 9317
mp 121 792 9318
intro 9319
dne 9320
mp 9178 792 9321
intro 9322
gen 9323
mp 136 792 9324
intro 9325
dne 9326
intro 9327
intro 9328
gen 9329
gen 9330
gen 9331
gen 9332
mp 150 9172 9333
intro 9334
= 9266 17
spec 5264 8 792
+ 263 18
= 9338 1
= 9338 13
= 1 8791
refl 7051
law 9342
subst 9341 7051 117 792 9343
refl 117
law 9345
subst 3383 117 7051 9344 9346
+ 1 8830
+ 8791 5
= 1 9349
= 9349 1
+ 17 263
+ 9352 5
= 9353 1
+ 5 1580
spec 32 132 8809
+ 17 7206
= 9357 25
spec 1660 1 1661
refl 8840
law 9360
subst 9358 133 1580 9359 9361
+ 9352 1
+ 17 1658
= 9363 9364
spec 2220 132 2221
spec 9365 1 9366
subst 9354 8840 9355 9362 9367
subst 9354 9355 9348 9356 9368
= 9349 13
spec 1660 5 1661
refl 7196
law 9372
subst 9370 7051 8830 9371 9373
subst 9351 8839 9348 9369 9374
subst 9350 7196 9348 9375 9373
+ 132 13
+ 263 7128
= 9378 1
+ 5 8791
= 9380 8
refl 9237
law 9382
subst 9381 7051 8830 9371 9383
spec 6711 1 6712
spec 8399 5 9385
subst 9379 9237 9348 9384 9386
= 9338 1658
refl 9266
law 9389
subst 9388 8 13 7162 9390
subst 9339 9377 9348 9387 9391
subst 9339 9348 7196 9376 9392
subst 9340 7051 117 9347 9393
subst 9339 118 17 8899 9394
mp 9336 9337 9395
intro 9396
mp 5266 792 9397
intro 9398
gen 9399
mp 121 792 9400
intro 9401
dne 9402
mp 7543 792 9403
intro 9404
gen 9405
mp 121 792 9406
intro 9407
dne 9408
intro 9409
intro 9410
gen 9411
gen 9412
gen 9413
mp 131 9335 9414
intro 9415
= 2320 1
spec 111 0 792
= 7594 1
subst 9419 5 1 792 6341
mp 9417 9418 9420
intro 9421
intro 9422
gen 9423
gen 9424
mp 116 9416 9425
intro 9426
spec 105 1 792
mp 3 9428 4957
intro 9429
gen 9430
mp 108 9427 9431
intro 9432
= 2318 1
spec 100 0 792
mp 9434 9435 2324
intro 9436
gen 9437
mp 103 9433 9438
intro 9439
* 1 0
= 9441 0
spec 95 0 792
mul0 1
law 9444
mp 9442 9443 9445
intro 9446
gen 9447
mp 98 9440 9448
intro 9449
spec 90 51 792
spec 53 1 792
mp 53 9451 9452
intro 9453
gen 9454
mp 93 9450 9455
intro 9456
* 69 198
* 5 198
* 17 9459
= 9458 9460
imp 84 9461
all 9462
* 59 0
* 5 9441
= 9464 9465
ind 84
* 69 0
= 9468 1
= 2846 70
= 1 2849
refl 9441
law 9472
subst 9471 9441 0 9445 9473
refl 2849
law 9475
subst 9470 0 9441 9474 9476
= 1 2846
subst 9478 2849 0 2964 9476
subst 3818 2849 9465 9477 9479
mul0 59
law 9481
subst 9469 0 9465 9480 9482
mp 9466 9467 9483
* 548 6
= 9485 1
+ 82 69
* 548 5
+ 9488 548
= 9489 1
+ 83 69
* 117 69
+ 9492 548
= 9493 1
+ 59 5
* 17 9495
+ 69 17
* 117 9497
= 9498 367
* 17 6
= 1 9500
mulS 5 1
law 9502
refl 9459
law 9504
subst 9501 9459 9495 9503 9505
refl 9496
law 9507
subst 9499 9495 9459 9506 9508
= 1 9498
* 117 346
+ 9492 367
= 9511 9512
spec 1822 59 1823
spec 9513 5 9514
subst 9510 9496 9491 9515 9508
subst 9494 9496 9460 9509 9516
+ 1 548
= 9489 9518
refl 9487
law 9520
subst 9519 82 83 792 9521
subst 9490 9491 9460 9517 9522
mulS 69 1
law 9524
subst 9486 9487 9460 9523 9525
intro 9526
gen 9527
mp 9463 9484 9528
gen 9529
gen 9530
mp 87 9457 9531
intro 9532
* 7172 5
= 9534 1
* 1 18
* 5 7172
= 9537 1
+ 1471 64
+ 1473 929
= 9540 1
+ 70 64
+ 153 929
= 9543 4694
spec 66 1 792
spec 65 5 9545
refl 9542
law 9547
subst 9544 64 59 9546 9548
= 9540 2504
spec 65 17 9545
refl 9539
law 9552
subst 9550 1471 70 9551 9553
subst 9541 9542 77 9549 9554
* 5 118
+ 1473 59
= 9556 9557
spec 73 17 2239
spec 9558 5 9559
subst 9538 9539 77 9555 9560
* 7172 1
* 1 7172
= 9562 9563
spec 66 18 792
spec 9564 1 9565
subst 9535 9536 77 9561 9566
gen 9567
gen 9568
gen 9569
mp 81 9533 9570
intro 9571
* 17 8607
* 17 198
+ 69 9574
= 9573 9575
imp 72 9576
all 9577
* 5 2318
+ 59 2849
= 9579 9580
ind 72
* 17 2320
= 9583 1
= 69 1
+ 59 0
+ 69 0
= 9587 346
refl 9586
law 9589
subst 9588 0 2849 9479 9590
= 1 9587
add0 59
law 9593
subst 9592 9586 59 9594 9590
subst 9585 9586 9580 9591 9595
= 9583 70
refl 9579
law 9598
subst 9597 2318 1 2324 9599
subst 9584 59 9580 9596 9600
mp 9581 9582 9601
* 117 8621
= 9603 1
* 17 9
s 18
* 117 9606
= 9607 1
+ 68 17
* 117 18
+ 9610 117
= 9611 1
+ 71 17
+ 548 153
+ 9614 117
= 9615 1
+ 70 17
+ 69 9617
+ 153 117
+ 548 9619
= 9620 549
* 117 6
= 1 9622
mulS 17 1
law 9624
refl 9574
law 9626
subst 9623 9574 9617 9625 9627
refl 9618
law 9629
subst 9621 9617 9574 9628 9630
+ 9614 1
+ 548 4694
= 9632 9633
+ 5019 1
+ 606 8
= 9635 9636
all 9637
spec 23 69 792
spec 9638 70 9639
spec 9634 17 9640
subst 9616 9618 9575 9631 9641
= 9611 4610
refl 9609
law 9644
subst 9643 68 71 792 9645
subst 9612 9613 9575 9642 9646
mulS 17 8
law 9648
subst 9608 9609 9575 9647 9649
= 9603 367
addS 5 1
law 9652
refl 9573
law 9654
subst 9651 8607 9 9653 9655
subst 9604 9605 9575 9650 9656
intro 9657
gen 9658
mp 9578 9602 9659
gen 9660
gen 9661
mp 75 9572 9662
intro 9663
= 9459 2451
imp 65 9665
all 9666
= 9441 48
ind 65
= 2849 1
subst 8186 48 0 8185 8188
subst 9670 0 48 9671 9445
mp 9668 9669 9672
= 9500 1
= 9497 1
= 1 2055
spec 62 1 792
spec 61 5 9677
subst 9676 2451 2477 9678 2514
= 9497 42
refl 9495
law 9681
subst 9680 59 64 792 9682
subst 9675 2477 2451 9679 9683
subst 9674 9495 2451 9684 9503
intro 9685
gen 9686
mp 9667 9673 9687
gen 9688
mp 67 9664 9689
intro 9690
* 6 198
+ 9459 198
= 9692 9693
imp 61 9694
all 9695
+ 9441 0
= 7869 9697
ind 61
= 7873 1
+ 2849 0
= 1 9701
add0 9441
law 9703
refl 9697
law 9705
subst 9702 9697 9441 9704 9706
subst 3818 9441 9697 9707 9474
subst 9700 0 9697 9708 7877
mp 9698 9699 9709
* 173 6
= 9711 1
+ 5296 173
= 9713 1
+ 60 6
+ 69 5
+ 9716 173
= 9717 1
+ 60 5
s 9719
+ 9716 17
s 9721
= 9722 1
+ 9495 1
s 9724
+ 9497 5
s 9726
= 9727 1
+ 9495 198
+ 9497 6
= 9730 8609
refl 9729
law 9732
subst 9731 9495 9459 9506 9733
= 1 9730
addS 9495 1
law 9736
subst 9735 9729 9725 9737 9733
subst 9728 9729 9693 9734 9738
= 9722 198
+ 9716 1
+ 346 5
= 9741 9742
+ 4948 1
+ 549 5
= 9744 9745
all 9746
spec 29 59 792
spec 9747 1 9748
spec 9743 5 9749
refl 9720
law 9751
subst 9740 9719 9724 9750 9752
subst 9723 9725 9693 9739 9753
addS 60 5
law 9755
subst 9718 9720 9693 9754 9756
= 9713 8613
subst 9758 58 60 792 8004
subst 9714 9715 9693 9757 9759
mulS 6 1
law 9761
subst 9712 8002 9693 9760 9762
intro 9763
gen 9764
mp 9696 9710 9765
gen 9766
mp 63 9691 9767
intro 9768
* 51 198
= 9770 198
imp 56 9771
all 9772
* 51 0
= 9774 0
ind 56
mul0 51
law 9777
mp 9775 9776 9778
* 51 6
= 9780 1
+ 55 51
+ 2248 51
= 9783 1
+ 55 0
s 9785
+ 2248 0
s 9787
= 9788 1
s 55
s 2248
= 9791 198
refl 9790
law 9793
subst 9792 55 1 792 9794
= 9788 198
add0 55
law 9797
refl 9786
law 9799
subst 9796 9785 55 9798 9800
subst 9789 9790 198 9795 9801
addS 55 0
law 9803
subst 9784 9786 198 9802 9804
mulS 51 1
law 9806
subst 9781 9782 198 9805 9807
intro 9808
gen 9809
mp 9773 9779 9810
mp 57 9769 9811
intro 9812
= 2847 1
+ 9441 1
+ 2849 5
= 9816 1
= 9816 13
refl 9815
law 9819
subst 9818 9441 0 9445 9820
subst 9817 2 1 4957 9821
mulS 1 0
law 9823
subst 9814 9815 1 9822 9824
gen 9825
mp 54 9813 9826
intro 9827
* 0 198
= 9829 0
imp 49 9830
all 9831
* 0 0
= 9833 0
ind 49
mul0 0
law 9836
mp 9834 9835 9837
* 0 6
= 9839 1
+ 48 0
+ 4960 0
= 9842 1
add0 48
law 9844
subst 9843 48 0 792 9845
mulS 0 1
law 9847
subst 9840 9841 0 9846 9848
intro 9849
gen 9850
mp 9832 9838 9851
mp 50 9828 9852
intro 9853
= 118 25
= 117 17
imp 9855 9856
= 133 8
imp 9858 5034
all 9859
spec 40 17 792
spec 9860 5 9861
spec 9857 1 9862
= 140 1
= 4289 1
spec 14 5 2313
subst 9865 13 8 9866 792
subst 9864 42 8 9867 6742
mp 36 9863 9868
intro 9869
gen 9870
gen 9871
gen 9872
mp 47 9854 9873
intro 9874
+ 17 198
= 9876 8607
imp 9877 37
imp 38 9878
all 9879
= 2320 2318
imp 9881 109
ind 38
subst 9419 2318 1 2324 792
subst 622 2320 1 9884 8628
intro 9885
mp 9882 9883 9886
= 8689 9
inj 25 8
law 9889
+ 117 6
= 9891 1
subst 9892 8607 9 9653 792
= 1 9891
addS 17 1
law 9895
refl 9876
law 9897
subst 9894 9876 8689 9896 9898
subst 8692 9876 9 9893 9899
mp 9888 9890 9900
mp 36 792 9901
intro 9902
intro 9903
gen 9904
mp 9880 9887 9905
gen 9906
gen 9907
mp 41 9875 9908
intro 9909
+ 117 18
= 9911 1
+ 7172 5
= 9913 1
+ 7128 1
+ 7261 1
+ 17 118
= 9916 9917
spec 2220 17 2221
spec 9918 1 9919
= 9913 13
spec 4611 5 4612
refl 19
law 9923
subst 9921 18 7128 9922 9924
subst 9914 9915 31 9920 9925
= 1 9913
+ 7172 1
+ 117 25
= 9928 9929
= 7196 9266
all 9931
spec 23 17 792
spec 9932 5 9933
spec 9930 1 9934
subst 9927 19 20 9935 9924
subst 9912 19 31 9926 9936
gen 9937
gen 9938
gen 9939
mp 35 9910 9940
intro 9941
+ 17 13
+ 140 17
= 1 9944
spec 9932 1 9933
spec 2219 5 9946
refl 26
law 9948
subst 9945 26 9943 9947 9949
= 9911 118
refl 20
law 9952
subst 9951 8 13 7162 9953
subst 9912 9943 26 9950 9954
subst 9914 20 26 9955 9935
gen 9956
gen 9957
gen 9958
mp 30 9942 9959
intro 9960
+ 18 198
+ 17 8607
= 9962 9963
imp 21 9964
all 9965
+ 8 0
+ 5 2318
= 9967 9968
ind 21
+ 18 0
= 9971 1
= 18 25
= 1 2320
refl 2318
law 9975
subst 9974 2318 1 2324 9976
refl 8
law 9978
subst 9973 1 2318 9977 9979
add0 8
law 9981
subst 9972 8 9968 9980 9982
mp 9969 9970 9983
+ 7172 6
= 9985 1
s 19
s 9913
= 9988 1
s 20
s 9911
= 9991 1
+ 17 9
+ 117 9606
= 9994 118
= 1 8621
subst 9996 8607 9 9653 8662
refl 9993
law 9998
subst 9995 9 8607 9997 9999
= 1 9994
addS 17 8
law 10002
subst 10001 9993 9990 10003 9999
subst 9992 9993 9963 10000 10004
= 9988 198
refl 9987
law 10007
subst 10006 19 20 792 10008
subst 9989 9990 9963 10005 10009
addS 18 1
law 10011
subst 9986 9987 9963 10010 10012
intro 10013
gen 10014
mp 9966 9984 10015
gen 10016
gen 10017
mp 24 9961 10018
intro 10019
+ 198 5
= 8607 10021
imp 14 10022
all 10023
= 2318 2
ind 14
= 1 2953
refl 2
law 10028
subst 10027 2 1 4957 10029
subst 9417 1 2 10030 2324
mp 10025 10026 10031
= 9606 1
s 13
+ 6 17
= 1 10035
spec 11 1 792
spec 10 5 10037
refl 10021
law 10039
subst 10036 10021 10034 10038 10040
= 9606 198
refl 9
law 10043
subst 10042 8 13 792 10044
subst 10033 10034 10021 10041 10045
subst 8622 9 10021 10046 9653
intro 10047
gen 10048
mp 10024 10032 10049
gen 10050
mp 16 10020 10051
intro 10052
+ 6 198
s 8607
= 10054 10055
imp 10 10056
all 10057
+ 198 0
= 10059 2319
ind 10
+ 6 0
= 10062 1
subst 8561 1 2318 9977 8583
add0 198
law 10065
subst 10063 198 2319 10064 10066
mp 10060 10061 10067
+ 173 6
= 10069 1
s 7
s 8623
= 10072 1
s 9
s 9606
= 10075 198
refl 10074
law 10077
subst 10076 9 8607 9997 10078
= 10072 198
refl 10071
law 10081
subst 10080 7 9 792 10082
subst 10073 10074 10055 10079 10083
addS 6 1
law 10085
subst 10070 10071 10055 10084 10086
intro 10087
gen 10088
mp 10058 10068 10089
gen 10090
mp 12 10053 10091
intro 10092
+ 0 198
= 10094 198
imp 3 10095
all 10096
= 2957 0
ind 3
mp 10098 10099 2959
+ 0 6
= 10101 1
s 2
s 2953
= 10104 198
refl 10103
law 10106
subst 10105 2 1 792 10107
addS 0 1
law 10109
subst 10102 10103 198 10108 10110
intro 10111
gen 10112
mp 10097 10100 10113
mp 4 10093 10114"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 17
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 17 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 2 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n0 * n4) + (n1 * n5)) = (n3 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → ((∃ n4 : Nat, ((n2 * n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n0 * n4) + (n1 * n5)) = (n3 + (n1 * n6)))))))))))))) :=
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
