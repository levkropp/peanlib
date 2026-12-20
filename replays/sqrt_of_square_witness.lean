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
  peanis_table% "v n1
* 0 0
v n2
= 1 2
v n0
+ 1 4
v n3
= 5 6
bot
imp 7 8
all 9
imp 10 8
s 6
+ 12 4
s 0
* 14 14
= 13 15
imp 16 8
all 17
imp 18 8
imp 19 8
imp 11 20
imp 21 8
= 4 0
imp 22 23
imp 3 24
all 25
all 26
all 27"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
* 116 17
+ 122 1
* 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 17
+ 135 1
= 136 6
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 7 5
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 1 0
imp 150 83
s 1
= 5 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 8 17
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 5
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
imp 163 93
imp 97 176
all 177
all 178
= 7 17
imp 180 83
all 181
imp 182 83
imp 159 183
all 184
all 185
imp 171 83
imp 187 163
all 188
all 189
* 17 17
+ 191 1
= 192 101
imp 193 83
all 194
imp 195 83
* 5 5
+ 197 1
= 198 101
imp 199 83
all 200
imp 201 83
s 101
+ 203 1
* 6 6
= 204 205
imp 206 83
all 207
imp 208 83
imp 209 83
imp 202 210
imp 211 83
imp 212 97
imp 196 213
all 214
all 215
all 216
* 135 135
= 204 218
imp 219 83
all 220
imp 221 83
imp 222 83
imp 196 223
imp 224 83
imp 212 93
imp 225 226
all 227
all 228
all 229
s 197
+ 231 1
= 232 205
imp 233 83
all 234
imp 235 83
all 236
= 198 197
imp 238 83
all 239
imp 240 83
imp 236 83
imp 241 242
imp 243 83
all 244
= 198 191
imp 246 83
all 247
imp 248 83
s 191
+ 250 1
= 251 205
imp 252 83
all 253
imp 254 83
imp 255 83
imp 249 256
imp 257 83
= 1 5
imp 258 259
all 260
all 261
* 101 101
= 198 263
imp 264 83
all 265
imp 266 83
s 263
+ 268 1
= 269 205
imp 270 83
all 271
imp 272 83
imp 273 83
imp 267 274
imp 275 83
= 1 17
imp 276 277
hyp
spec 261 5 279
spec 278 1 280
= 192 5
imp 282 83
all 283
imp 284 83
= 7 218
imp 286 83
all 287
imp 288 83
imp 289 83
imp 285 290
imp 291 83
= 1 191
refl 197
law 294
subst 293 197 17 279 295
subst 292 17 197 296 279
mp 258 281 297
intro 298
intro 299
gen 300
gen 301
gen 302
intro 303
= 192 191
imp 305 83
all 306
imp 307 83
= 251 218
imp 309 83
all 310
imp 311 83
imp 312 83
imp 308 313
imp 314 83
= 192 263
imp 316 83
all 317
imp 318 83
= 269 218
imp 320 83
all 321
imp 322 83
imp 323 83
imp 319 324
imp 325 83
imp 276 93
imp 326 327
* 116 116
= 192 329
imp 330 83
all 331
imp 332 83
s 329
+ 334 1
= 335 218
imp 336 83
all 337
imp 338 83
imp 339 83
imp 333 340
imp 341 83
= 198 329
imp 343 83
all 344
imp 345 83
= 335 205
imp 347 83
all 348
imp 349 83
imp 350 83
imp 346 351
imp 352 83
imp 353 93
imp 342 354
all 355
spec 229 197 279
spec 356 1 357
spec 328 5 358
mp 258 359 279
spec 244 5 279
mp 315 360 361
intro 362
gen 363
gen 364
mp 262 304 365
intro 366
* 1 1
spec 86 368 279
mp 241 279 369
spec 236 1 279
mp 236 370 371
intro 372
gen 373
mp 245 367 374
intro 375
s 368
+ 1 1
+ 377 378
* 152 152
= 379 380
spec 234 378 279
+ 5 5
+ 231 383
= 384 1
+ 1 368
+ 1 386
+ 51 387
= 1 205
= 205 1
+ 51 1
* 391 391
+ 51 5
* 393 393
= 394 1
+ 391 386
+ 393 1
+ 51 8
= 397 398
all 399
spec 23 51 279
spec 400 1 401
spec 399 386 402
* 51 391
* 1 391
+ 404 405
* 51 393
* 5 393
+ 407 408
= 409 1
+ 391 405
+ 393 408
= 412 397
= 408 1
+ 52 368
* 5 51
+ 416 197
+ 1 197
= 417 418
spec 53 1 279
refl 415
law 421
subst 419 52 1 420 422
* 5 391
+ 416 59
= 424 425
spec 74 1 279
spec 73 51 427
spec 426 1 428
subst 414 415 386 423 429
refl 411
law 431
subst 413 405 386 430 432
+ 1 408
= 409 434
= 407 1
* 51 51
+ 437 55
* 51 5
+ 437 439
= 440 1
+ 51 55
+ 51 439
= 443 391
spec 56 1 279
refl 442
law 446
subst 444 55 1 445 447
+ 1 439
= 440 449
spec 56 51 279
refl 438
law 452
subst 450 437 51 451 453
subst 441 442 391 448 454
= 404 438
* 51 8
+ 439 55
= 457 458
all 459
spec 74 51 279
spec 460 51 461
spec 456 1 462
subst 436 438 391 455 463
refl 406
law 465
subst 435 404 391 464 466
subst 410 411 396 433 467
* 393 1
+ 55 59
= 469 470
all 471
spec 80 51 279
spec 472 1 473
spec 471 391 474
subst 395 406 396 468 475
subst 395 396 388 403 476
* 391 152
* 393 6
= 479 469
= 6 1
+ 1 51
spec 15 1 279
spec 14 51 483
+ 5 51
= 1 485
= 485 1
+ 1 0
s 488
+ 5 0
s 490
= 491 152
add0 1
law 493
refl 489
law 495
subst 492 488 1 494 496
addS 1 0
law 498
subst 487 489 152 497 499
refl 482
law 501
subst 486 482 152 500 502
subst 481 482 391 484 503
refl 478
law 505
subst 480 152 391 504 506
* 1 6
= 205 508
refl 380
law 510
subst 509 152 391 504 511
subst 390 478 392 507 512
subst 390 392 388 477 513
subst 389 380 388 514 511
+ 51 368
+ 516 378
+ 51 197
+ 518 383
= 519 1
+ 368 378
+ 51 521
+ 197 383
+ 51 523
= 524 391
= 523 1
+ 368 1
+ 1 527
+ 197 5
+ 5 529
= 530 8
= 198 418
spec 15 368 279
spec 532 1 533
refl 528
law 535
subst 531 527 386 534 536
+ 197 8
+ 5 198
= 538 539
+ 191 8
+ 5 192
= 541 542
all 543
spec 34 368 279
spec 544 1 545
spec 540 1 546
subst 526 528 387 537 547
refl 522
law 549
subst 525 521 387 548 550
+ 518 1
+ 51 198
= 552 553
spec 400 368 401
spec 554 378 555
subst 520 522 388 551 556
+ 1 383
= 384 558
= 231 1
+ 368 51
spec 532 51 533
+ 197 51
= 1 563
= 563 1
+ 368 0
s 566
+ 197 0
s 568
= 569 152
add0 368
law 571
refl 567
law 573
subst 570 566 368 572 574
addS 368 0
law 576
subst 565 567 377 575 577
refl 561
law 579
subst 564 561 377 578 580
subst 560 561 516 562 581
refl 379
law 583
subst 559 377 516 582 584
subst 385 517 388 557 585
subst 385 388 380 515 586
mp 381 382 587
intro 588
gen 589
mp 237 376 590
intro 591
= 8 101
imp 593 83
all 594
imp 595 83
= 17 1
imp 596 597
imp 110 598
spec 178 5 279
spec 599 1 600
+ 263 1
= 602 116
imp 603 83
all 604
imp 605 83
= 198 116
imp 607 83
all 608
imp 609 83
s 116
+ 611 1
= 612 205
imp 613 83
all 614
imp 615 83
imp 616 83
imp 610 617
imp 618 83
imp 619 110
imp 606 620
v n5
= 192 622
imp 623 83
all 624
imp 625 83
= 198 622
imp 627 83
all 628
imp 629 83
s 622
+ 631 1
= 632 205
imp 633 83
all 634
imp 635 83
imp 636 83
imp 630 637
imp 638 83
imp 639 97
imp 626 640
all 641
spec 216 17 279
spec 642 5 643
spec 621 1 644
mp 196 279 279
intro 646
intro 647
mp 224 279 648
intro 649
dne 650
mp 196 645 651
mp 212 652 279
mp 97 601 653
= 192 116
imp 655 83
all 656
imp 657 83
imp 619 97
imp 658 659
spec 642 1 643
spec 660 5 661
mp 202 279 279
intro 663
intro 664
mp 211 279 665
intro 666
dne 667
mp 202 662 668
mp 225 669 279
mp 163 654 670
intro 671
intro 672
gen 673
gen 674
gen 675
mp 230 592 676
intro 677
imp 183 83
spec 189 1 279
spec 188 5 680
= 204 101
imp 682 83
all 683
imp 684 83
spec 148 17 279
+ 205 1
= 687 101
imp 688 83
all 689
imp 690 83
= 612 218
imp 692 83
all 693
imp 694 83
+ 218 1
= 696 5
imp 697 83
all 698
imp 699 83
= 612 5
imp 701 83
all 702
imp 703 83
imp 700 704
imp 695 705
= 632 17
imp 707 83
all 708
imp 709 83
= 632 5
imp 711 83
all 712
imp 713 83
imp 97 714
imp 710 715
all 716
spec 114 135 279
spec 717 380 718
spec 706 17 719
mp 209 279 279
intro 721
intro 722
mp 211 279 723
intro 724
dne 725
mp 209 720 726
= 687 191
imp 728 83
all 729
imp 730 83
= 696 263
imp 732 83
all 733
imp 734 83
= 602 5
imp 736 83
all 737
imp 738 83
imp 739 700
imp 735 740
* 203 203
+ 742 1
= 743 17
imp 744 83
all 745
imp 746 83
= 743 5
imp 748 83
all 749
imp 750 83
imp 97 751
imp 747 752
all 753
spec 114 380 279
spec 754 197 755
spec 741 17 756
= 136 101
imp 758 83
all 759
imp 760 83
= 696 124
imp 762 83
all 763
imp 764 83
imp 171 765
imp 761 766
= 204 116
imp 768 83
all 769
imp 770 83
* 203 17
+ 772 1
* 116 5
= 773 774
imp 775 83
all 776
imp 777 83
imp 97 778
imp 771 779
all 780
= 612 101
imp 782 83
all 783
imp 784 83
* 611 17
+ 786 1
= 787 124
imp 788 83
all 789
imp 790 83
imp 97 791
imp 785 792
all 793
all 794
spec 133 152 279
spec 795 5 796
spec 781 152 797
spec 767 5 798
mp 183 799 279
mp 183 800 279
mp 731 757 801
mp 196 802 279
mp 691 727 803
mp 685 686 804
intro 805
mp 679 681 806
intro 807
intro 808
gen 809
gen 810
gen 811
mp 217 678 812
intro 813
imp 163 83
spec 185 1 279
spec 184 5 816
mp 815 817 279
mp 171 279 818
intro 819
dne 820
intro 821
gen 822
gen 823
mp 190 814 824
intro 825
imp 259 83
spec 174 1 279
spec 173 5 828
imp 110 83
imp 830 596
spec 165 5 279
spec 831 1 832
mp 159 833 279
mp 163 829 834
imp 597 110
spec 99 5 279
spec 836 1 837
refl 1
law 839
subst 259 1 5 279 840
mp 93 838 841
mp 97 279 842
intro 843
mp 827 835 844
intro 845
gen 846
gen 847
mp 186 826 848
intro 849
= 136 17
imp 851 83
all 852
imp 853 83
spec 148 5 279
= 204 17
imp 856 83
all 857
imp 858 83
= 204 5
imp 860 83
all 861
imp 862 83
imp 97 863
imp 859 864
= 612 17
imp 866 83
all 867
imp 868 83
imp 97 704
imp 869 870
all 871
spec 114 6 279
spec 872 1 873
spec 865 5 874
imp 597 83
imp 876 863
imp 110 877
spec 174 5 279
spec 878 1 879
mp 97 880 279
mp 167 881 279
mp 171 875 882
mp 163 883 279
mp 854 855 884
intro 885
dne 886
intro 887
intro 888
gen 889
gen 890
mp 179 850 891
intro 892
spec 157 1 279
mp 151 894 279
spec 783 1 279
+ 611 5
= 897 1
+ 101 5
= 1 101
+ 116 17
= 1 901
refl 899
law 903
subst 902 899 17 279 904
refl 17
law 906
subst 900 17 899 905 907
= 897 117
refl 5
law 910
subst 277 5 152 279 911
+ 1 101
+ 51 913
+ 101 152
+ 116 6
= 1 916
= 916 1
+ 101 391
+ 116 393
= 920 1
+ 51 102
+ 116 5
+ 51 923
= 924 391
+ 1 116
= 117 926
spec 15 101 279
spec 927 1 928
refl 922
law 930
subst 925 102 913 929 931
+ 116 391
+ 51 117
= 933 934
+ 622 8
+ 622 1
+ 5 937
= 936 938
all 939
spec 34 101 279
spec 940 51 941
spec 935 1 942
subst 921 922 914 932 943
= 916 117
refl 915
law 946
subst 945 152 391 504 947
subst 918 919 914 944 948
subst 917 915 914 949 947
+ 51 101
+ 951 1
+ 51 116
+ 953 5
= 954 1
+ 953 1
= 956 934
spec 400 101 401
spec 957 1 958
subst 955 922 914 932 959
= 897 13
= 611 1
+ 101 51
spec 927 51 928
+ 116 51
= 1 965
= 965 1
+ 101 0
s 968
+ 116 0
s 970
= 971 152
add0 101
law 973
refl 969
law 975
subst 972 968 101 974 976
addS 101 0
law 978
subst 967 969 203 977 979
refl 963
law 981
subst 966 963 203 980 982
subst 962 963 951 964 983
refl 204
law 985
subst 961 203 951 984 986
subst 898 952 914 960 987
subst 898 914 915 950 988
subst 909 152 5 912 989
subst 898 899 17 908 990
mp 856 896 991
intro 992
mp 785 279 993
intro 994
gen 995
mp 155 895 996
intro 997
dne 998
mp 859 279 999
intro 1000
= 101 1
= 101 102
subst 259 1 0 279 840
= 1 968
+ 17 0
add0 17
law 1007
refl 1006
law 1009
subst 1005 1006 17 1008 1010
subst 1003 0 1 1004 1011
subst 1002 25 5 279 1012
mp 37 279 1013
intro 1014
dne 1015
mp 859 279 1016
intro 1017
mp 151 1001 1018
intro 1019
dne 1020
mp 859 279 1021
intro 1022
gen 1023
mp 96 279 1024
intro 1025
dne 1026
intro 1027
intro 1028
gen 1029
gen 1030
mp 175 893 1031
intro 1032
= 8 135
imp 1034 83
all 1035
imp 1036 83
imp 187 1037
all 1038
imp 165 1039
all 1040
imp 91 83
= 8 0
imp 1043 83
all 1044
imp 1045 83
imp 1042 1046
all 1047
ind 165
spec 91 1 279
mp 91 279 1050
intro 1051
dne 1052
intro 1053
gen 1054
mp 1048 1049 1055
= 25 203
imp 1057 83
all 1058
imp 1059 83
= 8 611
imp 1061 83
all 1062
imp 1063 83
spec 142 1 279
spec 141 17 1065
= 117 5
imp 1067 83
all 1068
imp 1069 83
imp 1070 83
= 8 116
imp 1072 83
all 1073
imp 1074 83
imp 1071 1075
spec 1076 1 279
= 612 6
imp 1078 83
all 1079
imp 1080 83
imp 1070 1081
spec 142 17 279
spec 1082 1 1083
mp 110 1084 279
subst 704 152 5 912 1085
mp 859 279 1086
intro 1087
mp 830 1077 1088
mp 596 1066 1089
subst 1064 152 5 912 1090
mp 1060 279 1091
intro 1092
gen 1093
mp 155 895 1094
intro 1095
dne 1096
mp 1037 279 1097
intro 1098
= 8 203
imp 1100 83
all 1101
imp 1102 83
spec 91 6 279
subst 1103 0 1 1004 1104
mp 1037 279 1105
intro 1106
mp 151 1099 1107
intro 1108
dne 1109
intro 1110
gen 1111
intro 1112
gen 1113
mp 1041 1056 1114
mp 166 1033 1115
intro 1116
= 152 0
imp 1118 83
= 6 152
imp 1120 83
all 1121
imp 1122 83
imp 1119 1123
imp 157 1124
all 1125
= 0 0
imp 1127 83
= 0 152
imp 1129 83
all 1130
imp 1131 83
imp 1128 1132
ind 157
refl 0
law 1135
mp 1127 279 1136
intro 1137
dne 1138
intro 1139
mp 1133 1134 1140
= 152 152
spec 1121 1 279
refl 152
law 1144
mp 1142 1143 1145
intro 1146
intro 1147
intro 1148
gen 1149
mp 1126 1141 1150
mp 158 1117 1151
intro 1152
nz 1
law 1154
+ 5 152
= 1156 490
+ 1 6
= 1158 488
= 6 0
imp 1159 1160
+ 1 135
= 1162 13
= 135 5
imp 1163 1164
all 1165
spec 46 152 279
spec 1166 0 1167
spec 1161 5 1168
+ 17 6
= 1170 1
+ 135 5
= 1172 1
= 1 1006
add0 5
law 1175
refl 490
law 1177
subst 1174 490 5 1176 1178
subst 1173 5 490 1179 279
+ 51 13
= 1 1172
+ 51 17
+ 1183 5
= 1184 1
+ 51 18
= 1186 391
= 25 42
spec 15 5 279
spec 1188 1 1189
refl 398
law 1191
subst 1187 8 13 1190 1192
+ 1183 1
+ 51 25
= 1194 1195
spec 400 5 401
spec 1196 1 1197
subst 1185 398 1181 1193 1198
= 1172 13
= 135 1
spec 1188 51 1189
+ 17 51
= 1 1203
= 1203 1
s 1006
= 1206 152
refl 491
law 1208
subst 1207 490 5 1176 1209
addS 5 0
law 1211
subst 1205 491 6 1210 1212
refl 485
law 1214
subst 1204 485 6 1213 1215
subst 1201 485 393 1202 1216
refl 7
law 1218
subst 1200 6 393 1217 1219
subst 1173 397 1181 1199 1220
subst 1182 7 1181 1221 1219
+ 5 391
+ 17 393
= 1224 1
+ 17 391
= 1226 1195
+ 101 8
+ 5 102
= 1228 1229
all 1230
spec 34 5 279
spec 1231 51 1232
spec 1227 1 1233
subst 1225 398 1181 1193 1234
= 1170 25
refl 1156
law 1237
subst 1236 152 391 504 1238
subst 1171 1223 1181 1235 1239
subst 1171 1181 7 1222 1240
subst 1171 7 490 1180 1241
mp 1157 1169 1242
mp 1118 1155 1243
mp 83 279 1244
intro 1245
gen 1246
mp 146 279 1247
intro 1248
dne 1249
intro 1250
gen 1251
mp 149 1153 1252
intro 1253
= 204 135
imp 1255 83
all 1256
imp 1257 83
spec 1256 1 279
+ 203 5
= 1260 152
= 1 899
refl 25
law 1263
subst 1262 25 5 279 1264
subst 277 5 25 1265 911
= 1260 1
+ 51 42
s 25
s 899
= 1 1270
= 1270 1
+ 42 51
+ 5 101
+ 1274 51
= 1275 1
+ 1 1183
= 1223 398
spec 34 1 279
spec 33 51 1279
spec 1278 17 1280
+ 1 1203
+ 5 963
= 1283 8
= 102 913
spec 15 17 279
spec 1285 51 1286
refl 1282
law 1288
subst 1284 1203 1183 1287 1289
+ 1274 1
= 1291 1229
spec 23 1 279
spec 22 17 1293
spec 1292 51 1294
subst 1276 1282 1277 1290 1295
subst 1276 1277 1268 1281 1296
s 42
= 1 1275
+ 42 0
s 1300
+ 1274 0
s 1302
= 1303 152
add0 42
law 1305
refl 1301
law 1307
subst 1304 1300 42 1306 1308
addS 42 0
law 1310
subst 1276 1301 1298 1309 1311
refl 1273
law 1313
subst 1299 1273 1298 1312 1314
= 1270 152
spec 1285 1 1286
refl 1269
law 1318
subst 1316 25 42 1317 1319
subst 1272 1298 1273 1315 1320
subst 1272 1273 1268 1297 1321
subst 1271 1269 1268 1322 1319
+ 951 5
= 1324 1
+ 51 899
= 1326 391
refl 1195
law 1328
subst 1327 25 42 1317 1329
= 952 922
spec 400 17 401
spec 1331 1 1332
subst 1325 1195 1268 1330 1333
= 1260 13
= 203 1
= 1 963
= 963 1
= 969 152
refl 1206
law 1340
subst 1339 1006 17 1008 1341
addS 17 0
law 1343
subst 1338 1206 135 1342 1344
refl 1203
law 1346
subst 1337 1203 135 1345 1347
subst 1336 1203 1183 1287 1348
refl 136
law 1350
subst 1335 135 1183 1349 1351
subst 1267 1194 1268 1334 1352
subst 1267 1268 1269 1323 1353
subst 1261 25 5 1266 1354
mp 137 1259 1355
intro 1356
mp 1258 279 1357
intro 1358
gen 1359
mp 96 279 1360
intro 1361
dne 1362
intro 1363
gen 1364
gen 1365
mp 143 1254 1366
intro 1367
* 622 101
+ 1369 1
= 1370 122
imp 1371 83
all 1372
imp 1373 83
v n6
* 1375 116
+ 1376 1
= 1377 1369
imp 1378 83
all 1379
imp 1380 83
* 5 101
* 116 1
+ 1382 1383
+ 1369 1384
= 1385 122
spec 1379 1384 279
* 17 116
+ 1388 64
+ 1376 1389
* 1 101
= 1390 1391
+ 622 5
= 1 622
+ 1375 17
= 1 1395
refl 1393
law 1397
subst 1396 1393 116 279 1398
refl 116
law 1400
subst 1394 116 1393 1399 1401
* 1395 5
+ 1388 1403
+ 1376 1404
* 1395 1
= 1405 1406
= 1 923
refl 102
law 1409
subst 1408 102 17 279 1410
subst 900 17 102 1411 907
= 1405 1
* 1 622
* 101 622
+ 1382 1415
+ 1414 1416
+ 64 1417
* 1393 102
* 1395 923
= 1 1420
= 1420 1
+ 5 622
* 1423 913
+ 17 1375
+ 5 116
* 1425 1426
= 1427 1
+ 64 1382
+ 1414 1415
+ 1429 1430
* 5 17
+ 1432 1388
* 5 1375
* 116 1375
+ 1434 1435
+ 1433 1436
= 1437 1
+ 1382 1430
+ 64 1439
+ 1388 1436
+ 1432 1441
+ 1432 1
= 1442 1443
+ 1434 1
+ 1388 1445
+ 1388 1
+ 1434 1447
= 1446 1448
+ 1415 8
+ 1415 1
+ 5 1451
= 1450 1452
all 1453
spec 34 1382 279
spec 1454 1414 1455
spec 1449 1415 1456
refl 1440
law 1458
subst 1444 1439 1417 1457 1459
+ 1433 1
+ 1432 1447
= 1461 1462
* 17 101
+ 1464 5
+ 1465 1
+ 1464 8
= 1466 1467
all 1468
spec 23 64 279
spec 1469 1382 1470
spec 1463 1430 1471
subst 1438 1440 1418 1460 1472
* 5 913
* 622 913
+ 1474 1475
* 17 1426
* 1375 1426
+ 1477 1478
= 1479 1
+ 1429 1475
+ 1433 1478
= 1482 1461
= 1478 1
* 622 1
+ 1485 1369
* 1375 5
+ 1487 1376
= 1488 1
+ 1414 1369
+ 1434 1376
= 1491 1445
* 1375 1
* 1 1375
= 1493 1494
spec 66 622 279
spec 1495 101 1496
refl 1490
law 1498
subst 1492 1369 1415 1497 1499
+ 1 1376
= 1488 1501
spec 1495 1 1496
refl 1486
law 1504
subst 1502 1485 1414 1503 1505
subst 1489 1490 1430 1500 1506
* 1375 8
+ 1487 1493
= 1508 1509
v n7
* 1511 8
* 1511 5
* 1511 1
+ 1513 1514
= 1512 1515
all 1516
spec 74 622 279
spec 1517 1 1518
spec 1510 101 1519
subst 1484 1486 1430 1507 1520
refl 1481
law 1522
subst 1483 1475 1430 1521 1523
+ 1 1478
= 1479 1525
= 1477 1
+ 59 1382
+ 69 1388
+ 1 1388
= 1529 1530
* 1 17
= 70 1532
spec 66 5 279
spec 1533 1 1534
refl 1528
law 1536
subst 1531 59 64 1535 1537
* 101 8
* 101 1
+ 124 1540
= 1539 1541
all 1542
spec 74 5 279
spec 1543 1 1544
spec 72 101 1545
subst 1527 1528 1429 1538 1546
refl 1476
law 1548
subst 1526 1474 1429 1547 1549
subst 1480 1481 1431 1524 1550
* 1425 1
+ 70 1493
= 1552 1553
* 899 1
+ 1540 59
= 1555 1556
all 1557
spec 80 5 279
spec 1558 622 1559
spec 1554 913 1560
subst 1428 1476 1431 1551 1561
subst 1428 1431 1418 1473 1562
* 1423 102
* 1425 923
= 1565 1552
refl 1564
law 1567
subst 1566 102 913 929 1568
* 1 923
= 1420 1570
+ 1375 1
+ 1 1375
= 1572 1573
spec 15 622 279
spec 1574 5 1575
refl 1419
law 1577
subst 1571 1393 1423 1576 1578
subst 1422 1564 1424 1569 1579
subst 1422 1424 1418 1563 1580
subst 1421 1419 1418 1581 1578
+ 1414 1382
+ 64 1583
+ 1415 1584
+ 1434 1388
+ 1432 1586
+ 1435 1587
= 1588 1
+ 1415 1583
+ 64 1590
+ 1435 1586
+ 1432 1592
= 1593 1443
= 1592 1
+ 1415 1382
+ 1414 1596
+ 1435 1388
+ 1434 1598
= 1599 1445
+ 1435 1
+ 1 1435
= 1601 1602
spec 15 1415 279
spec 1603 1382 1604
refl 1597
law 1606
subst 1600 1596 1416 1605 1607
+ 1435 1445
+ 1434 1601
= 1609 1610
* 622 1511
+ 1612 8
+ 1612 1
+ 5 1614
= 1613 1615
all 1616
spec 34 1415 279
spec 1617 1414 1618
spec 1611 1382 1619
subst 1595 1597 1417 1608 1620
refl 1591
law 1622
subst 1594 1590 1417 1621 1623
+ 1435 1443
+ 1432 1601
= 1625 1626
spec 1617 64 1618
spec 1627 1583 1628
subst 1589 1591 1418 1624 1629
* 1393 1
+ 1382 1631
+ 1415 1632
+ 1435 1404
= 1634 1601
= 1404 1
+ 64 1414
+ 1382 1637
+ 1432 1434
+ 1388 1639
= 1640 1
+ 1382 1414
+ 64 1642
+ 1388 1434
+ 1432 1644
= 1645 1443
= 1447 1530
spec 15 1382 279
spec 1647 1414 1648
refl 1643
law 1650
subst 1646 1642 1583 1649 1651
+ 1388 1443
= 1653 1462
spec 1454 64 1455
spec 1654 1414 1655
subst 1641 1643 1584 1652 1656
= 1404 1447
= 1403 1
* 1423 1
* 1425 5
= 1661 1
+ 59 1485
+ 69 1487
= 1664 1
+ 64 1485
+ 1432 1487
= 1667 1443
refl 1666
law 1669
subst 1668 1485 1414 1503 1670
+ 1 1487
= 1664 1672
refl 1663
law 1674
subst 1673 59 64 1535 1675
subst 1665 1666 1637 1671 1676
spec 1554 1 1560
subst 1662 1663 1637 1677 1678
= 1403 64
refl 1631
law 1681
subst 1680 1393 1423 1576 1682
subst 1659 1660 1637 1679 1683
refl 1632
law 1685
subst 1658 1631 1637 1684 1686
subst 1636 1638 1584 1657 1687
refl 1633
law 1689
subst 1635 1632 1584 1688 1690
+ 1 1404
= 1405 1692
+ 1369 1632
refl 1694
law 1695
subst 1693 1369 1415 1497 1696
subst 1413 1633 1585 1691 1697
subst 1413 1585 1418 1630 1698
subst 1413 1418 1419 1582 1699
subst 1407 102 17 1412 1700
subst 1392 1393 116 1402 1701
mp 1386 1387 1702
intro 1703
mp 1381 279 1704
intro 1705
gen 1706
mp 105 279 1707
intro 1708
dne 1709
mp 1374 279 1710
intro 1711
gen 1712
mp 120 279 1713
intro 1714
dne 1715
intro 1716
intro 1717
gen 1718
gen 1719
gen 1720
gen 1721
mp 134 1368 1722
intro 1723
= 117 17
imp 1725 83
all 1726
imp 1727 83
= 937 101
imp 1729 83
all 1730
imp 1731 83
+ 116 8
= 1733 17
spec 1730 8 279
+ 622 18
= 1736 1
= 1736 13
= 1 116
+ 622 17
= 1 1740
refl 923
law 1742
subst 1741 923 101 279 1743
refl 101
law 1745
subst 1739 101 923 1744 1746
+ 1 1426
+ 923 1
+ 1740 5
= 1 1750
= 1750 1
+ 1426 1
+ 17 622
+ 1754 5
= 1755 1
+ 5 926
spec 1231 1 1232
spec 32 116 1758
+ 5 117
+ 17 1393
= 1761 25
+ 1 622
= 937 1763
spec 15 116 279
spec 1764 1 1765
refl 1760
law 1767
subst 1762 117 926 1766 1768
+ 1754 1
+ 17 937
= 1770 1771
+ 899 1
= 1773 1228
all 1774
spec 23 5 279
spec 1775 116 1776
spec 1772 1 1777
subst 1756 1760 1757 1769 1778
subst 1756 1757 1748 1759 1779
= 1750 13
spec 1764 5 1765
refl 1749
law 1783
subst 1781 923 1426 1782 1784
subst 1752 1753 1748 1780 1785
subst 1751 1749 1748 1786 1784
+ 116 13
+ 5 17
+ 622 1789
= 1790 1
+ 1 923
+ 5 1740
= 1793 8
refl 1792
law 1795
subst 1794 923 1426 1782 1796
+ 1375 8
+ 5 1572
= 1798 1799
all 1800
spec 34 116 279
spec 1801 1 1802
spec 939 5 1803
subst 1791 1792 1748 1797 1804
= 1736 937
refl 1733
law 1807
subst 1806 8 13 1190 1808
subst 1737 1788 1748 1805 1809
subst 1737 1748 1749 1787 1810
subst 1738 923 101 1747 1811
subst 1737 102 17 1412 1812
mp 1734 1735 1813
intro 1814
mp 1732 279 1815
intro 1816
gen 1817
mp 105 279 1818
intro 1819
dne 1820
mp 1728 279 1821
intro 1822
gen 1823
mp 105 279 1824
intro 1825
dne 1826
intro 1827
intro 1828
gen 1829
gen 1830
gen 1831
mp 115 1724 1832
intro 1833
= 490 1
spec 95 0 279
= 1006 1
subst 1837 5 1 279 1176
mp 1835 1836 1838
intro 1839
intro 1840
gen 1841
gen 1842
mp 100 1834 1843
intro 1844
spec 89 1 279
spec 3 1 279
mp 3 1846 1847
intro 1848
gen 1849
mp 92 1845 1850
intro 1851
= 488 1
spec 84 0 279
mp 1853 1854 494
intro 1855
gen 1856
mp 87 1852 1857
intro 1858
+ 101 17
* 1860 5
= 1861 1
* 1 18
* 5 1860
= 1864 1
+ 1532 64
+ 1382 1432
= 1867 1
+ 70 64
+ 124 1432
+ 124 1
= 1870 1871
spec 66 1 279
spec 65 5 1873
refl 1869
law 1875
subst 1872 64 59 1874 1876
+ 1 1432
= 1867 1878
spec 65 17 1873
refl 1866
law 1881
subst 1879 1532 70 1880 1882
subst 1868 1869 77 1877 1883
* 5 102
+ 1382 59
= 1885 1886
spec 73 17 427
spec 1887 5 1888
subst 1865 1866 77 1884 1889
* 1860 1
* 1 1860
= 1891 1892
spec 66 18 279
spec 1893 1 1894
subst 1862 1863 77 1890 1895
gen 1896
gen 1897
gen 1898
mp 81 1859 1899
intro 1900
* 17 1156
* 17 152
+ 69 1903
= 1902 1904
imp 72 1905
all 1906
* 5 488
* 5 0
+ 59 1909
= 1908 1910
ind 72
* 17 490
= 1913 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1917 1918
* 17 0
= 1 1920
mul0 5
law 1922
refl 1909
law 1924
subst 1921 1909 0 1923 1925
refl 1916
law 1927
subst 1919 0 1909 1926 1928
= 1 1917
add0 59
law 1931
subst 1930 1916 59 1932 1928
subst 1915 1916 1910 1929 1933
= 1913 70
refl 1908
law 1936
subst 1935 488 1 494 1937
subst 1914 59 1910 1934 1938
mp 1911 1912 1939
* 101 1170
= 1941 1
* 17 9
s 18
* 101 1944
= 1945 1
+ 68 17
* 101 18
+ 1948 101
= 1949 1
+ 71 17
* 101 17
+ 1952 124
+ 1953 101
= 1954 1
+ 70 17
+ 69 1956
+ 124 101
+ 1952 1958
+ 1952 1
= 1959 1960
* 101 6
= 1 1962
mulS 17 1
law 1964
refl 1903
law 1966
subst 1963 1903 1956 1965 1967
refl 1957
law 1969
subst 1961 1956 1903 1968 1970
+ 1953 1
+ 1952 1871
= 1972 1973
* 116 101
+ 1975 5
+ 1976 1
+ 1975 8
= 1977 1978
all 1979
spec 23 69 279
spec 1980 70 1981
spec 1974 17 1982
subst 1955 1957 1904 1971 1983
= 1949 913
refl 1947
law 1986
subst 1985 68 71 279 1987
subst 1950 1951 1904 1984 1988
mulS 17 8
law 1990
subst 1946 1947 1904 1989 1991
= 1941 1540
addS 5 1
law 1994
refl 1902
law 1996
subst 1993 1156 9 1995 1997
subst 1942 1943 1904 1992 1998
intro 1999
gen 2000
mp 1907 1940 2001
gen 2002
gen 2003
mp 75 1901 2004
intro 2005
* 5 152
* 152 5
= 2007 2008
imp 65 2009
all 2010
* 1 0
= 2012 48
ind 65
= 1909 1
* 0 5
= 1 2016
spec 49 1 279
refl 48
law 2019
subst 2017 48 0 2018 2020
mul0 1
law 2022
subst 2015 0 48 2021 2023
mp 2013 2014 2024
* 17 6
= 2026 1
+ 59 5
+ 69 17
= 2029 1
+ 64 5
* 6 17
= 1 2032
spec 62 1 279
spec 61 5 2034
refl 2008
law 2036
subst 2033 2008 2031 2035 2037
= 2029 42
refl 2028
law 2040
subst 2039 59 64 279 2041
subst 2030 2031 2008 2038 2042
mulS 5 1
law 2044
subst 2027 2028 2008 2043 2045
intro 2046
gen 2047
mp 2011 2025 2048
gen 2049
mp 67 2006 2050
intro 2051
* 6 152
+ 2007 152
= 2053 2054
imp 61 2055
all 2056
* 152 0
+ 2012 0
= 2058 2059
ind 61
* 6 0
= 2062 1
= 0 1
+ 1909 0
= 1 2065
add0 2012
law 2067
refl 2059
law 2069
subst 2066 2059 2012 2068 2070
= 1 1909
refl 2012
law 2073
subst 2072 2012 0 2023 2074
subst 2064 2012 2059 2071 2075
mul0 152
law 2077
subst 2063 0 2059 2076 2078
mp 2060 2061 2079
* 135 6
= 2081 1
+ 58 6
* 135 5
+ 2084 135
= 2085 1
+ 60 6
+ 69 5
+ 2088 135
= 2089 1
+ 60 5
s 2091
+ 2088 17
s 2093
= 2094 1
+ 2028 1
s 2096
+ 2029 5
s 2098
= 2099 1
+ 2028 152
+ 2029 6
= 2102 1158
= 1 2026
refl 2007
law 2105
subst 2104 2007 2028 2045 2106
refl 2101
law 2108
subst 2103 2028 2007 2107 2109
= 1 2102
addS 2028 1
law 2112
subst 2111 2101 2097 2113 2109
subst 2100 2101 2054 2110 2114
= 2094 152
+ 2088 1
+ 1918 5
= 2117 2118
+ 1952 5
+ 2120 1
+ 1960 5
= 2121 2122
all 2123
spec 29 59 279
spec 2124 1 2125
spec 2119 5 2126
refl 2092
law 2128
subst 2116 2091 2096 2127 2129
subst 2095 2097 2054 2115 2130
addS 60 5
law 2132
subst 2090 2092 2054 2131 2133
= 2085 1162
refl 2083
law 2136
subst 2135 58 60 279 2137
subst 2086 2087 2054 2134 2138
mulS 6 1
law 2140
subst 2082 2083 2054 2139 2141
intro 2142
gen 2143
mp 2057 2080 2144
gen 2145
mp 63 2052 2146
intro 2147
* 51 152
= 2149 152
imp 56 2150
all 2151
* 51 0
= 2153 0
ind 56
mul0 51
law 2156
mp 2154 2155 2157
* 51 6
= 2159 1
+ 55 51
+ 439 51
= 2162 1
+ 55 0
s 2164
+ 439 0
s 2166
= 2167 1
s 55
s 439
= 2170 152
refl 2169
law 2172
subst 2171 55 1 279 2173
= 2167 152
add0 55
law 2176
refl 2165
law 2178
subst 2175 2164 55 2177 2179
subst 2168 2169 152 2174 2180
addS 55 0
law 2182
subst 2163 2165 152 2181 2183
mulS 51 1
law 2185
subst 2160 2161 152 2184 2186
intro 2187
gen 2188
mp 2152 2158 2189
mp 57 2148 2190
intro 2191
= 416 1
+ 2012 1
+ 1909 5
= 2195 1
= 2195 13
refl 2194
law 2198
subst 2197 2012 0 2023 2199
subst 2196 2 1 1847 2200
mulS 1 0
law 2202
subst 2193 2194 1 2201 2203
gen 2204
mp 54 2192 2205
intro 2206
* 0 152
= 2208 0
imp 49 2209
all 2210
* 0 0
= 2212 0
ind 49
mul0 0
law 2215
mp 2213 2214 2216
* 0 6
= 2218 1
+ 48 0
+ 2016 0
= 2221 1
add0 48
law 2223
subst 2222 48 0 279 2224
mulS 0 1
law 2226
subst 2219 2220 0 2225 2227
intro 2228
gen 2229
mp 2211 2217 2230
mp 50 2207 2231
intro 2232
= 102 25
= 101 17
imp 2234 2235
= 117 8
= 116 5
imp 2237 2238
all 2239
spec 40 17 279
spec 2240 5 2241
spec 2236 1 2242
= 899 1
= 1274 1
spec 14 5 483
subst 2245 13 8 2246 279
subst 2244 42 8 2247 1317
mp 36 2243 2248
intro 2249
gen 2250
gen 2251
gen 2252
mp 47 2233 2253
intro 2254
+ 17 152
= 2256 1156
imp 2257 37
imp 38 2258
all 2259
= 490 488
imp 2261 93
ind 38
subst 1837 488 1 494 279
subst 597 490 1 2264 1179
intro 2265
mp 2262 2263 2266
= 1269 9
inj 25 8
law 2269
+ 101 6
= 2271 1
subst 2272 1156 9 1995 279
= 1 2271
addS 17 1
law 2275
refl 2256
law 2277
subst 2274 2256 1269 2276 2278
subst 1272 2256 9 2273 2279
mp 2268 2270 2280
mp 36 279 2281
intro 2282
intro 2283
gen 2284
mp 2260 2267 2285
gen 2286
gen 2287
mp 41 2255 2288
intro 2289
+ 101 18
= 2291 1
+ 1860 5
= 2293 1
+ 1789 1
+ 17 101
+ 2296 1
+ 17 102
= 2297 2298
spec 1775 17 1776
spec 2299 1 2300
= 2293 13
spec 1285 5 1286
refl 19
law 2304
subst 2302 18 1789 2303 2305
subst 2294 2295 31 2301 2306
= 1 2293
+ 1860 1
+ 101 25
= 2309 2310
= 1749 1733
all 2312
spec 23 17 279
spec 2313 5 2314
spec 2311 1 2315
subst 2308 19 20 2316 2305
subst 2292 19 31 2307 2317
gen 2318
gen 2319
gen 2320
mp 35 2290 2321
intro 2322
+ 17 13
+ 899 17
= 1 2325
spec 2313 1 2314
spec 1774 5 2327
refl 26
law 2329
subst 2326 26 2324 2328 2330
= 2291 102
refl 20
law 2333
subst 2332 8 13 1190 2334
subst 2292 2324 26 2331 2335
subst 2294 20 26 2336 2316
gen 2337
gen 2338
gen 2339
mp 30 2323 2340
intro 2341
+ 18 152
+ 17 1156
= 2343 2344
imp 21 2345
all 2346
+ 8 0
+ 5 488
= 2348 2349
ind 21
+ 18 0
= 2352 1
= 18 25
= 1 490
refl 488
law 2356
subst 2355 488 1 494 2357
refl 8
law 2359
subst 2354 1 488 2358 2360
add0 8
law 2362
subst 2353 8 2349 2361 2363
mp 2350 2351 2364
+ 1860 6
= 2366 1
s 19
s 2293
= 2369 1
s 20
s 2291
= 2372 1
+ 17 9
+ 101 1944
= 2375 102
= 1 1170
subst 2377 1156 9 1995 1238
refl 2374
law 2379
subst 2376 9 1156 2378 2380
= 1 2375
addS 17 8
law 2383
subst 2382 2374 2371 2384 2380
subst 2373 2374 2344 2381 2385
= 2369 152
refl 2368
law 2388
subst 2387 19 20 279 2389
subst 2370 2371 2344 2386 2390
addS 18 1
law 2392
subst 2367 2368 2344 2391 2393
intro 2394
gen 2395
mp 2347 2365 2396
gen 2397
gen 2398
mp 24 2342 2399
intro 2400
+ 152 5
= 1156 2402
imp 14 2403
all 2404
= 488 2
ind 14
+ 0 5
= 1 2408
refl 2
law 2410
subst 2409 2 1 1847 2411
subst 1835 1 2 2412 494
mp 2406 2407 2413
= 1944 1
s 13
+ 6 17
= 1 2417
spec 11 1 279
spec 10 5 2419
refl 2402
law 2421
subst 2418 2402 2416 2420 2422
= 1944 152
refl 9
law 2425
subst 2424 8 13 279 2426
subst 2415 2416 2402 2423 2427
subst 1171 9 2402 2428 1995
intro 2429
gen 2430
mp 2405 2414 2431
gen 2432
mp 16 2401 2433
intro 2434
+ 6 152
s 1156
= 2436 2437
imp 10 2438
all 2439
+ 152 0
= 2441 489
ind 10
+ 6 0
= 2444 1
subst 1120 1 488 2358 1145
add0 152
law 2447
subst 2445 152 489 2446 2448
mp 2442 2443 2449
+ 135 6
= 2451 1
s 7
s 1172
= 2454 1
s 9
s 1944
= 2457 152
refl 2456
law 2459
subst 2458 9 1156 2378 2460
= 2454 152
refl 2453
law 2463
subst 2462 7 9 279 2464
subst 2455 2456 2437 2461 2465
addS 6 1
law 2467
subst 2452 2453 2437 2466 2468
intro 2469
gen 2470
mp 2440 2450 2471
gen 2472
mp 12 2435 2473
intro 2474
+ 0 152
= 2476 152
imp 3 2477
all 2478
+ 0 0
= 2480 0
ind 3
add0 0
law 2483
mp 2481 2482 2484
+ 0 6
= 2486 1
s 2
s 2408
= 2489 152
refl 2488
law 2491
subst 2490 2 1 279 2492
addS 0 1
law 2494
subst 2487 2488 152 2493 2495
intro 2496
gen 2497
mp 2479 2485 2498
mp 4 2475 2499"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n1) = n0) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 * n1) = n0) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (n2 = n1)))))) :=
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
