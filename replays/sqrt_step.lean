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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
v n3
s 21
= 3 22
imp 23 6
all 24
imp 25 6
s 22
+ 27 2
= 28 13
imp 29 6
all 30
imp 31 6
imp 32 6
imp 26 33
imp 34 6
imp 35 6
all 36
imp 37 6
imp 20 38
all 39
all 40"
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
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
s 17
+ 121 1
= 122 6
imp 123 83
all 124
imp 125 83
imp 102 126
all 127
all 128
= 7 5
imp 130 83
all 131
imp 132 83
imp 133 83
all 134
= 1 0
imp 136 83
s 1
= 5 138
imp 139 83
all 140
imp 141 83
imp 137 142
all 143
imp 102 83
= 8 17
imp 146 83
all 147
imp 148 83
imp 145 149
all 150
all 151
imp 98 83
= 122 5
imp 154 83
all 155
imp 156 83
imp 153 157
imp 102 158
all 159
all 160
imp 149 98
imp 102 162
all 163
all 164
= 7 17
imp 166 83
all 167
imp 168 83
imp 145 169
all 170
all 171
imp 157 83
imp 173 149
all 174
all 175
* 5 5
s 177
+ 178 1
* 6 6
= 179 180
imp 181 83
all 182
imp 183 83
all 184
+ 177 1
= 186 177
imp 187 83
all 188
imp 189 83
imp 184 83
imp 190 191
imp 192 83
all 193
s 121
+ 195 1
= 196 180
imp 197 83
all 198
imp 199 83
imp 200 83
s 106
= 186 202
imp 203 83
all 204
imp 205 83
s 202
+ 207 1
= 208 180
imp 209 83
all 210
imp 211 83
imp 212 83
imp 206 213
imp 214 83
imp 215 83
all 216
imp 217 83
hyp
+ 180 1
= 220 121
imp 221 83
all 222
imp 223 83
s 6
* 225 225
= 196 226
imp 227 83
all 228
imp 229 83
imp 230 83
imp 224 231
imp 232 83
spec 216 138 219
* 121 121
+ 235 1
= 236 5
imp 237 83
all 238
imp 239 83
* 195 195
= 7 241
imp 242 83
all 243
imp 244 83
imp 245 83
imp 240 246
imp 247 83
* 138 138
= 122 180
imp 250 83
all 251
imp 252 83
= 8 235
imp 254 83
all 255
imp 256 83
= 180 1
imp 257 258
imp 240 259
spec 164 249 219
spec 260 6 261
= 208 5
imp 263 83
all 264
imp 265 83
imp 266 83
= 8 202
imp 268 83
all 269
imp 270 83
imp 267 271
spec 175 6 219
spec 272 249 273
mp 201 274 219
mp 224 262 275
= 186 17
imp 277 83
all 278
imp 279 83
imp 253 83
imp 280 281
mp 253 219 219
intro 283
intro 284
mp 282 219 285
intro 286
dne 287
mp 253 276 288
spec 193 138 219
subst 248 249 6 289 290
mp 233 234 291
intro 292
mp 218 219 293
intro 294
= 186 121
imp 296 83
all 297
imp 298 83
imp 299 201
imp 300 83
spec 216 1 219
= 25 121
imp 303 83
all 304
imp 305 83
* 17 17
+ 307 1
= 308 106
imp 309 83
all 310
imp 311 83
= 308 5
imp 313 83
all 314
imp 315 83
imp 115 316
imp 312 317
* 106 106
+ 319 1
= 320 17
imp 321 83
all 322
imp 323 83
= 320 5
imp 325 83
all 326
imp 327 83
imp 102 328
imp 324 329
all 330
* 1 1
spec 119 332 219
spec 331 5 333
spec 318 6 334
mp 280 219 219
intro 336
intro 337
mp 282 219 338
intro 339
dne 340
mp 280 335 341
spec 96 5 219
mp 306 342 343
mp 299 219 344
mp 200 345 219
intro 346
mp 301 302 347
intro 348
mp 218 219 349
intro 350
mp 201 295 351
intro 352
dne 353
intro 354
gen 355
gen 356
intro 357
spec 86 332 219
mp 190 219 359
spec 184 1 219
mp 184 360 361
intro 362
gen 363
mp 194 358 364
intro 365
s 332
+ 1 1
+ 367 368
= 369 249
spec 182 368 219
+ 5 5
+ 178 372
= 373 1
+ 1 332
+ 1 375
+ 51 376
= 1 180
+ 51 1
* 379 379
+ 51 5
* 381 381
= 382 1
+ 379 375
+ 381 1
+ 51 8
= 385 386
all 387
spec 23 51 219
spec 388 1 389
spec 387 375 390
* 51 379
* 1 379
+ 392 393
* 51 381
* 5 381
+ 395 396
= 397 1
+ 379 393
+ 381 396
= 400 385
= 396 1
+ 52 332
* 5 51
+ 404 177
+ 1 177
= 405 406
spec 53 1 219
refl 403
law 409
subst 407 52 1 408 410
* 5 379
+ 404 59
= 412 413
spec 74 1 219
spec 73 51 415
spec 414 1 416
subst 402 403 375 411 417
refl 399
law 419
subst 401 393 375 418 420
+ 1 396
= 397 422
= 395 1
* 51 51
+ 425 55
* 51 5
+ 425 427
= 428 1
+ 51 55
+ 51 427
= 431 379
spec 56 1 219
refl 430
law 434
subst 432 55 1 433 435
+ 1 427
= 428 437
spec 56 51 219
refl 426
law 440
subst 438 425 51 439 441
subst 429 430 379 436 442
= 392 426
* 51 8
+ 427 55
= 445 446
all 447
spec 74 51 219
spec 448 51 449
spec 444 1 450
subst 424 426 379 443 451
refl 394
law 453
subst 423 392 379 452 454
subst 398 399 384 421 455
* 381 1
+ 55 59
= 457 458
all 459
spec 80 51 219
spec 460 1 461
spec 459 379 462
subst 383 394 384 456 463
subst 383 384 377 391 464
* 379 138
* 381 6
= 467 457
= 6 1
+ 1 51
spec 15 1 219
spec 14 51 471
+ 5 51
= 1 473
= 473 1
+ 1 0
s 476
+ 5 0
s 478
= 479 138
add0 1
law 481
refl 477
law 483
subst 480 476 1 482 484
addS 1 0
law 486
subst 475 477 138 485 487
refl 470
law 489
subst 474 470 138 488 490
subst 469 470 379 472 491
refl 466
law 493
subst 468 138 379 492 494
* 1 6
= 180 496
refl 249
law 498
subst 497 138 379 492 499
subst 258 466 380 495 500
subst 258 380 377 465 501
subst 378 249 377 502 499
+ 51 332
+ 504 368
+ 51 177
+ 506 372
= 507 1
+ 332 368
+ 51 509
+ 177 372
+ 51 511
= 512 379
= 511 1
+ 332 1
+ 1 515
+ 177 5
+ 5 517
= 518 8
= 186 406
spec 15 332 219
spec 520 1 521
refl 516
law 523
subst 519 515 375 522 524
+ 177 8
+ 5 186
= 526 527
+ 307 8
+ 5 308
= 529 530
all 531
spec 34 332 219
spec 532 1 533
spec 528 1 534
subst 514 516 376 525 535
refl 510
law 537
subst 513 509 376 536 538
+ 506 1
+ 51 186
= 540 541
spec 388 332 389
spec 542 368 543
subst 508 510 377 539 544
+ 1 372
= 373 546
= 178 1
+ 332 51
spec 520 51 521
+ 177 51
= 1 551
= 551 1
+ 332 0
s 554
+ 177 0
s 556
= 557 138
add0 332
law 559
refl 555
law 561
subst 558 554 332 560 562
addS 332 0
law 564
subst 553 555 367 563 565
refl 549
law 567
subst 552 549 367 566 568
subst 548 549 504 550 569
refl 369
law 571
subst 547 367 504 570 572
subst 374 505 377 545 573
subst 374 377 249 503 574
mp 370 371 575
intro 576
gen 577
mp 185 366 578
intro 579
imp 149 83
spec 171 1 219
spec 170 5 582
mp 581 583 219
mp 157 219 584
intro 585
dne 586
intro 587
gen 588
gen 589
mp 176 580 590
intro 591
= 1 5
imp 593 83
spec 160 1 219
spec 159 5 595
imp 115 83
= 8 106
imp 598 83
all 599
imp 600 83
imp 597 601
spec 151 5 219
spec 602 1 603
mp 145 604 219
mp 149 596 605
= 17 1
imp 607 115
spec 104 5 219
spec 608 1 609
refl 1
law 611
subst 593 1 5 219 612
mp 98 610 613
mp 102 219 614
intro 615
mp 594 606 616
intro 617
gen 618
gen 619
mp 172 592 620
intro 621
= 122 17
imp 623 83
all 624
imp 625 83
spec 134 5 219
+ 202 1
= 628 17
imp 629 83
all 630
imp 631 83
= 628 5
imp 633 83
all 634
imp 635 83
imp 102 636
imp 632 637
v n4
s 639
+ 640 1
= 641 17
imp 642 83
all 643
imp 644 83
= 641 5
imp 646 83
all 647
imp 648 83
imp 102 649
imp 645 650
all 651
spec 119 6 219
spec 652 1 653
spec 638 5 654
imp 607 83
imp 656 636
imp 115 657
spec 160 5 219
spec 658 1 659
mp 102 660 219
mp 153 661 219
mp 157 655 662
mp 149 663 219
mp 626 627 664
intro 665
dne 666
intro 667
intro 668
gen 669
gen 670
mp 165 622 671
intro 672
spec 143 1 219
mp 137 674 219
= 641 106
imp 676 83
all 677
imp 678 83
spec 677 1 219
+ 640 5
= 681 1
+ 106 5
= 1 106
+ 639 17
= 1 685
refl 683
law 687
subst 686 683 17 219 688
refl 17
law 690
subst 684 17 683 689 691
+ 639 1
= 681 693
= 1 17
refl 5
law 696
subst 695 5 138 219 697
+ 1 106
+ 51 699
+ 106 138
+ 639 6
= 1 702
= 702 1
+ 106 379
+ 639 381
= 706 1
+ 51 107
+ 639 5
+ 51 709
= 710 379
+ 1 639
= 693 712
spec 15 106 219
spec 713 1 714
refl 708
law 716
subst 711 107 699 715 717
+ 639 379
+ 51 693
= 719 720
v n5
+ 722 8
+ 722 1
+ 5 724
= 723 725
all 726
spec 34 106 219
spec 727 51 728
spec 721 1 729
subst 707 708 700 718 730
= 702 693
refl 701
law 733
subst 732 138 379 492 734
subst 704 705 700 731 735
subst 703 701 700 736 734
+ 51 106
+ 738 1
+ 51 639
+ 740 5
= 741 1
+ 740 1
= 743 720
spec 388 106 389
spec 744 1 745
subst 742 708 700 718 746
= 681 13
= 640 1
+ 106 51
spec 713 51 714
+ 639 51
= 1 752
= 752 1
+ 106 0
s 755
+ 639 0
s 757
= 758 138
add0 106
law 760
refl 756
law 762
subst 759 755 106 761 763
addS 106 0
law 765
subst 754 756 202 764 766
refl 750
law 768
subst 753 750 202 767 769
subst 749 750 738 751 770
refl 628
law 772
subst 748 202 738 771 773
subst 682 739 700 747 774
subst 682 700 701 737 775
subst 694 138 5 698 776
subst 682 683 17 692 777
mp 629 680 778
intro 779
mp 679 219 780
intro 781
gen 782
mp 141 675 783
intro 784
dne 785
mp 632 219 786
intro 787
= 106 1
= 106 107
subst 593 1 0 219 612
= 1 755
+ 17 0
add0 17
law 794
refl 793
law 796
subst 792 793 17 795 797
subst 790 0 1 791 798
subst 789 25 5 219 799
mp 37 219 800
intro 801
dne 802
mp 632 219 803
intro 804
mp 137 788 805
intro 806
dne 807
mp 632 219 808
intro 809
gen 810
mp 101 219 811
intro 812
dne 813
intro 814
intro 815
gen 816
gen 817
mp 161 673 818
intro 819
= 8 121
imp 821 83
all 822
imp 823 83
imp 173 824
all 825
imp 151 826
all 827
imp 91 83
= 8 0
imp 830 83
all 831
imp 832 83
imp 829 833
all 834
ind 151
spec 91 1 219
mp 91 219 837
intro 838
dne 839
intro 840
gen 841
mp 835 836 842
= 25 202
imp 844 83
all 845
imp 846 83
= 8 640
imp 848 83
all 849
imp 850 83
spec 128 1 219
spec 127 17 852
= 693 5
imp 854 83
all 855
imp 856 83
imp 857 83
= 8 639
imp 859 83
all 860
imp 861 83
imp 858 862
spec 863 1 219
= 641 6
imp 865 83
all 866
imp 867 83
imp 857 868
spec 128 17 219
spec 869 1 870
mp 115 871 219
subst 649 138 5 698 872
mp 632 219 873
intro 874
mp 597 864 875
mp 601 853 876
subst 851 138 5 698 877
mp 847 219 878
intro 879
gen 880
mp 141 675 881
intro 882
dne 883
mp 824 219 884
intro 885
spec 91 6 219
subst 271 0 1 791 887
mp 824 219 888
intro 889
mp 137 886 890
intro 891
dne 892
intro 893
gen 894
intro 895
gen 896
mp 828 843 897
mp 152 820 898
intro 899
= 138 0
imp 901 83
= 6 138
imp 903 83
all 904
imp 905 83
imp 902 906
imp 143 907
all 908
= 0 0
imp 910 83
= 0 138
imp 912 83
all 913
imp 914 83
imp 911 915
ind 143
refl 0
law 918
mp 910 219 919
intro 920
dne 921
intro 922
mp 916 917 923
= 138 138
spec 904 1 219
refl 138
law 927
mp 925 926 928
intro 929
intro 930
intro 931
gen 932
mp 909 924 933
mp 144 900 934
intro 935
nz 1
law 937
+ 5 138
= 939 478
+ 1 6
= 941 476
= 6 0
imp 942 943
+ 1 121
= 945 13
= 121 5
imp 946 947
all 948
spec 46 138 219
spec 949 0 950
spec 944 5 951
+ 17 6
= 953 1
+ 121 5
= 955 1
= 1 793
add0 5
law 958
refl 478
law 960
subst 957 478 5 959 961
subst 956 5 478 962 219
+ 51 13
= 1 955
+ 51 17
+ 966 5
= 967 1
+ 51 18
= 969 379
= 25 42
spec 15 5 219
spec 971 1 972
refl 386
law 974
subst 970 8 13 973 975
+ 966 1
+ 51 25
= 977 978
spec 388 5 389
spec 979 1 980
subst 968 386 964 976 981
= 955 13
= 121 1
spec 971 51 972
+ 17 51
= 1 986
= 986 1
s 793
= 989 138
refl 479
law 991
subst 990 478 5 959 992
addS 5 0
law 994
subst 988 479 6 993 995
refl 473
law 997
subst 987 473 6 996 998
subst 984 473 381 985 999
refl 7
law 1001
subst 983 6 381 1000 1002
subst 956 385 964 982 1003
subst 965 7 964 1004 1002
+ 5 379
+ 17 381
= 1007 1
+ 17 379
= 1009 978
+ 106 8
+ 5 107
= 1011 1012
all 1013
spec 34 5 219
spec 1014 51 1015
spec 1010 1 1016
subst 1008 386 964 976 1017
= 953 25
refl 939
law 1020
subst 1019 138 379 492 1021
subst 954 1006 964 1018 1022
subst 954 964 7 1005 1023
subst 954 7 478 963 1024
mp 940 952 1025
mp 901 938 1026
mp 83 219 1027
intro 1028
gen 1029
mp 132 219 1030
intro 1031
dne 1032
intro 1033
gen 1034
mp 135 936 1035
intro 1036
= 628 121
imp 1038 83
all 1039
imp 1040 83
spec 1039 1 219
+ 202 5
= 1043 138
= 1 683
refl 25
law 1046
subst 1045 25 5 219 1047
subst 695 5 25 1048 697
= 1043 1
+ 51 42
s 25
s 683
= 1 1053
= 1053 1
+ 42 51
+ 5 106
+ 1057 51
= 1058 1
+ 1 966
= 1006 386
spec 34 1 219
spec 33 51 1062
spec 1061 17 1063
+ 1 986
+ 5 750
= 1066 8
= 107 699
spec 15 17 219
spec 1068 51 1069
refl 1065
law 1071
subst 1067 986 966 1070 1072
+ 1057 1
= 1074 1012
spec 23 1 219
spec 22 17 1076
spec 1075 51 1077
subst 1059 1065 1060 1073 1078
subst 1059 1060 1051 1064 1079
s 42
= 1 1058
+ 42 0
s 1083
+ 1057 0
s 1085
= 1086 138
add0 42
law 1088
refl 1084
law 1090
subst 1087 1083 42 1089 1091
addS 42 0
law 1093
subst 1059 1084 1081 1092 1094
refl 1056
law 1096
subst 1082 1056 1081 1095 1097
= 1053 138
spec 1068 1 1069
refl 1052
law 1101
subst 1099 25 42 1100 1102
subst 1055 1081 1056 1098 1103
subst 1055 1056 1051 1080 1104
subst 1054 1052 1051 1105 1102
+ 738 5
= 1107 1
+ 51 683
= 1109 379
refl 978
law 1111
subst 1110 25 42 1100 1112
= 739 708
spec 388 17 389
spec 1114 1 1115
subst 1108 978 1051 1113 1116
= 1043 13
= 202 1
= 1 750
= 750 1
= 756 138
refl 989
law 1123
subst 1122 793 17 795 1124
addS 17 0
law 1126
subst 1121 989 121 1125 1127
refl 986
law 1129
subst 1120 986 121 1128 1130
subst 1119 986 966 1070 1131
refl 122
law 1133
subst 1118 121 966 1132 1134
subst 1050 977 1051 1117 1135
subst 1050 1051 1052 1106 1136
subst 1044 25 5 1049 1137
mp 123 1042 1138
intro 1139
mp 1041 219 1140
intro 1141
gen 1142
mp 101 219 1143
intro 1144
dne 1145
intro 1146
gen 1147
gen 1148
mp 129 1037 1149
intro 1150
= 693 17
imp 1152 83
all 1153
imp 1154 83
= 724 106
imp 1156 83
all 1157
imp 1158 83
+ 639 8
= 1160 17
spec 1157 8 219
+ 722 18
= 1163 1
= 1 709
refl 107
law 1166
subst 1165 107 17 219 1167
subst 684 17 107 1168 691
= 1163 13
= 1 639
+ 722 17
= 1 1172
refl 709
law 1174
subst 1173 709 106 219 1175
refl 106
law 1177
subst 1171 106 709 1176 1178
+ 5 639
+ 1 1180
+ 709 1
+ 1172 5
= 1 1183
= 1183 1
+ 1180 1
+ 17 722
+ 1187 5
= 1188 1
+ 5 712
spec 1014 1 1015
spec 32 639 1191
+ 5 693
+ 722 5
+ 17 1194
= 1195 25
+ 1 722
= 724 1197
spec 15 639 219
spec 1198 1 1199
refl 1193
law 1201
subst 1196 693 712 1200 1202
+ 1187 1
+ 17 724
= 1204 1205
+ 683 1
= 1207 1011
all 1208
spec 23 5 219
spec 1209 639 1210
spec 1206 1 1211
subst 1189 1193 1190 1203 1212
subst 1189 1190 1181 1192 1213
= 1183 13
spec 1198 5 1199
refl 1182
law 1217
subst 1215 709 1180 1216 1218
subst 1185 1186 1181 1214 1219
subst 1184 1182 1181 1220 1218
+ 639 13
+ 5 17
+ 722 1223
= 1224 1
+ 1 709
+ 5 1172
= 1227 8
refl 1226
law 1229
subst 1228 709 1180 1216 1230
v n6
+ 1232 8
+ 1232 1
+ 5 1234
= 1233 1235
all 1236
spec 34 639 219
spec 1237 1 1238
spec 726 5 1239
subst 1225 1226 1181 1231 1240
= 1163 724
refl 1160
law 1243
subst 1242 8 13 973 1244
subst 1164 1222 1181 1241 1245
subst 1164 1181 1182 1221 1246
subst 1170 709 106 1179 1247
subst 1164 107 17 1169 1248
mp 1161 1162 1249
intro 1250
mp 1159 219 1251
intro 1252
gen 1253
mp 110 219 1254
intro 1255
dne 1256
mp 1155 219 1257
intro 1258
gen 1259
mp 110 219 1260
intro 1261
dne 1262
intro 1263
intro 1264
gen 1265
gen 1266
gen 1267
mp 120 1151 1268
intro 1269
= 478 1
spec 100 0 219
= 793 1
subst 1273 5 1 219 959
mp 1271 1272 1274
intro 1275
intro 1276
gen 1277
gen 1278
mp 105 1270 1279
intro 1280
= 470 138
spec 94 51 219
= 1 6
subst 1284 138 379 492 928
subst 475 379 138 1285 472
mp 1282 1283 1286
intro 1287
gen 1288
mp 97 1281 1289
intro 1290
spec 89 1 219
spec 3 1 219
mp 3 1292 1293
intro 1294
gen 1295
mp 92 1291 1296
intro 1297
= 476 1
spec 84 0 219
mp 1299 1300 482
intro 1301
gen 1302
mp 87 1298 1303
intro 1304
+ 106 17
* 1306 5
= 1307 1
* 1 18
* 5 1306
= 1310 1
* 1 17
+ 1312 64
* 5 106
* 5 17
+ 1314 1315
= 1316 1
+ 70 64
* 106 5
+ 1319 1315
+ 1319 1
= 1320 1321
spec 66 1 219
spec 65 5 1323
refl 1318
law 1325
subst 1322 64 59 1324 1326
+ 1 1315
= 1316 1328
spec 65 17 1323
refl 1313
law 1331
subst 1329 1312 70 1330 1332
subst 1317 1318 77 1327 1333
* 5 107
+ 1314 59
= 1335 1336
spec 73 17 415
spec 1337 5 1338
subst 1311 1313 77 1334 1339
* 1306 1
* 1 1306
= 1341 1342
spec 66 18 219
spec 1343 1 1344
subst 1308 1309 77 1340 1345
gen 1346
gen 1347
gen 1348
mp 81 1305 1349
intro 1350
* 17 939
* 17 138
+ 69 1353
= 1352 1354
imp 72 1355
all 1356
* 5 476
* 5 0
+ 59 1359
= 1358 1360
ind 72
* 17 478
= 1363 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1367 1368
* 17 0
= 1 1370
mul0 5
law 1372
refl 1359
law 1374
subst 1371 1359 0 1373 1375
refl 1366
law 1377
subst 1369 0 1359 1376 1378
= 1 1367
add0 59
law 1381
subst 1380 1366 59 1382 1378
subst 1365 1366 1360 1379 1383
= 1363 70
refl 1358
law 1386
subst 1385 476 1 482 1387
subst 1364 59 1360 1384 1388
mp 1361 1362 1389
* 106 953
= 1391 1
* 17 9
s 18
* 106 1394
= 1395 1
+ 68 17
* 106 18
+ 1398 106
= 1399 1
+ 71 17
* 106 17
+ 1402 1319
+ 1403 106
= 1404 1
+ 70 17
+ 69 1406
+ 1319 106
+ 1402 1408
+ 1402 1
= 1409 1410
* 106 6
= 1 1412
mulS 17 1
law 1414
refl 1353
law 1416
subst 1413 1353 1406 1415 1417
refl 1407
law 1419
subst 1411 1406 1353 1418 1420
+ 1403 1
+ 1402 1321
= 1422 1423
* 639 106
+ 1425 5
+ 1426 1
+ 1425 8
= 1427 1428
all 1429
spec 23 69 219
spec 1430 70 1431
spec 1424 17 1432
subst 1405 1407 1354 1421 1433
= 1399 699
refl 1397
law 1436
subst 1435 68 71 219 1437
subst 1400 1401 1354 1434 1438
mulS 17 8
law 1440
subst 1396 1397 1354 1439 1441
* 106 1
= 1391 1443
addS 5 1
law 1445
refl 1352
law 1447
subst 1444 939 9 1446 1448
subst 1392 1393 1354 1442 1449
intro 1450
gen 1451
mp 1357 1390 1452
gen 1453
gen 1454
mp 75 1351 1455
intro 1456
* 5 138
* 138 5
= 1458 1459
imp 65 1460
all 1461
* 1 0
= 1463 48
ind 65
= 1359 1
* 0 5
= 1 1467
spec 49 1 219
refl 48
law 1470
subst 1468 48 0 1469 1471
mul0 1
law 1473
subst 1466 0 48 1472 1474
mp 1464 1465 1475
* 17 6
= 1477 1
+ 59 5
+ 69 17
= 1480 1
+ 64 5
* 6 17
= 1 1483
spec 62 1 219
spec 61 5 1485
refl 1459
law 1487
subst 1484 1459 1482 1486 1488
= 1480 42
refl 1479
law 1491
subst 1490 59 64 219 1492
subst 1481 1482 1459 1489 1493
mulS 5 1
law 1495
subst 1478 1479 1459 1494 1496
intro 1497
gen 1498
mp 1462 1476 1499
gen 1500
mp 67 1457 1501
intro 1502
* 6 138
+ 1458 138
= 1504 1505
imp 61 1506
all 1507
* 138 0
+ 1463 0
= 1509 1510
ind 61
* 6 0
= 1513 1
= 0 1
+ 1359 0
= 1 1516
add0 1463
law 1518
refl 1510
law 1520
subst 1517 1510 1463 1519 1521
= 1 1359
refl 1463
law 1524
subst 1523 1463 0 1474 1525
subst 1515 1463 1510 1522 1526
mul0 138
law 1528
subst 1514 0 1510 1527 1529
mp 1511 1512 1530
* 121 6
= 1532 1
+ 58 6
* 121 5
+ 1535 121
= 1536 1
+ 60 6
+ 69 5
+ 1539 121
= 1540 1
+ 60 5
s 1542
+ 1539 17
s 1544
= 1545 1
+ 1479 1
s 1547
+ 1480 5
s 1549
= 1550 1
+ 1479 138
+ 1480 6
= 1553 941
= 1 1477
refl 1458
law 1556
subst 1555 1458 1479 1496 1557
refl 1552
law 1559
subst 1554 1479 1458 1558 1560
= 1 1553
addS 1479 1
law 1563
subst 1562 1552 1548 1564 1560
subst 1551 1552 1505 1561 1565
= 1545 138
+ 1539 1
+ 1368 5
= 1568 1569
+ 1402 5
+ 1571 1
+ 1410 5
= 1572 1573
all 1574
spec 29 59 219
spec 1575 1 1576
spec 1570 5 1577
refl 1543
law 1579
subst 1567 1542 1547 1578 1580
subst 1546 1548 1505 1566 1581
addS 60 5
law 1583
subst 1541 1543 1505 1582 1584
= 1536 945
refl 1534
law 1587
subst 1586 58 60 219 1588
subst 1537 1538 1505 1585 1589
mulS 6 1
law 1591
subst 1533 1534 1505 1590 1592
intro 1593
gen 1594
mp 1508 1531 1595
gen 1596
mp 63 1503 1597
intro 1598
* 51 138
= 1600 138
imp 56 1601
all 1602
* 51 0
= 1604 0
ind 56
mul0 51
law 1607
mp 1605 1606 1608
* 51 6
= 1610 1
+ 55 51
+ 427 51
= 1613 1
+ 55 0
s 1615
+ 427 0
s 1617
= 1618 1
s 55
s 427
= 1621 138
refl 1620
law 1623
subst 1622 55 1 219 1624
= 1618 138
add0 55
law 1627
refl 1616
law 1629
subst 1626 1615 55 1628 1630
subst 1619 1620 138 1625 1631
addS 55 0
law 1633
subst 1614 1616 138 1632 1634
mulS 51 1
law 1636
subst 1611 1612 138 1635 1637
intro 1638
gen 1639
mp 1603 1609 1640
mp 57 1599 1641
intro 1642
= 404 1
+ 1463 1
+ 1359 5
= 1646 1
= 1646 13
refl 1645
law 1649
subst 1648 1463 0 1474 1650
subst 1647 2 1 1293 1651
mulS 1 0
law 1653
subst 1644 1645 1 1652 1654
gen 1655
mp 54 1643 1656
intro 1657
* 0 138
= 1659 0
imp 49 1660
all 1661
* 0 0
= 1663 0
ind 49
mul0 0
law 1666
mp 1664 1665 1667
* 0 6
= 1669 1
+ 48 0
+ 1467 0
= 1672 1
add0 48
law 1674
subst 1673 48 0 219 1675
mulS 0 1
law 1677
subst 1670 1671 0 1676 1678
intro 1679
gen 1680
mp 1662 1668 1681
mp 50 1658 1682
intro 1683
= 107 25
= 106 17
imp 1685 1686
= 693 8
= 639 5
imp 1688 1689
all 1690
spec 40 17 219
spec 1691 5 1692
spec 1687 1 1693
= 683 1
= 1057 1
spec 14 5 471
subst 1696 13 8 1697 219
subst 1695 42 8 1698 1100
mp 36 1694 1699
intro 1700
gen 1701
gen 1702
gen 1703
mp 47 1684 1704
intro 1705
+ 17 138
= 1707 939
imp 1708 37
imp 38 1709
all 1710
= 478 476
imp 1712 98
ind 38
subst 1273 476 1 482 219
subst 607 478 1 1715 962
intro 1716
mp 1713 1714 1717
= 1052 9
inj 25 8
law 1720
+ 106 6
= 1722 1
subst 1723 939 9 1446 219
= 1 1722
addS 17 1
law 1726
refl 1707
law 1728
subst 1725 1707 1052 1727 1729
subst 1055 1707 9 1724 1730
mp 1719 1721 1731
mp 36 219 1732
intro 1733
intro 1734
gen 1735
mp 1711 1718 1736
gen 1737
gen 1738
mp 41 1706 1739
intro 1740
+ 106 18
= 1742 1
+ 1306 5
= 1744 1
+ 1223 1
+ 17 106
+ 1747 1
+ 17 107
= 1748 1749
spec 1209 17 1210
spec 1750 1 1751
= 1744 13
spec 1068 5 1069
refl 19
law 1755
subst 1753 18 1223 1754 1756
subst 1745 1746 31 1752 1757
= 1 1744
+ 1306 1
+ 106 25
= 1760 1761
= 1182 1160
all 1763
spec 23 17 219
spec 1764 5 1765
spec 1762 1 1766
subst 1759 19 20 1767 1756
subst 1743 19 31 1758 1768
gen 1769
gen 1770
gen 1771
mp 35 1741 1772
intro 1773
+ 17 13
+ 683 17
= 1 1776
spec 1764 1 1765
spec 1208 5 1778
refl 26
law 1780
subst 1777 26 1775 1779 1781
= 1742 107
refl 20
law 1784
subst 1783 8 13 973 1785
subst 1743 1775 26 1782 1786
subst 1745 20 26 1787 1767
gen 1788
gen 1789
gen 1790
mp 30 1774 1791
intro 1792
+ 18 138
+ 17 939
= 1794 1795
imp 21 1796
all 1797
+ 8 0
+ 5 476
= 1799 1800
ind 21
+ 18 0
= 1803 1
= 18 25
= 1 478
refl 476
law 1807
subst 1806 476 1 482 1808
refl 8
law 1810
subst 1805 1 476 1809 1811
add0 8
law 1813
subst 1804 8 1800 1812 1814
mp 1801 1802 1815
+ 1306 6
= 1817 1
s 19
s 1744
= 1820 1
s 20
s 1742
= 1823 1
+ 17 9
+ 106 1394
= 1826 107
= 1 953
subst 1828 939 9 1446 1021
refl 1825
law 1830
subst 1827 9 939 1829 1831
= 1 1826
addS 17 8
law 1834
subst 1833 1825 1822 1835 1831
subst 1824 1825 1795 1832 1836
= 1820 138
refl 1819
law 1839
subst 1838 19 20 219 1840
subst 1821 1822 1795 1837 1841
addS 18 1
law 1843
subst 1818 1819 1795 1842 1844
intro 1845
gen 1846
mp 1798 1816 1847
gen 1848
gen 1849
mp 24 1793 1850
intro 1851
+ 138 5
= 939 1853
imp 14 1854
all 1855
= 476 2
ind 14
+ 0 5
= 1 1859
refl 2
law 1861
subst 1860 2 1 1293 1862
subst 1271 1 2 1863 482
mp 1857 1858 1864
= 1394 1
s 13
+ 6 17
= 1 1868
spec 11 1 219
spec 10 5 1870
refl 1853
law 1872
subst 1869 1853 1867 1871 1873
= 1394 138
refl 9
law 1876
subst 1875 8 13 219 1877
subst 1866 1867 1853 1874 1878
subst 954 9 1853 1879 1446
intro 1880
gen 1881
mp 1856 1865 1882
gen 1883
mp 16 1852 1884
intro 1885
+ 6 138
s 939
= 1887 1888
imp 10 1889
all 1890
+ 138 0
= 1892 477
ind 10
+ 6 0
= 1895 1
subst 903 1 476 1809 928
add0 138
law 1898
subst 1896 138 477 1897 1899
mp 1893 1894 1900
+ 121 6
= 1902 1
s 7
s 955
= 1905 1
s 9
s 1394
= 1908 138
refl 1907
law 1910
subst 1909 9 939 1829 1911
= 1905 138
refl 1904
law 1914
subst 1913 7 9 219 1915
subst 1906 1907 1888 1912 1916
addS 6 1
law 1918
subst 1903 1904 1888 1917 1919
intro 1920
gen 1921
mp 1891 1901 1922
gen 1923
mp 12 1886 1924
intro 1925
+ 0 138
= 1927 138
imp 3 1928
all 1929
+ 0 0
= 1931 0
ind 3
add0 0
law 1934
mp 1932 1933 1935
+ 0 6
= 1937 1
s 2
s 1859
= 1940 138
refl 1939
law 1942
subst 1941 2 1 219 1943
addS 0 1
law 1945
subst 1938 1939 138 1944 1946
intro 1947
gen 1948
mp 1930 1936 1949
mp 4 1926 1950"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ n0)) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((n2 * n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, (((Nat.succ (Nat.succ n0)) + n3) = ((Nat.succ n2) * (Nat.succ n2))))))))) :=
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
