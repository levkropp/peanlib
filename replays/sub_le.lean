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
  peanis_table% "v n2
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
= 10 0
imp 8 11
+ 3 1
= 13 0
imp 14 5
all 15
imp 16 5
z
= 1 18
imp 17 19
imp 20 5
imp 12 21
imp 22 5
= 10 3
imp 24 5
all 25
imp 26 5
imp 23 27
all 28
all 29
all 30"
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
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
imp 85 77
= 8 17
imp 105 77
all 106
imp 107 77
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 77
all 115
imp 116 77
imp 117 77
= 8 112
imp 119 77
all 120
imp 121 77
hyp
= 13 17
spec 120 5 123
+ 5 17
= 126 1
= 25 112
imp 128 77
all 129
imp 130 77
imp 131 105
imp 117 95
imp 133 77
imp 132 134
mp 132 123 123
intro 136
intro 137
mp 135 123 138
intro 139
dne 140
v n4
+ 142 1
= 143 5
imp 144 77
all 145
imp 146 77
imp 147 77
= 8 142
imp 149 77
all 150
imp 151 77
imp 148 152
spec 110 17 123
spec 153 5 154
mp 118 155 123
mp 131 141 156
spec 15 1 123
spec 14 5 158
subst 127 8 17 157 159
mp 124 125 160
intro 161
mp 122 123 162
intro 163
= 1 5
mp 133 123 123
intro 166
intro 167
mp 135 123 168
intro 169
dne 170
mp 117 171 123
refl 1
law 173
subst 165 1 0 172 174
spec 80 17 123
subst 152 0 1 175 176
mp 122 123 177
intro 178
mp 118 164 179
intro 180
dne 181
intro 182
gen 183
gen 184
gen 185
intro 186
= 87 5
imp 188 77
all 189
imp 190 77
imp 191 77
= 8 86
imp 193 77
all 194
imp 195 77
imp 192 196
all 197
imp 110 198
all 199
imp 80 77
= 8 0
imp 202 77
all 203
imp 204 77
imp 201 205
all 206
ind 110
spec 80 1 123
mp 80 123 209
intro 210
dne 211
intro 212
gen 213
mp 207 208 214
spec 102 1 123
mp 96 216 123
s 112
= 25 218
imp 219 77
all 220
imp 221 77
s 142
= 8 223
imp 224 77
all 225
imp 226 77
= 1 17
refl 5
law 229
subst 228 5 97 123 230
spec 93 1 123
spec 92 17 232
= 113 5
imp 234 77
all 235
imp 236 77
imp 237 77
spec 153 1 123
+ 218 1
= 240 17
imp 241 77
all 242
imp 243 77
+ 223 1
= 245 5
imp 246 77
all 247
imp 248 77
= 245 6
imp 250 77
all 251
imp 252 77
imp 147 253
spec 93 17 123
spec 254 1 255
mp 237 256 123
subst 249 97 5 231 257
mp 244 123 258
intro 259
mp 238 239 260
mp 122 233 261
subst 227 97 5 231 262
mp 222 123 263
intro 264
gen 265
mp 100 217 266
intro 267
dne 268
mp 196 123 269
intro 270
= 8 218
imp 272 77
all 273
imp 274 77
subst 165 1 0 123 174
spec 80 6 123
subst 275 0 1 276 277
mp 196 123 278
intro 279
mp 96 271 280
intro 281
dne 282
intro 283
gen 284
intro 285
gen 286
mp 200 215 287
mp 111 187 288
intro 289
= 97 0
imp 291 77
= 6 97
imp 293 77
all 294
imp 295 77
imp 292 296
imp 102 297
all 298
= 0 0
imp 300 77
= 0 97
imp 302 77
all 303
imp 304 77
imp 301 305
ind 102
refl 0
law 308
mp 300 123 309
intro 310
dne 311
intro 312
mp 306 307 313
= 97 97
spec 294 1 123
refl 97
law 317
mp 315 316 318
intro 319
intro 320
intro 321
gen 322
mp 299 314 323
mp 103 290 324
intro 325
= 240 86
imp 327 77
all 328
imp 329 77
spec 328 1 123
+ 218 5
= 332 97
+ 112 5
= 1 334
refl 25
law 336
subst 335 25 5 123 337
subst 228 5 25 338 230
= 332 1
+ 1 17
+ 39 341
s 25
s 334
= 1 344
= 344 1
+ 341 39
+ 5 112
+ 348 39
= 349 1
+ 39 17
+ 1 351
+ 39 1
+ 5 353
+ 39 8
= 354 355
spec 34 1 123
spec 33 39 357
spec 356 17 358
+ 17 39
+ 1 360
+ 112 39
+ 5 362
= 363 8
+ 1 112
= 113 365
spec 15 17 123
spec 366 39 367
refl 361
law 369
subst 364 360 351 368 370
+ 348 1
+ 5 113
= 372 373
spec 23 1 123
spec 22 17 375
spec 374 39 376
subst 350 361 352 371 377
subst 350 352 342 359 378
s 341
= 1 349
+ 341 0
s 382
+ 348 0
s 384
= 385 97
add0 341
law 387
refl 383
law 389
subst 386 382 341 388 390
addS 341 0
law 392
subst 350 383 380 391 393
refl 347
law 395
subst 381 347 380 394 396
= 344 97
spec 366 1 367
refl 343
law 400
subst 398 25 341 399 401
subst 346 380 347 397 402
subst 346 347 342 379 403
subst 345 343 342 404 401
+ 351 1
+ 39 112
+ 407 5
= 408 1
+ 39 25
+ 39 334
= 411 353
refl 410
law 413
subst 412 25 341 399 414
+ 407 1
+ 39 113
= 416 417
+ 39 5
+ 419 1
= 420 355
all 421
spec 23 39 123
spec 422 17 423
spec 418 1 424
subst 409 410 342 415 425
= 332 13
= 218 1
= 1 362
= 362 1
+ 17 0
s 431
+ 112 0
s 433
= 434 97
add0 17
law 436
refl 432
law 438
subst 435 431 17 437 439
addS 17 0
law 441
subst 430 432 86 440 442
refl 360
law 444
subst 429 360 86 443 445
subst 428 360 351 368 446
refl 87
law 448
subst 427 86 351 447 449
subst 340 406 342 426 450
subst 340 342 343 405 451
subst 333 25 5 339 452
mp 88 331 453
intro 454
mp 330 123 455
intro 456
gen 457
mp 84 123 458
intro 459
dne 460
intro 461
gen 462
gen 463
mp 94 326 464
intro 465
spec 78 1 123
spec 3 1 123
mp 3 467 468
intro 469
gen 470
mp 81 466 471
intro 472
* 57 97
* 5 97
* 17 475
= 474 476
imp 72 477
all 478
* 47 0
* 1 0
* 5 481
= 480 482
ind 72
* 57 0
= 485 1
= 0 1
* 5 0
* 17 0
= 489 58
= 1 488
mul0 1
law 492
refl 481
law 494
subst 491 481 0 493 495
refl 488
law 497
subst 490 0 481 496 498
= 1 489
mul0 5
law 501
subst 500 488 0 502 498
subst 487 488 482 499 503
mul0 47
law 505
subst 486 0 482 504 506
mp 483 484 507
* 112 17
* 509 6
= 510 1
+ 70 57
* 509 5
+ 513 509
= 514 1
+ 71 57
* 112 57
+ 517 509
= 518 1
+ 47 5
* 17 520
+ 57 17
* 112 522
* 112 1
= 523 524
* 17 6
= 1 526
mulS 5 1
law 528
refl 475
law 530
subst 527 475 520 529 531
refl 521
law 533
subst 525 520 475 532 534
= 1 523
+ 57 1
* 112 537
+ 517 524
= 538 539
* 142 8
* 142 5
* 142 1
+ 542 543
= 541 544
all 545
spec 62 17 123
spec 546 47 547
spec 540 5 548
subst 536 521 516 549 534
subst 519 521 476 535 550
+ 1 509
= 514 552
refl 512
law 554
subst 553 70 71 123 555
subst 515 516 476 551 556
mulS 57 1
law 558
subst 511 512 476 557 559
intro 560
gen 561
mp 479 508 562
gen 563
gen 564
mp 75 473 565
intro 566
+ 112 17
* 568 5
= 569 1
* 1 18
* 5 568
= 572 1
* 1 17
+ 574 52
* 5 112
* 5 17
+ 576 577
= 578 1
+ 58 52
* 112 5
+ 581 577
+ 581 1
= 582 583
spec 54 1 123
spec 53 5 585
refl 580
law 587
subst 584 52 47 586 588
+ 1 577
= 578 590
spec 53 17 585
refl 575
law 593
subst 591 574 58 592 594
subst 579 580 65 589 595
* 5 113
+ 576 47
= 597 598
spec 62 1 123
spec 61 17 600
spec 599 5 601
subst 573 575 65 596 602
* 568 1
* 1 568
= 604 605
spec 54 18 123
spec 606 1 607
subst 570 571 65 603 608
gen 609
gen 610
gen 611
mp 69 567 612
intro 613
+ 5 97
* 17 615
* 17 97
+ 57 617
= 616 618
imp 60 619
all 620
+ 1 0
* 5 622
+ 47 488
= 623 624
ind 60
+ 5 0
* 17 627
= 628 1
= 57 1
+ 47 0
+ 57 0
= 632 537
refl 631
law 634
subst 633 0 488 503 635
= 1 632
add0 47
law 638
subst 637 631 47 639 635
subst 630 631 624 636 640
= 628 58
add0 1
law 643
refl 623
law 645
subst 642 622 1 644 646
subst 629 47 624 641 647
mp 625 626 648
+ 17 6
* 112 650
= 651 1
* 17 9
s 18
* 112 654
= 655 1
+ 56 17
* 112 18
+ 658 112
= 659 1
+ 59 17
+ 509 581
+ 662 112
= 663 1
+ 58 17
+ 57 665
+ 581 112
+ 509 667
+ 509 1
= 668 669
* 112 6
= 1 671
mulS 17 1
law 673
refl 617
law 675
subst 672 617 665 674 676
refl 666
law 678
subst 670 665 617 677 679
+ 662 1
+ 509 583
= 681 682
* 142 112
+ 684 5
+ 685 1
+ 684 8
= 686 687
all 688
spec 23 57 123
spec 689 58 690
spec 683 17 691
subst 664 666 618 680 692
= 659 365
refl 657
law 695
subst 694 56 59 123 696
subst 660 661 618 693 697
mulS 17 8
law 699
subst 656 657 618 698 700
= 651 524
addS 5 1
law 703
refl 616
law 705
subst 702 615 9 704 706
subst 652 653 618 701 707
intro 708
gen 709
mp 621 649 710
gen 711
gen 712
mp 63 614 713
intro 714
* 97 5
= 475 716
imp 53 717
all 718
= 481 36
ind 53
= 488 1
* 0 5
= 1 723
spec 37 1 123
refl 36
law 726
subst 724 36 0 725 727
subst 722 0 36 728 493
mp 720 721 729
= 526 1
= 522 1
+ 52 5
* 6 17
= 1 734
spec 50 1 123
spec 49 5 736
refl 716
law 738
subst 735 716 733 737 739
= 522 341
refl 520
law 742
subst 741 47 52 123 743
subst 732 733 716 740 744
subst 731 520 716 745 529
intro 746
gen 747
mp 719 730 748
gen 749
mp 55 715 750
intro 751
* 6 97
+ 475 97
= 753 754
imp 49 755
all 756
* 97 0
+ 481 0
= 758 759
ind 49
* 6 0
= 762 1
+ 488 0
= 1 764
add0 481
law 766
refl 759
law 768
subst 765 759 481 767 769
subst 487 481 759 770 496
mul0 97
law 772
subst 763 0 759 771 773
mp 760 761 774
* 86 6
= 776 1
+ 46 6
* 86 5
+ 779 86
= 780 1
+ 48 6
+ 57 5
+ 783 86
= 784 1
+ 48 5
s 786
+ 783 17
s 788
= 789 1
+ 520 1
s 791
+ 522 5
s 793
= 794 1
+ 520 97
+ 522 6
+ 1 6
= 797 798
refl 796
law 800
subst 799 520 475 532 801
= 1 797
addS 520 1
law 804
subst 803 796 792 805 801
subst 795 796 754 802 806
= 789 97
+ 783 1
+ 537 5
= 809 810
+ 509 5
+ 812 1
+ 669 5
= 813 814
all 815
spec 29 47 123
spec 816 1 817
spec 811 5 818
refl 787
law 820
subst 808 786 791 819 821
subst 790 792 754 807 822
addS 48 5
law 824
subst 785 787 754 823 825
+ 1 86
= 780 827
refl 778
law 829
subst 828 46 48 123 830
subst 781 782 754 826 831
mulS 6 1
law 833
subst 777 778 754 832 834
intro 835
gen 836
mp 757 775 837
gen 838
mp 51 752 839
intro 840
* 39 97
= 842 97
imp 44 843
all 844
* 39 0
= 846 0
ind 44
mul0 39
law 849
mp 847 848 850
* 39 6
= 852 1
+ 43 39
* 39 5
+ 855 39
= 856 1
+ 43 0
s 858
+ 855 0
s 860
= 861 1
s 43
s 855
= 864 97
refl 863
law 866
subst 865 43 1 123 867
= 861 97
add0 43
law 870
refl 859
law 872
subst 869 858 43 871 873
subst 862 863 97 868 874
addS 43 0
law 876
subst 857 859 97 875 877
mulS 39 1
law 879
subst 853 854 97 878 880
intro 881
gen 882
mp 845 851 883
mp 45 841 884
intro 885
* 5 39
= 887 1
+ 481 1
+ 488 5
= 890 1
= 890 13
refl 889
law 893
subst 892 481 0 493 894
subst 891 2 1 468 895
mulS 1 0
law 897
subst 888 889 1 896 898
gen 899
mp 42 886 900
intro 901
* 0 97
= 903 0
imp 37 904
all 905
* 0 0
= 907 0
ind 37
mul0 0
law 910
mp 908 909 911
* 0 6
= 913 1
+ 36 0
+ 723 0
= 916 1
add0 36
law 918
subst 917 36 0 123 919
mulS 0 1
law 921
subst 914 915 0 920 922
intro 923
gen 924
mp 906 912 925
mp 38 902 926
intro 927
+ 112 18
= 929 1
+ 568 5
= 931 1
+ 126 1
+ 17 112
+ 934 1
+ 17 113
= 935 936
+ 334 1
+ 112 8
= 938 939
all 940
spec 23 5 123
spec 941 17 942
spec 937 1 943
= 931 13
spec 366 5 367
refl 19
law 947
subst 945 18 126 946 948
subst 932 933 31 944 949
= 1 931
+ 568 1
+ 112 25
= 952 953
+ 142 5
+ 955 1
+ 142 8
= 956 957
all 958
spec 23 17 123
spec 959 5 960
spec 954 1 961
subst 951 19 20 962 948
subst 930 19 31 950 963
gen 964
gen 965
gen 966
mp 35 928 967
intro 968
+ 17 13
+ 334 17
= 1 971
spec 959 1 960
spec 940 5 973
refl 26
law 975
subst 972 26 970 974 976
= 929 113
= 25 341
spec 15 5 123
spec 979 1 980
refl 20
law 982
subst 978 8 13 981 983
subst 930 970 26 977 984
subst 932 20 26 985 962
gen 986
gen 987
gen 988
mp 30 969 989
intro 990
+ 18 97
+ 17 615
= 992 993
imp 21 994
all 995
+ 8 0
+ 5 622
= 997 998
ind 21
+ 18 0
= 1001 1
= 18 25
= 1 627
refl 622
law 1005
subst 1004 622 1 644 1006
refl 8
law 1008
subst 1003 1 622 1007 1009
add0 8
law 1011
subst 1002 8 998 1010 1012
mp 999 1000 1013
+ 568 6
= 1015 1
s 19
s 931
= 1018 1
s 20
s 929
= 1021 1
+ 17 9
+ 112 654
= 1024 113
= 1 650
refl 615
law 1027
subst 1026 615 9 704 1028
refl 1023
law 1030
subst 1025 9 615 1029 1031
= 1 1024
addS 17 8
law 1034
subst 1033 1023 1020 1035 1031
subst 1022 1023 993 1032 1036
= 1018 97
refl 1017
law 1039
subst 1038 19 20 123 1040
subst 1019 1020 993 1037 1041
addS 18 1
law 1043
subst 1016 1017 993 1042 1044
intro 1045
gen 1046
mp 996 1014 1047
gen 1048
gen 1049
mp 24 991 1050
intro 1051
+ 97 5
= 615 1053
imp 14 1054
all 1055
= 622 2
ind 14
= 627 1
+ 0 5
= 1 1060
refl 2
law 1062
subst 1061 2 1 468 1063
subst 1059 1 2 1064 644
mp 1057 1058 1065
= 650 1
= 654 1
s 13
+ 6 17
= 1 1070
spec 11 1 123
spec 10 5 1072
refl 1053
law 1074
subst 1071 1053 1069 1073 1075
= 654 97
refl 9
law 1078
subst 1077 8 13 123 1079
subst 1068 1069 1053 1076 1080
subst 1067 9 1053 1081 704
intro 1082
gen 1083
mp 1056 1066 1084
gen 1085
mp 16 1052 1086
intro 1087
+ 6 97
s 615
= 1089 1090
imp 10 1091
all 1092
+ 97 0
s 622
= 1094 1095
ind 10
+ 6 0
= 1098 1
subst 293 1 622 1007 318
add0 97
law 1101
subst 1099 97 1095 1100 1102
mp 1096 1097 1103
+ 86 6
= 1105 1
s 7
+ 86 5
s 1108
= 1109 1
s 9
s 654
= 1112 97
refl 1111
law 1114
subst 1113 9 615 1029 1115
= 1109 97
refl 1107
law 1118
subst 1117 7 9 123 1119
subst 1110 1111 1090 1116 1120
addS 6 1
law 1122
subst 1106 1107 1090 1121 1123
intro 1124
gen 1125
mp 1093 1104 1126
gen 1127
mp 12 1088 1128
intro 1129
+ 0 97
= 1131 97
imp 3 1132
all 1133
+ 0 0
= 1135 0
ind 3
add0 0
law 1138
mp 1136 1137 1139
+ 0 6
= 1141 1
s 2
s 1060
= 1144 97
refl 1143
law 1146
subst 1145 2 1 123 1147
addS 0 1
law 1149
subst 1142 1143 97 1148 1150
intro 1151
gen 1152
mp 1134 1140 1153
mp 4 1130 1154"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, ((n2 + n3) = n0)))))) :=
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
