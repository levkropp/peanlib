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
  peanis_table% "v n3
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
v n1
+ 9 10
= 11 0
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 10 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
+ 9 1
= 25 0
imp 8 26
= 1 19
imp 18 28
imp 29 5
imp 27 30
imp 31 5
= 10 1
imp 32 33
imp 24 34
all 35
all 36
all 37
all 38"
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
v n4
+ 124 1
v n3
= 125 126
imp 127 89
all 128
imp 129 89
imp 130 89
= 5 1
hyp
= 18 25
+ 1 126
= 135 13
= 126 5
imp 136 137
all 138
spec 46 5 133
spec 139 1 140
spec 44 17 141
+ 126 17
= 143 1
+ 126 5
= 1 145
+ 126 1
= 147 124
imp 148 89
all 149
imp 150 89
= 25 126
imp 151 152
imp 130 107
imp 154 89
imp 153 155
mp 153 133 133
intro 157
intro 158
mp 156 133 159
intro 160
dne 161
v n5
+ 163 1
= 164 5
imp 165 89
all 166
imp 167 89
imp 168 89
= 8 163
imp 170 89
all 171
imp 172 89
imp 169 173
spec 122 126 133
spec 174 17 175
mp 131 176 133
mp 151 162 177
refl 25
law 179
subst 146 25 126 178 180
= 18 126
imp 151 182
= 5 0
imp 130 184
imp 185 89
imp 183 186
mp 183 133 133
intro 188
intro 189
mp 187 133 190
intro 191
dne 192
mp 151 193 177
subst 144 126 25 181 194
mp 134 142 195
mp 132 133 196
intro 197
= 17 1
= 1 5
mp 154 133 133
intro 201
intro 202
mp 156 133 203
intro 204
dne 205
mp 130 206 133
refl 1
law 208
subst 200 1 0 207 209
mp 185 133 133
intro 211
intro 212
mp 187 133 213
intro 214
dne 215
mp 130 216 133
subst 199 0 1 210 217
mp 132 133 218
intro 219
mp 131 198 220
intro 221
dne 222
intro 223
intro 224
gen 225
gen 226
gen 227
gen 228
intro 229
= 99 5
imp 231 89
all 232
imp 233 89
imp 234 89
= 8 98
imp 236 89
all 237
imp 238 89
imp 235 239
all 240
imp 122 241
all 242
imp 92 89
= 8 0
imp 245 89
all 246
imp 247 89
imp 244 248
all 249
ind 122
spec 92 1 133
mp 92 133 252
intro 253
dne 254
intro 255
gen 256
mp 250 251 257
spec 114 1 133
mp 108 259 133
s 126
= 25 261
imp 262 89
all 263
imp 264 89
s 124
= 8 266
imp 267 89
all 268
imp 269 89
= 1 17
refl 5
law 272
subst 271 5 109 133 273
= 8 126
imp 275 89
all 276
imp 277 89
spec 105 1 133
spec 104 17 279
= 147 5
imp 281 89
all 282
imp 283 89
imp 284 89
= 125 5
imp 286 89
all 287
imp 288 89
imp 289 89
= 8 124
imp 291 89
all 292
imp 293 89
imp 290 294
spec 295 1 133
+ 261 1
= 297 17
imp 298 89
all 299
imp 300 89
+ 266 1
= 302 5
imp 303 89
all 304
imp 305 89
= 302 6
imp 307 89
all 308
imp 309 89
imp 289 310
spec 105 17 133
spec 311 1 312
mp 284 313 133
subst 306 109 5 274 314
mp 301 133 315
intro 316
mp 285 296 317
mp 278 280 318
subst 270 109 5 274 319
mp 265 133 320
intro 321
gen 322
mp 112 260 323
intro 324
dne 325
mp 239 133 326
intro 327
= 8 261
imp 329 89
all 330
imp 331 89
subst 200 1 0 133 209
spec 92 6 133
subst 332 0 1 333 334
mp 239 133 335
intro 336
mp 108 328 337
intro 338
dne 339
intro 340
gen 341
intro 342
gen 343
mp 243 258 344
mp 123 230 345
intro 346
= 109 0
imp 348 89
= 6 109
imp 350 89
all 351
imp 352 89
imp 349 353
imp 114 354
all 355
= 0 0
imp 357 89
= 0 109
imp 359 89
all 360
imp 361 89
imp 358 362
ind 114
refl 0
law 365
mp 357 133 366
intro 367
dne 368
intro 369
mp 363 364 370
= 109 109
spec 351 1 133
refl 109
law 374
mp 372 373 375
intro 376
intro 377
intro 378
gen 379
mp 356 371 380
mp 115 347 381
intro 382
= 297 98
imp 384 89
all 385
imp 386 89
spec 385 1 133
+ 261 5
= 389 109
subst 146 25 5 133 180
subst 271 5 25 391 273
= 389 1
+ 51 42
s 25
s 145
= 1 396
= 396 1
+ 42 51
+ 5 126
+ 400 51
= 401 1
+ 51 17
+ 1 403
+ 51 1
+ 5 405
+ 51 8
= 406 407
spec 34 1 133
spec 33 51 409
spec 408 17 410
+ 17 51
+ 1 412
+ 126 51
+ 5 414
= 415 8
= 147 135
spec 15 17 133
spec 417 51 418
refl 413
law 420
subst 416 412 403 419 421
+ 400 1
+ 5 147
= 423 424
spec 23 1 133
spec 22 17 426
spec 425 51 427
subst 402 413 404 422 428
subst 402 404 394 411 429
s 42
= 1 401
+ 42 0
s 433
+ 400 0
s 435
= 436 109
add0 42
law 438
refl 434
law 440
subst 437 433 42 439 441
addS 42 0
law 443
subst 402 434 431 442 444
refl 399
law 446
subst 432 399 431 445 447
= 396 109
spec 417 1 418
refl 395
law 451
subst 449 25 42 450 452
subst 398 431 399 448 453
subst 398 399 394 430 454
subst 397 395 394 455 452
+ 403 1
+ 51 126
+ 458 5
= 459 1
+ 51 25
+ 51 145
= 462 405
refl 461
law 464
subst 463 25 42 450 465
+ 458 1
+ 51 147
= 467 468
+ 51 5
+ 470 1
= 471 407
all 472
spec 23 51 133
spec 473 17 474
spec 469 1 475
subst 460 461 394 466 476
= 389 13
= 261 1
= 1 414
= 414 1
+ 17 0
s 482
+ 126 0
s 484
= 485 109
add0 17
law 487
refl 483
law 489
subst 486 482 17 488 490
addS 17 0
law 492
subst 481 483 98 491 493
refl 412
law 495
subst 480 412 98 494 496
subst 479 412 403 419 497
refl 99
law 499
subst 478 98 403 498 500
subst 393 457 394 477 501
subst 393 394 395 456 502
subst 390 25 5 392 503
mp 100 388 504
intro 505
mp 387 133 506
intro 507
gen 508
mp 96 133 509
intro 510
dne 511
intro 512
gen 513
gen 514
mp 106 383 515
intro 516
spec 90 1 133
spec 3 1 133
mp 3 518 519
intro 520
gen 521
mp 93 517 522
intro 523
* 69 109
* 5 109
* 17 526
= 525 527
imp 84 528
all 529
* 59 0
* 1 0
* 5 532
= 531 533
ind 84
* 69 0
= 536 1
= 0 1
* 5 0
* 17 0
= 540 70
= 1 539
mul0 1
law 543
refl 532
law 545
subst 542 532 0 544 546
refl 539
law 548
subst 541 0 532 547 549
= 1 540
mul0 5
law 552
subst 551 539 0 553 549
subst 538 539 533 550 554
mul0 59
law 556
subst 537 0 533 555 557
mp 534 535 558
* 126 17
* 560 6
= 561 1
+ 82 69
* 560 5
+ 564 560
= 565 1
+ 83 69
* 126 69
+ 568 560
= 569 1
+ 59 5
* 17 571
+ 69 17
* 126 573
* 126 1
= 574 575
* 17 6
= 1 577
mulS 5 1
law 579
refl 526
law 581
subst 578 526 571 580 582
refl 572
law 584
subst 576 571 526 583 585
= 1 574
+ 69 1
* 126 588
+ 568 575
= 589 590
* 124 8
* 124 5
* 124 1
+ 593 594
= 592 595
all 596
spec 74 17 133
spec 597 59 598
spec 591 5 599
subst 587 572 567 600 585
subst 570 572 527 586 601
+ 1 560
= 565 603
refl 563
law 605
subst 604 82 83 133 606
subst 566 567 527 602 607
mulS 69 1
law 609
subst 562 563 527 608 610
intro 611
gen 612
mp 530 559 613
gen 614
gen 615
mp 87 524 616
intro 617
* 143 5
= 619 1
* 1 18
* 5 143
= 622 1
* 1 17
+ 624 64
* 5 126
* 5 17
+ 626 627
= 628 1
+ 70 64
* 126 5
+ 631 627
+ 631 1
= 632 633
spec 66 1 133
spec 65 5 635
refl 630
law 637
subst 634 64 59 636 638
+ 1 627
= 628 640
spec 65 17 635
refl 625
law 643
subst 641 624 70 642 644
subst 629 630 77 639 645
* 5 147
+ 626 59
= 647 648
spec 74 1 133
spec 73 17 650
spec 649 5 651
subst 623 625 77 646 652
* 143 1
* 1 143
= 654 655
spec 66 18 133
spec 656 1 657
subst 620 621 77 653 658
gen 659
gen 660
gen 661
mp 81 618 662
intro 663
+ 5 109
* 17 665
* 17 109
+ 69 667
= 666 668
imp 72 669
all 670
+ 1 0
* 5 672
+ 59 539
= 673 674
ind 72
+ 5 0
* 17 677
= 678 1
= 69 1
+ 59 0
+ 69 0
= 682 588
refl 681
law 684
subst 683 0 539 554 685
= 1 682
add0 59
law 688
subst 687 681 59 689 685
subst 680 681 674 686 690
= 678 70
add0 1
law 693
refl 673
law 695
subst 692 672 1 694 696
subst 679 59 674 691 697
mp 675 676 698
+ 17 6
* 126 700
= 701 1
* 17 9
s 18
* 126 704
= 705 1
+ 68 17
* 126 18
+ 708 126
= 709 1
+ 71 17
+ 560 631
+ 712 126
= 713 1
+ 70 17
+ 69 715
+ 631 126
+ 560 717
+ 560 1
= 718 719
* 126 6
= 1 721
mulS 17 1
law 723
refl 667
law 725
subst 722 667 715 724 726
refl 716
law 728
subst 720 715 667 727 729
+ 712 1
+ 560 633
= 731 732
* 124 126
+ 734 5
+ 735 1
+ 734 8
= 736 737
all 738
spec 23 69 133
spec 739 70 740
spec 733 17 741
subst 714 716 668 730 742
= 709 135
refl 707
law 745
subst 744 68 71 133 746
subst 710 711 668 743 747
mulS 17 8
law 749
subst 706 707 668 748 750
= 701 575
addS 5 1
law 753
refl 666
law 755
subst 752 665 9 754 756
subst 702 703 668 751 757
intro 758
gen 759
mp 671 699 760
gen 761
gen 762
mp 75 664 763
intro 764
* 109 5
= 526 766
imp 65 767
all 768
= 532 48
ind 65
= 539 1
* 0 5
= 1 773
spec 49 1 133
refl 48
law 776
subst 774 48 0 775 777
subst 772 0 48 778 544
mp 770 771 779
= 577 1
= 573 1
+ 64 5
* 6 17
= 1 784
spec 62 1 133
spec 61 5 786
refl 766
law 788
subst 785 766 783 787 789
= 573 42
refl 571
law 792
subst 791 59 64 133 793
subst 782 783 766 790 794
subst 781 571 766 795 580
intro 796
gen 797
mp 769 780 798
gen 799
mp 67 765 800
intro 801
* 6 109
+ 526 109
= 803 804
imp 61 805
all 806
* 109 0
+ 532 0
= 808 809
ind 61
* 6 0
= 812 1
+ 539 0
= 1 814
add0 532
law 816
refl 809
law 818
subst 815 809 532 817 819
subst 538 532 809 820 547
mul0 109
law 822
subst 813 0 809 821 823
mp 810 811 824
* 98 6
= 826 1
+ 58 6
* 98 5
+ 829 98
= 830 1
+ 60 6
+ 69 5
+ 833 98
= 834 1
+ 60 5
s 836
+ 833 17
s 838
= 839 1
+ 571 1
s 841
+ 573 5
s 843
= 844 1
+ 571 109
+ 573 6
+ 1 6
= 847 848
refl 846
law 850
subst 849 571 526 583 851
= 1 847
addS 571 1
law 854
subst 853 846 842 855 851
subst 845 846 804 852 856
= 839 109
+ 833 1
+ 588 5
= 859 860
+ 560 5
+ 862 1
+ 719 5
= 863 864
all 865
spec 29 59 133
spec 866 1 867
spec 861 5 868
refl 837
law 870
subst 858 836 841 869 871
subst 840 842 804 857 872
addS 60 5
law 874
subst 835 837 804 873 875
+ 1 98
= 830 877
refl 828
law 879
subst 878 58 60 133 880
subst 831 832 804 876 881
mulS 6 1
law 883
subst 827 828 804 882 884
intro 885
gen 886
mp 807 825 887
gen 888
mp 63 802 889
intro 890
* 51 109
= 892 109
imp 56 893
all 894
* 51 0
= 896 0
ind 56
mul0 51
law 899
mp 897 898 900
* 51 6
= 902 1
+ 55 51
* 51 5
+ 905 51
= 906 1
+ 55 0
s 908
+ 905 0
s 910
= 911 1
s 55
s 905
= 914 109
refl 913
law 916
subst 915 55 1 133 917
= 911 109
add0 55
law 920
refl 909
law 922
subst 919 908 55 921 923
subst 912 913 109 918 924
addS 55 0
law 926
subst 907 909 109 925 927
mulS 51 1
law 929
subst 903 904 109 928 930
intro 931
gen 932
mp 895 901 933
mp 57 891 934
intro 935
* 5 51
= 937 1
+ 532 1
+ 539 5
= 940 1
= 940 13
refl 939
law 943
subst 942 532 0 544 944
subst 941 2 1 519 945
mulS 1 0
law 947
subst 938 939 1 946 948
gen 949
mp 54 936 950
intro 951
* 0 109
= 953 0
imp 49 954
all 955
* 0 0
= 957 0
ind 49
mul0 0
law 960
mp 958 959 961
* 0 6
= 963 1
+ 48 0
+ 773 0
= 966 1
add0 48
law 968
subst 967 48 0 133 969
mulS 0 1
law 971
subst 964 965 0 970 972
intro 973
gen 974
mp 956 962 975
mp 50 952 976
intro 977
= 147 25
= 126 17
imp 979 980
= 125 8
= 124 5
imp 982 983
all 984
spec 40 17 133
spec 985 5 986
spec 981 1 987
= 145 1
= 400 1
spec 15 1 133
spec 14 5 991
subst 990 13 8 992 133
subst 989 42 8 993 450
mp 36 988 994
intro 995
gen 996
gen 997
gen 998
mp 47 978 999
intro 1000
+ 17 109
= 1002 665
imp 1003 37
imp 38 1004
all 1005
= 677 672
imp 1007 132
ind 38
= 482 1
subst 1010 672 1 694 133
= 1 482
add0 5
law 1013
refl 677
law 1015
subst 1012 677 5 1014 1016
subst 199 677 1 1011 1017
intro 1018
mp 1008 1009 1019
= 395 9
inj 25 8
law 1022
+ 126 6
= 1024 1
subst 1025 665 9 754 133
= 1 1024
addS 17 1
law 1028
refl 1002
law 1030
subst 1027 1002 395 1029 1031
subst 398 1002 9 1026 1032
mp 1021 1023 1033
mp 36 133 1034
intro 1035
intro 1036
gen 1037
mp 1006 1020 1038
gen 1039
gen 1040
mp 41 1001 1041
intro 1042
+ 126 18
= 1044 1
+ 143 5
= 1046 1
+ 5 17
+ 1048 1
+ 17 126
+ 1050 1
+ 17 147
= 1051 1052
+ 145 1
+ 126 8
= 1054 1055
all 1056
spec 23 5 133
spec 1057 17 1058
spec 1053 1 1059
= 1046 13
spec 417 5 418
refl 19
law 1063
subst 1061 18 1048 1062 1064
subst 1047 1049 31 1060 1065
= 1 1046
+ 143 1
+ 126 25
= 1068 1069
+ 124 5
+ 1071 1
+ 124 8
= 1072 1073
all 1074
spec 23 17 133
spec 1075 5 1076
spec 1070 1 1077
subst 1067 19 20 1078 1064
subst 1045 19 31 1066 1079
gen 1080
gen 1081
gen 1082
mp 35 1043 1083
intro 1084
+ 17 13
+ 145 17
= 1 1087
spec 1075 1 1076
spec 1056 5 1089
refl 26
law 1091
subst 1088 26 1086 1090 1092
= 1044 147
= 25 42
spec 15 5 133
spec 1095 1 1096
refl 20
law 1098
subst 1094 8 13 1097 1099
subst 1045 1086 26 1093 1100
subst 1047 20 26 1101 1078
gen 1102
gen 1103
gen 1104
mp 30 1085 1105
intro 1106
+ 18 109
+ 17 665
= 1108 1109
imp 21 1110
all 1111
+ 8 0
+ 5 672
= 1113 1114
ind 21
+ 18 0
= 1117 1
= 1 677
refl 672
law 1120
subst 1119 672 1 694 1121
refl 8
law 1123
subst 134 1 672 1122 1124
add0 8
law 1126
subst 1118 8 1114 1125 1127
mp 1115 1116 1128
+ 143 6
= 1130 1
s 19
s 1046
= 1133 1
s 20
s 1044
= 1136 1
+ 17 9
+ 126 704
= 1139 147
= 1 700
refl 665
law 1142
subst 1141 665 9 754 1143
refl 1138
law 1145
subst 1140 9 665 1144 1146
= 1 1139
addS 17 8
law 1149
subst 1148 1138 1135 1150 1146
subst 1137 1138 1109 1147 1151
= 1133 109
refl 1132
law 1154
subst 1153 19 20 133 1155
subst 1134 1135 1109 1152 1156
addS 18 1
law 1158
subst 1131 1132 1109 1157 1159
intro 1160
gen 1161
mp 1112 1129 1162
gen 1163
gen 1164
mp 24 1107 1165
intro 1166
+ 109 5
= 665 1168
imp 14 1169
all 1170
= 672 2
ind 14
= 677 1
+ 0 5
= 1 1175
refl 2
law 1177
subst 1176 2 1 519 1178
subst 1174 1 2 1179 694
mp 1172 1173 1180
= 700 1
= 704 1
s 13
+ 6 17
= 1 1185
spec 11 1 133
spec 10 5 1187
refl 1168
law 1189
subst 1186 1168 1184 1188 1190
= 704 109
refl 9
law 1193
subst 1192 8 13 133 1194
subst 1183 1184 1168 1191 1195
subst 1182 9 1168 1196 754
intro 1197
gen 1198
mp 1171 1181 1199
gen 1200
mp 16 1167 1201
intro 1202
+ 6 109
s 665
= 1204 1205
imp 10 1206
all 1207
+ 109 0
s 672
= 1209 1210
ind 10
+ 6 0
= 1213 1
subst 350 1 672 1122 375
add0 109
law 1216
subst 1214 109 1210 1215 1217
mp 1211 1212 1218
+ 98 6
= 1220 1
s 7
+ 98 5
s 1223
= 1224 1
s 9
s 704
= 1227 109
refl 1226
law 1229
subst 1228 9 665 1144 1230
= 1224 109
refl 1222
law 1233
subst 1232 7 9 133 1234
subst 1225 1226 1205 1231 1235
addS 6 1
law 1237
subst 1221 1222 1205 1236 1238
intro 1239
gen 1240
mp 1208 1219 1241
gen 1242
mp 12 1203 1243
intro 1244
+ 0 109
= 1246 109
imp 3 1247
all 1248
+ 0 0
= 1250 0
ind 3
add0 0
law 1253
mp 1251 1252 1254
+ 0 6
= 1256 1
s 2
s 1175
= 1259 109
refl 1258
law 1261
subst 1260 2 1 133 1262
addS 0 1
law 1264
subst 1257 1258 109 1263 1265
intro 1266
gen 1267
mp 1249 1255 1268
mp 4 1245 1269"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = 0))) → ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = 0))) → (n2 = n3))))))) :=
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
