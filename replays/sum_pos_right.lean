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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
+ 10 4
= 3 11
imp 12 6
all 13
imp 14 6
imp 9 15
all 16
all 17"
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
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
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
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
+ 8 20
+ 220 0
= 221 1
imp 222 83
all 223
imp 224 83
imp 225 83
+ 20 96
+ 227 0
= 228 8
imp 229 83
all 230
imp 231 83
imp 232 83
= 10 227
imp 234 83
all 235
imp 236 83
imp 233 237
hyp
spec 176 16 239
spec 238 1 240
+ 20 1
s 242
+ 243 0
= 244 242
imp 245 83
all 246
imp 247 83
+ 8 1
spec 143 249 239
+ 54 220
+ 251 0
= 252 242
imp 253 83
all 254
imp 255 83
= 244 251
imp 257 83
all 258
imp 259 83
+ 96 1
s 261
+ 262 0
+ 54 227
= 263 264
imp 265 83
all 266
imp 267 83
+ 264 0
= 269 8
imp 270 83
all 271
imp 272 83
= 263 8
imp 274 83
all 275
imp 276 83
imp 273 277
imp 268 278
+ 111 1
s 280
+ 281 0
= 282 20
imp 283 83
all 284
imp 285 83
= 282 8
imp 287 83
all 288
imp 289 83
imp 92 290
imp 286 291
all 292
+ 54 16
s 249
spec 109 295 239
spec 293 294 296
spec 279 249 297
+ 295 0
= 299 294
spec 258 0 239
+ 243 8
= 302 0
* 54 8
+ 304 54
+ 55 305
= 0 251
= 251 0
* 1 8
+ 309 54
+ 51 310
+ 304 1
+ 55 312
+ 311 313
+ 310 312
= 315 305
+ 1 54
= 317 54
+ 191 54
* 54 20
+ 320 1
+ 319 321
+ 320 54
= 322 323
+ 51 319
+ 55 321
+ 325 326
+ 55 323
= 327 328
imp 324 329
imp 318 330
* 1 96
+ 332 54
* 54 96
+ 334 1
+ 333 335
= 336 8
+ 51 333
+ 55 335
+ 338 339
+ 55 8
= 340 341
imp 337 342
imp 318 343
all 344
= 317 20
* 1 111
+ 347 54
* 54 111
+ 349 1
+ 348 350
= 351 8
+ 51 348
+ 55 350
+ 353 354
= 355 209
imp 352 356
imp 346 357
all 358
all 359
* 1 199
+ 361 54
+ 362 96
= 363 8
+ 51 362
+ 55 96
+ 365 366
= 367 209
imp 364 368
imp 346 369
all 370
all 371
all 372
+ 51 111
+ 374 366
= 375 209
imp 203 376
imp 346 377
all 378
all 379
all 380
all 381
+ 1 199
= 383 20
+ 374 207
= 385 209
imp 203 386
imp 384 387
all 388
all 389
all 390
all 391
all 392
spec 218 1 239
spec 393 54 394
spec 382 310 395
spec 373 312 396
spec 360 54 397
spec 345 305 398
spec 331 0 399
spec 6 54 239
mp 318 400 401
+ 54 1
= 403 54
+ 51 54
+ 55 1
+ 405 406
+ 55 54
= 407 408
imp 404 409
imp 318 410
= 403 8
= 407 341
imp 412 413
imp 318 414
all 415
= 407 209
imp 412 417
imp 346 418
all 419
all 420
+ 54 96
= 422 8
+ 405 366
= 424 209
imp 423 425
imp 346 426
all 427
all 428
all 429
spec 382 54 395
spec 430 1 431
spec 421 54 432
spec 416 54 433
spec 411 8 434
mp 318 435 401
spec 3 54 239
mp 404 436 437
mp 316 402 438
= 16 313
= 54 311
+ 309 319
= 54 442
= 220 0
+ 442 0
= 251 445
imp 444 446
imp 443 447
= 54 8
= 227 0
= 264 11
imp 450 451
imp 449 452
all 453
+ 54 20
= 455 11
imp 179 456
imp 449 457
all 458
all 459
spec 186 54 239
spec 460 16 461
spec 454 311 462
spec 448 313 463
= 54 0
= 403 0
+ 309 1
+ 51 467
+ 311 468
+ 310 467
= 470 310
+ 1 1
= 472 1
+ 191 1
+ 319 474
= 475 319
+ 51 474
+ 325 477
= 478 325
imp 476 479
imp 473 480
+ 332 1
+ 333 482
= 483 8
+ 51 482
+ 338 485
+ 51 8
= 486 487
imp 484 488
imp 473 489
all 490
= 472 20
+ 347 1
+ 348 493
= 494 8
+ 51 493
+ 353 496
= 497 209
imp 495 498
imp 492 499
all 500
all 501
+ 51 96
+ 365 503
= 504 209
imp 364 505
imp 492 506
all 507
all 508
all 509
+ 374 503
= 511 209
imp 203 512
imp 492 513
all 514
all 515
all 516
all 517
spec 393 1 394
spec 518 310 519
spec 510 467 520
spec 502 1 521
spec 491 310 522
spec 481 0 523
spec 3 1 239
mp 473 524 525
+ 51 1
+ 405 527
= 528 405
imp 404 529
imp 473 530
= 528 487
imp 412 532
imp 473 533
all 534
= 528 209
imp 412 536
imp 492 537
all 538
all 539
+ 405 503
= 541 209
imp 423 542
imp 492 543
all 544
all 545
all 546
spec 518 54 519
spec 547 1 548
spec 540 1 549
spec 535 54 550
spec 531 8 551
mp 473 552 525
mp 404 553 437
mp 471 526 554
= 1 468
= 1 0
= 403 445
imp 557 558
imp 443 559
= 403 11
imp 557 561
imp 449 562
all 563
spec 460 1 461
spec 564 311 565
spec 560 468 566
= 54 310
+ 309 0
= 54 569
imp 465 570
spec 196 0 239
spec 195 54 572
spec 571 310 573
= 54 54
= 54 192
imp 465 576
+ 332 0
= 8 578
imp 88 579
all 580
spec 196 8 239
spec 581 54 582
spec 577 54 583
refl 54
law 585
mp 575 584 586
mp 568 574 587
mp 441 567 588
= 1 467
= 1 569
imp 557 591
spec 195 1 572
spec 592 467 593
= 1 1
= 1 192
imp 557 596
spec 581 1 582
spec 597 1 598
refl 1
law 600
mp 595 599 601
mp 590 594 602
mp 556 589 603
subst 466 469 311 555 604
spec 189 1 239
subst 465 403 311 605 606
mp 441 464 607
+ 55 467
+ 51 312
+ 609 610
+ 467 312
= 612 312
+ 474 321
= 614 321
+ 55 474
+ 51 321
+ 616 617
= 618 326
imp 615 619
imp 404 620
+ 482 335
= 622 8
+ 55 482
+ 51 335
+ 624 625
= 626 341
imp 623 627
imp 404 628
all 629
= 403 20
+ 493 350
= 632 8
+ 55 493
+ 51 350
+ 634 635
= 636 209
imp 633 637
imp 631 638
all 639
all 640
+ 361 1
+ 642 96
= 643 8
+ 55 642
+ 645 503
= 646 209
imp 644 647
imp 631 648
all 649
all 650
all 651
+ 55 111
+ 653 503
= 654 209
imp 203 655
imp 631 656
all 657
all 658
all 659
all 660
+ 54 199
= 662 20
+ 653 207
= 664 209
imp 203 665
imp 663 666
all 667
all 668
all 669
all 670
all 671
spec 218 54 239
spec 672 1 673
spec 661 467 674
spec 652 312 675
spec 641 54 676
spec 630 312 677
spec 621 0 678
mp 404 679 437
+ 527 406
= 681 406
imp 473 682
imp 318 683
= 472 8
= 681 341
imp 685 686
imp 318 687
all 688
= 681 209
imp 685 690
imp 346 691
all 692
all 693
+ 1 96
= 695 8
+ 527 366
= 697 209
imp 696 698
imp 346 699
all 700
all 701
all 702
spec 382 1 395
spec 703 1 704
spec 694 54 705
spec 689 1 706
spec 684 8 707
mp 318 708 401
mp 473 709 525
mp 613 680 710
= 8 610
= 0 609
+ 304 474
= 8 714
+ 714 0
= 220 716
imp 179 717
imp 715 718
= 96 0
= 227 11
imp 720 721
imp 40 722
all 723
spec 186 0 239
spec 185 8 725
spec 724 609 726
spec 719 610 727
= 0 714
= 714 0
add0 0
law 731
+ 0 467
+ 8 474
= 734 11
= 474 0
add0 1
law 737
= 474 2
spec 52 8 239
refl 467
law 741
subst 739 309 1 740 742
subst 736 472 1 738 743
refl 733
law 745
subst 735 467 1 744 746
+ 0 474
= 714 748
spec 56 0 239
refl 609
law 751
subst 749 55 0 750 752
subst 730 733 2 747 753
subst 730 2 0 732 754
subst 729 609 0 755 752
mp 713 728 756
+ 309 321
= 0 758
= 758 0
+ 1 8
spec 6 8 239
+ 1 312
+ 1 321
= 764 5
= 321 0
add0 8
law 767
= 321 2
spec 56 8 239
refl 312
law 771
subst 769 304 8 770 772
subst 766 249 8 768 773
refl 763
law 775
subst 765 312 8 774 776
+ 0 321
= 758 778
spec 52 0 239
refl 610
law 781
subst 779 51 1 780 782
subst 760 763 761 777 783
subst 760 761 8 762 784
subst 759 610 8 785 782
mp 712 757 786
subst 444 611 313 711 787
mp 440 608 788
subst 308 314 306 439 789
refl 294
law 791
subst 307 294 306 790 792
+ 51 305
+ 794 609
+ 305 467
= 796 305
+ 323 474
= 798 323
+ 51 323
+ 800 616
= 801 328
imp 799 802
imp 318 803
+ 334 54
+ 805 482
= 806 8
+ 51 805
+ 808 624
= 809 341
imp 807 810
imp 318 811
all 812
+ 349 54
+ 814 493
= 815 8
+ 51 814
+ 817 634
= 818 209
imp 816 819
imp 346 820
all 821
all 822
* 54 199
+ 824 54
+ 825 96
= 826 8
+ 51 825
+ 828 366
= 829 209
imp 827 830
imp 346 831
all 832
all 833
all 834
spec 382 305 395
spec 835 467 836
spec 823 54 837
spec 813 305 838
spec 804 0 839
mp 318 840 401
+ 408 527
= 842 408
imp 404 843
imp 404 844
= 842 341
imp 412 846
imp 404 847
all 848
= 842 209
imp 412 850
imp 631 851
all 852
all 853
+ 408 503
= 855 209
imp 423 856
imp 631 857
all 858
all 859
all 860
spec 661 54 674
spec 861 1 862
spec 854 54 863
spec 849 54 864
spec 845 8 865
mp 404 866 437
mp 404 867 437
mp 797 841 868
= 295 794
+ 309 323
= 243 871
+ 871 0
= 302 873
imp 88 874
imp 872 875
= 262 8
+ 262 20
= 878 11
imp 179 879
imp 877 880
all 881
= 281 8
+ 281 20
= 884 11
imp 179 885
imp 883 886
all 887
all 888
spec 186 295 239
spec 889 0 890
spec 882 794 891
spec 876 609 892
= 243 0
+ 54 249
+ 54 242
= 896 0
+ 311 610
+ 325 617
= 899 800
imp 324 900
imp 473 901
+ 338 625
= 903 487
imp 337 904
imp 473 905
all 906
+ 353 635
= 908 209
imp 352 909
imp 492 910
all 911
all 912
spec 510 312 520
spec 913 1 914
spec 907 305 915
spec 902 0 916
mp 473 917 525
mp 316 918 438
= 249 610
= 242 0
= 896 445
imp 921 922
imp 443 923
= 261 0
+ 54 261
= 926 11
imp 925 927
imp 449 928
all 929
spec 460 249 461
spec 930 311 931
spec 924 610 932
mp 441 933 588
+ 610 468
+ 312 467
= 936 312
+ 321 474
= 938 321
+ 617 477
= 940 617
imp 939 941
imp 473 942
+ 335 482
= 944 8
+ 625 485
= 946 487
imp 945 947
imp 473 948
all 949
+ 350 493
= 951 8
+ 635 496
= 953 209
imp 952 954
imp 492 955
all 956
all 957
+ 824 1
+ 959 96
= 960 8
+ 51 959
+ 962 503
= 963 209
imp 961 964
imp 492 965
all 966
all 967
all 968
spec 518 312 519
spec 969 467 970
spec 958 1 971
spec 950 312 972
spec 943 0 973
mp 473 974 525
+ 406 527
= 976 406
imp 473 977
imp 404 978
= 976 341
imp 685 980
imp 404 981
all 982
= 976 209
imp 685 984
imp 631 985
all 986
all 987
+ 406 503
= 989 209
imp 696 990
imp 631 991
all 992
all 993
all 994
spec 661 1 674
spec 995 1 996
spec 988 54 997
spec 983 1 998
spec 979 8 999
mp 404 1000 437
mp 473 1001 525
mp 937 975 1002
= 20 758
+ 758 0
= 242 1005
imp 557 1006
imp 1004 1007
= 261 11
imp 557 1009
imp 178 1010
all 1011
= 111 8
= 117 11
imp 179 1014
imp 1013 1015
all 1016
all 1017
spec 186 8 239
spec 1018 1 1019
spec 1012 610 1020
spec 1008 468 1021
mp 712 1022 786
mp 556 1023 603
subst 921 935 610 1003 1024
mp 920 934 1025
subst 897 898 794 919 1026
spec 189 249 239
subst 894 895 794 1027 1028
mp 870 893 1029
mp 713 1030 756
subst 303 795 306 869 1031
subst 303 306 294 793 1032
mp 300 301 1033
intro 1034
mp 260 298 1035
= 188 20
imp 1037 83
all 1038
imp 1039 83
= 188 96
imp 1041 83
all 1042
imp 1043 83
= 269 119
imp 1045 83
all 1046
imp 1047 83
imp 232 1048
imp 1044 1049
= 188 111
imp 1051 83
all 1052
imp 1053 83
+ 455 0
+ 111 8
= 1055 1056
imp 1057 83
all 1058
imp 1059 83
imp 92 1060
imp 1054 1061
all 1062
= 1055 119
imp 1064 83
all 1065
imp 1066 83
imp 92 1067
imp 1044 1068
all 1069
all 1070
spec 128 54 239
spec 1071 8 1072
spec 1063 16 1073
spec 1050 1 1074
mp 1040 1075 239
mp 225 1076 239
mp 256 1036 1077
mp 248 250 1078
intro 1079
mp 226 241 1080
intro 1081
gen 1082
gen 1083
intro 1084
v n7
* 1086 8
+ 1087 199
* 198 8
+ 1089 111
+ 1088 1090
= 1091 0
* 200 0
+ 1093 202
+ 1086 198
* 1095 8
+ 199 111
+ 1096 1097
= 1098 0
+ 70 202
* 96 8
+ 1101 1097
+ 1101 0
= 1102 1103
refl 1100
law 1105
subst 1104 202 8 239 1106
+ 64 1097
= 1098 1108
refl 1094
law 1110
subst 1109 200 20 239 1111
subst 1099 1100 209 1107 1112
* 0 199
* 0 198
+ 96 111
+ 1115 1116
+ 1114 1117
= 0 1098
+ 1114 1115
+ 1120 1116
* 8 198
* 8 1086
+ 1122 1123
+ 1124 0
+ 1123 0
+ 1122 1126
= 1125 1127
* 20 1086
+ 1129 8
+ 1130 0
+ 1129 11
= 1131 1132
all 1133
spec 26 1114 239
spec 1134 1115 1135
spec 1128 1116 1136
+ 1120 202
+ 1124 1097
= 1139 1125
+ 199 0
+ 0 199
= 1141 1142
spec 18 111 239
spec 1143 96 1144
refl 1138
law 1146
subst 1140 202 1116 1145 1147
+ 0 1097
= 1098 1149
= 1096 0
+ 199 198
* 1152 0
+ 198 1086
* 1154 8
= 1155 0
+ 206 204
+ 1089 1087
= 1158 0
+ 1114 204
+ 1122 1087
+ 1122 0
= 1161 1162
* 1086 0
* 0 1086
= 1164 1165
spec 66 198 239
spec 1166 0 1167
refl 1160
law 1169
subst 1163 204 1115 1168 1170
+ 0 1087
= 1158 1172
= 204 1115
spec 66 199 239
spec 1174 0 1175
refl 1157
law 1177
subst 1173 206 1114 1176 1178
subst 1159 1160 1120 1171 1179
* 1154 0
+ 204 1164
= 1181 1182
+ 1086 8
* 1184 0
+ 1164 59
= 1185 1186
all 1187
spec 80 199 239
spec 1188 198 1189
spec 1183 0 1190
subst 1156 1157 1120 1180 1191
= 1096 64
+ 1086 0
+ 0 1086
= 1194 1195
spec 18 198 239
spec 1196 199 1197
refl 1093
law 1199
subst 1193 200 1152 1198 1200
subst 1151 1153 1120 1192 1201
subst 1150 1093 1120 1202 1111
subst 1099 1138 1121 1148 1203
subst 1099 1121 1118 1137 1204
subst 1119 1094 1118 1205 1111
+ 1115 111
+ 1114 96
+ 1207 1208
+ 1123 199
+ 1122 111
+ 1210 1211
= 1212 0
+ 1114 1116
+ 1115 1214
+ 1123 1162
= 1216 1127
v n8
* 20 1218
+ 1219 11
+ 1219 0
+ 8 1221
= 1220 1222
all 1223
spec 37 1115 239
spec 1224 1114 1225
spec 1217 1116 1226
+ 111 1208
+ 1115 1228
+ 199 1211
+ 1123 1230
= 1231 1126
= 1230 0
+ 1114 202
+ 1122 1097
= 1235 1162
refl 1234
law 1237
subst 1236 202 1116 1145 1238
+ 199 1162
+ 1122 1141
= 1240 1241
+ 198 11
+ 198 0
+ 8 1244
= 1243 1245
all 1246
spec 37 111 239
spec 1247 1114 1248
spec 1242 96 1249
subst 1233 1234 1214 1239 1250
refl 1229
law 1252
subst 1232 1228 1214 1251 1253
+ 1210 0
+ 1123 1141
= 1255 1256
+ 1219 8
+ 1258 0
= 1259 1220
all 1260
spec 26 1115 239
spec 1261 111 1262
spec 1257 1208 1263
subst 1213 1229 1215 1254 1264
subst 1213 1215 1118 1227 1265
+ 1207 207
+ 1210 1090
= 1268 1255
+ 0 111
= 1090 1270
refl 207
law 1272
subst 1271 206 1114 1176 1273
refl 1267
law 1275
subst 1269 207 1208 1274 1276
+ 0 1090
= 1091 1278
= 1088 1142
refl 205
law 1281
subst 1280 204 1115 1168 1282
refl 208
law 1284
subst 1279 205 1207 1283 1285
subst 1092 1267 1209 1277 1286
subst 1092 1209 1118 1266 1287
subst 1092 1118 1094 1206 1288
subst 1092 1094 209 1113 1289
intro 1290
intro 1291
gen 1292
gen 1293
gen 1294
gen 1295
gen 1296
gen 1297
gen 1298
mp 219 1085 1299
intro 1300
+ 332 8
= 0 1302
= 1302 0
spec 6 0 239
= 1302 16
spec 52 20 239
refl 192
law 1308
subst 1306 191 1 1307 1309
subst 1304 5 0 1305 1310
subst 1303 192 0 1311 1309
subst 179 0 192 1312 239
intro 1313
gen 1314
gen 1315
gen 1316
mp 197 1301 1317
intro 1318
= 9 0
+ 0 54
spec 18 0 239
spec 17 54 1322
+ 8 54
= 0 1324
= 1324 0
s 2
= 295 147
refl 1327
law 1329
subst 1328 2 0 732 1330
addS 0 1
law 1332
subst 1326 1327 147 1331 1333
refl 1321
law 1335
subst 1325 1321 147 1334 1336
subst 1320 1321 188 1323 1337
gen 1338
mp 190 1319 1339
intro 1340
= 202 0
= 227 28
refl 220
law 1344
subst 1343 20 0 239 1345
+ 0 96
= 202 1347
refl 180
law 1349
subst 1348 96 8 239 1350
subst 1342 220 11 1346 1351
intro 1352
intro 1353
gen 1354
gen 1355
gen 1356
gen 1357
mp 187 1341 1358
intro 1359
= 0 8
imp 1361 83
spec 169 0 239
spec 168 8 1363
imp 105 83
= 11 96
imp 1366 83
all 1367
imp 1368 83
imp 1365 1369
spec 160 8 239
spec 1370 0 1371
mp 154 1372 239
mp 158 1364 1373
imp 179 105
spec 94 8 239
spec 1375 0 1376
refl 0
law 1378
subst 1361 0 8 239 1379
mp 88 1377 1380
mp 92 239 1381
intro 1382
mp 1362 1374 1383
intro 1384
gen 1385
gen 1386
mp 177 1360 1387
intro 1388
s 96
+ 1390 0
= 1391 20
imp 1392 83
all 1393
imp 1394 83
spec 152 0 239
mp 146 1396 239
s 111
+ 1398 0
= 1399 96
imp 1400 83
all 1401
imp 1402 83
spec 1401 0 239
+ 1398 8
= 1405 0
= 0 96
= 0 117
refl 119
law 1409
subst 1408 119 20 239 1410
refl 20
law 1412
subst 1407 20 119 1411 1413
= 1405 112
= 0 20
refl 8
law 1417
subst 1416 8 147 239 1418
+ 54 1347
+ 96 147
+ 111 9
= 0 1422
= 1422 0
+ 96 188
+ 54 8
+ 111 1426
= 1427 0
+ 54 97
+ 54 1056
= 1430 188
= 112 1270
spec 18 96 239
spec 1432 0 1433
refl 1429
law 1435
subst 1431 97 1347 1434 1436
+ 111 188
+ 54 112
= 1438 1439
+ 199 11
+ 8 1141
= 1441 1442
all 1443
spec 37 96 239
spec 1444 54 1445
spec 1440 0 1446
subst 1428 1429 1420 1437 1447
= 1422 112
refl 1421
law 1450
subst 1449 147 188 1338 1451
subst 1424 1425 1420 1448 1452
subst 1423 1421 1420 1453 1451
+ 422 0
+ 54 111
+ 1456 8
= 1457 0
+ 1456 0
= 1459 1439
+ 1426 0
+ 54 11
= 1461 1462
all 1463
spec 26 54 239
spec 1464 96 1465
spec 1460 0 1466
subst 1458 1429 1420 1437 1467
= 1405 16
= 1398 0
+ 96 54
spec 1432 54 1433
+ 111 54
= 0 1473
= 1473 0
= 281 147
add0 96
law 1477
refl 262
law 1479
subst 1476 261 96 1478 1480
addS 96 1
law 1482
subst 1475 262 1390 1481 1483
refl 1471
law 1485
subst 1474 1471 1390 1484 1486
subst 1470 1471 422 1472 1487
refl 1391
law 1489
subst 1469 1390 422 1488 1490
subst 1406 1455 1420 1468 1491
subst 1406 1420 1421 1454 1492
subst 1415 147 8 1419 1493
subst 1406 119 20 1414 1494
mp 1392 1404 1495
intro 1496
mp 1403 239 1497
intro 1498
gen 1499
mp 150 1397 1500
intro 1501
dne 1502
mp 1395 239 1503
intro 1504
= 96 97
subst 1361 0 1 239 1379
= 0 261
add0 20
law 1509
refl 242
law 1511
subst 1508 242 20 1510 1512
subst 1506 1 0 1507 1513
subst 720 28 8 239 1514
mp 40 239 1515
intro 1516
dne 1517
mp 1395 239 1518
intro 1519
mp 146 1505 1520
intro 1521
dne 1522
mp 1395 239 1523
intro 1524
gen 1525
mp 91 239 1526
intro 1527
dne 1528
intro 1529
intro 1530
gen 1531
gen 1532
mp 170 1389 1533
intro 1534
imp 166 83
= 11 130
imp 1537 83
all 1538
imp 1539 83
imp 1536 1540
all 1541
imp 160 1542
all 1543
imp 86 83
= 11 1
imp 1546 83
all 1547
imp 1548 83
imp 1545 1549
all 1550
ind 160
spec 86 0 239
mp 86 239 1553
intro 1554
dne 1555
intro 1556
gen 1557
mp 1551 1552 1558
= 28 1390
imp 1560 83
all 1561
imp 1562 83
= 11 1398
imp 1564 83
all 1565
imp 1566 83
spec 137 0 239
spec 136 20 1568
= 112 8
imp 1570 83
all 1571
imp 1572 83
imp 1573 83
= 11 111
imp 1575 83
all 1576
imp 1577 83
imp 1574 1578
spec 1579 0 239
= 1399 8
imp 1581 83
all 1582
imp 1583 83
= 1399 9
imp 1585 83
all 1586
imp 1587 83
imp 1573 1588
spec 137 20 239
spec 1589 0 1590
mp 105 1591 239
subst 1584 147 8 1419 1592
mp 1395 239 1593
intro 1594
mp 1365 1580 1595
mp 1369 1569 1596
subst 1567 147 8 1419 1597
mp 1563 239 1598
intro 1599
gen 1600
mp 150 1397 1601
intro 1602
dne 1603
mp 1540 239 1604
intro 1605
= 11 1390
imp 1607 83
all 1608
imp 1609 83
spec 86 9 239
subst 1610 1 0 1507 1611
mp 1540 239 1612
intro 1613
mp 146 1606 1614
intro 1615
dne 1616
intro 1617
gen 1618
intro 1619
gen 1620
mp 1544 1559 1621
mp 161 1535 1622
intro 1623
= 147 1
imp 1625 83
= 9 147
imp 1627 83
all 1628
imp 1629 83
imp 1626 1630
imp 152 1631
all 1632
imp 595 83
= 1 147
imp 1635 83
all 1636
imp 1637 83
imp 1634 1638
ind 152
mp 595 239 601
intro 1641
dne 1642
intro 1643
mp 1639 1640 1644
= 147 147
spec 1628 0 239
refl 147
law 1648
mp 1646 1647 1649
intro 1650
intro 1651
intro 1652
gen 1653
mp 1633 1645 1654
mp 153 1624 1655
intro 1656
nz 0
law 1658
+ 8 147
= 1660 249
+ 0 9
= 1662 2
= 9 1
imp 1663 1664
+ 0 130
= 1666 16
= 130 8
imp 1667 1668
all 1669
spec 49 147 239
spec 1670 1 1671
spec 1665 8 1672
+ 20 9
= 1674 0
+ 130 8
= 1676 0
= 0 242
refl 249
law 1679
subst 1678 249 8 768 1680
subst 1677 8 249 1681 239
= 0 1676
+ 455 8
= 1684 0
+ 54 21
= 1686 188
= 28 45
spec 18 8 239
spec 1688 0 1689
refl 1462
law 1691
subst 1687 11 16 1690 1692
+ 54 28
= 1055 1694
spec 1464 8 1465
spec 1695 0 1696
subst 1685 1462 294 1693 1697
= 1676 16
= 130 0
spec 1688 54 1689
+ 20 54
= 0 1702
= 1702 0
= 243 147
refl 295
law 1706
subst 1705 249 8 768 1707
addS 8 1
law 1709
subst 1704 295 9 1708 1710
refl 1324
law 1712
subst 1703 1324 9 1711 1713
subst 1700 1324 1426 1701 1714
refl 10
law 1716
subst 1699 9 1426 1715 1717
subst 1677 1461 294 1698 1718
subst 1683 10 294 1719 1717
+ 8 188
+ 20 1426
= 1722 0
+ 20 188
= 1724 1694
+ 96 11
+ 8 97
= 1726 1727
all 1728
spec 37 8 239
spec 1729 54 1730
spec 1725 0 1731
subst 1723 1462 294 1693 1732
= 1674 28
refl 1660
law 1735
subst 1734 147 188 1338 1736
subst 1675 1721 294 1733 1737
subst 1675 294 10 1720 1738
subst 1675 10 249 1682 1739
mp 1661 1673 1740
mp 1625 1659 1741
mp 83 239 1742
intro 1743
gen 1744
mp 141 239 1745
intro 1746
dne 1747
intro 1748
gen 1749
mp 144 1657 1750
intro 1751
= 1391 130
imp 1753 83
all 1754
imp 1755 83
spec 1754 0 239
+ 1390 8
= 1758 147
= 0 119
refl 28
law 1761
subst 1760 28 8 239 1762
subst 1416 8 28 1763 1418
= 1758 0
+ 54 45
s 28
s 119
= 0 1768
= 1768 0
+ 45 54
+ 8 96
+ 1772 54
= 1773 0
+ 0 455
= 1721 1462
spec 37 0 239
spec 36 54 1777
spec 1776 20 1778
+ 0 1702
+ 8 1471
= 1781 11
= 97 1347
spec 18 20 239
spec 1783 54 1784
refl 1780
law 1786
subst 1782 1702 455 1785 1787
+ 1772 0
= 1789 1727
spec 26 0 239
spec 25 20 1791
spec 1790 54 1792
subst 1774 1780 1775 1788 1793
subst 1774 1775 1766 1779 1794
s 45
= 0 1773
+ 45 1
s 1798
+ 1772 1
s 1800
= 1801 147
add0 45
law 1803
refl 1799
law 1805
subst 1802 1798 45 1804 1806
addS 45 1
law 1808
subst 1774 1799 1796 1807 1809
refl 1771
law 1811
subst 1797 1771 1796 1810 1812
= 1768 147
spec 1783 0 1784
refl 1767
law 1816
subst 1814 28 45 1815 1817
subst 1770 1796 1771 1813 1818
subst 1770 1771 1766 1795 1819
subst 1769 1767 1766 1820 1817
+ 422 8
= 1822 0
+ 54 119
= 1824 188
refl 1694
law 1826
subst 1825 28 45 1815 1827
= 1455 1429
spec 1464 20 1465
spec 1829 0 1830
subst 1823 1694 1766 1828 1831
= 1758 16
= 1390 0
= 0 1471
= 1471 0
= 262 147
refl 243
law 1838
subst 1837 242 20 1510 1839
addS 20 1
law 1841
subst 1836 243 130 1840 1842
refl 1702
law 1844
subst 1835 1702 130 1843 1845
subst 1834 1702 455 1785 1846
refl 131
law 1848
subst 1833 130 455 1847 1849
subst 1765 1055 1766 1832 1850
subst 1765 1766 1767 1821 1851
subst 1759 28 8 1764 1852
mp 132 1757 1853
intro 1854
mp 1756 239 1855
intro 1856
gen 1857
mp 91 239 1858
intro 1859
dne 1860
intro 1861
gen 1862
gen 1863
mp 138 1752 1864
intro 1865
+ 199 96
+ 1867 0
= 1868 117
imp 1869 83
all 1870
imp 1871 83
+ 198 111
+ 1873 0
= 1874 1867
imp 1875 83
all 1876
imp 1877 83
+ 1867 11
= 1879 117
spec 1876 11 239
+ 1873 21
= 1882 1347
+ 199 8
= 0 199
+ 198 20
= 0 1886
refl 1884
law 1888
subst 1887 1884 111 239 1889
refl 111
law 1891
subst 1885 111 1884 1890 1892
+ 1886 0
= 1882 1894
= 0 1056
refl 97
law 1897
subst 1896 97 20 239 1898
subst 1407 20 97 1899 1413
= 1882 0
+ 96 199
+ 8 1902
+ 0 1903
+ 1884 97
+ 1886 1056
= 0 1906
= 1906 0
+ 8 199
+ 1909 1347
+ 20 198
+ 8 111
+ 1911 1912
= 1913 0
+ 0 1902
+ 8 1915
spec 1729 0 1730
spec 35 1902 1917
+ 199 1347
+ 8 1919
+ 198 1912
+ 20 1921
= 1922 28
= 1921 0
+ 0 1867
+ 8 1873
= 1926 11
+ 0 198
= 1244 1928
spec 18 199 239
spec 1929 96 1930
refl 1925
law 1932
subst 1927 1867 1902 1931 1933
+ 1086 11
+ 8 1194
= 1935 1936
all 1937
spec 37 199 239
spec 1938 0 1939
spec 1246 96 1940
subst 1924 1925 1915 1934 1941
refl 1920
law 1943
subst 1923 1919 1915 1942 1944
+ 1911 0
+ 20 1244
= 1946 1947
+ 119 0
= 1949 1726
all 1950
spec 26 8 239
spec 1951 199 1952
spec 1948 1347 1953
subst 1914 1920 1916 1945 1954
subst 1914 1916 1904 1918 1955
+ 1909 97
+ 1911 1056
= 1958 1946
refl 1957
law 1960
subst 1959 97 1347 1434 1961
+ 0 1056
= 1906 1963
spec 1929 8 1930
refl 1905
law 1966
subst 1964 1884 1909 1965 1967
subst 1908 1957 1910 1962 1968
subst 1908 1910 1904 1956 1969
subst 1907 1905 1904 1970 1967
+ 1902 16
+ 111 198
+ 1973 220
= 1974 0
+ 0 1909
+ 96 1976
+ 8 1911
+ 111 1978
= 1979 0
+ 96 1909
+ 0 1981
+ 111 1911
+ 8 1983
= 1984 11
+ 111 28
+ 20 112
= 1986 1987
spec 1444 8 1445
spec 1988 199 1989
refl 1982
law 1991
subst 1985 1981 1903 1990 1992
+ 111 11
+ 8 112
= 1994 1995
spec 1444 0 1445
spec 1996 1909 1997
subst 1980 1982 1904 1993 1998
+ 199 16
+ 96 2000
+ 198 220
+ 111 2002
= 2003 112
= 2002 0
+ 0 1884
+ 8 1886
= 2007 11
refl 2006
law 2009
subst 2008 1884 1909 1965 2010
spec 1246 8 1940
subst 2005 2006 1976 2011 2012
refl 2001
law 2014
subst 2004 2000 1976 2013 2015
+ 1973 0
+ 111 1244
= 2017 2018
+ 1884 0
= 2020 1441
all 2021
spec 26 96 239
spec 2022 199 2023
spec 2019 16 2024
subst 1975 2001 1977 2016 2025
subst 1975 1977 1904 1999 2026
+ 1902 11
+ 1973 21
= 2029 2017
refl 2028
law 2031
subst 2030 11 16 1690 2032
+ 0 21
= 1882 2034
refl 1879
law 2036
subst 2035 1867 1902 1931 2037
subst 1901 2028 1972 2033 2038
subst 1901 1972 1904 2027 2039
subst 1901 1904 1905 1971 2040
subst 1895 97 20 1900 2041
subst 1883 1884 111 1893 2042
mp 1880 1881 2043
intro 2044
mp 1878 239 2045
intro 2046
gen 2047
mp 100 239 2048
intro 2049
dne 2050
mp 1872 239 2051
intro 2052
gen 2053
mp 115 239 2054
intro 2055
dne 2056
intro 2057
intro 2058
gen 2059
gen 2060
gen 2061
gen 2062
mp 129 1866 2063
intro 2064
= 112 20
imp 2066 83
all 2067
imp 2068 83
= 1141 96
imp 2070 83
all 2071
imp 2072 83
= 1994 20
spec 2071 11 239
+ 199 21
= 2076 0
= 2076 16
= 0 111
+ 199 20
= 0 2080
refl 1056
law 2082
subst 2081 1056 96 239 2083
refl 96
law 2085
subst 2079 96 1056 2084 2086
+ 0 1912
+ 1056 0
+ 2080 8
= 0 2090
= 2090 0
+ 1912 0
+ 20 199
+ 2094 8
= 2095 0
+ 8 1270
spec 35 111 1917
+ 20 1884
= 2099 28
spec 1143 0 1144
refl 1995
law 2102
subst 2100 112 1270 2101 2103
+ 2094 0
+ 20 1141
= 2105 2106
spec 1951 111 1952
spec 2107 0 2108
subst 2096 1995 2097 2104 2109
subst 2096 2097 2088 2098 2110
= 2090 16
spec 1143 8 1144
refl 2089
law 2114
subst 2112 1056 1912 2113 2115
subst 2092 2093 2088 2111 2116
subst 2091 2089 2088 2117 2115
+ 111 16
+ 199 220
= 2120 0
+ 8 2080
= 2122 11
refl 1963
law 2124
subst 2123 1056 1912 2113 2125
spec 1247 0 1248
spec 1443 8 2127
subst 2121 1963 2088 2126 2128
= 2076 1141
refl 1994
law 2131
subst 2130 11 16 1690 2132
subst 2077 2119 2088 2129 2133
subst 2077 2088 2089 2118 2134
subst 2078 1056 96 2087 2135
subst 2077 97 20 1900 2136
mp 2074 2075 2137
intro 2138
mp 2073 239 2139
intro 2140
gen 2141
mp 100 239 2142
intro 2143
dne 2144
mp 2069 239 2145
intro 2146
gen 2147
mp 100 239 2148
intro 2149
dne 2150
intro 2151
intro 2152
gen 2153
gen 2154
gen 2155
mp 110 2065 2156
intro 2157
= 249 0
spec 90 1 239
subst 921 8 0 239 768
mp 2159 2160 2161
intro 2162
intro 2163
gen 2164
gen 2165
mp 95 2158 2166
intro 2167
spec 84 0 239
mp 6 2169 1305
intro 2170
gen 2171
mp 87 2168 2172
intro 2173
* 180 8
= 2175 0
* 0 21
* 8 180
= 2178 0
* 0 20
+ 2180 64
* 8 96
* 8 20
+ 2182 2183
= 2184 0
+ 70 64
+ 1101 2183
= 2187 1103
spec 66 0 239
spec 65 8 2189
refl 2186
law 2191
subst 2188 64 59 2190 2192
+ 0 2183
= 2184 2194
spec 65 20 2189
refl 2181
law 2197
subst 2195 2180 70 2196 2198
subst 2185 2186 77 2193 2199
* 8 97
+ 2182 59
= 2201 2202
spec 74 0 239
spec 73 20 2204
spec 2203 8 2205
subst 2179 2181 77 2200 2206
* 180 0
* 0 180
= 2208 2209
spec 66 21 239
spec 2210 0 2211
subst 2176 2177 77 2207 2212
gen 2213
gen 2214
gen 2215
mp 81 2174 2216
intro 2217
* 20 1660
* 20 147
+ 69 2220
= 2219 2221
imp 72 2222
all 2223
* 8 2
* 8 1
+ 59 2226
= 2225 2227
ind 72
* 20 249
= 2230 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2234 2235
* 20 1
= 0 2237
mul0 8
law 2239
refl 2226
law 2241
subst 2238 2226 1 2240 2242
refl 2233
law 2244
subst 2236 1 2226 2243 2245
= 0 2234
add0 59
law 2248
subst 2247 2233 59 2249 2245
subst 2232 2233 2227 2246 2250
= 2230 70
refl 2225
law 2253
subst 2252 2 0 732 2254
subst 2231 59 2227 2251 2255
mp 2228 2229 2256
* 96 1674
= 2258 0
* 20 12
s 21
* 96 2261
= 2262 0
+ 68 20
* 96 21
+ 2265 96
= 2266 0
+ 71 20
* 96 20
+ 2269 1101
+ 2270 96
= 2271 0
+ 70 20
+ 69 2273
+ 1101 96
+ 2269 2275
+ 2269 0
= 2276 2277
* 96 9
= 0 2279
mulS 20 0
law 2281
refl 2220
law 2283
subst 2280 2220 2273 2282 2284
refl 2274
law 2286
subst 2278 2273 2220 2285 2287
+ 2270 0
+ 2269 1103
= 2289 2290
* 111 96
+ 2292 8
+ 2293 0
+ 2292 11
= 2294 2295
all 2296
spec 26 69 239
spec 2297 70 2298
spec 2291 20 2299
subst 2272 2274 2221 2288 2300
= 2266 1347
refl 2264
law 2303
subst 2302 68 71 239 2304
subst 2267 2268 2221 2301 2305
mulS 20 11
law 2307
subst 2263 2264 2221 2306 2308
* 96 0
= 2258 2310
addS 8 0
law 2312
refl 2219
law 2314
subst 2311 1660 12 2313 2315
subst 2259 2260 2221 2309 2316
intro 2317
gen 2318
mp 2224 2257 2319
gen 2320
gen 2321
mp 75 2218 2322
intro 2323
* 8 147
* 147 8
= 2325 2326
imp 65 2327
all 2328
* 0 1
= 2330 51
ind 65
= 2226 0
= 0 309
refl 51
law 2335
subst 2334 51 1 780 2336
mul0 0
law 2338
subst 2333 1 51 2337 2339
mp 2331 2332 2340
* 20 9
= 2342 0
+ 59 8
+ 69 20
= 2345 0
+ 64 8
* 9 20
= 0 2348
spec 62 0 239
spec 61 8 2350
refl 2326
law 2352
subst 2349 2326 2347 2351 2353
= 2345 45
refl 2344
law 2356
subst 2355 59 64 239 2357
subst 2346 2347 2326 2354 2358
mulS 8 0
law 2360
subst 2343 2344 2326 2359 2361
intro 2362
gen 2363
mp 2329 2341 2364
gen 2365
mp 67 2324 2366
intro 2367
* 9 147
+ 2325 147
= 2369 2370
imp 61 2371
all 2372
* 147 1
+ 2330 1
= 2374 2375
ind 61
* 9 1
= 2378 0
+ 2226 1
= 0 2380
add0 2330
law 2382
refl 2375
law 2384
subst 2381 2375 2330 2383 2385
= 0 2226
refl 2330
law 2388
subst 2387 2330 1 2339 2389
subst 557 2330 2375 2386 2390
mul0 147
law 2392
subst 2379 1 2375 2391 2393
mp 2376 2377 2394
* 130 9
= 2396 0
+ 58 9
* 130 8
+ 2399 130
= 2400 0
+ 60 9
+ 69 8
+ 2403 130
= 2404 0
+ 60 8
s 2406
+ 2403 20
s 2408
= 2409 0
+ 2344 0
s 2411
+ 2345 8
s 2413
= 2414 0
+ 2344 147
+ 2345 9
= 2417 1662
= 0 2342
refl 2325
law 2420
subst 2419 2325 2344 2361 2421
refl 2416
law 2423
subst 2418 2344 2325 2422 2424
= 0 2417
addS 2344 0
law 2427
subst 2426 2416 2412 2428 2424
subst 2415 2416 2370 2425 2429
= 2409 147
+ 2403 0
+ 2235 8
= 2432 2433
+ 2269 8
+ 2435 0
+ 2277 8
= 2436 2437
all 2438
spec 32 59 239
spec 2439 0 2440
spec 2434 8 2441
refl 2407
law 2443
subst 2431 2406 2411 2442 2444
subst 2410 2412 2370 2430 2445
addS 60 8
law 2447
subst 2405 2407 2370 2446 2448
= 2400 1666
refl 2398
law 2451
subst 2450 58 60 239 2452
subst 2401 2402 2370 2449 2453
mulS 9 0
law 2455
subst 2397 2398 2370 2454 2456
intro 2457
gen 2458
mp 2373 2395 2459
gen 2460
mp 63 2368 2461
intro 2462
* 54 147
= 2464 147
imp 56 2465
all 2466
* 54 1
= 2468 1
ind 56
mul0 54
law 2471
mp 2469 2470 2472
* 54 9
= 2474 0
= 305 0
s 406
s 312
= 2478 0
s 55
s 304
= 2481 147
refl 2480
law 2483
subst 2482 55 0 239 2484
= 2478 147
add0 55
law 2487
refl 2477
law 2489
subst 2486 406 55 2488 2490
subst 2479 2480 147 2485 2491
addS 55 1
law 2493
subst 2476 2477 147 2492 2494
mulS 54 0
law 2496
subst 2475 408 147 2495 2497
intro 2498
gen 2499
mp 2467 2473 2500
mp 57 2463 2501
intro 2502
* 1 147
= 2504 1
imp 52 2505
all 2506
* 1 1
= 2508 1
ind 52
mul0 1
law 2511
mp 2509 2510 2512
* 1 9
= 2514 0
= 467 0
add0 51
law 2517
subst 2516 51 1 239 2518
mulS 1 0
law 2520
subst 2515 527 1 2519 2521
intro 2522
gen 2523
mp 2507 2513 2524
mp 53 2503 2525
intro 2526
= 97 28
= 96 20
imp 2528 2529
= 112 11
imp 2531 1013
all 2532
spec 43 20 239
spec 2533 8 2534
spec 2530 0 2535
= 119 0
= 1772 0
spec 17 8 1322
subst 2538 16 11 2539 239
subst 2537 45 11 2540 1815
mp 39 2536 2541
intro 2542
gen 2543
gen 2544
gen 2545
mp 50 2527 2546
intro 2547
+ 20 147
= 2549 1660
imp 2550 40
imp 41 2551
all 2552
= 249 2
imp 2554 88
ind 41
subst 921 2 0 732 239
subst 179 249 0 2557 1681
intro 2558
mp 2555 2556 2559
= 1767 12
inj 28 11
law 2562
+ 96 9
= 2564 0
subst 2565 1660 12 2313 239
= 0 2564
addS 20 0
law 2568
refl 2549
law 2570
subst 2567 2549 1767 2569 2571
subst 1770 2549 12 2566 2572
mp 2561 2563 2573
mp 39 239 2574
intro 2575
intro 2576
gen 2577
mp 2553 2560 2578
gen 2579
gen 2580
mp 44 2548 2581
intro 2582
+ 96 21
= 2584 0
+ 180 8
= 2586 0
+ 20 97
= 228 2588
spec 1951 20 1952
spec 2589 0 2590
= 2586 16
spec 1783 8 1784
refl 22
law 2594
subst 2592 21 220 2593 2595
subst 2587 221 34 2591 2596
= 0 2586
+ 180 0
+ 96 28
= 2599 2600
= 2089 1994
all 2602
spec 26 20 239
spec 2603 8 2604
spec 2601 0 2605
subst 2598 22 23 2606 2595
subst 2585 22 34 2597 2607
gen 2608
gen 2609
gen 2610
mp 38 2583 2611
intro 2612
+ 20 16
+ 119 20
= 0 2615
spec 2603 0 2604
spec 1950 8 2617
refl 29
law 2619
subst 2616 29 2614 2618 2620
= 2584 97
refl 23
law 2623
subst 2622 11 16 1690 2624
subst 2585 2614 29 2621 2625
subst 2587 23 29 2626 2606
gen 2627
gen 2628
gen 2629
mp 33 2613 2630
intro 2631
+ 21 147
+ 20 1660
= 2633 2634
imp 24 2635
all 2636
+ 11 1
+ 8 2
= 2638 2639
ind 24
+ 21 1
= 2642 0
= 21 28
= 0 249
refl 2
law 2646
subst 2645 2 0 732 2647
refl 11
law 2649
subst 2644 0 2 2648 2650
add0 11
law 2652
subst 2643 11 2639 2651 2653
mp 2640 2641 2654
+ 180 9
= 2656 0
s 22
s 2586
= 2659 0
s 23
s 2584
= 2662 0
+ 20 12
+ 96 2261
= 2665 97
= 0 1674
subst 2667 1660 12 2313 1736
refl 2664
law 2669
subst 2666 12 1660 2668 2670
= 0 2665
addS 20 11
law 2673
subst 2672 2664 2661 2674 2670
subst 2663 2664 2634 2671 2675
= 2659 147
refl 2658
law 2678
subst 2677 22 23 239 2679
subst 2660 2661 2634 2676 2680
addS 21 0
law 2682
subst 2657 2658 2634 2681 2683
intro 2684
gen 2685
mp 2637 2655 2686
gen 2687
gen 2688
mp 27 2632 2689
intro 2690
+ 147 8
= 1660 2692
imp 17 2693
all 2694
= 2 5
ind 17
= 0 761
refl 5
law 2699
subst 2698 5 0 1305 2700
subst 2159 0 5 2701 732
mp 2696 2697 2702
= 2261 0
s 16
+ 9 20
= 0 2706
spec 14 0 239
spec 13 8 2708
refl 2692
law 2710
subst 2707 2692 2705 2709 2711
= 2261 147
refl 12
law 2714
subst 2713 11 16 239 2715
subst 2704 2705 2692 2712 2716
subst 1675 12 2692 2717 2313
intro 2718
gen 2719
mp 2695 2703 2720
gen 2721
mp 19 2691 2722
intro 2723
+ 9 147
s 1660
= 2725 2726
imp 13 2727
all 2728
+ 147 1
= 2730 1327
ind 13
+ 9 1
= 2733 0
subst 1627 0 2 2648 1649
add0 147
law 2736
subst 2734 147 1327 2735 2737
mp 2731 2732 2738
+ 130 9
= 2740 0
s 10
s 1676
= 2743 0
s 12
s 2261
= 2746 147
refl 2745
law 2748
subst 2747 12 1660 2668 2749
= 2743 147
refl 2742
law 2752
subst 2751 10 12 239 2753
subst 2744 2745 2726 2750 2754
addS 9 0
law 2756
subst 2741 2742 2726 2755 2757
intro 2758
gen 2759
mp 2729 2739 2760
gen 2761
mp 15 2724 2762
intro 2763
+ 1 147
= 2765 147
imp 6 2766
all 2767
ind 6
mp 473 2769 738
+ 1 9
= 2771 0
s 5
s 761
= 2774 147
refl 2773
law 2776
subst 2775 5 0 239 2777
addS 1 0
law 2779
subst 2772 2773 147 2778 2780
intro 2781
gen 2782
mp 2768 2770 2783
mp 7 2764 2784
intro 2785
gen 732
mp 4 2786 2787"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (n1 + n0)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = (n1 + n0)))))) :=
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
