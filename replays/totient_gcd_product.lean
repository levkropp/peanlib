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
  peanis_table% "v n5
v n0
* 0 1
v n7
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n6
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n8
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
z
s 38
+ 39 1
* 39 14
s 41
= 40 42
imp 43 5
all 44
imp 45 5
v n2
* 1 42
+ 48 38
= 47 49
imp 50 5
all 51
imp 52 5
imp 53 5
imp 46 54
imp 55 5
s 47
+ 57 1
v n9
= 58 59
imp 60 5
all 61
imp 62 5
s 14
+ 64 1
v n3
* 57 66
s 67
= 65 68
imp 69 5
all 70
imp 71 5
v n4
* 1 68
+ 74 14
= 73 75
imp 76 5
all 77
imp 78 5
imp 79 5
imp 72 80
imp 81 5
v n10
= 15 83
imp 84 5
all 85
imp 86 5
= 15 66
imp 88 5
all 89
imp 90 5
= 1 39
imp 91 92
imp 87 93
all 94
s 64
+ 96 1
s 57
* 98 66
s 99
= 97 100
imp 101 5
all 102
imp 103 5
* 1 100
+ 105 64
= 73 106
imp 107 5
all 108
imp 109 5
imp 110 5
imp 104 111
imp 112 5
imp 95 113
imp 95 5
= 65 100
imp 116 5
all 117
imp 118 5
+ 105 14
= 73 120
imp 121 5
all 122
imp 123 5
imp 124 5
imp 119 125
imp 126 5
imp 115 127
imp 128 5
imp 114 129
imp 130 5
imp 82 131
imp 63 132
all 133
all 134
s 9
+ 136 1
s 3
* 138 14
s 139
= 137 140
imp 141 5
all 142
imp 143 5
* 1 140
+ 145 9
= 47 146
imp 147 5
all 148
imp 149 5
imp 150 5
imp 144 151
imp 152 5
imp 153 5
imp 135 154
imp 155 5
imp 156 5
imp 56 157
imp 158 5
imp 159 5
all 160
imp 161 5
imp 162 5
all 163
imp 164 5
v n11
* 166 83
= 58 167
imp 168 5
all 169
imp 170 5
v n12
* 172 166
= 15 173
imp 174 5
all 175
imp 176 5
imp 177 93
all 178
imp 179 113
imp 179 5
imp 181 127
imp 182 5
imp 180 183
imp 184 5
imp 82 185
imp 171 186
all 187
all 188
s 0
+ 190 1
* 59 16
s 192
* 193 14
s 194
= 191 195
imp 196 5
all 197
imp 198 5
* 1 195
+ 200 0
= 47 201
imp 202 5
all 203
imp 204 5
imp 205 5
imp 199 206
imp 207 5
imp 208 5
imp 189 209
imp 210 5
imp 211 5
imp 56 212
imp 213 5
imp 214 5
all 215
imp 216 5
imp 217 5
all 218
imp 219 5
= 58 166
imp 221 5
all 222
imp 223 5
= 15 172
imp 225 5
all 226
imp 227 5
imp 228 93
all 229
imp 230 113
imp 230 5
imp 232 127
imp 233 5
imp 231 234
imp 235 5
imp 82 236
imp 224 237
all 238
all 239
s 73
+ 241 1
s 59
* 243 14
s 244
= 242 245
imp 246 5
all 247
imp 248 5
* 1 245
+ 250 73
= 47 251
imp 252 5
all 253
imp 254 5
imp 255 5
imp 249 256
imp 257 5
imp 258 5
imp 240 259
imp 260 5
imp 261 5
imp 56 262
imp 263 5
imp 264 5
all 265
imp 266 5
imp 267 5
all 268
imp 269 5
= 58 83
imp 271 5
all 272
imp 273 5
= 15 166
imp 275 5
all 276
imp 277 5
imp 278 93
all 279
imp 280 113
imp 280 5
imp 282 127
imp 283 5
imp 281 284
imp 285 5
imp 82 286
imp 274 287
all 288
all 289
s 66
+ 291 1
s 16
* 293 14
s 294
= 292 295
imp 296 5
all 297
imp 298 5
* 1 295
+ 300 66
= 47 301
imp 302 5
all 303
imp 304 5
imp 305 5
imp 299 306
imp 307 5
imp 308 5
imp 290 309
imp 310 5
imp 311 5
imp 56 312
imp 313 5
imp 314 5
all 315
imp 316 5
imp 317 5
all 318
imp 319 5
* 66 47
* 15 73
= 321 322
imp 320 323
imp 270 324
imp 220 325
imp 165 326
imp 37 327
all 328
all 329
all 330
all 331
all 332
all 333
all 334"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
= 7 69
imp 549 89
all 550
imp 551 89
imp 207 552
imp 521 553
all 554
all 555
imp 231 89
all 557
imp 558 89
imp 559 206
all 560
imp 258 258
imp 102 562
all 563
imp 564 89
imp 92 565
imp 566 89
imp 567 89
imp 102 568
imp 569 89
all 570
imp 302 212
all 572
= 298 6
imp 574 89
all 575
imp 576 89
all 577
= 7 394
imp 579 89
all 580
imp 581 89
* 394 1
+ 583 5
= 584 17
imp 585 89
all 586
imp 587 89
imp 588 89
imp 582 589
imp 590 89
imp 591 89
all 592
imp 593 89
all 594
all 595
= 7 127
imp 597 89
all 598
imp 599 89
+ 69 1
= 601 127
imp 602 89
imp 600 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 302 611
all 612
all 613
= 17 0
= 1 127
imp 615 616
= 298 127
imp 618 89
all 619
imp 620 89
+ 330 5
= 622 142
imp 623 89
all 624
imp 625 89
imp 626 89
imp 600 627
imp 628 89
imp 621 629
imp 630 89
imp 617 631
imp 632 89
imp 605 633
all 634
all 635
all 636
all 637
imp 292 515
+ 70 5
= 640 127
imp 641 89
all 642
imp 643 89
imp 644 89
imp 317 645
imp 646 89
imp 443 647
imp 648 89
imp 639 649
imp 650 89
imp 651 89
all 652
imp 653 89
all 654
all 655
= 59 142
imp 657 89
all 658
imp 659 89
imp 510 258
imp 660 661
all 662
imp 663 89
imp 258 664
imp 665 89
imp 666 89
imp 510 667
imp 668 89
imp 660 258
imp 510 670
all 671
imp 672 89
imp 510 673
imp 674 89
imp 675 89
imp 258 676
imp 677 89
imp 669 678
all 679
all 680
all 681
= 330 18
imp 683 89
all 684
imp 685 89
imp 686 338
imp 334 687
all 688
all 689
all 690
imp 686 334
imp 338 692
all 693
all 694
all 695
+ 17 163
+ 0 330
= 697 698
imp 699 89
all 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 705 291
all 706
all 707
v n5
* 709 5
+ 142 710
* 709 1
+ 127 712
= 711 713
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
+ 127 710
+ 17 712
= 721 722
imp 723 89
all 724
imp 725 89
imp 726 89
all 727
imp 728 89
= 711 722
imp 730 89
all 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 729 736
imp 720 737
all 738
all 739
all 740
all 741
* 142 5
+ 127 743
* 142 1
+ 17 745
= 744 746
imp 747 89
all 748
imp 749 89
imp 750 89
all 751
imp 752 89
+ 17 743
+ 127 745
= 754 755
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 753 762
all 763
all 764
all 765
= 745 127
imp 767 89
all 768
imp 769 89
imp 753 729
imp 770 771
all 772
all 773
all 774
all 775
imp 291 705
all 777
all 778
= 59 709
imp 780 89
all 781
imp 782 89
imp 783 258
imp 660 784
all 785
imp 786 89
imp 660 787
imp 788 89
imp 789 89
imp 510 790
imp 791 89
imp 510 784
all 793
imp 794 89
imp 660 795
imp 796 89
imp 797 89
imp 258 798
imp 799 89
imp 792 800
imp 720 801
all 802
all 803
all 804
all 805
imp 615 292
= 7 142
imp 808 89
all 809
imp 810 89
* 127 17
+ 812 1
= 813 142
imp 814 89
imp 811 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 621 820
imp 821 89
imp 807 822
imp 823 89
imp 605 824
all 825
all 826
all 827
all 828
imp 292 206
imp 443 608
imp 831 89
imp 830 832
imp 833 89
imp 834 89
all 835
imp 836 89
all 837
all 838
s 709
= 435 840
imp 841 89
all 842
imp 843 89
* 434 5
+ 845 127
= 846 709
* 434 1
+ 848 17
= 849 709
imp 850 219
imp 847 851
imp 844 852
all 853
all 854
all 855
all 856
all 857
all 858
= 480 709
imp 860 89
all 861
imp 862 89
* 142 127
+ 864 17
= 865 709
imp 866 89
imp 863 867
imp 868 89
= 7 709
imp 870 89
all 871
imp 872 89
+ 743 1
= 874 709
imp 875 89
imp 873 876
imp 877 89
= 127 5
= 17 1
imp 880 89
imp 879 881
imp 882 89
imp 878 883
imp 869 884
all 885
all 886
all 887
all 888
all 889
all 890
imp 633 605
imp 824 892
imp 621 893
all 894
all 895
all 896
all 897
imp 633 602
imp 824 899
all 900
all 901
all 902
all 903
+ 142 330
= 697 905
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 651 912
all 913
all 914
all 915
= 127 0
= 5 17
imp 917 918
= 298 142
imp 920 89
all 921
imp 922 89
= 184 142
imp 924 89
all 925
imp 926 89
+ 745 17
= 928 127
imp 929 89
all 930
imp 931 89
imp 932 89
imp 927 933
imp 934 89
imp 923 935
imp 936 89
imp 919 937
imp 938 89
imp 783 670
all 940
imp 941 89
imp 510 942
imp 943 89
imp 944 89
imp 660 945
imp 946 89
imp 800 947
imp 939 948
all 949
all 950
all 951
all 952
= 25 127
imp 954 89
all 955
imp 956 89
imp 669 89
all 958
imp 959 89
imp 957 960
all 961
all 962
all 963
all 960
all 965
* 51 5
s 967
= 298 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 0
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
= 184 0
imp 982 89
all 983
imp 984 89
* 183 127
s 986
= 7 987
imp 988 89
all 989
imp 990 89
* 1 987
+ 992 5
= 142 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 991 998
imp 999 89
v n6
= 59 1001
imp 1002 89
all 1003
imp 1004 89
imp 510 259
imp 1005 1006
all 1007
s 6
+ 1009 1
s 183
* 1011 127
s 1012
= 1010 1013
imp 1014 89
all 1015
imp 1016 89
* 1 1013
+ 1018 6
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1017 1024
imp 1025 89
imp 1008 1026
imp 1008 89
= 7 1013
imp 1029 89
all 1030
imp 1031 89
+ 1018 5
= 142 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 1028 1040
imp 1041 89
imp 1027 1042
imp 1043 89
imp 1000 1044
imp 985 1045
all 1046
all 1047
imp 981 89
imp 1048 1049
imp 1050 89
imp 1051 89
imp 981 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
all 1060
= 298 69
imp 1062 89
all 1063
imp 1064 89
imp 302 1065
imp 443 1066
all 1067
all 1068
= 330 69
imp 1070 89
all 1071
imp 1072 89
imp 334 1073
all 1074
all 1075
all 1076
= 8 127
imp 1078 89
all 1079
imp 1080 89
imp 1081 258
imp 302 1082
all 1083
imp 136 89
imp 1084 1085
imp 1086 89
imp 1087 89
imp 302 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
all 1093
all 1094
* 987 1
+ 1096 5
= 1097 142
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 991 1102
imp 1103 89
imp 1104 1000
all 1105
all 1106
all 1107
all 1108
imp 1000 89
all 1110
imp 1111 89
all 1112
all 1113
all 1114
* 5 365
s 1116
= 58 1117
imp 1118 89
all 1119
imp 1120 89
imp 302 1121
all 1122
* 812 59
* 163 70
= 1124 1125
all 1126
all 1127
all 1128
all 1129
= 8 142
imp 1131 89
all 1132
imp 1133 89
imp 1134 783
imp 302 1135
all 1136
* 183 709
s 1138
* 1139 5
* 394 709
s 1141
* 1142 1
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 317 1151
imp 957 1152
imp 1137 1153
imp 923 1154
all 1155
all 1156
all 1157
all 1158
s 70
* 5 1160
+ 1161 1
* 17 1162
s 1163
s 69
* 1165 1160
= 1164 1166
all 1167
all 1168
all 1169
imp 219 510
imp 302 1171
all 1172
* 6 142
s 1174
* 1175 1
* 394 142
s 1177
* 1178 17
s 1179
= 1176 1180
imp 1181 89
all 1182
imp 1183 89
imp 600 1184
all 1185
imp 1186 89
all 1187
imp 1188 89
imp 1173 1189
imp 443 1190
all 1191
all 1192
s 583
+ 812 5
* 1194 1195
+ 17 1196
* 1 1195
+ 1198 17
* 1199 394
+ 1200 5
= 1197 1201
all 1202
all 1203
all 1204
all 1205
= 184 1178
imp 1207 89
all 1208
imp 1209 89
* 1 1178
+ 1211 17
= 709 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
* 1178 1
= 1220 5
imp 1221 89
all 1222
imp 1223 89
+ 709 5
= 1225 1212
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1210 1230
imp 1231 89
imp 1224 1232
imp 1219 1233
all 1234
all 1235
all 1236
all 1237
all 1238
imp 1081 660
imp 302 1240
all 1241
= 5 1212
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1210 1247
imp 1248 89
= 184 709
imp 1250 89
all 1251
imp 1252 89
* 183 1001
s 1254
= 7 1255
imp 1256 89
all 1257
imp 1258 89
v n7
* 1 1255
+ 1261 5
= 1260 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1259 1267
imp 1268 89
= 127 1262
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1259 1274
imp 1275 89
imp 1269 1276
imp 1253 1277
all 1278
all 1279
imp 1280 89
imp 1249 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1081 1286
imp 1242 1287
imp 621 1288
all 1289
all 1290
all 1291
all 1292
imp 1000 1134
all 1294
all 1295
all 1296
all 1297
= 184 394
imp 1299 89
all 1300
imp 1301 89
+ 583 17
= 1303 142
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1302 1308
imp 1309 89
= 584 142
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 582 1315
imp 1316 89
imp 1317 119
imp 1310 1318
all 1319
all 1320
all 1321
all 1322
imp 1000 1104
all 1324
all 1325
all 1326
all 1327
= 7 1178
imp 1329 89
all 1330
imp 1331 89
+ 1211 5
= 709 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 119
imp 1219 1341
all 1342
all 1343
all 1344
all 1345
all 1346
= 143 5
imp 1348 89
all 1349
imp 1350 89
* 183 142
s 1352
= 7 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 5
= 127 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1269 1366
imp 1253 1367
all 1368
all 1369
imp 1370 89
all 1371
imp 1372 89
imp 1351 1373
imp 1084 1374
imp 302 1375
all 1376
all 1377
all 1378
all 1379
s 845
= 480 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 127
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
= 184 1001
imp 1395 89
all 1396
imp 1397 89
* 183 1260
s 1399
= 7 1400
imp 1401 89
all 1402
imp 1403 89
v n8
* 1 1400
+ 1406 5
= 1405 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1404 1412
imp 1413 89
imp 1414 1000
imp 1398 1415
all 1416
all 1417
imp 1418 89
imp 1394 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
all 1427
all 1428
all 1429
all 1430
* 183 1405
s 1432
= 7 1433
imp 1434 89
all 1435
imp 1436 89
v n9
* 1 1433
+ 1439 5
= 1438 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1437 1445
imp 1446 89
imp 1447 1269
imp 1253 1448
all 1449
all 1450
= 184 127
imp 1452 89
all 1453
imp 1454 89
= 709 1359
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1357 1460
imp 1461 89
imp 1462 1269
imp 1455 1463
imp 1451 1464
all 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
= 59 1405
imp 1473 89
all 1474
imp 1475 89
imp 1476 1006
all 1477
imp 1478 1026
imp 1478 89
imp 1480 1040
imp 1481 89
imp 1479 1482
imp 1483 89
imp 1000 1484
imp 1398 1485
all 1486
all 1487
imp 1394 89
imp 1488 1489
imp 1490 89
imp 1491 89
imp 981 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 660 1006
all 1501
imp 1502 89
s 1001
= 184 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 1485
all 1509
all 1510
s 434
* 1512 5
s 1513
= 480 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 127
= 17 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
imp 1527 89
imp 1511 1528
imp 1529 89
imp 1530 89
imp 981 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1503 1539
imp 1500 1540
all 1541
all 1542
all 1543
= 400 1514
imp 1545 89
all 1546
imp 1547 89
+ 1519 394
= 17 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1511 1557
imp 1558 89
imp 1559 89
imp 981 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1502 1568
imp 1500 1569
all 1570
all 1571
all 1572
imp 1500 89
all 1574
imp 1575 89
all 1576
all 1577
imp 615 89
* 812 1
= 1580 163
imp 1581 89
all 1582
imp 1583 89
imp 1584 291
imp 1579 1585
all 1586
all 1587
all 1588
imp 291 1584
all 1590
all 1591
all 1592
= 330 709
imp 1594 89
all 1595
imp 1596 89
= 330 142
imp 1598 89
all 1599
imp 1600 89
imp 783 660
imp 1005 1602
all 1603
imp 1604 89
imp 1601 1605
imp 1606 89
imp 1607 89
imp 1597 1608
imp 1609 89
* 17 709
= 59 1611
imp 1612 89
all 1613
imp 1614 89
* 17 142
= 59 1616
imp 1617 89
all 1618
imp 1619 89
* 17 127
= 59 1621
imp 1622 89
all 1623
imp 1624 89
imp 1620 1625
imp 1615 1626
imp 1610 1627
all 1628
all 1629
all 1630
all 1631
all 1632
= 250 709
imp 1634 89
all 1635
imp 1636 89
= 1 709
imp 260 1638
imp 1005 1639
all 1640
imp 1641 89
imp 1637 1642
imp 1643 89
= 70 142
imp 1645 89
all 1646
imp 1647 89
= 70 127
imp 1649 89
all 1650
imp 1651 89
imp 660 510
imp 783 1653
all 1654
imp 1655 89
imp 1652 1656
imp 1657 89
imp 1658 89
imp 1648 1659
imp 1660 89
* 709 142
= 59 1662
imp 1663 89
all 1664
imp 1665 89
* 1001 709
= 59 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 670
all 1672
imp 1673 89
imp 510 1674
imp 1675 89
imp 1676 89
imp 1666 1677
imp 1678 89
= 1 743
imp 269 1680
imp 1679 1681
imp 1661 1682
imp 1644 1683
all 1684
all 1685
all 1686
all 1687
all 1688
= 59 1260
imp 1690 89
all 1691
imp 1692 89
imp 1693 1006
all 1694
imp 1695 1026
imp 1695 89
imp 1697 1040
imp 1698 89
imp 1696 1699
imp 1700 89
imp 1000 1701
imp 985 1702
all 1703
all 1704
= 480 968
imp 1706 89
all 1707
imp 1708 89
+ 973 127
= 17 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 1717 89
imp 1705 1718
imp 1719 89
imp 1720 89
imp 981 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 206
all 1730
all 1731
= 184 1260
imp 1733 89
all 1734
imp 1735 89
= 59 1438
imp 1737 89
all 1738
imp 1739 89
imp 1740 1006
all 1741
imp 1742 1026
imp 1742 89
imp 1744 1040
imp 1745 89
imp 1743 1746
imp 1747 89
imp 1000 1748
imp 1736 1749
all 1750
all 1751
* 840 5
s 1753
= 480 1754
imp 1755 89
all 1756
imp 1757 89
* 1 1754
+ 1759 127
= 17 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1758 1765
imp 1766 89
imp 1767 89
imp 1752 1768
imp 1769 89
imp 1770 89
imp 981 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 660 259
imp 783 1780
all 1781
imp 1782 209
imp 1782 89
imp 1784 119
imp 1785 89
imp 1783 1786
imp 1787 89
imp 1788 89
imp 1779 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1539 1794
all 1795
all 1796
all 1797
= 435 1754
imp 1799 89
all 1800
imp 1801 89
+ 1759 142
= 17 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
imp 1810 89
imp 1752 1811
imp 1812 89
imp 1813 89
imp 981 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1779 119
imp 1822 1823
all 1824
all 1825
all 1826
all 1827
s 1260
= 184 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 1749
all 1834
all 1835
s 840
* 1837 5
s 1838
= 480 1839
imp 1840 89
all 1841
imp 1842 89
* 1 1839
+ 1844 127
= 17 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1843 1850
imp 1851 89
imp 1852 89
imp 1836 1853
imp 1854 89
imp 1855 89
imp 981 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
= 1 6
imp 1782 1865
imp 1784 261
imp 1867 89
imp 1866 1868
imp 1869 89
imp 1864 1870
imp 1822 1871
all 1872
all 1873
all 1874
all 1875
imp 258 259
imp 510 1877
all 1878
imp 660 1877
all 1880
imp 1879 1881
imp 334 1882
all 1883
all 1884
all 1885
imp 258 1006
all 1887
imp 1879 1888
all 1889
all 1890
imp 119 291
all 1892
all 1893
= 55 17
imp 1895 89
all 1896
imp 1897 89
= 59 51
imp 1899 89
all 1900
imp 1901 89
imp 258 1902
imp 510 1903
all 1904
imp 1905 89
imp 97 1906
imp 1907 89
imp 1908 89
imp 1898 1909
imp 1910 89
imp 1879 1911
all 1912
all 1913
= 59 812
imp 1915 89
all 1916
imp 1917 89
imp 1918 510
imp 510 1918
imp 1920 89
imp 1919 1921
imp 1922 89
imp 1888 1923
all 1924
all 1925
all 1926
imp 258 1780
all 1928
imp 1918 258
imp 258 1918
imp 1931 89
imp 1930 1932
imp 1933 89
imp 1929 1934
all 1935
all 1936
all 1937
= 59 864
imp 1939 89
all 1940
imp 1941 89
imp 1942 1877
all 1943
imp 1879 89
imp 1881 1945
imp 1946 89
imp 1944 1947
imp 1947 1944
imp 1949 89
imp 1948 1950
imp 1951 89
all 1952
all 1953
all 1954
= 250 127
imp 1956 89
all 1957
imp 1958 89
imp 260 616
imp 660 1960
all 1961
imp 1962 89
imp 1959 1963
imp 1964 89
imp 334 89
* 1438 1260
= 184 1967
imp 1968 89
all 1969
imp 1970 89
v n10
* 1972 1438
= 59 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 1006
all 1978
imp 1979 1026
imp 1979 89
imp 1981 1040
imp 1982 89
imp 1980 1983
imp 1984 89
imp 1000 1985
imp 1971 1986
all 1987
all 1988
* 1260 709
s 1990
* 1991 5
s 1992
= 435 1993
imp 1994 89
all 1995
imp 1996 89
* 1 1993
+ 1998 142
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1997 2004
imp 2005 89
imp 2006 89
imp 1989 2007
imp 2008 89
imp 2009 89
imp 981 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 1971 1749
all 2019
all 2020
+ 142 127
s 2022
+ 2023 1
= 2024 1993
imp 2025 89
all 2026
imp 2027 89
+ 1998 2022
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2028 2034
imp 2035 89
imp 2036 89
imp 2021 2037
imp 2038 89
imp 2039 89
imp 981 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 1779 2048
imp 2018 2049
all 2050
all 2051
s 1967
= 184 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 1986
all 2058
all 2059
s 1991
* 2061 5
s 2062
= 435 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 142
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
imp 2060 2077
imp 2078 89
imp 2079 89
imp 981 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2057 1749
all 2089
all 2090
= 2024 2063
imp 2092 89
all 2093
imp 2094 89
+ 2068 2022
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 2091 2104
imp 2105 89
imp 2106 89
imp 981 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 1864 2115
imp 2088 2116
all 2117
all 2118
imp 2052 2119
imp 1966 2120
imp 1965 2121
all 2122
all 2123
all 2124
imp 783 1006
all 2126
= 184 1405
imp 2128 89
all 2129
imp 2130 89
v n11
* 2132 1972
= 59 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 1006
all 2138
imp 2139 1026
imp 2139 89
imp 2141 1040
imp 2142 89
imp 2140 2143
imp 2144 89
imp 1000 2145
imp 2131 2146
all 2147
all 2148
* 1504 5
s 2150
= 435 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 142
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 89
imp 2149 2165
imp 2166 89
imp 2167 89
imp 981 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
= 59 1972
imp 2177 89
all 2178
imp 2179 89
imp 2180 1006
all 2181
imp 2182 1026
imp 2182 89
imp 2184 1040
imp 2185 89
imp 2183 2186
imp 2187 89
imp 1000 2188
imp 1736 2189
all 2190
all 2191
imp 2192 1768
imp 2193 89
imp 2194 89
imp 981 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2131 2189
all 2204
all 2205
= 2024 2151
imp 2207 89
all 2208
imp 2209 89
+ 2156 2022
= 17 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
imp 2218 89
imp 2206 2219
imp 2220 89
imp 2221 89
imp 981 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2203 2230
imp 2176 2231
all 2232
all 2233
s 1405
= 184 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 2146
all 2240
all 2241
s 1504
* 2243 5
s 2244
= 435 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 142
= 17 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
imp 2258 89
imp 2242 2259
imp 2260 89
imp 2261 89
imp 981 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2239 2189
all 2271
all 2272
= 2024 2245
imp 2274 89
all 2275
imp 2276 89
+ 2250 2022
= 17 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2277 2283
imp 2284 89
imp 2285 89
imp 2273 2286
imp 2287 89
imp 2288 89
imp 981 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2203 2297
imp 2270 2298
all 2299
all 2300
imp 2234 2301
imp 2127 2302
all 2303
all 2304
all 2305
all 2306
* 1972 1405
+ 2308 1829
= 184 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 2146
all 2314
all 2315
* 1405 1001
+ 2317 840
s 2318
* 2319 5
s 2320
= 435 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 142
= 17 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
imp 2334 89
imp 2316 2335
imp 2336 89
imp 2337 89
imp 981 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
= 480 2245
imp 2347 89
all 2348
imp 2349 89
+ 2250 127
= 17 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2350 2356
imp 2357 89
imp 2358 89
imp 2273 2359
imp 2360 89
imp 2361 89
imp 981 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2313 2189
all 2371
all 2372
= 2024 2321
imp 2374 89
all 2375
imp 2376 89
+ 2326 2022
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 89
imp 2373 2386
imp 2387 89
imp 2388 89
imp 981 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2370 2397
imp 2346 2398
all 2399
all 2400
imp 811 2401
all 2402
imp 2052 2403
imp 1966 2404
imp 1965 2405
all 2406
all 2407
all 2408
imp 291 89
all 2052
imp 2410 2411
imp 521 2412
all 2413
all 2414
imp 338 686
imp 334 2416
all 2417
all 2418
all 2419
+ 127 17
= 59 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 259
imp 510 2426
all 2427
imp 2428 1879
imp 1879 2428
imp 2430 89
imp 2429 2431
imp 2432 89
all 2433
all 2434
imp 1398 1702
all 2436
all 2437
imp 2438 1489
imp 2439 89
imp 2440 89
imp 981 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 1398 1749
all 2450
all 2451
imp 2452 1489
imp 2453 89
imp 2454 89
imp 981 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
+ 1405 1001
= 184 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 1749
all 2469
all 2470
+ 709 127
s 2472
+ 2473 1
+ 1001 142
s 2475
* 2476 5
s 2477
= 2474 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 2472
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
imp 2491 89
imp 2471 2492
imp 2493 89
imp 2494 89
imp 981 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2463 2503
all 2504
all 2505
imp 2449 2506
all 2507
all 2508
* 709 1260
= 184 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 1485
all 2515
all 2516
* 127 142
s 2518
+ 2519 1
* 127 709
s 2521
* 2522 5
s 2523
= 2520 2524
imp 2525 89
all 2526
imp 2527 89
* 1 2524
+ 2529 2518
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
imp 2537 89
imp 2517 2538
imp 2539 89
imp 2540 89
imp 981 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
all 2549
imp 2449 2550
all 2551
all 2552
= 250 142
imp 2554 89
all 2555
imp 2556 89
= 1 142
imp 260 2558
imp 783 2559
all 2560
imp 2561 89
imp 2557 2562
imp 2563 89
imp 770 89
imp 1736 1485
all 2566
all 2567
imp 2568 1811
imp 2569 89
imp 2570 89
imp 981 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
* 1405 1260
= 184 2580
imp 2581 89
all 2582
imp 2583 89
* 1438 1405
= 59 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 1006
all 2590
imp 2591 1026
imp 2591 89
imp 2593 1040
imp 2594 89
imp 2592 2595
imp 2596 89
imp 1000 2597
imp 2584 2598
all 2599
all 2600
s 1667
* 2602 5
s 2603
= 480 2604
imp 2605 89
all 2606
imp 2607 89
* 1 2604
+ 2609 127
= 17 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2608 2615
imp 2616 89
imp 2617 89
imp 2601 2618
imp 2619 89
imp 2620 89
imp 981 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
= 13 163
imp 2629 2630
imp 2579 2631
imp 2565 2632
imp 2564 2633
all 2634
all 2635
all 2636
all 2637
= 208 127
= 2520 2604
imp 2640 89
all 2641
imp 2642 89
+ 2609 2518
= 17 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2643 2649
imp 2650 89
imp 2651 89
imp 2601 2652
imp 2653 89
imp 2654 89
imp 981 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2639 2663
imp 2579 2664
imp 2565 2665
imp 2564 2666
all 2667
all 2668
all 2669
all 2670
imp 1398 2598
all 2672
all 2673
imp 2674 1489
imp 2675 89
imp 2676 89
imp 981 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 1500 2685
all 2686
all 2687
imp 291 2688
all 2689
all 2690
imp 338 89
imp 1073 89
imp 2692 2693
imp 1966 2694
imp 1965 2695
all 2696
all 2697
all 2698
imp 258 119
imp 291 2700
all 2701
all 2702
imp 1902 259
all 2704
imp 1902 1877
all 2706
imp 89 89
imp 2707 2708
imp 2708 2707
imp 2710 89
imp 2709 2711
imp 2712 89
all 2713
= 184 51
imp 2715 89
all 2716
imp 2717 89
imp 1902 1006
all 2719
imp 2720 1026
imp 2720 89
imp 2722 1040
imp 2723 89
imp 2721 2724
imp 2725 89
imp 1000 2726
imp 2718 2727
all 2728
all 2729
* 249 5
s 2731
= 480 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 127
= 17 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
imp 2745 89
imp 2730 2746
imp 2747 89
imp 2748 89
imp 981 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 259
all 2758
imp 102 1006
all 2760
imp 2761 1026
imp 2761 89
imp 2763 1040
imp 2764 89
imp 2762 2765
imp 2766 89
imp 1000 2767
imp 985 2768
all 2769
all 2770
imp 2771 1718
imp 2772 89
imp 2773 89
imp 981 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 206
all 2783
= 712 1260
imp 2785 89
all 2786
imp 2787 89
= 712 1001
imp 2789 89
all 2790
imp 2791 89
imp 1693 1005
imp 1476 2793
all 2794
imp 2795 89
imp 2792 2796
imp 2797 89
imp 2798 89
imp 2788 2799
imp 2800 89
= 184 1438
imp 2802 89
all 2803
imp 2804 89
imp 2805 2189
all 2806
all 2807
+ 1504 1
* 1829 5
s 2810
= 2809 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 1001
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
imp 2824 89
imp 2808 2825
imp 2826 89
imp 2827 89
imp 981 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
= 184 2133
imp 2837 89
all 2838
imp 2839 89
v n12
* 2841 2132
= 59 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 1006
all 2847
imp 2848 1026
imp 2848 89
imp 2850 1040
imp 2851 89
imp 2849 2852
imp 2853 89
imp 1000 2854
imp 2840 2855
all 2856
all 2857
+ 840 1
s 2585
* 2860 5
s 2861
= 2859 2862
imp 2863 89
all 2864
imp 2865 89
* 1 2862
+ 2867 709
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2866 2873
imp 2874 89
imp 2875 89
imp 2858 2876
imp 2877 89
imp 2878 89
imp 981 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
= 184 2132
imp 2888 89
all 2889
imp 2890 89
= 59 2841
imp 2892 89
all 2893
imp 2894 89
imp 2895 1006
all 2896
imp 2897 1026
imp 2897 89
imp 2899 1040
imp 2900 89
imp 2898 2901
imp 2902 89
imp 1000 2903
imp 2891 2904
all 2905
all 2906
s 1438
* 2908 5
s 2909
= 435 2910
imp 2911 89
all 2912
imp 2913 89
* 1 2910
+ 2915 142
= 17 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2914 2921
imp 2922 89
imp 2923 89
imp 2907 2924
imp 2925 89
imp 2926 89
imp 981 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
= 184 1972
imp 2936 89
all 2937
imp 2938 89
= 59 2132
imp 2940 89
all 2941
imp 2942 89
imp 2943 1006
all 2944
imp 2945 1026
imp 2945 89
imp 2947 1040
imp 2948 89
imp 2946 2949
imp 2950 89
imp 1000 2951
imp 2939 2952
all 2953
all 2954
* 2235 5
s 2956
= 480 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 127
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
imp 2970 89
imp 2955 2971
imp 2972 89
imp 2973 89
imp 981 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
* 59 142
= 812 2983
imp 2982 2984
imp 2935 2985
imp 2887 2986
imp 2836 2987
imp 2801 2988
all 2989
all 2990
all 2991
all 2992
all 2993
all 2994
imp 317 2995
all 2996
all 2997
= 7 6
imp 2999 89
all 3000
imp 3001 89
= 7 183
imp 3003 89
all 3004
imp 3005 89
imp 3006 2995
hyp
spec 2997 208 3008
spec 3007 1 3009
spec 107 208 3008
mp 3002 3010 3011
gen 3012
intro 3013
all 3007
imp 2997 3015
all 3016
= 7 0
imp 3018 89
all 3019
imp 3020 89
imp 3021 2995
all 3022
ind 2997
spec 196 1 3008
imp 112 201
imp 985 3026
= 480 17
imp 3028 89
all 3029
imp 3030 89
= 480 5
imp 3032 89
all 3033
imp 3034 89
imp 123 3035
imp 3031 3036
all 3037
spec 140 208 3008
spec 3038 0 3039
spec 3027 1 3040
mp 3021 3041 3008
spec 112 1 3008
mp 112 3042 3043
mp 195 3025 3044
intro 3045
dne 3046
intro 3047
gen 3048
mp 3023 3024 3049
spec 547 1 3008
mp 260 3051 3008
= 712 1405
imp 3053 89
all 3054
imp 3055 89
imp 1740 2793
all 3057
imp 3058 89
imp 2792 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
* 2841 1972
= 184 3065
imp 3066 89
all 3067
imp 3068 89
v n13
* 3070 2132
= 59 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 1006
all 3076
imp 3077 1026
imp 3077 89
imp 3079 1040
imp 3080 89
imp 3078 3081
imp 3082 89
imp 1000 3083
imp 3069 3084
all 3085
all 3086
s 2308
* 3088 5
s 3089
= 2859 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 709
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
imp 3103 89
imp 3087 3104
imp 3105 89
imp 3106 89
imp 981 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
= 184 2841
imp 3116 89
all 3117
imp 3118 89
= 59 3070
imp 3120 89
all 3121
imp 3122 89
imp 3123 1006
all 3124
imp 3125 1026
imp 3125 89
imp 3127 1040
imp 3128 89
imp 3126 3129
imp 3130 89
imp 1000 3131
imp 3119 3132
all 3133
all 3134
s 1972
* 3136 5
s 3137
= 435 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 142
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3151 89
imp 3135 3152
imp 3153 89
imp 3154 89
imp 981 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 2985
imp 3115 3164
imp 2836 3165
imp 3064 3166
all 3167
all 3168
all 3169
all 3170
all 3171
all 3172
= 712 1438
imp 3174 89
all 3175
imp 3176 89
imp 2180 2793
all 3178
imp 3179 89
imp 2792 3180
imp 3181 89
imp 3182 89
imp 3177 3183
imp 3184 89
* 3070 1972
= 184 3186
imp 3187 89
all 3188
imp 3189 89
v n14
* 3191 2132
= 59 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 1006
all 3197
imp 3198 1026
imp 3198 89
imp 3200 1040
imp 3201 89
imp 3199 3202
imp 3203 89
imp 1000 3204
imp 3190 3205
all 3206
all 3207
* 2132 1405
s 3209
* 3210 5
s 3211
= 2859 3212
imp 3213 89
all 3214
imp 3215 89
* 1 3212
+ 3217 709
= 17 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3216 3223
imp 3224 89
imp 3225 89
imp 3208 3226
imp 3227 89
imp 3228 89
imp 981 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
= 184 3070
imp 3238 89
all 3239
imp 3240 89
= 59 3191
imp 3242 89
all 3243
imp 3244 89
imp 3245 1006
all 3246
imp 3247 1026
imp 3247 89
imp 3249 1040
imp 3250 89
imp 3248 3251
imp 3252 89
imp 1000 3253
imp 3241 3254
all 3255
all 3256
s 2132
* 3258 5
s 3259
= 435 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 142
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
imp 3273 89
imp 3257 3274
imp 3275 89
imp 3276 89
imp 981 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 2985
imp 3237 3286
imp 2836 3287
imp 3185 3288
all 3289
all 3290
all 3291
all 3292
all 3293
all 3294
imp 1476 258
imp 1740 3296
all 3297
imp 3298 89
imp 1693 3299
imp 3300 89
imp 3301 89
imp 1476 3302
imp 3303 89
imp 3304 89
all 3305
imp 2180 661
all 3307
imp 3308 89
imp 258 3309
imp 3310 89
imp 3311 89
imp 1740 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
spec 965 1001 3008
spec 3317 709 3318
* 69 709
= 864 3320
imp 2449 89
all 3322
spec 1577 1 3008
spec 1576 1 3324
* 812 1001
= 1662 3326
* 3191 3070
= 184 3328
imp 3329 89
all 3330
imp 3331 89
v n15
* 3333 3191
= 59 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 1006
all 3339
imp 3340 1026
imp 3340 89
imp 3342 1040
imp 3343 89
imp 3341 3344
imp 3345 89
imp 1000 3346
imp 3332 3347
all 3348
all 3349
s 2842
* 3351 5
s 3352
= 480 3353
imp 3354 89
all 3355
imp 3356 89
* 1 3353
+ 3358 127
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3357 3364
imp 3365 89
imp 3366 89
imp 3350 3367
imp 3368 89
imp 3369 89
imp 981 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
v n16
* 3381 3333
= 59 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 1006
all 3387
imp 3388 1026
imp 3388 89
imp 3390 1040
imp 3391 89
imp 3389 3392
imp 3393 89
imp 1000 3394
imp 1398 3395
all 3396
all 3397
imp 3398 1489
imp 3399 89
imp 3400 89
imp 981 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
spec 1577 2580 3008
spec 3412 2580 3413
* 864 1260
= 1667 3415
= 184 3333
imp 3417 89
all 3418
imp 3419 89
= 59 3381
imp 3421 89
all 3422
imp 3423 89
imp 3424 1006
all 3425
imp 3426 1026
imp 3426 89
imp 3428 1040
imp 3429 89
imp 3427 3430
imp 3431 89
imp 1000 3432
imp 3420 3433
all 3434
all 3435
s 3070
* 3437 5
s 3438
= 480 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 127
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
imp 3452 89
imp 3436 3453
imp 3454 89
imp 3455 89
imp 981 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
v n17
= 59 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 1006
all 3472
imp 3473 1026
imp 3473 89
imp 3475 1040
imp 3476 89
imp 3474 3477
imp 3478 89
imp 1000 3479
imp 1398 3480
all 3481
all 3482
imp 3483 1489
imp 3484 89
imp 3485 89
imp 981 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
spec 1577 1438 3008
spec 3497 1438 3498
* 1260 1001
* 1662 1405
= 3500 3501
= 1405 127
imp 3503 89
* 2132 127
= 1405 3505
* 2841 1
= 3507 2132
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
= 2841 208
imp 3513 89
all 3514
= 2132 0
imp 3516 89
spec 213 2132 3008
= 0 2132
= 298 2841
imp 3520 89
all 3521
imp 3522 89
= 0 1
imp 3524 89
imp 302 3525
spec 204 0 3008
spec 3526 2132 3527
= 250 2841
imp 3529 89
all 3530
imp 3531 89
= 298 249
imp 3533 89
all 3534
imp 3535 89
imp 254 302
imp 3536 3537
imp 123 302
imp 443 3539
all 3540
spec 140 51 3008
spec 3541 249 3542
spec 3538 2132 3543
spec 117 51 3008
mp 3536 3544 3545
= 1 2841
imp 260 3547
imp 3123 3548
all 3549
imp 3550 89
imp 3532 3551
mp 3532 3008 3008
intro 3553
intro 3554
mp 3552 3008 3555
intro 3556
dne 3557
mp 3532 3546 3558
mp 3523 3528 3559
refl 2132
law 3561
subst 3547 2132 0 3008 3562
mp 3519 3560 3563
intro 3564
mp 3517 3518 3565
* 1667 1438
= 2580 3567
= 2585 1
* 1 2841
* 3570 812
* 5 3070
* 3572 864
= 3573 1
* 5 709
* 3575 142
* 3570 3576
* 3500 1972
= 1 3578
* 1 1001
* 3580 1972
* 17 1001
* 3582 709
* 3572 3583
= 3581 3584
= 1 1260
* 3467 3381
= 184 3587
imp 3588 89
all 3589
imp 3590 89
v n18
* 3592 3467
= 59 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 1006
all 3598
imp 3599 1026
imp 3599 89
imp 3601 1040
imp 3602 89
imp 3600 3603
imp 3604 89
imp 1000 3605
imp 3591 3606
all 3607
all 3608
s 3334
* 3610 5
s 3611
= 2520 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 2518
= 17 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
imp 3625 89
imp 3609 3626
imp 3627 89
imp 3628 89
imp 981 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
+ 2908 1
= 3638 3612
imp 3639 89
all 3640
imp 3641 89
+ 3617 1438
= 17 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
imp 3650 89
imp 3609 3651
imp 3652 89
imp 3653 89
imp 981 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 184 3593
imp 3663 89
all 3664
imp 3665 89
v n19
* 3667 3592
= 59 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 1006
all 3673
imp 3674 1026
imp 3674 89
imp 3676 1040
imp 3677 89
imp 3675 3678
imp 3679 89
imp 1000 3680
imp 3666 3681
all 3682
all 3683
+ 3136 1
s 3382
* 3686 5
s 3687
= 3685 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 1972
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
imp 3701 89
imp 3684 3702
imp 3703 89
imp 3704 89
imp 981 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
= 480 3688
imp 3714 89
all 3715
imp 3716 89
+ 3693 127
= 17 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3717 3723
imp 3724 89
imp 3725 89
imp 3684 3726
imp 3727 89
imp 3728 89
imp 981 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
= 1260 1
imp 3737 3738
imp 3713 3739
= 184 3668
imp 3741 89
all 3742
imp 3743 89
v n20
* 3745 3667
= 59 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 1006
all 3751
imp 3752 1026
imp 3752 89
imp 3754 1040
imp 3755 89
imp 3753 3756
imp 3757 89
imp 1000 3758
imp 3744 3759
all 3760
all 3761
s 3587
* 3763 5
s 3764
= 435 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 142
= 17 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
imp 3778 89
imp 3762 3779
imp 3780 89
imp 3781 89
imp 981 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
= 480 3765
imp 3791 89
all 3792
imp 3793 89
+ 3770 127
= 17 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3794 3800
imp 3801 89
imp 3802 89
imp 3762 3803
imp 3804 89
imp 3805 89
imp 981 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 119
imp 3790 3815
all 3816
v n21
* 3818 3745
= 59 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 1006
all 3824
imp 3825 1026
imp 3825 89
imp 3827 1040
imp 3828 89
imp 3826 3829
imp 3830 89
imp 1000 3831
imp 1736 3832
all 3833
all 3834
imp 3835 1811
imp 3836 89
imp 3837 89
imp 981 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3835 1768
imp 3847 89
imp 3848 89
imp 981 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 119
imp 3846 3858
all 3859
all 3860
spec 1827 2842 3008
spec 3861 2842 3862
spec 3817 1001 3863
spec 3740 64 3864
mp 3662 3865 3008
= 208 2841
= 184 3381
imp 3868 89
all 3869
imp 3870 89
imp 3871 3480
all 3872
all 3873
s 3191
* 3875 5
s 3876
= 435 3877
imp 3878 89
all 3879
imp 3880 89
* 1 3877
+ 3882 142
= 17 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3881 3888
imp 3889 89
imp 3890 89
imp 3874 3891
imp 3892 89
imp 3893 89
imp 981 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
* 3070 1
= 3903 2841
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
= 250 3070
imp 3909 89
all 3910
imp 3911 89
= 1 3070
imp 260 3913
imp 3245 3914
all 3915
imp 3916 89
imp 3912 3917
imp 3918 89
= 250 3191
imp 3920 89
all 3921
imp 3922 89
= 59 3333
imp 3924 89
all 3925
imp 3926 89
= 1 3191
imp 260 3928
imp 3927 3929
all 3930
imp 3931 89
imp 3923 3932
imp 3933 89
* 3191 1
= 3935 3070
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
= 184 3467
imp 3941 89
all 3942
imp 3943 89
= 59 3592
imp 3945 89
all 3946
imp 3947 89
imp 3948 1006
all 3949
imp 3950 1026
imp 3950 89
imp 3952 1040
imp 3953 89
imp 3951 3954
imp 3955 89
imp 1000 3956
imp 3944 3957
all 3958
all 3959
s 3333
* 3961 5
s 3962
= 2859 3963
imp 3964 89
all 3965
imp 3966 89
* 1 3963
+ 3968 709
= 17 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3967 3974
imp 3975 89
imp 3976 89
imp 3960 3977
imp 3978 89
imp 3979 89
imp 981 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
= 208 3070
+ 2522 1
= 3990 3688
imp 3991 89
all 3992
imp 3993 89
+ 3693 2521
= 17 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3994 4000
imp 4001 89
imp 4002 89
imp 3684 4003
imp 4004 89
imp 4005 89
imp 981 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 3989 4014
imp 3988 4015
imp 3940 4016
imp 3934 4017
= 250 3333
imp 4019 89
all 4020
imp 4021 89
= 1 3333
imp 260 4023
imp 3424 4024
all 4025
imp 4026 89
imp 4022 4027
imp 4028 89
* 3333 1
= 4030 3191
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
= 184 3592
imp 4036 89
all 4037
imp 4038 89
= 59 3667
imp 4040 89
all 4041
imp 4042 89
imp 4043 1006
all 4044
imp 4045 1026
imp 4045 89
imp 4047 1040
imp 4048 89
imp 4046 4049
imp 4050 89
imp 1000 4051
imp 4039 4052
all 4053
all 4054
s 3381
* 4056 5
s 4057
= 435 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 142
= 17 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
imp 4071 89
imp 4055 4072
imp 4073 89
imp 4074 89
imp 981 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
= 208 3191
= 2520 3765
imp 4085 89
all 4086
imp 4087 89
+ 3770 2518
= 17 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4088 4094
imp 4095 89
imp 4096 89
imp 3762 4097
imp 4098 89
imp 4099 89
imp 981 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4084 4108
imp 4083 4109
imp 4035 4110
imp 4029 4111
all 4112
= 250 3381
imp 4114 89
all 4115
imp 4116 89
= 1 3381
imp 260 4118
imp 3471 4119
all 4120
imp 4121 89
imp 4117 4122
imp 4123 89
* 3381 1
= 4125 127
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
= 208 3333
* 3745 1260
= 184 4132
imp 4133 89
all 4134
imp 4135 89
* 3818 1405
= 59 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 1006
all 4142
imp 4143 1026
imp 4143 89
imp 4145 1040
imp 4146 89
imp 4144 4147
imp 4148 89
imp 1000 4149
imp 4136 4150
all 4151
all 4152
* 3592 709
s 4154
* 4155 5
s 4156
= 2520 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 2518
= 17 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
imp 4170 89
imp 4153 4171
imp 4172 89
imp 4173 89
imp 981 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4131 4182
imp 2579 4183
imp 4130 4184
imp 4124 4185
all 4186
all 4187
spec 2670 2841 3008
spec 4188 2132 4189
spec 4113 5 4190
spec 4018 1 4191
mp 3919 4192 3008
mp 3908 4193 3008
mp 3902 4194 3008
refl 2841
law 4196
subst 3913 2841 208 3008 4197
mp 3867 4195 4198
mp 3637 3866 4199
refl 1001
law 4201
subst 3586 1001 64 4200 4202
* 5 17
* 4204 1001
* 4205 1
= 4206 3584
* 2841 142
= 1 1972
refl 1438
law 4210
subst 4209 1438 4208 3008 4211
* 3070 709
* 4205 4213
= 4214 1
* 709 2841
* 142 4216
* 5 4217
* 1 4218
= 1 3584
= 3584 1
* 142 709
* 5 4222
* 3570 4223
* 709 1001
* 17 4225
* 3572 4226
= 4227 1
* 2841 4223
* 1 4229
* 3070 4226
* 5 4231
= 4232 59
= 4231 1
* 2841 4222
* 5 4235
* 3070 4225
* 17 4237
= 4238 70
= 4237 1
* 2841 709
* 142 4241
* 3070 1001
* 709 4243
= 4244 712
* 1 3070
= 3903 4246
spec 66 2841 3008
spec 4247 709 4248
refl 4242
law 4250
subst 4245 4241 4216 4249 4251
* 142 2841
* 4253 709
* 709 3070
* 4255 1
* 709 3903
= 4256 4257
* 1001 5
* 4259 1
* 1001 59
= 4260 4261
all 4262
spec 86 142 3008
spec 4263 2841 4264
spec 4258 709 4265
* 4208 709
* 4213 1001
= 4268 3580
spec 4247 142 4248
refl 4267
law 4271
subst 4269 4208 4253 4270 4272
= 1 4268
* 4213 1
* 3070 712
= 4275 4276
* 3191 5
* 4278 1
* 3191 59
= 4279 4280
all 4281
spec 86 2841 3008
spec 4282 142 4283
spec 4277 709 4284
subst 4274 4267 4235 4285 4272
subst 4240 4267 4254 4273 4286
subst 4240 4254 4242 4266 4287
subst 4240 4242 4217 4252 4288
refl 4236
law 4290
subst 4239 4235 4217 4289 4291
* 5 2841
* 4293 4222
* 17 3070
* 4295 1
* 17 3903
= 4296 4297
* 163 1
* 127 59
= 4299 4300
all 4301
spec 86 5 3008
spec 4302 2841 4303
spec 4298 4222 4304
* 2841 5
* 4306 4222
* 3070 17
* 4308 4225
* 1 4225
= 4309 4310
spec 4247 5 4248
refl 4307
law 4313
subst 4311 4306 4293 4312 4314
= 1 4309
* 4308 1
* 3070 70
= 4317 4318
spec 4282 5 4283
spec 4319 4222 4320
subst 4316 4307 4229 4321 4314
subst 4234 4307 4294 4315 4322
subst 4234 4294 4236 4305 4323
subst 4234 4236 4218 4292 4324
refl 4230
law 4326
subst 4233 4229 4218 4325 4327
* 3572 1
* 5 3903
= 4329 4330
spec 86 1 3008
spec 85 2841 4332
spec 4331 4223 4333
subst 4228 4230 4219 4328 4334
= 3584 4329
= 3583 1
* 5 1662
* 17 1667
= 4339 70
* 1001 1
= 4341 3580
spec 66 709 3008
spec 4342 142 4343
refl 4338
law 4345
subst 4340 1662 4222 4344 4346
* 3582 1
* 17 4341
= 4348 4349
spec 4302 709 4303
spec 4350 142 4351
subst 4337 4338 4223 4347 4352
refl 3577
law 4354
subst 4336 3576 4223 4353 4355
subst 4221 4224 4219 4335 4356
subst 4220 3577 4219 4357 4355
* 1 3575
* 4359 4253
* 5 3582
* 4361 4255
= 4362 1
* 3575 4253
* 1 4364
* 3582 4255
* 5 4366
= 4367 59
= 4366 1
* 709 4253
* 5 4370
* 1001 4255
* 17 4372
= 4373 70
= 4372 1
* 4222 2841
* 4225 1
* 709 4341
= 4377 4378
spec 4263 709 4264
spec 4379 2841 4380
* 1662 2841
* 1667 3070
= 4383 4246
refl 4382
law 4385
subst 4384 1662 4222 4344 4386
= 1 4383
* 1667 1
* 1001 712
= 4389 4390
* 1260 5
* 4392 1
* 1260 59
= 4393 4394
all 4395
spec 86 709 3008
spec 4396 142 4397
spec 4391 2841 4398
subst 4388 4382 4370 4399 4386
subst 4375 4382 4376 4387 4400
subst 4375 4376 4217 4381 4401
refl 4371
law 4403
subst 4374 4370 4217 4402 4404
spec 4350 4253 4351
subst 4369 4371 4218 4405 4406
refl 4365
law 4408
subst 4368 4364 4218 4407 4409
* 4361 1
* 5 4348
= 4411 4412
spec 85 3575 4332
spec 4413 4253 4414
subst 4363 4365 4219 4410 4415
* 4359 4208
* 4361 4213
= 4418 4411
refl 4417
law 4420
subst 4419 4208 4253 4270 4421
* 1 4213
= 4214 4423
* 64 709
* 4204 1
* 5 70
= 4426 4427
spec 85 5 4332
spec 4428 709 4429
* 4425 4208
refl 4431
law 4432
subst 4424 4425 4359 4430 4433
subst 4215 4417 4360 4422 4434
subst 4215 4360 4219 4416 4435
subst 4215 4219 3577 4358 4436
subst 4207 4208 1438 4212 4437
subst 3585 64 1001 4203 4438
refl 3567
law 4440
subst 3579 3567 3577 4439 4441
= 4329 3584
= 1 864
+ 2235 1
= 4445 3439
imp 4446 89
all 4447
imp 4448 89
+ 3444 1405
= 17 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4449 4455
imp 4456 89
imp 4457 89
imp 3436 4458
imp 4459 89
imp 4460 89
imp 981 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
= 184 3382
imp 4470 89
all 4471
imp 4472 89
= 59 3587
imp 4474 89
all 4475
imp 4476 89
imp 4477 1006
all 4478
imp 4479 1026
imp 4479 89
imp 4481 1040
imp 4482 89
imp 4480 4483
imp 4484 89
imp 1000 4485
imp 4473 4486
all 4487
all 4488
s 3328
* 4490 5
s 4491
= 2859 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 709
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 4505 89
imp 4489 4506
imp 4507 89
imp 4508 89
imp 981 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
= 712 2841
imp 4518 89
all 4519
imp 4520 89
= 712 2132
imp 4522 89
all 4523
imp 4524 89
imp 2895 1005
imp 3123 4526
all 4527
imp 4528 89
imp 4525 4529
imp 4530 89
imp 4531 89
imp 4521 4532
imp 4533 89
= 4341 3070
imp 4535 89
all 4536
imp 4537 89
= 4341 2841
imp 4539 89
all 4540
imp 4541 89
imp 3123 1693
imp 3245 4543
all 4544
imp 4545 89
imp 4542 4546
imp 4547 89
imp 4548 89
imp 4538 4549
imp 4550 89
+ 1829 1
= 4552 2957
imp 4553 89
all 4554
imp 4555 89
+ 2962 1260
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 89
imp 2955 4565
imp 4566 89
imp 4567 89
imp 981 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
= 2809 3612
imp 4577 89
all 4578
imp 4579 89
+ 3617 1001
= 17 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4580 4586
imp 4587 89
imp 4588 89
imp 3609 4589
imp 4590 89
imp 4591 89
imp 981 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
= 480 3877
imp 4601 89
all 4602
imp 4603 89
+ 3882 127
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4604 4610
imp 4611 89
imp 4612 89
imp 3874 4613
imp 4614 89
imp 4615 89
imp 981 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
* 70 709
= 864 4625
imp 4624 4626
imp 3988 4627
imp 4600 4628
imp 4576 4629
imp 4551 4630
* 1260 1
= 4632 3191
imp 4633 89
all 4634
imp 4635 89
= 4632 3070
imp 4637 89
all 4638
imp 4639 89
imp 3245 1476
imp 3927 4641
all 4642
imp 4643 89
imp 4640 4644
imp 4645 89
imp 4646 89
imp 4636 4647
imp 4648 89
= 4445 2910
imp 4650 89
all 4651
imp 4652 89
+ 2915 1405
= 17 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4661 89
imp 2907 4662
imp 4663 89
imp 4664 89
imp 981 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
= 4552 3688
imp 4674 89
all 4675
imp 4676 89
+ 3693 1260
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 89
imp 3684 4686
imp 4687 89
imp 4688 89
imp 981 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
= 480 3963
imp 4698 89
all 4699
imp 4700 89
+ 3968 127
= 17 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4701 4707
imp 4708 89
imp 4709 89
imp 3960 4710
imp 4711 89
imp 4712 89
imp 981 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
* 59 1001
= 1662 4722
imp 4721 4723
imp 4083 4724
imp 4697 4725
imp 4673 4726
imp 4649 4727
all 4728
* 1405 1
= 4730 3333
imp 4731 89
all 4732
imp 4733 89
= 4730 3191
imp 4735 89
all 4736
imp 4737 89
imp 3927 1740
imp 3424 4739
all 4740
imp 4741 89
imp 4738 4742
imp 4743 89
imp 4744 89
imp 4734 4745
imp 4746 89
= 3638 3138
imp 4748 89
all 4749
imp 4750 89
+ 3143 1438
= 17 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4751 4757
imp 4758 89
imp 4759 89
imp 3135 4760
imp 4761 89
imp 4762 89
imp 981 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
= 2859 3765
imp 4772 89
all 4773
imp 4774 89
+ 3770 709
= 17 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4775 4781
imp 4782 89
imp 4783 89
imp 3762 4784
imp 4785 89
imp 4786 89
imp 981 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
= 184 3667
imp 4796 89
all 4797
imp 4798 89
= 59 3745
imp 4800 89
all 4801
imp 4802 89
imp 4803 1006
all 4804
imp 4805 1026
imp 4805 89
imp 4807 1040
imp 4808 89
imp 4806 4809
imp 4810 89
imp 1000 4811
imp 4799 4812
all 4813
all 4814
s 3467
* 4816 5
s 4817
= 435 4818
imp 4819 89
all 4820
imp 4821 89
* 1 4818
+ 4823 142
= 17 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4822 4829
imp 4830 89
imp 4831 89
imp 4815 4832
imp 4833 89
imp 4834 89
imp 981 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
= 480 4058
imp 4844 89
all 4845
imp 4846 89
+ 4063 127
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
imp 4855 89
imp 4055 4856
imp 4857 89
imp 4858 89
imp 981 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
* 1001 17
* 59 1260
= 4868 4869
imp 4867 4870
imp 4843 4871
imp 4795 4872
imp 4771 4873
imp 4747 4874
all 4875
all 4876
* 1438 1
= 4878 3381
imp 4879 89
all 4880
imp 4881 89
= 4878 3333
imp 4883 89
all 4884
imp 4885 89
imp 3424 2180
imp 3471 4887
all 4888
imp 4889 89
imp 4886 4890
imp 4891 89
imp 4892 89
imp 4882 4893
imp 4894 89
= 2809 3260
imp 4896 89
all 4897
imp 4898 89
+ 3265 1001
= 17 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4899 4905
imp 4906 89
imp 4907 89
imp 3257 4908
imp 4909 89
imp 4910 89
imp 981 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
= 184 3746
imp 4920 89
all 4921
imp 4922 89
imp 4923 3832
all 4924
all 4925
s 3593
* 4927 5
s 4928
= 2859 4929
imp 4930 89
all 4931
imp 4932 89
* 1 4929
+ 4934 709
= 17 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4933 4940
imp 4941 89
imp 4942 89
imp 4926 4943
imp 4944 89
imp 4945 89
imp 981 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
= 184 3745
imp 4955 89
all 4956
imp 4957 89
= 59 3818
imp 4959 89
all 4960
imp 4961 89
imp 4962 1006
all 4963
imp 4964 1026
imp 4964 89
imp 4966 1040
imp 4967 89
imp 4965 4968
imp 4969 89
imp 1000 4970
imp 4958 4971
all 4972
all 4973
s 3592
* 4975 5
s 4976
= 435 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 142
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
imp 4990 89
imp 4974 4991
imp 4992 89
imp 4993 89
imp 981 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
= 480 4818
imp 5003 89
all 5004
imp 5005 89
+ 4823 127
= 17 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5006 5012
imp 5013 89
imp 5014 89
imp 4815 5015
imp 5016 89
imp 5017 89
imp 981 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
* 59 1405
= 812 5027
imp 5026 5028
imp 5002 5029
imp 4954 5030
imp 4919 5031
imp 4895 5032
all 5033
all 5034
all 5035
= 712 3467
imp 5037 89
all 5038
imp 5039 89
= 712 3381
imp 5041 89
all 5042
imp 5043 89
imp 3471 1005
imp 3948 5045
all 5046
imp 5047 89
imp 5044 5048
imp 5049 89
imp 5050 89
imp 5040 5051
imp 5052 89
= 184 3819
imp 5054 89
all 5055
imp 5056 89
v n22
* 5058 3818
= 59 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 1006
all 5064
imp 5065 1026
imp 5065 89
imp 5067 1040
imp 5068 89
imp 5066 5069
imp 5070 89
imp 1000 5071
imp 5057 5072
all 5073
all 5074
s 3668
* 5076 5
s 5077
= 2859 5078
imp 5079 89
all 5080
imp 5081 89
* 1 5078
+ 5083 709
= 17 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5082 5089
imp 5090 89
imp 5091 89
imp 5075 5092
imp 5093 89
imp 5094 89
imp 981 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
= 184 3818
imp 5104 89
all 5105
imp 5106 89
= 59 5058
imp 5108 89
all 5109
imp 5110 89
imp 5111 1006
all 5112
imp 5113 1026
imp 5113 89
imp 5115 1040
imp 5116 89
imp 5114 5117
imp 5118 89
imp 1000 5119
imp 5107 5120
all 5121
all 5122
s 3667
* 5124 5
s 5125
= 435 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 142
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
imp 5139 89
imp 5123 5140
imp 5141 89
imp 5142 89
imp 981 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
= 480 4977
imp 5152 89
all 5153
imp 5154 89
+ 4982 127
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 89
imp 4974 5164
imp 5165 89
imp 5166 89
imp 981 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 2984
imp 5151 5176
imp 5103 5177
imp 2836 5178
imp 5053 5179
all 5180
all 5181
all 5182
all 5183
= 712 3592
imp 5185 89
all 5186
imp 5187 89
imp 4043 2793
all 5189
imp 5190 89
imp 2792 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
* 5058 1972
= 184 5197
imp 5198 89
all 5199
imp 5200 89
v n23
* 5202 2132
= 59 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 1006
all 5208
imp 5209 1026
imp 5209 89
imp 5211 1040
imp 5212 89
imp 5210 5213
imp 5214 89
imp 1000 5215
imp 5201 5216
all 5217
all 5218
* 3745 1405
s 5220
* 5221 5
s 5222
= 2859 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 709
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5236 89
imp 5219 5237
imp 5238 89
imp 5239 89
imp 981 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
= 184 5058
imp 5249 89
all 5250
imp 5251 89
= 59 5202
imp 5253 89
all 5254
imp 5255 89
imp 5256 1006
all 5257
imp 5258 1026
imp 5258 89
imp 5260 1040
imp 5261 89
imp 5259 5262
imp 5263 89
imp 1000 5264
imp 5252 5265
all 5266
all 5267
s 3745
* 5269 5
s 5270
= 435 5271
imp 5272 89
all 5273
imp 5274 89
* 1 5271
+ 5276 142
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5275 5282
imp 5283 89
imp 5284 89
imp 5268 5285
imp 5286 89
imp 5287 89
imp 981 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 2985
imp 5248 5297
imp 2836 5298
imp 5196 5299
all 5300
all 5301
all 5302
all 5303
all 5304
spec 5305 1972 3008
spec 5184 142 5306
spec 5036 127 5307
spec 4877 17 5308
spec 4729 5 5309
spec 4631 709 5310
mp 4534 5311 3008
mp 2836 5312 3008
mp 4517 5313 3008
mp 3902 5314 3008
mp 4469 5315 3008
refl 812
law 5317
subst 4444 812 3576 5316 5318
subst 4443 3576 812 5319 4355
subst 3574 3577 3567 4442 5320
* 1 1405
= 5322 3573
* 1 127
= 1 1438
* 3467 1438
= 184 5326
imp 5327 89
all 5328
imp 5329 89
* 3592 1972
= 59 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 1006
all 5336
imp 5337 1026
imp 5337 89
imp 5339 1040
imp 5340 89
imp 5338 5341
imp 5342 89
imp 1000 5343
imp 5330 5344
all 5345
all 5346
* 127 1001
s 5348
+ 5349 1
* 3333 1260
s 5351
* 5352 5
s 5353
= 5350 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 5348
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
imp 5367 89
imp 5347 5368
imp 5369 89
imp 5370 89
imp 981 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
+ 3258 1
= 5380 5354
imp 5381 89
all 5382
imp 5383 89
+ 5359 2132
= 17 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5384 5390
imp 5391 89
imp 5392 89
imp 5347 5393
imp 5394 89
imp 5395 89
imp 981 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
= 184 5331
imp 5405 89
all 5406
imp 5407 89
* 3667 2132
= 59 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 1006
all 5414
imp 5415 1026
imp 5415 89
imp 5417 1040
imp 5418 89
imp 5416 5419
imp 5420 89
imp 1000 5421
imp 5408 5422
all 5423
all 5424
s 2841
+ 5426 1
* 3381 1405
s 5428
* 5429 5
s 5430
= 5427 5431
imp 5432 89
all 5433
imp 5434 89
* 1 5431
+ 5436 2841
= 17 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5435 5442
imp 5443 89
imp 5444 89
imp 5425 5445
imp 5446 89
imp 5447 89
imp 981 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
= 480 5431
imp 5457 89
all 5458
imp 5459 89
+ 5436 127
= 17 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
imp 5468 89
imp 5425 5469
imp 5470 89
imp 5471 89
imp 981 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
= 1438 1
imp 5480 5481
imp 5456 5482
= 184 5409
imp 5484 89
all 5485
imp 5486 89
* 3745 2841
= 59 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 1006
all 5493
imp 5494 1026
imp 5494 89
imp 5496 1040
imp 5497 89
imp 5495 5498
imp 5499 89
imp 1000 5500
imp 5487 5501
all 5502
all 5503
s 5326
* 5505 5
s 5506
= 435 5507
imp 5508 89
all 5509
imp 5510 89
* 1 5507
+ 5512 142
= 17 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5511 5518
imp 5519 89
imp 5520 89
imp 5504 5521
imp 5522 89
imp 5523 89
imp 981 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
= 480 5507
imp 5533 89
all 5534
imp 5535 89
+ 5512 127
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 89
imp 5504 5545
imp 5546 89
imp 5547 89
imp 981 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 119
imp 5532 5557
all 5558
* 3818 3070
= 59 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 1006
all 5565
imp 5566 1026
imp 5566 89
imp 5568 1040
imp 5569 89
imp 5567 5570
imp 5571 89
imp 1000 5572
imp 1736 5573
all 5574
all 5575
imp 5576 1811
imp 5577 89
imp 5578 89
imp 981 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5576 1768
imp 5588 89
imp 5589 89
imp 981 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 119
imp 5587 5599
all 5600
all 5601
spec 1827 4208 3008
spec 5602 4208 5603
spec 5559 1405 5604
spec 5483 5324 5605
imp 1253 1045
all 5607
all 5608
* 394 5
s 5610
= 5427 5611
imp 5612 89
all 5613
imp 5614 89
* 1 5611
+ 5616 2841
= 17 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 5615 5622
imp 5623 89
imp 5624 89
imp 5609 5625
imp 5626 89
imp 5627 89
imp 981 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
subst 5636 1438 4208 3008 3008
mp 5404 5606 5637
= 3903 709
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
= 3935 1001
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
* 127 1260
s 5649
+ 5650 1
= 5651 5431
imp 5652 89
all 5653
imp 5654 89
+ 5436 5649
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5655 5661
imp 5662 89
imp 5663 89
imp 5425 5664
imp 5665 89
imp 5666 89
imp 981 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 3989 5675
imp 4576 5676
imp 5648 5677
imp 3934 5678
= 4030 1260
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
= 2520 5507
imp 5685 89
all 5686
imp 5687 89
+ 5512 2518
= 17 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5688 5694
imp 5695 89
imp 5696 89
imp 5504 5697
imp 5698 89
imp 5699 89
imp 981 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 4084 5708
imp 2935 5709
imp 5684 5710
imp 4029 5711
all 5712
spec 4188 142 4189
spec 5713 127 5714
spec 5679 1 5715
mp 3919 5716 3008
= 4341 5
imp 5718 89
all 5719
imp 5720 89
= 3935 5
imp 5722 89
all 5723
imp 5724 89
imp 5721 5725
imp 5647 5726
= 4030 17
imp 5728 89
all 5729
imp 5730 89
= 4030 5
imp 5732 89
all 5733
imp 5734 89
imp 291 5735
imp 5731 5736
all 5737
spec 342 2841 3008
spec 5738 142 5739
spec 5727 2132 5740
mp 5642 5741 3008
mp 4521 3008 3008
intro 5743
intro 5744
mp 4533 3008 5745
intro 5746
dne 5747
mp 4521 5742 5748
mp 3907 3008 5749
intro 5750
mp 5643 5717 5751
mp 2836 5752 3008
mp 3867 5753 4198
mp 5379 5638 5754
refl 1405
law 5756
subst 5325 1405 5324 5755 5757
* 5 142
* 5759 1
= 5760 3573
* 2841 17
= 1 1405
* 3467 3382
= 184 5764
imp 5765 89
all 5766
imp 5767 89
* 3592 3587
= 59 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 1006
all 5774
imp 5775 1026
imp 5775 89
imp 5777 1040
imp 5778 89
imp 5776 5779
imp 5780 89
imp 1000 5781
imp 5768 5782
all 5783
all 5784
* 3333 709
s 5786
+ 5787 1
* 3333 3328
s 5789
* 5790 5
s 5791
= 5788 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 5786
= 17 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
imp 5805 89
imp 5785 5806
imp 5807 89
imp 5808 89
imp 981 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
= 3685 5792
imp 5818 89
all 5819
imp 5820 89
+ 5797 1972
= 17 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5821 5827
imp 5828 89
imp 5829 89
imp 5785 5830
imp 5831 89
imp 5832 89
imp 981 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
= 184 5769
imp 5842 89
all 5843
imp 5844 89
* 3667 3593
= 59 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 1006
all 5851
imp 5852 1026
imp 5852 89
imp 5854 1040
imp 5855 89
imp 5853 5856
imp 5857 89
imp 1000 5858
imp 5845 5859
all 5860
all 5861
* 3381 3334
s 5863
* 5864 5
s 5865
= 5380 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 2132
= 17 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
imp 5879 89
imp 5862 5880
imp 5881 89
imp 5882 89
imp 981 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
= 480 5866
imp 5892 89
all 5893
imp 5894 89
+ 5871 127
= 17 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
imp 5903 89
imp 5862 5904
imp 5905 89
imp 5906 89
imp 981 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
= 1405 1
imp 5915 5916
imp 5891 5917
= 184 5846
imp 5919 89
all 5920
imp 5921 89
* 3745 3668
= 59 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 1006
all 5928
imp 5929 1026
imp 5929 89
imp 5931 1040
imp 5932 89
imp 5930 5933
imp 5934 89
imp 1000 5935
imp 5922 5936
all 5937
all 5938
s 5764
* 5940 5
s 5941
= 435 5942
imp 5943 89
all 5944
imp 5945 89
* 1 5942
+ 5947 142
= 17 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5946 5953
imp 5954 89
imp 5955 89
imp 5939 5956
imp 5957 89
imp 5958 89
imp 981 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
= 480 5942
imp 5968 89
all 5969
imp 5970 89
+ 5947 127
= 17 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5971 5977
imp 5978 89
imp 5979 89
imp 5939 5980
imp 5981 89
imp 5982 89
imp 981 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 119
imp 5967 5992
all 5993
* 3818 3746
= 59 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 1006
all 6000
imp 6001 1026
imp 6001 89
imp 6003 1040
imp 6004 89
imp 6002 6005
imp 6006 89
imp 1000 6007
imp 1736 6008
all 6009
all 6010
imp 6011 1811
imp 6012 89
imp 6013 89
imp 981 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6011 1768
imp 6023 89
imp 6024 89
imp 981 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 119
imp 6022 6034
all 6035
all 6036
* 2841 2133
spec 1827 6038 3008
spec 6037 6038 6039
spec 5994 1260 6040
spec 5918 5762 6041
= 5380 5611
imp 6043 89
all 6044
imp 6045 89
+ 5616 2132
= 17 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6046 6052
imp 6053 89
imp 6054 89
imp 5609 6055
imp 6056 89
imp 6057 89
imp 981 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
* 2842 1972
* 3070 2841
* 6068 2132
= 6069 1
* 2132 2841
* 1972 6071
* 3070 2842
= 1 6073
= 6073 1
* 1972 2132
* 2841 6076
* 3070 6071
= 6078 1
* 1972 2842
* 2132 6068
* 2132 1
= 6081 6082
spec 4247 2132 4248
refl 6080
law 6085
subst 6083 2842 6071 6084 6086
* 1972 2841
* 6088 2132
* 2132 3070
* 6090 1
* 2132 3903
= 6091 6092
* 4306 1
* 2841 59
= 6094 6095
all 6096
spec 86 1972 3008
spec 6097 2841 6098
spec 6093 2132 6099
* 3065 2132
* 3071 2841
= 6102 3570
spec 4247 1972 4248
refl 6101
law 6105
subst 6103 3065 6088 6104 6106
= 1 6102
* 3071 1
* 3070 6082
= 6109 6110
spec 4282 1972 4283
spec 6111 2132 6112
subst 6108 6101 6077 6113 6106
subst 6079 6101 6089 6107 6114
subst 6079 6089 6080 6100 6115
subst 6079 6080 6072 6087 6116
= 6073 3903
= 3507 3570
spec 66 2132 3008
spec 6119 1972 6120
refl 6038
law 6122
subst 6118 2133 6076 6121 6123
subst 6075 6077 6072 6117 6124
subst 6074 6038 6072 6125 6123
* 6071 1972
* 2841 3070
* 6128 2132
= 6129 1
* 2132 6088
* 2841 6090
= 6132 1
* 6076 2841
* 6071 1
* 2132 3507
= 6135 6136
spec 6097 2132 6098
spec 6137 2841 6138
* 2133 2841
* 2842 3070
= 6141 4246
refl 6140
law 6143
subst 6142 2133 6076 6121 6144
= 1 6141
* 2842 1
* 2841 6082
= 6147 6148
* 3070 5
* 6150 1
* 3070 59
= 6151 6152
all 6153
spec 86 2132 3008
spec 6154 1972 6155
spec 6149 2841 6156
subst 6146 6140 6131 6157 6144
subst 6133 6140 6134 6145 6158
subst 6133 6134 6072 6139 6159
* 2132 3065
* 2841 3071
= 6162 3507
refl 6161
law 6164
subst 6163 3065 6088 6104 6165
* 6128 1
* 2841 3903
= 6167 6168
spec 6154 2841 6155
spec 6169 1972 6170
subst 6130 6161 6131 6166 6171
subst 6130 6131 6072 6160 6172
* 1 2132
= 6069 6174
refl 6067
law 6176
subst 6175 2842 6071 6084 6177
subst 6070 6127 6072 6173 6178
subst 6070 6072 6038 6126 6179
subst 6066 6067 6038 6180 3008
mp 5841 6042 6181
imp 5768 4486
all 6183
all 6184
imp 6185 5806
imp 6186 89
imp 6187 89
imp 981 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 5845 3606
all 6197
all 6198
imp 6199 5904
imp 6200 89
imp 6201 89
imp 981 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 5915
imp 1398 3681
all 6212
all 6213
imp 6214 1489
imp 6215 89
imp 6216 89
imp 981 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 1398 5936
all 6226
all 6227
imp 6228 1489
imp 6229 89
imp 6230 89
imp 981 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6225 6239
all 6240
= 3903 2842
imp 6242 89
all 6243
imp 6244 89
imp 1398 4150
all 6246
all 6247
imp 6248 1489
imp 6249 89
imp 6250 89
imp 981 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 1500 6259
all 6260
all 6261
imp 5725 6262
spec 2690 2841 3008
spec 6263 2133 6264
= 1 2842
refl 2133
law 6267
subst 6266 2133 6076 6121 6268
= 3903 2132
imp 6270 89
all 6271
imp 6272 89
= 3935 2841
imp 6274 89
all 6275
imp 6276 89
= 3935 4306
imp 6278 89
all 6279
imp 6280 89
imp 6277 6281
= 4030 69
imp 6283 89
all 6284
imp 6285 89
imp 5731 6286
all 6287
spec 1076 2841 3008
spec 6288 1972 6289
spec 6282 2132 6290
* 1972 1
= 6292 2132
imp 6293 89
all 6294
imp 6295 89
= 3903 1972
imp 6297 89
all 6298
imp 6299 89
= 3935 2132
imp 6301 89
all 6302
imp 6303 89
= 6082 5
imp 6305 89
all 6306
imp 6307 89
imp 6308 5725
imp 6304 6309
spec 5738 1438 5739
spec 6310 1972 6311
= 4208 4208
= 3903 4213
imp 6314 89
spec 6315 142 3008
refl 4208
law 6317
mp 6313 6316 6318
intro 6319
subst 5725 4208 1438 4212 6320
mp 6300 6312 6321
= 59 3328
imp 6323 89
all 6324
imp 6325 89
imp 2895 2943
imp 6326 6327
all 6328
imp 6329 89
imp 6296 6330
= 6292 6068
imp 6332 89
all 6333
imp 6334 89
imp 6331 89
imp 6336 89
imp 6335 6337
mp 6336 3008 3008
intro 6339
intro 6340
mp 6338 3008 6341
intro 6342
dne 6343
mp 6296 3008 3008
intro 6345
intro 6346
mp 6331 6344 6347
intro 6348
dne 6349
mp 6296 6322 6350
mp 6273 6291 6351
subst 5725 6076 2133 6269 6352
mp 6245 6265 6353
spec 6241 6038 6354
spec 6211 5762 6355
* 709 3587
= 184 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 3606
all 6362
all 6363
* 127 3334
s 6365
* 6366 5
s 6367
= 5350 6368
imp 6369 89
all 6370
imp 6371 89
* 1 6368
+ 6373 5348
= 17 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6372 6379
imp 6380 89
imp 6381 89
imp 6364 6382
imp 6383 89
imp 6384 89
imp 981 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
= 480 3612
imp 6394 89
all 6395
imp 6396 89
+ 3617 127
= 17 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6397 6403
imp 6404 89
imp 6405 89
imp 3609 6406
imp 6407 89
imp 6408 89
imp 981 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
* 709 3593
= 184 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 3681
all 6423
all 6424
* 127 3382
s 6426
* 6427 5
s 6428
= 2520 6429
imp 6430 89
all 6431
imp 6432 89
* 1 6429
+ 6434 2518
= 17 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6433 6440
imp 6441 89
imp 6442 89
imp 6425 6443
imp 6444 89
imp 6445 89
imp 981 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
all 6454
imp 6417 6455
spec 2552 2133 3008
spec 6456 17 6457
mp 4517 6458 3008
spec 6393 2841 6459
mp 6196 6356 6460
mp 5817 6182 6461
refl 1260
law 6463
subst 5763 1260 5762 6462 6464
* 3070 127
* 5759 6466
= 6467 1
* 127 2841
* 17 6469
* 1 6470
= 1 3573
* 3570 1621
* 3572 2518
= 6474 1
* 2841 1621
* 1 6476
* 3070 2518
* 5 6478
= 6479 59
= 6478 1
* 2841 127
* 17 6482
* 3070 142
* 127 6484
= 6485 330
spec 4247 127 4248
refl 6483
law 6488
subst 6486 6482 6469 6487 6489
* 17 2841
* 6491 127
* 127 3070
* 6493 1
* 127 3903
= 6494 6495
* 743 1
* 142 59
= 6497 6498
all 6499
spec 86 17 3008
spec 6500 2841 6501
spec 6496 127 6502
* 5762 127
* 6466 142
* 1 142
= 6505 6506
spec 4247 17 4248
refl 6504
law 6509
subst 6507 5762 6491 6508 6510
= 1 6505
* 6466 1
* 3070 330
= 6513 6514
spec 4282 17 4283
spec 6515 127 6516
subst 6512 6504 6476 6517 6510
subst 6481 6504 6492 6511 6518
subst 6481 6492 6483 6503 6519
subst 6481 6483 6470 6490 6520
refl 6477
law 6522
subst 6480 6476 6470 6521 6523
spec 4331 1621 4333
subst 6475 6477 6471 6524 6525
= 3573 4329
= 745 6506
spec 66 127 3008
spec 6528 17 6529
refl 3571
law 6531
subst 6527 812 1621 6530 6532
subst 3574 6473 6471 6526 6533
subst 6472 3571 6471 6534 6532
* 5324 6491
* 5759 6493
= 6537 1
* 127 6491
* 1 6539
* 142 6493
* 5 6541
= 6542 59
= 6541 1
* 1621 2841
* 2518 1
* 127 745
= 6546 6547
spec 6500 127 6501
spec 6548 2841 6549
* 812 2841
* 864 3070
= 6552 4246
refl 6551
law 6554
subst 6553 812 1621 6530 6555
= 1 6552
* 864 1
* 142 330
= 6558 6559
* 710 1
* 709 59
= 6561 6562
all 6563
spec 86 127 3008
spec 6564 17 6565
spec 6560 2841 6566
subst 6557 6551 6539 6567 6555
subst 6544 6551 6545 6556 6568
subst 6544 6545 6470 6550 6569
refl 6540
law 6571
subst 6543 6539 6470 6570 6572
* 5 745
= 5760 6574
spec 85 127 4332
spec 6575 6491 6576
subst 6538 6540 6471 6573 6577
= 6467 5760
* 5324 5762
refl 6580
law 6581
subst 6579 5762 6491 6508 6582
subst 6468 6536 6471 6578 6583
subst 6468 6471 3571 6535 6584
subst 5761 5762 1260 6465 6585
subst 5323 5324 1405 5758 6586
subst 3569 3571 3567 5321 6587
mp 3568 3008 6588
intro 6589
gen 6590
mp 3515 3566 6591
intro 6592
dne 6593
mp 3502 3008 6594
intro 6595
= 2580 1
* 2132 2132
* 6598 69
* 2841 2841
* 6600 812
= 6601 1
* 6506 127
* 6598 6603
= 1 3567
* 1 709
* 6606 1438
* 6600 3576
= 6607 6608
= 1 1001
* 3191 127
s 6611
+ 6612 1
= 6613 4492
imp 6614 89
all 6615
imp 6616 89
+ 4497 6611
= 17 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6617 6623
imp 6624 89
imp 6625 89
imp 4489 6626
imp 6627 89
imp 6628 89
imp 981 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
= 4445 4492
imp 6638 89
all 6639
imp 6640 89
+ 4497 1405
= 17 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6641 6647
imp 6648 89
imp 6649 89
imp 4489 6650
imp 6651 89
imp 6652 89
imp 981 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
= 1001 1
imp 6417 6662
imp 3662 6663
= 435 3688
imp 6665 89
all 6666
imp 6667 89
+ 3693 142
= 17 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6668 6674
imp 6675 89
imp 6676 89
imp 3684 6677
imp 6678 89
imp 6679 89
imp 981 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 3737 119
imp 6688 6689
all 6690
imp 1736 3759
all 6692
all 6693
imp 6694 1811
imp 6695 89
imp 6696 89
imp 981 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6694 1768
imp 6706 89
imp 6707 89
imp 981 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 119
imp 6705 6717
all 6718
all 6719
spec 1827 2133 3008
spec 6720 2133 6721
spec 6691 709 6722
spec 6664 6082 6723
mp 6661 6724 3008
imp 4473 3433
all 6726
all 6727
imp 6728 6626
imp 6729 89
imp 6730 89
imp 981 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 3591 3480
all 6740
all 6741
imp 6742 6406
imp 6743 89
imp 6744 89
imp 981 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 6417
imp 1398 3957
all 6755
all 6756
imp 6757 1489
imp 6758 89
imp 6759 89
imp 981 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 6225
all 6769
= 3903 5
imp 6771 89
all 6772
imp 6773 89
= 59 5220
imp 6775 89
all 6776
imp 6777 89
imp 6778 1006
all 6779
imp 6780 1026
imp 6780 89
imp 6782 1040
imp 6783 89
imp 6781 6784
imp 6785 89
imp 1000 6786
imp 1398 6787
all 6788
all 6789
imp 6790 1489
imp 6791 89
imp 6792 89
imp 981 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 1500 6801
all 6802
all 6803
imp 6774 6804
spec 2690 2132 3008
spec 6805 1972 6806
mp 3511 6807 3008
spec 6770 2133 6808
spec 6754 6082 6809
* 709 3381
= 184 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 3480
all 6816
all 6817
* 127 3191
s 6819
* 6820 5
s 6821
= 2520 6822
imp 6823 89
all 6824
imp 6825 89
* 1 6822
+ 6827 2518
= 17 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6826 6833
imp 6834 89
imp 6835 89
imp 6818 6836
imp 6837 89
imp 6838 89
imp 981 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
* 709 3467
= 184 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 3957
all 6853
all 6854
* 127 3333
s 6856
* 6857 5
s 6858
= 2520 6859
imp 6860 89
all 6861
imp 6862 89
* 1 6859
+ 6864 2518
= 17 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6863 6870
imp 6871 89
imp 6872 89
imp 6855 6873
imp 6874 89
imp 6875 89
imp 981 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
all 6884
imp 4624 6885
spec 2552 1972 3008
spec 6886 1 6887
mp 3464 6888 3008
spec 6847 2132 6889
mp 6739 6810 6890
mp 6637 6725 6891
refl 709
law 6893
subst 6610 709 6082 6892 6894
* 4306 709
* 6896 1
= 6897 6608
subst 5325 1405 3505 3008 5757
* 6896 4208
= 6900 1
* 142 6598
* 127 6902
* 1 6903
= 1 6608
= 6608 1
* 1 2518
* 6598 6907
* 6600 4223
= 6909 1
* 142 2132
* 127 6911
* 1 6912
* 2132 6913
* 2841 4218
= 6915 1
* 2132 6912
* 1 6917
* 2841 4217
* 5 6919
= 6920 59
= 6919 1
* 2132 6911
* 127 6923
* 2841 4216
* 142 6925
= 6926 745
= 6925 1
* 6911 2132
* 4216 1
* 709 3507
= 6930 6931
spec 4263 2132 4264
spec 6932 2132 6933
* 2132 142
* 6935 2132
* 4241 2841
= 6937 3570
spec 6119 142 6120
refl 6936
law 6940
subst 6938 6935 6911 6939 6941
= 1 6937
* 4241 1
* 2841 712
= 6944 6945
spec 6154 142 6155
spec 6946 2132 6947
subst 6943 6936 6923 6948 6941
subst 6928 6936 6929 6942 6949
subst 6928 6929 6902 6934 6950
refl 6924
law 6952
subst 6927 6923 6902 6951 6953
* 127 2132
* 6955 6911
* 4253 1
* 142 3507
= 6957 6958
spec 6564 2132 6565
spec 6959 6911 6960
* 3505 6911
* 4208 4216
* 1 4216
= 6963 6964
spec 6119 127 6120
refl 6962
law 6967
subst 6965 3505 6955 6966 6968
= 1 6963
* 4208 1
* 2841 745
= 6971 6972
spec 6154 127 6155
spec 6973 6911 6974
subst 6970 6962 6917 6975 6968
subst 6922 6962 6956 6969 6976
subst 6922 6956 6924 6961 6977
subst 6922 6924 6903 6954 6978
refl 6918
law 6980
subst 6921 6917 6903 6979 6981
* 6174 6912
* 4293 1
* 5 3507
= 6984 6985
spec 85 2132 4332
spec 6986 6912 6987
* 6082 6912
* 4306 4217
* 1 4217
= 6990 6991
spec 6119 1 6120
refl 6989
law 6994
subst 6992 6082 6174 6993 6995
= 1 6990
spec 6154 1 6155
spec 6096 6912 6998
subst 6997 6989 6914 6999 6995
subst 6916 6989 6983 6996 7000
subst 6916 6983 6918 6988 7001
subst 6916 6918 6904 6982 7002
* 2132 6907
* 2132 7004
* 2841 4229
= 7006 3507
= 4229 1
* 2132 2518
* 1 7009
= 4236 59
= 4235 1
* 127 6935
= 4242 745
refl 7013
law 7015
subst 7014 6935 6911 6939 7016
* 6955 142
spec 6959 142 6960
* 3505 142
= 4267 6606
refl 7020
law 7022
subst 7021 3505 6955 6966 7023
= 1 4267
spec 6973 142 6974
subst 7025 7020 7009 7026 7023
subst 7012 7020 7018 7024 7027
subst 7012 7018 7013 7019 7028
subst 7012 7013 6912 7017 7029
refl 7010
law 7031
subst 7011 7009 6912 7030 7032
* 6174 2518
spec 6986 2518 6987
* 6082 2518
* 1 4222
= 4307 7037
refl 7036
law 7039
subst 7038 6082 6174 6993 7040
= 1 4307
spec 6096 2518 6998
subst 7042 7036 7004 7043 7040
subst 7008 7036 7034 7041 7044
subst 7008 7034 7010 7035 7045
subst 7008 7010 6913 7033 7046
refl 7005
law 7048
subst 7007 7004 6913 7047 7049
* 6600 1
* 2841 3507
= 7051 7052
spec 6154 2132 6155
spec 7053 6907 7054
subst 6910 7005 6914 7050 7055
subst 6910 6914 6904 7003 7056
= 6608 7051
= 3576 1
* 1 864
= 4338 59
= 712 6606
spec 66 142 3008
spec 7062 127 7063
refl 7060
law 7065
subst 7061 864 2518 7064 7066
* 3575 1
* 5 712
= 7068 7069
spec 85 142 4332
spec 7070 127 7071
subst 7059 7060 6907 7067 7072
refl 6604
law 7074
subst 7058 6603 6907 7073 7075
subst 6906 6908 6904 7057 7076
subst 6905 6604 6904 7077 7075
* 1 6911
* 7079 6955
* 5 4216
* 7081 4253
= 7082 1
* 6911 6955
* 1 7084
* 4216 4253
* 5 7086
= 7087 59
= 7086 1
* 127 6598
* 142 7090
* 142 6600
* 709 7092
= 7093 1
* 2518 6598
* 4222 1
* 142 712
= 7096 7097
spec 6564 142 6565
spec 7098 6598 7099
* 864 6598
* 1662 6600
* 1 6600
= 7102 7103
refl 7101
law 7105
subst 7104 864 2518 7064 7106
= 1 7102
* 1662 1
* 709 745
= 7109 7110
spec 4263 127 4264
spec 7111 6598 7112
subst 7108 7101 7091 7113 7106
subst 7094 7101 7095 7107 7114
subst 7094 7095 6903 7100 7115
* 2132 6955
* 142 7117
* 2841 4253
* 709 7119
= 7120 712
= 7119 1
* 6955 2132
spec 6959 2132 6960
* 3505 2132
* 4208 2841
= 7126 3570
refl 7125
law 7128
subst 7127 3505 6955 6966 7129
= 1 7126
spec 6973 2132 6974
subst 7131 7125 7117 7132 7129
subst 7122 7125 7123 7130 7133
subst 7122 7123 7090 7124 7134
refl 7118
law 7136
subst 7121 7117 7090 7135 7137
spec 6932 6955 6933
subst 7089 7118 7091 7138 7139
subst 7089 7091 6903 7116 7140
refl 7085
law 7142
subst 7088 7084 6903 7141 7143
* 7081 1
* 5 6930
= 7145 7146
spec 85 6911 4332
spec 7147 6955 7148
subst 7083 7085 6904 7144 7149
* 7079 3505
* 7081 4208
= 7152 7145
refl 7151
law 7154
subst 7153 3505 6955 6966 7155
* 1 4208
= 6900 7157
* 6082 142
= 6896 1
* 6174 142
* 4293 709
= 7162 1
* 1 6935
* 5 4241
= 7165 59
refl 7164
law 7167
subst 7166 6935 6911 6939 7168
spec 6986 142 6987
subst 7163 7164 7079 7169 7170
= 6896 6606
refl 7159
law 7173
subst 7172 6082 6174 6993 7174
subst 7160 7161 7079 7171 7175
* 7159 3505
refl 7177
law 7178
subst 7158 7159 7079 7176 7179
subst 6901 7151 7080 7156 7180
subst 6901 7080 6904 7150 7181
subst 6901 6904 6604 7078 7182
subst 6898 3505 1405 6899 7183
subst 6609 6082 709 6895 7184
refl 3501
law 7186
subst 6605 3501 6604 7185 7187
= 7051 6608
= 1 812
= 184 3191
imp 7191 89
all 7192
imp 7193 89
imp 3927 1006
all 7195
imp 7196 1026
imp 7196 89
imp 7198 1040
imp 7199 89
imp 7197 7200
imp 7201 89
imp 1000 7202
imp 7194 7203
all 7204
all 7205
* 5426 5
s 7207
= 4552 7208
imp 7209 89
all 7210
imp 7211 89
* 1 7208
+ 7213 1260
= 17 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7212 7219
imp 7220 89
imp 7221 89
imp 7206 7222
imp 7223 89
imp 7224 89
imp 981 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
= 184 3334
imp 7234 89
all 7235
imp 7236 89
imp 7237 3395
all 7238
all 7239
s 6068
* 7241 5
s 7242
= 435 7243
imp 7244 89
all 7245
imp 7246 89
* 1 7243
+ 7248 142
= 17 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7247 7254
imp 7255 89
imp 7256 89
imp 7240 7257
imp 7258 89
imp 7259 89
imp 981 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 2131 1749
all 7269
all 7270
= 2859 2151
imp 7272 89
all 7273
imp 7274 89
+ 2156 709
= 17 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7275 7281
imp 7282 89
imp 7283 89
imp 7271 7284
imp 7285 89
imp 7286 89
imp 981 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
= 745 2132
imp 7296 89
all 7297
imp 7298 89
= 745 1972
imp 7300 89
all 7301
imp 7302 89
imp 2943 783
imp 2895 7304
all 7305
imp 7306 89
imp 7303 7307
imp 7308 89
imp 7309 89
imp 7299 7310
imp 7311 89
imp 3464 2984
imp 3902 7313
imp 4517 7314
imp 2836 7315
imp 4534 7316
= 435 3963
imp 7318 89
all 7319
imp 7320 89
+ 3968 142
= 17 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 7321 7327
imp 7328 89
imp 7329 89
imp 3960 7330
imp 7331 89
imp 7332 89
imp 981 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
* 59 709
= 864 7342
imp 4624 7343
imp 7341 7344
imp 4600 7345
imp 4576 7346
imp 4551 7347
all 7348
= 2859 3688
imp 7350 89
all 7351
imp 7352 89
+ 3693 709
= 17 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7353 7359
imp 7360 89
imp 7361 89
imp 3684 7362
imp 7363 89
imp 7364 89
imp 981 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
* 709 17
= 7374 4722
imp 4721 7375
imp 4083 7376
imp 7373 7377
imp 4673 7378
imp 4649 7379
all 7380
all 7381
= 2809 3138
imp 7383 89
all 7384
imp 7385 89
+ 3143 1001
= 17 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7386 7392
imp 7393 89
imp 7394 89
imp 3135 7395
imp 7396 89
imp 7397 89
imp 981 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
= 812 4869
imp 4867 7407
imp 4843 7408
imp 4795 7409
imp 7406 7410
imp 4747 7411
all 7412
all 7413
all 7414
= 712 3333
imp 7416 89
all 7417
imp 7418 89
imp 3424 1005
imp 3471 7420
all 7421
imp 7422 89
imp 7419 7423
imp 7424 89
imp 7425 89
imp 5044 7426
imp 7427 89
imp 5026 2984
imp 5002 7429
imp 4954 7430
imp 2836 7431
imp 7428 7432
all 7433
all 7434
all 7435
all 7436
imp 3948 2793
all 7438
imp 7439 89
imp 2792 7440
imp 7441 89
imp 7442 89
imp 5040 7443
imp 7444 89
* 3818 1972
= 184 7446
imp 7447 89
all 7448
imp 7449 89
* 5058 2132
= 59 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 1006
all 7456
imp 7457 1026
imp 7457 89
imp 7459 1040
imp 7460 89
imp 7458 7461
imp 7462 89
imp 1000 7463
imp 7450 7464
all 7465
all 7466
* 3667 1405
s 7468
* 7469 5
s 7470
= 2859 7471
imp 7472 89
all 7473
imp 7474 89
* 1 7471
+ 7476 709
= 17 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
imp 7484 89
imp 7467 7485
imp 7486 89
imp 7487 89
imp 981 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 5151 2985
imp 7496 7497
imp 2836 7498
imp 7445 7499
all 7500
all 7501
all 7502
all 7503
all 7504
spec 7505 1438 3008
spec 7437 127 7506
spec 7415 17 7507
spec 7382 5 7508
spec 7349 1 7509
spec 7317 142 7510
mp 7312 7511 3008
mp 7295 7512 3008
mp 7268 7513 3008
mp 3464 7514 3008
mp 7233 7515 3008
refl 69
law 7517
subst 7190 69 6603 7516 7518
subst 7189 6603 69 7519 7075
subst 6602 6604 3501 7188 7520
* 1 1260
= 7522 6601
* 2132 17
= 184 5428
imp 7525 89
all 7526
imp 7527 89
= 59 5326
imp 7529 89
all 7530
imp 7531 89
imp 7532 1006
all 7533
imp 7534 1026
imp 7534 89
imp 7536 1040
imp 7537 89
imp 7535 7538
imp 7539 89
imp 1000 7540
imp 7528 7541
all 7542
all 7543
* 3191 709
s 7545
+ 7546 1
* 3191 1001
s 7548
* 7549 5
s 7550
= 7547 7551
imp 7552 89
all 7553
imp 7554 89
* 1 7551
+ 7556 7545
= 17 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7555 7562
imp 7563 89
imp 7564 89
imp 7544 7565
imp 7566 89
imp 7567 89
imp 981 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
= 3685 7551
imp 7577 89
all 7578
imp 7579 89
+ 7556 1972
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
imp 7588 89
imp 7544 7589
imp 7590 89
imp 7591 89
imp 981 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
= 480 5354
imp 7601 89
all 7602
imp 7603 89
+ 5359 127
= 17 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7604 7610
imp 7611 89
imp 7612 89
imp 5347 7613
imp 7614 89
imp 7615 89
imp 981 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 5916
imp 5404 7625
= 435 5431
imp 7627 89
all 7628
imp 7629 89
+ 5436 142
= 17 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7630 7636
imp 7637 89
imp 7638 89
imp 5425 7639
imp 7640 89
imp 7641 89
imp 981 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 5480 119
imp 7650 7651
all 7652
imp 1736 5501
all 7654
all 7655
imp 7656 1811
imp 7657 89
imp 7658 89
imp 981 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7656 1768
imp 7668 89
imp 7669 89
imp 981 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 119
imp 7667 7679
all 7680
all 7681
spec 1827 3505 3008
spec 7682 3505 7683
spec 7653 1260 7684
spec 7626 7524 7685
subst 6066 1405 3505 3008 3008
mp 7600 7686 7687
imp 7528 1749
all 7689
all 7690
imp 7691 7565
imp 7692 89
imp 7693 89
imp 981 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 5330 2189
all 7703
all 7704
imp 7705 7613
imp 7706 89
imp 7707 89
imp 981 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 7624
imp 1398 2952
all 7718
all 7719
imp 7720 1489
imp 7721 89
imp 7722 89
imp 981 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 1398 5422
all 7732
all 7733
imp 7734 1489
imp 7735 89
imp 7736 89
imp 981 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7731 7745
all 7746
= 3507 142
imp 7748 89
all 7749
imp 7750 89
spec 6805 127 6806
= 3507 1972
imp 7753 89
all 7754
imp 7755 89
mp 7309 3008 3008
intro 7757
intro 7758
mp 7311 3008 7759
intro 7760
dne 7761
mp 7306 3008 3008
intro 7763
intro 7764
mp 7308 7762 7765
intro 7766
dne 7767
spec 7305 2132 7768
mp 3511 7769 3008
= 4878 1972
imp 7771 89
all 7772
imp 7773 89
= 3507 1438
imp 7775 89
all 7776
imp 7777 89
= 6292 5
imp 7779 89
all 7780
imp 7781 89
imp 7782 6774
imp 6300 7783
= 3935 17
imp 7785 89
all 7786
imp 7787 89
imp 291 5725
imp 7788 7789
all 7790
spec 342 2132 3008
spec 7791 1405 7792
spec 7784 1438 7793
= 3505 3505
= 3507 4208
imp 7796 89
spec 7797 127 3008
refl 3505
law 7799
mp 7795 7798 7800
intro 7801
subst 6774 3505 1405 6899 7802
mp 7778 7794 7803
= 59 6068
imp 7805 89
all 7806
imp 7807 89
imp 2943 2180
imp 7808 7809
all 7810
imp 7811 89
imp 7774 7812
= 4878 2842
imp 7814 89
all 7815
imp 7816 89
imp 7813 89
imp 7818 89
imp 7817 7819
mp 7818 3008 3008
intro 7821
intro 7822
mp 7820 3008 7823
intro 7824
dne 7825
mp 7774 3008 3008
intro 7827
intro 7828
mp 7813 7826 7829
intro 7830
dne 7831
mp 7774 7804 7832
mp 7756 7770 7833
mp 7751 7752 7834
spec 7747 3505 7835
spec 7717 7524 7836
* 709 1438
= 184 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 2189
all 7843
all 7844
* 5650 5
s 7846
= 5350 7847
imp 7848 89
all 7849
imp 7850 89
* 1 7847
+ 7852 5348
= 17 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7851 7858
imp 7859 89
imp 7860 89
imp 7845 7861
imp 7862 89
imp 7863 89
imp 981 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
= 480 2811
imp 7873 89
all 7874
imp 7875 89
+ 2816 127
= 17 7877
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 7876 7882
imp 7883 89
imp 7884 89
imp 2808 7885
imp 7886 89
imp 7887 89
imp 981 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
* 709 1972
= 184 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 2952
all 7902
all 7903
* 127 1405
s 7905
* 7906 5
s 7907
= 2520 7908
imp 7909 89
all 7910
imp 7911 89
* 1 7908
+ 7913 2518
= 17 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7912 7919
imp 7920 89
imp 7921 89
imp 7904 7922
imp 7923 89
imp 7924 89
imp 981 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
all 7933
imp 7896 7934
spec 2552 127 3008
spec 7935 17 7936
mp 7295 7937 3008
spec 7872 2132 7938
mp 7702 7837 7939
mp 7576 7688 7940
subst 5763 1260 7524 7941 6464
* 6482 1
= 7943 6601
* 2132 5
= 184 5863
imp 7946 89
all 7947
imp 7948 89
= 59 5764
imp 7950 89
all 7951
imp 7952 89
imp 7953 1006
all 7954
imp 7955 1026
imp 7955 89
imp 7957 1040
imp 7958 89
imp 7956 7959
imp 7960 89
imp 1000 7961
imp 7949 7962
all 7963
all 7964
* 3191 142
s 7966
+ 7967 1
* 3191 6068
s 7969
* 7970 5
s 7971
= 7968 7972
imp 7973 89
all 7974
imp 7975 89
* 1 7972
+ 7977 7966
= 17 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7976 7983
imp 7984 89
imp 7985 89
imp 7965 7986
imp 7987 89
imp 7988 89
imp 981 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
= 3638 7972
imp 7998 89
all 7999
imp 8000 89
+ 7977 1438
= 17 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8001 8007
imp 8008 89
imp 8009 89
imp 7965 8010
imp 8011 89
imp 8012 89
imp 981 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
= 480 5792
imp 8022 89
all 8023
imp 8024 89
+ 5797 127
= 17 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8025 8031
imp 8032 89
imp 8033 89
imp 5785 8034
imp 8035 89
imp 8036 89
imp 981 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 3738
imp 5841 8046
= 435 5866
imp 8048 89
all 8049
imp 8050 89
+ 5871 142
= 17 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 89
imp 5862 8060
imp 8061 89
imp 8062 89
imp 981 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 5915 119
imp 8071 8072
all 8073
imp 1736 5936
all 8075
all 8076
imp 8077 1811
imp 8078 89
imp 8079 89
imp 981 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8077 1768
imp 8089 89
imp 8090 89
imp 981 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 119
imp 8088 8100
all 8101
all 8102
* 2132 1973
spec 1827 8104 3008
spec 8103 8104 8105
spec 8074 1001 8106
spec 8047 7945 8107
= 3685 5611
imp 8109 89
all 8110
imp 8111 89
+ 5616 1972
= 17 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8112 8118
imp 8119 89
imp 8120 89
imp 5609 8121
imp 8122 89
imp 8123 89
imp 981 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
* 2133 1438
= 6067 1
* 1438 6076
= 1 6038
= 6038 1
* 1438 1972
* 2132 8138
= 6077 1
* 1438 2133
= 6080 6292
refl 8141
law 8143
subst 8142 2133 6076 6121 8144
* 1438 2132
* 8146 1972
* 6088 1
* 1972 3507
= 8148 8149
* 7945 1
* 2132 59
= 8151 8152
all 8153
spec 86 1438 3008
spec 8154 2132 8155
spec 8150 1972 8156
* 2132 1438
* 8158 1972
= 6101 6174
spec 6119 1438 6120
refl 8159
law 8162
subst 8160 8158 8146 8161 8163
= 1 6101
* 3065 1
* 2841 6292
= 8166 8167
spec 6154 1438 6155
spec 8168 1972 8169
subst 8165 8159 8139 8170 8163
subst 8140 8159 8147 8164 8171
subst 8140 8147 8141 8157 8172
subst 8140 8141 8135 8145 8173
= 6038 3507
= 6082 6174
spec 66 1972 3008
spec 8176 1438 8177
refl 8104
law 8179
subst 8175 1973 8138 8178 8180
subst 8137 8139 8135 8174 8181
subst 8136 8104 8135 8182 8180
* 6076 1438
= 6127 1
* 1972 8146
= 6131 1
* 8138 2132
* 6076 1
* 1972 6082
= 8189 8190
spec 8154 1972 8155
spec 8191 2132 8192
* 1973 2132
= 6140 3570
refl 8194
law 8196
subst 8195 1973 8138 8178 8197
= 1 6140
* 2133 1
* 2132 6292
= 8200 8201
spec 6097 1438 6098
spec 8202 2132 8203
subst 8199 8194 8186 8204 8197
subst 8187 8194 8188 8198 8205
subst 8187 8188 8135 8193 8206
* 1972 8158
= 6161 6082
refl 8208
law 8210
subst 8209 8158 8146 8161 8211
spec 6137 1438 6138
subst 8185 8208 8186 8212 8213
subst 8185 8186 8135 8207 8214
* 1 1972
= 6067 8216
refl 8133
law 8218
subst 8217 2133 6076 6121 8219
subst 8134 8184 8135 8215 8220
subst 8134 8135 8104 8183 8221
subst 8132 8133 8104 8222 3008
mp 8021 8108 8223
imp 7949 3395
all 8225
all 8226
imp 8227 7986
imp 8228 89
imp 8229 89
imp 981 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 6185 8034
imp 8239 89
imp 8240 89
imp 981 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 8045
imp 1398 3606
all 8251
all 8252
imp 8253 1489
imp 8254 89
imp 8255 89
imp 981 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 1398 5859
all 8265
all 8266
imp 8267 1489
imp 8268 89
imp 8269 89
imp 981 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8264 8278
all 8279
= 3507 2133
imp 8281 89
all 8282
imp 8283 89
spec 6805 1973 6806
= 1 2133
refl 1973
law 8287
subst 8286 1973 8138 8178 8288
= 3903 7945
imp 8290 89
all 8291
imp 8292 89
imp 6273 8293
= 3935 69
imp 8295 89
all 8296
imp 8297 89
imp 7788 8298
all 8299
spec 1076 2132 3008
spec 8300 1438 8301
spec 8294 1972 8302
mp 7756 8303 7833
subst 6774 8138 1973 8289 8304
mp 8284 8285 8305
spec 8280 8104 8306
spec 8250 7945 8307
* 709 3382
= 184 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 4486
all 8314
all 8315
* 127 3328
s 8317
* 8318 5
s 8319
= 3990 8320
imp 8321 89
all 8322
imp 8323 89
* 1 8320
+ 8325 2521
= 17 8326
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 8324 8331
imp 8332 89
imp 8333 89
imp 8316 8334
imp 8335 89
imp 8336 89
imp 981 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
= 480 4492
imp 8346 89
all 8347
imp 8348 89
+ 4497 127
= 17 8350
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
imp 8349 8355
imp 8356 89
imp 8357 89
imp 4489 8358
imp 8359 89
imp 8360 89
imp 981 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
= 2520 6368
imp 8370 89
all 8371
imp 8372 89
+ 6373 2518
= 17 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8373 8379
imp 8380 89
imp 8381 89
imp 6364 8382
imp 8383 89
imp 8384 89
imp 981 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
all 8393
imp 8369 8394
spec 2552 1973 3008
spec 8395 5 8396
mp 7268 8397 3008
spec 8345 2132 8398
mp 8238 8308 8399
mp 7997 8224 8400
subst 3586 1001 7945 8401 4202
* 6482 5762
= 8403 1
* 17 6598
* 5 8405
= 1 6601
* 6598 4204
* 6600 1621
= 8409 1
* 17 2132
* 5 8411
* 2132 8412
* 2841 6470
= 8414 1
* 2132 8411
* 5 8416
* 2841 6469
* 17 8418
= 8419 70
= 8418 1
* 8411 2132
* 6469 1
* 127 3507
= 8423 8424
spec 6500 2132 6501
spec 8425 2132 8426
* 7524 2132
* 6482 2841
= 8429 3570
spec 6119 17 6120
refl 8428
law 8432
subst 8430 7524 8411 8431 8433
= 1 8429
* 2841 330
= 7943 8436
spec 6154 17 6155
spec 8437 2132 8438
subst 8435 8428 8416 8439 8433
subst 8421 8428 8422 8434 8440
subst 8421 8422 8405 8427 8441
refl 8417
law 8443
subst 8420 8416 8405 8442 8444
* 5 2132
* 8446 8411
* 6491 1
* 17 3507
= 8448 8449
spec 4302 2132 4303
spec 8450 8411 8451
* 7945 8411
* 5762 6469
* 1 6469
= 8454 8455
spec 6119 5 6120
refl 8453
law 8458
subst 8456 7945 8446 8457 8459
= 1 8454
* 5762 1
* 2841 70
= 8462 8463
spec 6154 5 6155
spec 8464 8411 8465
subst 8461 8453 8413 8466 8459
subst 8415 8453 8447 8460 8467
subst 8415 8447 8417 8452 8468
subst 8415 8417 8406 8445 8469
* 2132 4204
* 2132 8471
* 2841 6476
= 8473 3507
= 6476 1
* 5 7524
= 6483 70
refl 8476
law 8478
subst 8477 7524 8411 8431 8479
* 8446 17
spec 8450 17 8451
* 7945 17
= 6504 5324
refl 8483
law 8485
subst 8484 7945 8446 8457 8486
= 1 6504
spec 8464 17 8465
subst 8488 8483 8471 8489 8486
subst 8475 8483 8481 8487 8490
subst 8475 8481 8476 8482 8491
subst 8475 8476 8412 8480 8492
refl 8472
law 8494
subst 8474 8471 8412 8493 8495
spec 7053 4204 7054
subst 8410 8472 8413 8496 8497
subst 8410 8413 8406 8470 8498
= 6601 7051
= 330 5324
spec 66 17 3008
spec 8501 5 8502
refl 6599
law 8504
subst 8500 69 4204 8503 8505
subst 6602 8408 8406 8499 8506
subst 8407 6599 8406 8507 8505
* 8411 8446
* 6469 6491
= 8510 1
* 5 6598
* 17 8512
* 17 6600
* 127 8514
= 8515 1
* 4204 6598
* 1621 1
* 17 330
= 8518 8519
spec 4302 17 4303
spec 8520 6598 8521
* 69 6598
* 812 6600
= 8524 7103
refl 8523
law 8526
subst 8525 69 4204 8503 8527
= 1 8524
* 127 70
= 1580 8530
spec 6500 5 6501
spec 8531 6598 8532
subst 8529 8523 8513 8533 8527
subst 8516 8523 8517 8528 8534
subst 8516 8517 8406 8522 8535
* 2132 8446
* 17 8537
* 2841 6491
* 127 8539
= 8540 330
= 8539 1
* 8446 2132
spec 8450 2132 8451
* 7945 2132
* 5762 2841
= 8546 3570
refl 8545
law 8548
subst 8547 7945 8446 8457 8549
= 1 8546
spec 8464 2132 8465
subst 8551 8545 8537 8552 8549
subst 8542 8545 8543 8550 8553
subst 8542 8543 8512 8544 8554
refl 8538
law 8556
subst 8541 8537 8512 8555 8557
spec 8425 8446 8426
subst 8511 8538 8513 8558 8559
subst 8511 8513 8406 8536 8560
* 8411 7945
* 6469 5762
= 8563 8423
refl 8562
law 8565
subst 8564 7945 8446 8457 8566
* 1 5762
= 8403 8568
* 7524 7945
refl 8570
law 8571
subst 8569 7524 8411 8431 8572
subst 8404 8562 8509 8567 8573
subst 8404 8509 8406 8561 8574
subst 8404 8406 6599 8508 8575
subst 7944 7945 1001 8402 8576
subst 7523 7524 1260 7942 8577
subst 6597 6599 3501 7521 8578
mp 3502 3008 8579
intro 8580
mp 3512 6596 8581
intro 8582
dne 8583
intro 8584
imp 7820 89
imp 3552 89
imp 2895 258
imp 6326 8588
all 8589
imp 8590 89
imp 2943 8591
imp 8592 89
imp 8593 89
imp 7808 8594
imp 8595 89
imp 2558 89
= 1 4208
imp 8597 8598
imp 8596 8599
imp 4534 8600
imp 3919 8601
= 70 3070
imp 8603 89
all 8604
imp 8605 89
= 70 2841
imp 8607 89
all 8608
imp 8609 89
imp 3123 510
imp 3245 8611
all 8612
imp 8613 89
imp 8610 8614
imp 8615 89
imp 8616 89
imp 8606 8617
imp 8618 89
imp 3123 258
imp 3338 8620
all 8621
imp 8622 89
imp 2895 8623
imp 8624 89
imp 8625 89
imp 6326 8626
imp 8627 89
= 1 6150
imp 269 8629
imp 8628 8630
imp 8619 8631
imp 3934 8632
all 8633
= 70 3191
imp 8635 89
all 8636
imp 8637 89
imp 3927 1653
all 8639
imp 8640 89
imp 1652 8641
imp 8642 89
imp 8643 89
imp 8638 8644
imp 8645 89
imp 3386 670
all 8647
imp 8648 89
imp 510 8649
imp 8650 89
imp 8651 89
imp 3338 8652
imp 8653 89
= 1 4278
imp 269 8655
imp 8654 8656
imp 8646 8657
imp 4029 8658
all 8659
all 8660
* 3381 142
= 59 8662
imp 8663 89
all 8664
imp 8665 89
* 3467 709
= 59 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 670
all 8672
imp 8673 89
imp 510 8674
imp 8675 89
imp 8676 89
imp 8666 8677
imp 8678 89
* 3333 5
= 1 8680
imp 269 8681
imp 8679 8682
imp 1661 8683
imp 4124 8684
all 8685
all 8686
all 8687
spec 1688 2132 3008
spec 8688 1972 8689
spec 8661 1438 8690
spec 8634 127 8691
spec 8602 1405 8692
mp 8587 8693 3008
mp 7312 8694 3008
mp 8586 8695 3008
mp 3504 8696 3008
mp 3506 8585 8697
mp 3502 3008 8698
intro 8699
* 1 812
* 5 864
= 8702 1
* 1 3576
* 5 3583
= 3581 8705
= 4206 8705
subst 4209 1438 142 3008 4211
* 4205 709
= 8709 1
* 1 4223
= 1 8705
= 8705 59
refl 8704
law 8714
subst 8713 3576 4223 4353 8715
subst 8712 8704 8711 8716 8715
* 4359 142
* 4361 709
= 8719 1
spec 4413 142 4414
subst 8720 8704 8711 8716 8721
= 8709 6606
* 4425 142
refl 8724
law 8725
subst 8723 4425 4359 4430 8726
subst 8710 8718 8711 8722 8727
subst 8710 8711 8704 8717 8728
subst 8707 142 1438 8708 8729
subst 8706 64 1001 4203 8730
subst 3579 3567 8704 8731 4441
= 59 8705
subst 8733 3576 812 5319 8715
subst 8703 8704 3567 8732 8734
= 5322 8702
= 5380 2811
imp 8737 89
all 8738
imp 8739 89
+ 2816 2132
= 17 8741
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 8740 8746
imp 8747 89
imp 8748 89
imp 2808 8749
imp 8750 89
imp 8751 89
imp 981 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
= 5427 2957
imp 8761 89
all 8762
imp 8763 89
+ 2962 2841
= 17 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8764 8770
imp 8771 89
imp 8772 89
imp 2955 8773
imp 8774 89
imp 8775 89
imp 981 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 2982 5481
imp 8784 8785
= 480 2910
imp 8787 89
all 8788
imp 8789 89
+ 2915 127
= 17 8791
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 8790 8796
imp 8797 89
imp 8798 89
imp 2907 8799
imp 8800 89
imp 8801 89
imp 981 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 119
imp 2935 8811
all 8812
imp 1736 3132
all 8814
all 8815
imp 8816 1811
imp 8817 89
imp 8818 89
imp 981 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8816 1768
imp 8828 89
imp 8829 89
imp 981 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 119
imp 8827 8839
all 8840
all 8841
spec 1827 142 3008
spec 8842 142 8843
spec 8813 1405 8844
spec 8786 127 8845
subst 5636 1438 142 3008 3008
mp 8760 8846 8847
mp 2836 8848 3008
subst 5325 1405 127 8849 5757
= 745 8702
* 1 17
= 3990 5792
imp 8853 89
all 8854
imp 8855 89
+ 5797 2521
= 17 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 8864 89
imp 5785 8865
imp 8866 89
imp 8867 89
imp 981 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
spec 5918 8852 6041
mp 5841 8877 6181
imp 6245 89
= 3935 6068
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
= 5350 5866
imp 8885 89
all 8886
imp 8887 89
+ 5871 5348
= 17 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8888 8894
imp 8895 89
imp 8896 89
imp 5862 8897
imp 8898 89
imp 8899 89
imp 981 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 3989 8908
imp 4600 8909
imp 8884 8910
imp 3934 8911
= 4030 3328
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
= 2520 5942
imp 8918 89
all 8919
imp 8920 89
+ 5947 2518
= 17 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 8921 8927
imp 8928 89
imp 8929 89
imp 5939 8930
imp 8931 89
imp 8932 89
imp 981 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 4084 8941
imp 6688 8942
imp 8917 8943
imp 4029 8944
all 8945
spec 4188 2133 4189
spec 8946 17 8947
spec 8912 1 8948
mp 3919 8949 3008
imp 6273 89
imp 5725 89
= 3935 6150
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8952 8957
imp 3940 8958
imp 3934 8959
imp 5731 89
imp 5735 89
imp 6286 89
imp 8962 8963
imp 8961 8964
imp 4029 8965
all 8966
spec 2698 2841 3008
spec 8967 2132 8968
spec 8960 1972 8969
mp 3919 8970 3008
mp 3908 8971 3008
= 3903 6068
imp 8973 89
all 8974
imp 8975 89
mp 6329 3008 3008
intro 8977
intro 8978
mp 6331 6344 8979
intro 8980
dne 8981
spec 6328 2841 8982
= 2842 2842
spec 8974 2132 3008
refl 2842
law 8986
mp 8984 8985 8987
intro 8988
mp 8976 8983 8989
mp 6273 8990 3008
subst 5725 1438 142 3008 8991
mp 5642 5741 8992
mp 4521 8993 5748
mp 3907 3008 8994
intro 8995
mp 8951 8972 8996
mp 8879 8950 8997
mp 4517 8998 3008
mp 3867 8999 4198
mp 8876 8878 9000
subst 5763 1260 8852 9001 6464
* 5 127
* 142 9003
= 9004 1
* 1 1621
= 1 8702
= 8702 59
refl 8701
law 9009
subst 9008 812 1621 6530 9010
subst 9007 8701 9006 9011 9010
* 5324 17
spec 6575 17 6576
* 330 17
* 743 127
= 9016 5324
spec 6528 1 6529
refl 9015
law 9019
subst 9017 330 5324 9018 9020
= 1 9016
* 127 8852
spec 6564 1 6565
spec 6499 17 9024
subst 9022 9015 9023 9025 9020
subst 9005 9015 9013 9021 9026
subst 9005 9013 8701 9014 9027
subst 9005 8701 9006 9011 9028
subst 9005 9006 8701 9012 9029
subst 8851 8852 1260 9002 9030
subst 8736 127 1405 8850 9031
subst 3569 8701 3567 8735 9032
mp 3568 3008 9033
intro 9034
gen 9035
mp 3515 3566 9036
intro 9037
dne 9038
mp 3502 3008 9039
intro 9040
* 2132 69
* 2841 812
= 9043 1
* 2132 6603
* 2841 3576
= 6607 9046
= 6897 9046
subst 5325 1405 127 3008 5757
* 6896 142
= 9050 1
= 1 9046
= 9046 1
= 9046 3507
refl 9045
law 9055
subst 9054 6603 6907 7073 9056
subst 9053 7004 6913 7047 9057
subst 9052 9045 6913 9058 9056
* 7079 127
* 7081 142
= 9061 1
* 6911 127
* 1 9063
* 4216 142
* 5 9065
= 9066 59
= 9065 1
* 142 6955
= 4370 1
* 2518 2132
spec 7098 2132 7099
* 864 2132
= 4382 3570
refl 9073
law 9075
subst 9074 864 2518 7064 9076
= 1 4382
spec 7111 2132 7112
subst 9078 9073 9069 9079 9076
subst 9070 9073 9071 9077 9080
subst 9070 9071 6912 9072 9081
* 142 3505
* 709 4208
= 9084 712
refl 9083
law 9086
subst 9085 3505 6955 6966 9087
spec 6932 127 6933
subst 9068 9083 9069 9088 9089
subst 9068 9069 6912 9082 9090
refl 9064
law 9092
subst 9067 9063 6912 9091 9093
spec 7147 127 7148
subst 9062 9064 6913 9094 9095
= 9050 6506
* 7159 127
refl 9098
law 9099
subst 9097 7159 7079 7176 9100
subst 9051 9060 6913 9096 9101
subst 9051 6913 9045 9059 9102
subst 9048 127 1405 9049 9103
subst 9047 6082 709 6895 9104
subst 6605 3501 9045 9105 7187
= 3507 9046
subst 9107 6603 69 7519 9056
subst 9044 9045 3501 9106 9108
= 7522 9043
= 3685 2151
imp 9111 89
all 9112
imp 9113 89
+ 2156 1972
= 17 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9114 9120
imp 9121 89
imp 9122 89
imp 7271 9123
imp 9124 89
imp 9125 89
imp 981 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 7896 5916
imp 8760 9135
= 435 2957
imp 9137 89
all 9138
imp 9139 89
+ 2962 142
= 17 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9140 9146
imp 9147 89
imp 9148 89
imp 2955 9149
imp 9150 89
imp 9151 89
imp 981 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 2982 119
imp 9160 9161
all 9162
imp 1736 2904
all 9164
all 9165
imp 9166 1811
imp 9167 89
imp 9168 89
imp 981 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9166 1768
imp 9178 89
imp 9179 89
imp 981 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 119
imp 9177 9189
all 9190
all 9191
spec 1827 127 3008
spec 9192 127 9193
spec 9163 1260 9194
spec 9136 17 9195
subst 6066 1405 127 3008 3008
mp 9134 9196 9197
mp 7295 9198 3008
subst 5763 1260 17 9199 6464
= 330 9043
= 3903 4306
imp 9202 89
all 9203
imp 9204 89
imp 3907 9205
spec 8300 1972 8301
spec 9206 1438 9207
mp 3511 9208 3008
mp 8284 8285 9209
spec 8280 8104 9210
spec 8250 7945 9211
mp 8238 9212 8399
mp 7997 8224 9213
subst 3586 1001 7945 9214 4202
* 127 5762
= 9216 1
= 1 9043
= 9043 3507
refl 9042
law 9220
subst 9219 69 4204 8503 9221
subst 9044 8471 8412 8493 9222
subst 9218 9042 8412 9223 9221
* 17 8446
= 6539 1
* 4204 2132
spec 8520 2132 8521
* 69 2132
= 6551 3570
refl 9229
law 9231
subst 9230 69 4204 8503 9232
= 1 6551
spec 8531 2132 8532
subst 9234 9229 9225 9235 9232
subst 9226 9229 9227 9233 9236
subst 9226 9227 8412 9228 9237
= 9216 330
* 17 7945
refl 9240
law 9241
subst 9239 7945 8446 8457 9242
subst 9217 9225 8412 9238 9243
subst 9217 8412 9042 9224 9244
subst 9201 7945 1001 9215 9245
subst 9110 17 1260 9200 9246
subst 6597 9042 3501 9109 9247
mp 3502 3008 9248
intro 9249
mp 3512 9041 9250
intro 9251
dne 9252
mp 3502 3008 9253
intro 9254
mp 3504 8700 9255
intro 9256
dne 9257
mp 3502 3008 9258
intro 9259
gen 9260
mp 3466 3499 9261
intro 9262
dne 9263
mp 3416 3008 9264
intro 9265
gen 9266
mp 3380 3414 9267
intro 9268
dne 9269
mp 3327 3008 9270
intro 9271
gen 9272
mp 3323 3325 9273
intro 9274
dne 9275
mp 3321 3008 9276
intro 9277
gen 9278
mp 3306 3319 9279
intro 9280
dne 9281
intro 9282
intro 9283
intro 9284
intro 9285
intro 9286
gen 9287
gen 9288
gen 9289
gen 9290
gen 9291
gen 9292
subst 2995 59 17 3008 9293
intro 9294
imp 811 2995
spec 9296 1 3008
= 7 163
imp 9298 89
all 9299
imp 9300 89
imp 207 9301
imp 1965 9302
spec 555 5 3008
spec 9303 1 9304
mp 521 9305 3008
mp 207 9306 3008
subst 201 59 17 3008 9307
mp 600 9297 9308
mp 2995 9295 9309
intro 9310
spec 296 1 3008
spec 295 17 9312
= 64 17
spec 508 5 3008
= 4204 1
= 1 69
= 70 8852
spec 66 5 3008
spec 9318 1 9319
refl 59
law 9321
subst 9317 59 64 9320 9322
subst 9316 59 17 3008 9323
mp 9314 9315 9324
intro 9325
mp 510 9313 9326
mp 1579 9327 3008
mp 207 9311 9328
mp 3295 3008 9329
intro 9330
gen 9331
mp 257 3008 9332
intro 9333
dne 9334
intro 9335
mp 258 3008 3008
intro 9337
intro 9338
mp 542 3008 9339
intro 9340
dne 9341
mp 258 9336 9342
intro 9343
mp 267 3008 3008
intro 9345
intro 9346
mp 542 3008 9347
intro 9348
dne 9349
mp 267 9344 9350
intro 9351
mp 543 9352 3008
mp 3173 3008 9353
intro 9354
gen 9355
mp 545 3052 9356
intro 9357
dne 9358
mp 2995 3008 9359
intro 9360
refl 1
law 9362
subst 261 1 51 3008 9363
= 864 1
= 1 3320
= 4425 5
= 435 2732
imp 9368 89
all 9369
imp 9370 89
+ 2737 142
= 17 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9371 9377
imp 9378 89
imp 9379 89
imp 2730 9380
imp 9381 89
imp 9382 89
imp 981 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
spec 2758 5 3008
mp 9391 9392 3008
refl 5
law 9394
subst 515 5 51 9393 9395
* 967 1
= 9397 5
= 712 51
imp 9399 89
all 9400
imp 9401 89
spec 2704 142 3008
imp 1902 2793
all 9404
imp 9405 89
imp 2792 9406
imp 9407 89
imp 9408 89
imp 9402 9409
mp 9402 3008 3008
intro 9411
intro 9412
mp 9410 3008 9413
intro 9414
dne 9415
mp 9402 9403 9416
refl 142
law 9418
subst 1638 142 51 9417 9419
* 967 51
= 9421 1
spec 53 1 3008
= 9421 52
spec 56 1 3008
* 55 51
refl 9426
law 9427
subst 9424 55 1 9425 9428
subst 9422 52 1 9423 9429
subst 9398 51 142 9420 9430
subst 9367 51 5 9396 9431
refl 2983
law 9433
subst 9366 2983 1 9432 9434
= 5324 5
= 2809 2732
imp 9437 89
all 9438
imp 9439 89
+ 2737 1001
= 17 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9440 9446
imp 9447 89
imp 9448 89
imp 2730 9449
imp 9450 89
imp 9451 89
imp 981 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
spec 2758 127 3008
= 4552 5611
imp 9462 89
all 9463
imp 9464 89
+ 5616 1260
= 17 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9465 9471
imp 9472 89
imp 9473 89
imp 5609 9474
imp 9475 89
imp 9476 89
imp 981 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
subst 9485 142 51 9417 3008
mp 9460 9461 9486
refl 127
law 9488
subst 2558 127 51 9487 9489
= 2859 2957
imp 9491 89
all 9492
imp 9493 89
+ 2962 709
= 17 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9494 9500
imp 9501 89
imp 9502 89
imp 2955 9503
imp 9504 89
imp 9505 89
imp 981 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
= 2809 2910
imp 9515 89
all 9516
imp 9517 89
+ 2915 1001
= 17 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 9518 9524
imp 9525 89
imp 9526 89
imp 2907 9527
imp 9528 89
imp 9529 89
imp 981 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
= 127 1
imp 8810 9539
imp 9538 9540
= 480 3138
imp 9542 89
all 9543
imp 9544 89
+ 3143 127
= 17 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9545 9551
imp 9552 89
imp 9553 89
imp 3135 9554
imp 9555 89
imp 9556 89
imp 981 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 119
imp 3163 9566
all 9567
imp 1736 3254
all 9569
all 9570
imp 9571 1811
imp 9572 89
imp 9573 89
imp 981 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9571 1768
imp 9583 89
imp 9584 89
imp 981 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 119
imp 9582 9594
all 9595
all 9596
spec 1827 709 3008
spec 9597 709 9598
spec 9568 17 9599
spec 9541 1 9600
= 2809 5611
imp 9602 89
all 9603
imp 9604 89
+ 5616 1001
= 17 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9605 9611
imp 9612 89
imp 9613 89
imp 5609 9614
imp 9615 89
imp 9616 89
imp 981 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
* 51 709
spec 56 709 3008
subst 9625 9626 709 9627 3008
mp 9514 9601 9628
mp 2982 9629 3008
refl 17
law 9631
subst 616 17 1 9630 9632
subst 94 1 17 9633 9425
subst 9436 51 127 9490 9634
subst 9365 1 2983 9435 9635
intro 9636
intro 9637
intro 9638
intro 9639
intro 9640
gen 9641
gen 9642
gen 9643
gen 9644
gen 9645
gen 9646
subst 2995 51 1 9364 9647
mp 2995 3008 9648
intro 9649
mp 260 9361 9650
intro 9651
dne 9652
mp 2995 3008 9653
intro 9654
subst 261 1 0 3008 9363
= 4425 0
= 435 968
imp 9658 89
all 9659
imp 9660 89
+ 973 142
= 17 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 9661 9667
imp 9668 89
imp 9669 89
imp 2771 9670
imp 9671 89
imp 9672 89
imp 981 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
spec 2783 5 3008
mp 9681 9682 3008
subst 515 5 0 9683 9395
* 0 5
* 9685 709
= 9686 1
* 0 142
spec 49 142 3008
= 9686 6606
spec 49 1 3008
* 48 142
refl 9692
law 9693
subst 9690 48 0 9691 9694
subst 9687 9688 0 9689 9695
subst 9657 0 5 9684 9696
subst 9366 2983 0 9697 9434
= 745 0
= 2859 968
imp 9700 89
all 9701
imp 9702 89
+ 973 709
= 17 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9703 9709
imp 9710 89
imp 9711 89
imp 2771 9712
imp 9713 89
imp 9714 89
imp 981 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
spec 2783 17 3008
* 0 709
spec 49 709 3008
subst 9625 9725 0 9726 3008
mp 9723 9724 9727
subst 616 17 0 9728 9632
mul0 127
law 9730
subst 9699 0 17 9729 9731
subst 9365 0 2983 9698 9732
intro 9733
intro 9734
intro 9735
intro 9736
intro 9737
gen 9738
gen 9739
gen 9740
gen 9741
gen 9742
gen 9743
subst 2995 0 1 9656 9744
mp 2995 3008 9745
intro 9746
mp 207 9655 9747
intro 9748
dne 9749
intro 9750
imp 136 201
imp 1455 9752
spec 3038 5 3039
spec 9753 17 9754
mp 317 9755 3008
= 480 6
imp 9757 89
all 9758
imp 9759 89
imp 9760 136
spec 247 5 3008
spec 9761 17 9762
mp 1302 9763 3008
mp 957 9756 9764
mp 600 9297 9765
intro 9766
gen 9767
mp 2997 9751 9768
intro 9769
gen 9770
intro 9771
gen 9772
mp 3017 3050 9773
mp 2998 3014 9774
intro 9775
imp 2771 1049
imp 9777 89
imp 9778 89
imp 981 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 2782 119
imp 9681 9788
all 9789
imp 1736 2768
all 9791
all 9792
imp 9793 1811
imp 9794 89
imp 9795 89
imp 981 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9793 1768
imp 9805 89
imp 9806 89
imp 981 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 119
imp 9804 9816
all 9817
all 9818
spec 1827 0 3008
spec 9819 0 9820
spec 9790 1 9821
spec 9789 0 9822
mp 2782 9823 3008
spec 1060 0 3008
mp 9787 9824 9825
intro 9826
gen 9827
mp 2784 9776 9828
intro 9829
= 250 2732
imp 9831 89
all 9832
imp 9833 89
+ 2737 51
= 17 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9834 9840
imp 9841 89
imp 9842 89
imp 2730 9843
imp 9844 89
imp 9845 89
imp 981 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 2757 119
imp 9391 9855
all 9856
imp 1736 2727
all 9858
all 9859
imp 9860 1811
imp 9861 89
imp 9862 89
imp 981 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9860 1768
imp 9872 89
imp 9873 89
imp 981 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 119
imp 9871 9883
all 9884
all 9885
spec 1827 51 3008
spec 9886 51 9887
spec 9857 1 9888
spec 9856 51 9889
mp 2757 9890 3008
imp 102 259
imp 1902 9892
all 9893
imp 985 2727
all 9895
all 9896
imp 9897 1049
imp 9898 89
imp 9899 89
imp 981 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9897 1718
imp 9909 89
imp 9910 89
imp 981 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
= 400 2732
imp 9920 89
all 9921
imp 9922 89
+ 2737 394
= 17 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 9923 9929
imp 9930 89
imp 9931 89
imp 2730 9932
imp 9933 89
imp 9934 89
imp 981 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9894 9943
imp 9919 9944
imp 1398 2727
all 9946
all 9947
imp 9948 1489
imp 9949 89
imp 9950 89
imp 981 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 1508 2727
all 9960
all 9961
imp 9962 1557
imp 9963 89
imp 9964 89
imp 981 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 2720 9973
imp 9959 9974
all 9975
spec 1572 51 3008
spec 9976 0 9977
spec 9945 0 9978
spec 1060 51 3008
mp 9908 9979 9980
imp 9894 2708
imp 2708 9894
imp 9983 89
imp 9982 9984
spec 2713 0 3008
mp 9983 3008 3008
intro 9987
intro 9988
mp 9985 9986 9989
intro 9990
dne 9991
intro 3008
mp 2708 9992 9993
mp 9894 9981 9994
mp 9854 9891 9995
intro 9996
gen 9997
mp 2759 9830 9998
intro 9999
intro 9993
mp 2709 3008 10001
spec 2704 1 3008
mp 1902 10003 3008
intro 10004
intro 10005
gen 10006
intro 10007
mp 2710 10002 10008
intro 10009
gen 10010
mp 2714 10000 10011
intro 10012
spec 2702 1 3008
spec 2701 51 10014
mp 1902 10015 3008
spec 97 1 3008
mp 97 10016 10017
intro 10018
gen 10019
mp 2705 10013 10020
intro 10021
imp 1081 880
imp 136 10023
spec 229 5 3008
spec 10024 1 10025
imp 207 136
imp 338 10027
spec 312 5 3008
spec 10028 1 10029
mp 291 10030 3008
mp 207 10031 3008
mp 123 10026 10032
spec 312 1 3008
spec 311 5 10034
mp 258 10035 3008
mp 293 10036 3008
mp 219 10033 10037
mp 119 3008 10038
intro 10039
subst 515 5 0 3008 9395
subst 119 0 5 10041 3008
intro 10042
= 48 17
imp 10044 89
all 10045
imp 10046 89
spec 286 5 3008
subst 510 1 0 3008 3008
mp 10047 10048 10049
mp 292 10043 10050
subst 261 1 5 10051 9363
mp 119 3008 10052
intro 10053
mp 207 10040 10054
intro 10055
dne 10056
mp 119 3008 10057
intro 10058
subst 880 0 1 9656 3008
intro 10060
spec 286 1 3008
subst 258 5 0 3008 3008
mp 285 10062 10063
mp 206 10061 10064
mp 119 3008 10065
intro 10066
mp 293 10059 10067
intro 10068
dne 10069
intro 10070
intro 10071
gen 10072
gen 10073
mp 2703 10022 10074
intro 10075
imp 1073 338
imp 338 1073
imp 10078 89
imp 10077 10079
imp 783 259
imp 258 10081
all 10082
= 59 161
imp 10084 89
all 10085
imp 10086 89
imp 10087 258
imp 258 10087
imp 10089 89
imp 10088 10090
imp 10091 89
imp 10083 10092
all 10093
spec 1937 5 3008
spec 10094 1 10095
spec 1935 17 10096
mp 2561 3008 3008
intro 10098
intro 10099
mp 2563 3008 10100
intro 10101
dne 10102
spec 2560 1 10103
mp 660 10104 3008
mp 260 10105 3008
subst 660 1 127 10106 3008
mp 770 3008 10107
intro 10108
dne 10109
intro 10110
intro 10111
gen 10112
mp 1502 10097 10113
mp 10077 3008 3008
intro 10115
intro 10116
mp 10080 10114 10117
intro 10118
dne 10119
mp 1073 10120 3008
mp 338 3008 10121
intro 10122
intro 10123
intro 10124
intro 10125
gen 10126
gen 10127
gen 10128
mp 2699 10076 10129
intro 10130
imp 1508 2598
all 10132
all 10133
imp 10134 1528
imp 10135 89
imp 10136 89
imp 981 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 1539 10145
all 10146
imp 2687 10147
all 10148
= 59 2580
imp 10150 89
all 10151
imp 10152 89
imp 10153 1006
all 10154
imp 10155 1026
imp 10155 89
imp 10157 1040
imp 10158 89
imp 10156 10159
imp 10160 89
imp 1000 10161
imp 985 10162
all 10163
all 10164
imp 10165 1718
imp 10166 89
imp 10167 89
imp 981 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 1729 10176
all 10177
ind 2687
imp 985 2598
all 10180
all 10181
imp 10182 1718
imp 10183 89
imp 10184 89
imp 981 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 1705 1049
imp 10194 89
imp 10195 89
imp 981 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 985 1485
all 10205
all 10206
imp 10207 1049
imp 10208 89
imp 10209 89
imp 981 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10207 1718
imp 10219 89
imp 10220 89
imp 981 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 3524
imp 10218 10230
imp 985 1749
all 10232
all 10233
imp 10234 9670
imp 10235 89
imp 10236 89
imp 981 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10234 1718
imp 10246 89
imp 10247 89
imp 981 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 119
imp 10245 10257
all 10258
imp 2192 1811
imp 10260 89
imp 10261 89
imp 981 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 2203 119
imp 10270 10271
all 10272
all 10273
spec 1827 5 3008
spec 10274 0 10275
spec 10259 0 10276
spec 10231 1 10277
spec 1060 5 3008
mp 10204 10278 10279
mp 1729 10280 3008
spec 1060 69 3008
subst 10193 0 1 10281 10282
intro 10283
gen 10284
mp 10178 10179 10285
imp 1779 89
all 10287
imp 1398 2189
all 10289
all 10290
imp 10291 1489
imp 10292 89
imp 10293 89
imp 981 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
spec 1577 17 3008
spec 10305 5 10306
imp 1833 1986
all 10308
all 10309
= 435 1839
imp 10311 89
all 10312
imp 10313 89
+ 1844 142
= 17 10315
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 10314 10320
imp 10321 89
imp 10322 89
imp 10310 10323
imp 10324 89
imp 10325 89
imp 981 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 1736 1986
all 10335
all 10336
imp 10337 1768
imp 10338 89
imp 10339 89
imp 981 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 2242 2359
imp 10349 89
imp 10350 89
imp 981 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 1836 10323
imp 10360 89
imp 10361 89
imp 981 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 2206 2165
imp 10371 89
imp 10372 89
imp 981 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 1005 10081
all 10382
imp 10383 1865
imp 10383 89
imp 10385 261
imp 10386 89
imp 10384 10387
imp 10388 89
imp 2370 10389
imp 10381 10390
imp 2805 2952
all 10392
all 10393
= 435 2811
imp 10395 89
all 10396
imp 10397 89
+ 2816 142
= 17 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10398 10404
imp 10405 89
imp 10406 89
imp 10394 10407
imp 10408 89
imp 10409 89
imp 981 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
= 184 2908
imp 10419 89
all 10420
imp 10421 89
imp 10422 2952
all 10423
all 10424
s 1829
* 10426 5
s 10427
= 480 10428
imp 10429 89
all 10430
imp 10431 89
* 1 10428
+ 10433 127
= 17 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10432 10439
imp 10440 89
imp 10441 89
imp 10425 10442
imp 10443 89
imp 10444 89
imp 981 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 1005 259
imp 1693 10454
all 10455
imp 10456 1865
imp 10456 89
imp 10458 261
imp 10459 89
imp 10457 10460
imp 10461 89
imp 10453 10462
imp 10418 10463
all 10464
imp 1833 2904
all 10466
all 10467
imp 10468 1853
imp 10469 89
imp 10470 89
imp 981 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 1476 1780
all 10480
imp 10481 1865
imp 10481 89
imp 10483 261
imp 10484 89
imp 10482 10485
imp 10486 89
imp 10479 10487
imp 9177 10488
all 10489
all 10490
spec 1875 127 3008
spec 10491 17 10492
spec 10465 1 10493
spec 10391 5 10494
mp 1779 10495 3008
mp 10370 10496 3008
mp 1785 3008 3008
intro 10498
intro 10499
mp 1787 10497 10500
intro 10501
dne 10502
mp 1784 10503 3008
subst 515 5 1 10504 9395
imp 1671 1780
all 10506
imp 10507 89
= 480 2151
imp 10509 89
all 10510
imp 10511 89
+ 2156 127
= 17 10513
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 10512 10518
imp 10519 89
imp 10520 89
imp 2149 10521
imp 10522 89
imp 10523 89
imp 981 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
= 59 3500
imp 10533 89
all 10534
imp 10535 89
imp 10536 10081
all 10537
imp 10538 89
imp 10539 10359
imp 10532 10540
imp 1398 2855
all 10542
all 10543
imp 10544 1489
imp 10545 89
imp 10546 89
imp 981 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 1508 2855
all 10556
all 10557
imp 10558 1528
imp 10559 89
imp 10560 89
imp 981 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10157 10569
imp 10555 10570
all 10571
spec 1543 864 3008
spec 10572 17 10573
spec 10541 1 10574
mp 10348 10575 3008
= 745 1662
imp 10577 89
all 10578
imp 10579 89
= 712 1667
imp 10581 89
all 10582
imp 10583 89
imp 10536 1877
all 10585
imp 1005 1877
all 10587
imp 10586 10588
imp 10584 10589
= 4341 17
imp 10591 89
all 10592
imp 10593 89
imp 1693 1877
all 10595
imp 1879 10596
imp 10594 10597
all 10598
spec 1885 127 3008
spec 10599 864 10600
spec 10590 17 10601
= 2518 864
spec 10578 142 3008
= 1 1662
refl 864
law 10606
subst 10605 864 2518 7064 10607
mp 10603 10604 10608
intro 10609
mp 10580 10602 10610
mp 10507 10611 3008
mp 1782 3008 10612
intro 10613
mp 10508 10576 10614
subst 10359 1 5 10505 10615
mp 10334 3008 10616
intro 10617
mp 1783 3008 3008
intro 10619
intro 10620
mp 1787 10497 10621
intro 10622
dne 10623
mp 1782 10624 3008
subst 515 5 208 10625 9395
= 400 2245
imp 10627 89
all 10628
imp 10629 89
+ 2250 394
= 17 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10630 10636
imp 10637 89
imp 10638 89
imp 2242 10639
imp 10640 89
imp 10641 89
imp 981 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10538 10650
imp 10532 10651
imp 10558 1557
imp 10653 89
imp 10654 89
imp 981 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10155 10663
imp 10555 10664
all 10665
spec 1572 864 3008
spec 10666 17 10667
spec 10652 1 10668
mp 10348 10669 3008
imp 1005 1780
all 10671
imp 10672 1784
imp 10673 89
imp 10507 10674
imp 10674 10507
imp 10676 89
imp 10675 10677
imp 10588 89
imp 10596 10679
imp 10680 89
imp 10586 10681
imp 10681 10586
imp 10683 89
imp 10682 10684
imp 10685 89
* 1405 127
= 59 10687
imp 10688 89
all 10689
imp 10690 89
imp 10691 1877
all 10692
imp 1476 1877
all 10694
imp 10695 1945
imp 10696 89
imp 10693 10697
imp 10697 10693
imp 10699 89
imp 10698 10700
imp 10701 89
all 10702
spec 1954 142 3008
spec 10703 127 10704
spec 10686 17 10705
mp 10676 3008 3008
intro 10707
intro 10708
mp 10678 10706 10709
intro 10710
dne 10711
= 712 142
imp 10713 89
all 10714
imp 10715 89
= 4341 709
imp 10717 89
all 10718
imp 10719 89
imp 10588 10596
imp 10720 10721
= 4632 17
imp 10723 89
all 10724
imp 10725 89
imp 1879 10695
imp 10726 10727
all 10728
spec 1885 142 3008
spec 10729 127 10730
spec 10722 17 10731
mp 10716 10732 3008
mp 1782 10733 3008
mp 10672 3008 10734
mp 1782 10735 3008
intro 10736
mp 10674 10712 10737
mp 10507 10670 10738
subst 10359 208 5 10626 10739
mp 10334 3008 10740
intro 10741
mp 1784 10618 10742
intro 10743
dne 10744
intro 10745
imp 2206 10521
imp 10747 89
imp 10748 89
imp 981 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 10532
spec 10758 1 3008
mp 1779 10759 3008
mp 10348 10746 10760
mp 10334 3008 10761
intro 10762
gen 10763
mp 10288 10307 10764
intro 10765
dne 10766
intro 10767
gen 10768
intro 10769
gen 10770
mp 10149 10286 10771
intro 10772
gen 10773
gen 10774
mp 2691 10131 10775
intro 10776
= 184 2585
imp 10778 89
all 10779
imp 10780 89
imp 10781 1986
all 10782
all 10783
s 3500
* 10785 5
s 10786
= 480 10787
imp 10788 89
all 10789
imp 10790 89
* 1 10787
+ 10792 127
= 17 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10791 10798
imp 10799 89
imp 10800 89
imp 10784 10801
imp 10802 89
imp 10803 89
imp 981 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 1398 2146
all 10815
all 10816
imp 10817 1489
imp 10818 89
imp 10819 89
imp 981 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
spec 1577 812 3008
spec 10831 812 10832
s 4222
+ 10834 1
= 10835 10787
imp 10836 89
all 10837
imp 10838 89
+ 10792 4222
= 17 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 10839 10845
imp 10846 89
imp 10847 89
imp 10784 10848
imp 10849 89
imp 10850 89
imp 981 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
= 184 1973
imp 10860 89
all 10861
imp 10862 89
imp 10863 2146
all 10864
all 10865
s 2580
* 10867 5
s 10868
= 480 10869
imp 10870 89
all 10871
imp 10872 89
* 1 10869
+ 10874 127
= 17 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10873 10880
imp 10881 89
imp 10882 89
imp 10866 10883
imp 10884 89
imp 10885 89
imp 981 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
+ 4204 17
= 42 10895
+ 1621 1
= 8 10897
= 5 1621
imp 10898 10899
spec 40 1 3008
spec 39 4204 10901
spec 10900 17 10902
+ 5 127
= 10904 1
+ 1621 127
= 5324 10906
= 1 183
refl 6
law 10909
subst 10908 6 142 3008 10910
subst 1638 142 6 10911 9419
= 986 1
+ 51 5
* 10914 17
+ 51 17
* 10916 127
= 10917 1
+ 17 4204
+ 1 127
= 128 10920
spec 15 17 3008
spec 10921 4204 10922
* 51 17
+ 10924 4204
* 51 127
+ 10926 1621
+ 1 1621
= 10927 10928
spec 56 17 3008
refl 10925
law 10931
subst 10929 10924 17 10930 10932
* 10916 1
+ 55 70
= 10934 10935
* 10914 1
+ 55 59
= 10937 10938
all 10939
spec 80 51 3008
spec 10940 5 10941
spec 10936 17 10942
subst 10918 10925 10919 10933 10943
subst 10918 10919 10895 10923 10944
= 986 5324
= 183 1
+ 5 51
= 25 42
spec 15 5 3008
spec 10949 51 10950
+ 17 51
= 1 10952
= 10952 1
+ 5 0
s 10955
+ 17 0
s 10957
= 10958 208
add0 5
law 10960
refl 10956
law 10962
subst 10959 10955 5 10961 10963
addS 5 0
law 10965
subst 10954 10956 6 10964 10966
refl 10948
law 10968
subst 10953 10948 6 10967 10969
subst 10947 10948 10914 10951 10970
* 6 17
refl 10972
law 10973
subst 10946 6 10914 10971 10974
subst 10913 10915 10895 10945 10975
subst 10907 6 142 10912 10976
imp 10716 89
= 250 1001
imp 10979 89
all 10980
imp 10981 89
imp 260 6610
imp 1693 10983
all 10984
imp 10985 89
imp 10982 10986
imp 10987 89
imp 10720 89
* 709 127
= 10920 10990
imp 10894 10991
imp 2836 10992
imp 10989 10993
imp 10988 10994
= 250 1260
imp 10996 89
all 10997
imp 10998 89
imp 260 3586
imp 1476 11000
all 11001
imp 11002 89
imp 10999 11003
imp 11004 89
= 4632 1001
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
= 480 2862
imp 11011 89
all 11012
imp 11013 89
+ 2867 127
= 17 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
imp 11014 11020
imp 11021 89
imp 11022 89
imp 2858 11023
imp 11024 89
imp 11025 89
imp 981 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
= 13 4259
imp 11034 11035
imp 9160 11036
imp 11010 11037
imp 11005 11038
all 11039
= 250 1405
imp 11041 89
all 11042
imp 11043 89
imp 260 5763
imp 1740 11045
all 11046
imp 11047 89
imp 11044 11048
imp 11049 89
= 4730 127
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
* 2841 1260
= 184 11056
imp 11057 89
all 11058
imp 11059 89
* 3070 1405
= 59 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 1006
all 11066
imp 11067 1026
imp 11067 89
imp 11069 1040
imp 11070 89
imp 11068 11071
imp 11072 89
imp 1000 11073
imp 11060 11074
all 11075
all 11076
* 1972 709
s 11078
* 11079 5
s 11080
= 480 11081
imp 11082 89
all 11083
imp 11084 89
* 1 11081
+ 11086 127
= 17 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11085 11092
imp 11093 89
imp 11094 89
imp 11077 11095
imp 11096 89
imp 11097 89
imp 981 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
= 13 4392
imp 11106 11107
imp 2579 11108
imp 11055 11109
imp 11050 11110
all 11111
all 11112
spec 2637 142 3008
spec 11113 127 11114
spec 11040 17 11115
spec 10995 1 11116
mp 1644 11117 3008
mp 10978 11118 3008
mp 7295 11119 3008
mp 10812 11120 3008
subst 10905 161 10895 10977 11121
mp 10896 10903 11122
subst 10894 1 4204 11123 3008
mp 10859 3008 11124
intro 11125
gen 11126
mp 10814 10833 11127
intro 11128
dne 11129
intro 11130
intro 11131
intro 11132
intro 11133
gen 11134
gen 11135
gen 11136
gen 11137
mp 2671 10777 11138
intro 11139
imp 2584 1485
all 11141
all 11142
* 1001 142
s 11144
+ 11145 1
= 11146 2604
imp 11147 89
all 11148
imp 11149 89
+ 2609 11144
= 17 11151
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 11150 11156
imp 11157 89
imp 11158 89
imp 11143 11159
imp 11160 89
imp 11161 89
imp 981 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
+ 127 142
s 11171
+ 11172 1
= 11173 2604
imp 11174 89
all 11175
imp 11176 89
+ 2609 11171
= 17 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
imp 11185 89
imp 11143 11186
imp 11187 89
imp 11188 89
imp 981 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 10781 1749
all 11198
all 11199
+ 142 709
s 11201
+ 11202 1
= 11203 10787
imp 11204 89
all 11205
imp 11206 89
+ 10792 11201
= 17 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 11207 11213
imp 11214 89
imp 11215 89
imp 11200 11216
imp 11217 89
imp 11218 89
imp 981 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11200 10801
imp 11228 89
imp 11229 89
imp 981 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
+ 5 17
= 11239 1
imp 11238 11240
imp 11227 11241
imp 10863 2189
all 11243
all 11244
= 435 10869
imp 11246 89
all 11247
imp 11248 89
+ 10874 142
= 17 11250
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 11249 11255
imp 11256 89
imp 11257 89
imp 11245 11258
imp 11259 89
imp 11260 89
imp 981 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11245 10883
imp 11270 89
imp 11271 89
imp 981 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 119
imp 11269 11281
all 11282
imp 1736 2952
all 11284
all 11285
imp 11286 1811
imp 11287 89
imp 11288 89
imp 981 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11286 1768
imp 11298 89
imp 11299 89
imp 981 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11308 119
imp 11297 11309
all 11310
all 11311
spec 1827 17 3008
spec 11312 812 11313
spec 11283 13 11314
spec 11242 163 11315
= 435 10787
imp 11317 89
all 11318
imp 11319 89
+ 10792 142
= 17 11321
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
imp 11320 11326
imp 11327 89
imp 11328 89
imp 10784 11329
imp 11330 89
imp 11331 89
imp 981 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 7271 10521
imp 11341 89
imp 11342 89
imp 981 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
= 2024 10787
imp 11352 89
all 11353
imp 11354 89
+ 10792 2022
= 17 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11355 11361
imp 11362 89
imp 11363 89
imp 11200 11364
imp 11365 89
imp 11366 89
imp 981 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11351 11375
imp 11340 11376
imp 10866 11258
imp 11378 89
imp 11379 89
imp 981 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
= 2024 10869
imp 11389 89
all 11390
imp 11391 89
+ 10874 2022
= 17 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11392 11398
imp 11399 89
imp 11400 89
imp 11245 11401
imp 11402 89
imp 11403 89
imp 981 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 7896 11412
imp 11388 11413
all 11414
* 2132 1260
= 184 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 2855
all 11421
all 11422
* 1438 709
s 11424
* 11425 5
s 11426
= 435 11427
imp 11428 89
all 11429
imp 11430 89
* 1 11427
+ 11432 142
= 17 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 11431 11438
imp 11439 89
imp 11440 89
imp 11423 11441
imp 11442 89
imp 11443 89
imp 981 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11420 2952
all 11453
all 11454
= 2024 11427
imp 11456 89
all 11457
imp 11458 89
+ 11432 2022
= 17 11460
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
imp 11459 11465
imp 11466 89
imp 11467 89
imp 11455 11468
imp 11469 89
imp 11470 89
imp 981 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11308 11479
imp 11452 11480
all 11481
all 11482
= 712 5
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
* 3070 1438
= 59 11489
imp 11490 89
all 11491
imp 11492 89
imp 11493 1006
all 11494
imp 11495 1026
imp 11495 89
imp 11497 1040
imp 11498 89
imp 11496 11499
imp 11500 89
imp 1000 11501
imp 11060 11502
all 11503
all 11504
= 435 11081
imp 11506 89
all 11507
imp 11508 89
+ 11086 142
= 17 11510
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
imp 11509 11515
imp 11516 89
imp 11517 89
imp 11505 11518
imp 11519 89
imp 11520 89
imp 981 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11060 1749
all 11530
all 11531
= 2024 11081
imp 11533 89
all 11534
imp 11535 89
+ 11086 2022
= 17 11537
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 11536 11542
imp 11543 89
imp 11544 89
imp 11532 11545
imp 11546 89
imp 11547 89
imp 981 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 1779 11556
imp 11529 11557
all 11558
all 11559
all 11560
imp 11488 11561
imp 1644 11562
spec 2414 127 3008
spec 11563 17 11564
mp 2564 11565 3008
mp 2565 11566 3008
spec 11483 17 11567
spec 11415 1 11568
spec 11377 5 11569
mp 2629 11570 3008
mp 2579 11571 3008
mp 11197 11316 11572
* 709 1405
= 184 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 1749
all 11579
all 11580
* 5349 5
s 11582
= 3990 11583
imp 11584 89
all 11585
imp 11586 89
* 1 11583
+ 11588 2521
= 17 11589
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 11587 11594
imp 11595 89
imp 11596 89
imp 11581 11597
imp 11598 89
imp 11599 89
imp 981 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
= 2520 7847
imp 11609 89
all 11610
imp 11611 89
+ 7852 2518
= 17 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 11612 11618
imp 11619 89
imp 11620 89
imp 7845 11621
imp 11622 89
imp 11623 89
imp 981 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
all 11632
imp 11351 11633
spec 2552 17 3008
spec 11634 5 11635
mp 2579 11636 3008
spec 11608 127 11637
mp 11170 11573 11638
intro 11639
intro 11640
intro 11641
intro 11642
gen 11643
gen 11644
gen 11645
gen 11646
mp 2638 11140 11647
intro 11648
* 840 1260
= 184 11650
imp 11651 89
all 11652
imp 11653 89
imp 11654 1485
all 11655
all 11656
+ 1178 1
* 1142 5
s 11659
= 11658 11660
imp 11661 89
all 11662
imp 11663 89
* 1 11660
+ 11665 1177
= 17 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 11664 11671
imp 11672 89
imp 11673 89
imp 11657 11674
imp 11675 89
imp 11676 89
imp 981 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 2549 11685
all 11686
* 0 1001
= 184 11688
imp 11689 89
all 11690
imp 11691 89
imp 11692 1702
all 11693
all 11694
* 0 127
s 11696
+ 11697 1
s 9688
* 11699 5
s 11700
= 11698 11701
imp 11702 89
all 11703
imp 11704 89
* 1 11701
+ 11706 11696
= 17 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11705 11712
imp 11713 89
imp 11714 89
imp 11695 11715
imp 11716 89
imp 11717 89
imp 981 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
ind 2549
imp 1253 1485
all 11728
all 11729
+ 11699 1
= 11731 5611
imp 11732 89
all 11733
imp 11734 89
+ 5616 9688
= 17 11736
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
imp 11735 11741
imp 11742 89
imp 11743 89
imp 11730 11744
imp 11745 89
imp 11746 89
imp 981 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
* 0 17
= 1 11756
spec 49 5 3008
refl 9685
law 11759
subst 11757 9685 0 11758 11760
= 1 9685
refl 48
law 11763
subst 11762 48 0 9691 11764
subst 10229 0 48 11765 10279
subst 11755 0 9685 11761 11766
mp 11726 11727 11767
imp 1253 1749
all 11769
all 11770
* 434 709
s 11772
+ 11773 1
= 11774 5611
imp 11775 89
all 11776
imp 11777 89
+ 5616 11772
= 17 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 11778 11784
imp 11785 89
imp 11786 89
imp 11771 11787
imp 11788 89
imp 11789 89
imp 981 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
+ 17 8852
* 208 17
+ 127 9003
= 11801 1
+ 8852 17
* 6 127
= 1 11804
= 11804 1
* 298 17
* 10914 127
= 11808 1
spec 10921 8852 10922
+ 10924 8852
+ 10926 9003
+ 1 9003
= 11812 11813
refl 11811
law 11815
subst 11814 10924 17 10930 11816
spec 10940 1 10941
spec 10939 17 11818
subst 11809 11811 11799 11817 11819
subst 11809 11799 11803 11810 11820
= 11804 5324
= 6 1
+ 1 51
spec 15 1 3008
spec 14 51 11825
= 1 10948
= 10948 1
+ 1 0
s 11829
= 10956 208
add0 1
law 11832
refl 11830
law 11834
subst 11831 11829 1 11833 11835
addS 1 0
law 11837
subst 11828 11830 208 11836 11838
refl 11824
law 11840
subst 11827 11824 208 11839 11841
subst 11823 11824 298 11826 11842
refl 11800
law 11844
subst 11822 208 298 11843 11845
subst 11806 11807 11803 11821 11846
subst 11805 11800 11803 11847 11845
subst 11802 11803 11800 11848 11810
* 1001 1405
+ 1405 11850
= 184 11851
imp 11852 89
all 11853
imp 11854 89
imp 11855 1749
all 11856
all 11857
* 142 1001
+ 1001 11859
s 11860
* 11861 5
s 11862
= 480 11863
imp 11864 89
all 11865
imp 11866 89
* 1 11863
+ 11868 127
= 17 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11867 11874
imp 11875 89
imp 11876 89
imp 11858 11877
imp 11878 89
imp 11879 89
imp 981 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
+ 5 64
* 208 5
= 10919 1
+ 64 5
= 1 10972
= 10972 1
* 298 5
= 10915 1
spec 10949 64 10950
+ 967 64
+ 1 4204
= 10925 11899
spec 56 5 3008
refl 11898
law 11902
subst 11900 967 5 11901 11903
spec 10939 5 11818
subst 11896 11898 11889 11904 11905
subst 11896 11889 11892 11897 11906
= 10972 8852
refl 11890
law 11909
subst 11908 208 298 11843 11910
subst 11894 11895 11892 11907 11911
subst 11893 11890 11892 11912 11910
subst 11891 11892 11890 11913 11897
= 184 11850
imp 11915 89
all 11916
imp 11917 89
imp 11918 1749
all 11919
all 11920
s 11859
* 11922 5
s 11923
= 480 11924
imp 11925 89
all 11926
imp 11927 89
* 1 11924
+ 11929 127
= 17 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 11928 11935
imp 11936 89
imp 11937 89
imp 11921 11938
imp 11939 89
imp 11940 89
imp 981 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
= 2474 11863
imp 11950 89
all 11951
imp 11952 89
+ 11868 2472
= 17 11954
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 11953 11959
imp 11960 89
imp 11961 89
imp 11858 11962
imp 11963 89
imp 11964 89
imp 981 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
imp 11949 11973
+ 1438 1001
= 184 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 2189
all 11980
all 11981
+ 1001 127
s 11983
+ 11984 1
+ 1260 142
s 11986
* 11987 5
s 11988
= 11985 11989
imp 11990 89
all 11991
imp 11992 89
* 1 11989
+ 11994 11983
= 17 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11993 12000
imp 12001 89
imp 12002 89
imp 11982 12003
imp 12004 89
imp 12005 89
imp 981 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 10302 12014
all 12015
+ 1972 1001
= 184 12017
imp 12018 89
all 12019
imp 12020 89
imp 12021 2952
all 12022
all 12023
+ 1405 142
s 12025
* 12026 5
s 12027
= 2474 12028
imp 12029 89
all 12030
imp 12031 89
* 1 12028
+ 12033 2472
= 17 12034
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 12032 12039
imp 12040 89
imp 12041 89
imp 12024 12042
imp 12043 89
imp 12044 89
imp 981 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
imp 7731 12053
all 12054
all 12055
imp 11351 12056
spec 2508 17 3008
spec 12057 5 12058
mp 2579 12059 3008
spec 12016 8852 12060
spec 11974 64 12061
mp 2549 12062 3008
subst 11888 11889 11890 11914 12063
subst 11798 11799 11800 11849 12064
intro 12065
gen 12066
mp 11687 11768 12067
intro 12068
gen 12069
gen 12070
mp 2553 11649 12071
intro 12072
imp 1508 1749
all 12074
all 12075
imp 12076 1528
imp 12077 89
imp 12078 89
imp 981 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
+ 1405 1504
= 184 12088
imp 12089 89
all 12090
imp 12091 89
imp 12092 1749
all 12093
all 12094
+ 1001 434
s 12096
* 12097 5
s 12098
= 2474 12099
imp 12100 89
all 12101
imp 12102 89
* 1 12099
+ 12104 2472
= 17 12105
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 12103 12110
imp 12111 89
imp 12112 89
imp 12095 12113
imp 12114 89
imp 12115 89
imp 981 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12087 12124
all 12125
imp 2505 12126
all 12127
+ 1260 0
= 184 12129
imp 12130 89
all 12131
imp 12132 89
imp 12133 1485
all 12134
all 12135
+ 709 0
s 12137
* 12138 5
s 12139
= 2024 12140
imp 12141 89
all 12142
imp 12143 89
* 1 12140
+ 12145 2022
= 17 12146
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 12144 12151
imp 12152 89
imp 12153 89
imp 12136 12154
imp 12155 89
imp 12156 89
imp 981 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 10229 12165
all 12166
ind 2505
+ 1405 0
= 184 12169
imp 12170 89
all 12171
imp 12172 89
imp 12173 1749
all 12174
all 12175
+ 1001 0
s 12177
* 12178 5
s 12179
= 2474 12180
imp 12181 89
all 12182
imp 12183 89
* 1 12180
+ 12185 2472
= 17 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12184 12191
imp 12192 89
imp 12193 89
imp 12176 12194
imp 12195 89
imp 12196 89
imp 981 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 10234 1049
imp 12206 89
imp 12207 89
imp 981 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 10256 3524
imp 12216 12217
imp 985 2189
all 12219
all 12220
imp 12221 9670
imp 12222 89
imp 12223 89
imp 981 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12221 1718
imp 12233 89
imp 12234 89
imp 981 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 119
imp 12232 12244
all 12245
spec 11312 0 11313
spec 12246 0 12247
spec 12218 1 12248
spec 1060 17 3008
mp 10218 12249 12250
mp 10229 12251 3008
+ 12138 1
= 12253 5611
imp 12254 89
all 12255
imp 12256 89
+ 5616 12137
= 17 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12257 12263
imp 12264 89
imp 12265 89
imp 11771 12266
imp 12267 89
imp 12268 89
imp 981 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
+ 127 0
= 1 12278
add0 17
law 12280
refl 10957
law 12282
subst 12279 10957 17 12281 12283
= 1 10957
refl 10955
law 12286
subst 12285 10955 5 10961 12287
subst 11351 5 10955 12288 3008
subst 12277 17 10957 12284 12289
subst 12205 0 1 12252 12290
intro 12291
gen 12292
mp 12167 12168 12293
imp 2203 89
all 12295
imp 7731 89
all 12297
imp 12298 89
spec 1577 127 3008
spec 12299 5 12300
+ 1438 1829
= 184 12302
imp 12303 89
all 12304
imp 12305 89
imp 12306 2189
all 12307
all 12308
+ 2476 1
+ 1260 840
s 12311
* 12312 5
s 12313
= 12310 12314
imp 12315 89
all 12316
imp 12317 89
* 1 12314
+ 12319 2475
= 17 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
imp 12318 12325
imp 12326 89
imp 12327 89
imp 12309 12328
imp 12329 89
imp 12330 89
imp 981 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
+ 1438 1260
= 184 12340
imp 12341 89
all 12342
imp 12343 89
imp 12344 2189
all 12345
all 12346
+ 1260 709
s 12348
* 12349 5
s 12350
= 11985 12351
imp 12352 89
all 12353
imp 12354 89
* 1 12351
+ 12356 11983
= 17 12357
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 12355 12362
imp 12363 89
imp 12364 89
imp 12347 12365
imp 12366 89
imp 12367 89
imp 981 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 10672 89
+ 1972 2235
= 184 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 2952
all 12383
all 12384
+ 1260 127
s 12386
+ 12387 1
s 12088
* 12389 5
s 12390
= 12388 12391
imp 12392 89
all 12393
imp 12394 89
* 1 12391
+ 12396 12386
= 17 12397
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 12395 12402
imp 12403 89
imp 12404 89
imp 12385 12405
imp 12406 89
imp 12407 89
imp 981 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 10672 209
imp 12377 119
imp 12418 89
imp 12417 12419
imp 1833 2189
all 12421
all 12422
imp 12423 10323
imp 12424 89
imp 12425 89
imp 981 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 2131 2952
all 12435
all 12436
imp 12437 2165
imp 12438 89
imp 12439 89
imp 981 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 2239 2952
all 12449
all 12450
imp 12451 2359
imp 12452 89
imp 12453 89
imp 981 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 1693 10081
all 12463
imp 12464 1865
imp 12464 89
imp 12466 261
imp 12467 89
imp 12465 12468
imp 12469 89
imp 12462 12470
imp 12448 12471
imp 2805 2904
all 12473
all 12474
imp 12475 10407
imp 12476 89
imp 12477 89
imp 981 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 10422 2904
all 12487
all 12488
imp 12489 10442
imp 12490 89
imp 12491 89
imp 981 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 1476 10454
all 12501
imp 12502 1865
imp 12502 89
imp 12504 261
imp 12505 89
imp 12503 12506
imp 12507 89
imp 12500 12508
imp 12486 12509
all 12510
imp 1833 3132
all 12512
all 12513
imp 12514 1853
imp 12515 89
imp 12516 89
imp 981 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 1740 1780
all 12526
imp 12527 1865
imp 12527 89
imp 12529 261
imp 12530 89
imp 12528 12531
imp 12532 89
imp 12525 12533
imp 8827 12534
all 12535
all 12536
spec 1875 142 3008
spec 12537 17 12538
spec 12511 1 12539
spec 12472 5 12540
mp 2203 12541 3008
mp 12434 12542 3008
mp 12418 3008 3008
intro 12544
intro 12545
mp 12420 12543 12546
intro 12547
dne 12548
mp 12377 12549 3008
subst 515 5 1 12550 9395
imp 1253 2952
all 12552
all 12553
+ 11987 1
= 12555 5611
imp 12556 89
all 12557
imp 12558 89
+ 5616 11986
= 17 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12559 12565
imp 12566 89
imp 12567 89
imp 12554 12568
imp 12569 89
imp 12570 89
imp 981 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
s 148
+ 142 183
= 2473 1
+ 17 142
+ 51 12583
+ 709 394
= 1 12585
= 12585 1
+ 142 10916
+ 51 127
+ 709 12589
= 12590 1
+ 51 148
+ 51 2472
= 12593 298
+ 709 1
+ 1 709
= 12595 12596
spec 15 142 3008
spec 12597 17 12598
refl 12592
law 12600
subst 12594 148 12583 12599 12601
+ 709 298
+ 51 12595
= 12603 12604
+ 1001 8
+ 1001 1
+ 5 12607
= 12606 12608
all 12609
spec 34 142 3008
spec 12610 51 12611
spec 12605 17 12612
subst 12591 12592 12584 12602 12613
= 12585 12595
= 394 1
spec 10921 51 10922
+ 127 51
= 1 12618
= 12618 1
s 12278
= 12621 208
refl 10958
law 12623
subst 12622 10957 17 12281 12624
addS 17 0
law 12626
subst 12620 10958 183 12625 12627
refl 10952
law 12629
subst 12619 10952 183 12628 12630
subst 12616 10952 10916 12617 12631
refl 12581
law 12633
subst 12615 183 10916 12632 12634
subst 12587 12588 12584 12614 12635
subst 12586 12581 12584 12636 12634
+ 12583 51
+ 127 709
+ 12639 51
= 12640 1
+ 51 142
+ 17 12642
+ 127 298
+ 51 128
= 12644 12645
+ 142 8
+ 5 143
= 12647 12648
all 12649
spec 34 17 3008
spec 12650 51 12651
spec 12646 142 12652
+ 142 51
+ 17 12654
+ 709 51
+ 127 12656
= 12657 128
spec 12597 51 12598
refl 12655
law 12660
subst 12658 12654 12642 12659 12661
+ 12639 1
+ 127 12595
= 12663 12664
+ 142 5
+ 12666 1
= 12667 12647
all 12668
spec 23 17 3008
spec 12669 142 12670
spec 12665 51 12671
subst 12641 12655 12643 12662 12672
subst 12641 12643 12584 12653 12673
s 12583
= 1 12640
+ 12583 0
s 12677
+ 12639 0
s 12679
= 12680 208
add0 12583
law 12682
refl 12678
law 12684
subst 12681 12677 12583 12683 12685
addS 12583 0
law 12687
subst 12641 12678 12675 12686 12688
refl 12638
law 12690
subst 12676 12638 12675 12689 12691
= 2473 208
refl 12580
law 12694
subst 12693 148 12583 12599 12695
subst 12582 12675 12638 12692 12696
subst 12582 12638 12584 12674 12697
subst 12582 12584 12581 12637 12698
+ 1972 1405
s 12700
= 184 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 2952
all 12706
all 12707
s 2464
s 12709
* 12710 5
s 12711
= 480 12712
imp 12713 89
all 12714
imp 12715 89
* 1 12712
+ 12717 127
= 17 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 12716 12723
imp 12724 89
imp 12725 89
imp 12708 12726
imp 12727 89
imp 12728 89
imp 981 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
refl 128
law 12738
= 59 2475
imp 12740 89
all 12741
imp 12742 89
imp 12743 259
imp 1005 12744
all 12745
imp 12746 89
= 184 12700
imp 12748 89
all 12749
imp 12750 89
imp 12751 2952
all 12752
all 12753
* 12709 5
s 12755
= 480 12756
imp 12757 89
all 12758
imp 12759 89
* 1 12756
+ 12761 127
= 17 12762
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 12760 12767
imp 12768 89
imp 12769 89
imp 12754 12770
imp 12771 89
imp 12772 89
imp 981 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
= 59 12348
imp 12782 89
all 12783
imp 12784 89
imp 12785 259
imp 1693 12786
all 12787
imp 12788 89
imp 12789 12737
imp 12781 12790
imp 1398 2904
all 12792
all 12793
imp 12794 1489
imp 12795 89
imp 12796 89
imp 981 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 1508 2904
all 12806
all 12807
imp 12808 1528
imp 12809 89
imp 12810 89
imp 981 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 1480 12819
imp 12805 12820
all 12821
spec 1543 142 3008
spec 12822 148 12823
spec 12791 128 12824
mp 12376 12825 3008
imp 12746 10672
imp 10672 12746
imp 12828 89
imp 12827 12829
+ 1260 17
= 59 12831
imp 12832 89
all 12833
imp 12834 89
imp 12835 259
imp 1693 12836
all 12837
imp 12838 10596
imp 10596 12838
imp 12840 89
imp 12839 12841
imp 12842 89
spec 2434 142 3008
spec 12843 17 12844
mp 12827 3008 3008
intro 12846
intro 12847
mp 12830 12845 12848
intro 12849
dne 12850
mp 12746 12851 3008
mp 10672 3008 12852
intro 12853
mp 12747 12826 12854
subst 12737 128 128 12739 12855
subst 12579 12580 12581 12699 12856
subst 12416 1 5 12551 12857
mp 12339 3008 12858
intro 12859
mp 12417 3008 3008
intro 12861
intro 12862
mp 12420 12543 12863
intro 12864
dne 12865
mp 10672 12866 3008
subst 515 5 208 12867 9395
+ 1260 434
s 12869
+ 12870 1
= 12871 5611
imp 12872 89
all 12873
imp 12874 89
+ 5616 12869
= 17 12876
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 12875 12881
imp 12882 89
imp 12883 89
imp 12554 12884
imp 12885 89
imp 12886 89
imp 981 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
s 128
+ 127 208
s 12666
= 12898 1
+ 51 10920
+ 142 6
= 1 12901
= 12901 1
+ 142 10914
= 12904 1
+ 51 12666
= 12906 298
+ 1 142
= 143 12908
spec 15 127 3008
spec 12909 1 12910
refl 12645
law 12912
subst 12907 128 10920 12911 12913
+ 142 298
+ 51 143
= 12915 12916
+ 709 8
+ 5 12595
= 12918 12919
all 12920
spec 34 127 3008
spec 12921 51 12922
spec 12917 1 12923
subst 12905 12645 12900 12914 12924
= 12901 143
refl 12897
law 12927
subst 12926 208 298 11843 12928
subst 12903 12644 12900 12925 12929
subst 12902 12897 12900 12930 12928
+ 10920 51
+ 5 142
+ 12933 51
= 12934 1
+ 1 12589
+ 5 298
+ 51 8
= 12937 12938
spec 34 1 3008
spec 33 51 12940
spec 12939 127 12941
+ 1 12618
+ 5 12654
= 12944 8
spec 12909 51 12910
refl 12943
law 12947
subst 12945 12618 12589 12946 12948
+ 12933 1
= 12950 12648
spec 23 1 3008
spec 22 127 12952
spec 12951 51 12953
subst 12935 12943 12936 12949 12954
subst 12935 12936 12900 12942 12955
s 10920
= 1 12934
+ 10920 0
s 12959
+ 12933 0
s 12961
= 12962 208
add0 10920
law 12964
refl 12960
law 12966
subst 12963 12959 10920 12965 12967
addS 10920 0
law 12969
subst 12935 12960 12957 12968 12970
refl 12932
law 12972
subst 12958 12932 12957 12971 12973
= 12898 208
refl 12896
law 12976
subst 12975 128 10920 12911 12977
subst 12899 12957 12932 12974 12978
subst 12899 12932 12900 12956 12979
subst 12899 12900 12897 12931 12980
= 400 12712
imp 12982 89
all 12983
imp 12984 89
+ 12717 394
= 17 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12985 12991
imp 12992 89
imp 12993 89
imp 12708 12994
imp 12995 89
imp 12996 89
imp 981 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 12788 13005
imp 12781 13006
imp 12808 1557
imp 13008 89
imp 13009 89
imp 981 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 1478 13018
imp 12805 13019
all 13020
spec 1572 142 3008
spec 13021 148 13022
spec 13007 128 13023
mp 12376 13024 3008
mp 12828 3008 3008
intro 13026
intro 13027
mp 12830 12845 13028
intro 13029
dne 13030
mp 10672 13031 3008
mp 12746 13025 13032
subst 12737 12896 12897 12981 13033
subst 12895 12580 12581 12699 13034
subst 12416 208 5 12868 13035
mp 12339 3008 13036
intro 13037
mp 12377 12860 13038
intro 13039
dne 13040
intro 13041
imp 12437 10521
imp 13043 89
imp 13044 89
imp 981 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
= 12388 12756
imp 13054 89
all 13055
imp 13056 89
+ 12761 12386
= 17 13058
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 13057 13063
imp 13064 89
imp 13065 89
imp 12754 13066
imp 13067 89
imp 13068 89
imp 981 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 13053 13077
spec 13078 1 3008
mp 2203 13079 3008
mp 12376 13042 13080
mp 12339 3008 13081
intro 13082
gen 13083
mp 12296 12301 13084
intro 13085
dne 13086
intro 13087
gen 13088
intro 13089
gen 13090
mp 12128 12294 13091
intro 13092
gen 13093
gen 13094
mp 2509 12073 13095
intro 13096
= 59 2022
imp 13098 89
all 13099
imp 13100 89
imp 13101 259
imp 660 13102
spec 13103 1 3008
mp 510 13104 3008
= 70 12666
imp 13106 89
all 13107
imp 13108 89
imp 291 13109
imp 1648 13110
spec 2419 1 3008
spec 2418 17 13112
spec 13111 5 13113
mp 510 13114 3008
mp 258 13115 3008
mp 2425 13105 13116
intro 13117
intro 13118
gen 13119
intro 13120
mp 2429 3008 13121
spec 1501 1 3008
mp 510 13123 3008
imp 13109 291
imp 1648 13125
spec 690 1 3008
spec 689 17 13127
spec 13126 5 13128
mp 510 13129 3008
mp 2425 13130 3008
mp 258 13124 13131
intro 13132
intro 13133
gen 13134
intro 13135
mp 2430 13122 13136
intro 13137
gen 13138
gen 13139
mp 2435 13097 13140
intro 13141
= 745 2421
imp 13143 89
all 13144
imp 13145 89
= 745 17
imp 13147 89
all 13148
= 712 2022
imp 13150 89
all 13151
imp 13152 89
* 142 8
= 13154 2421
spec 13151 8 3008
* 709 18
= 13157 1
+ 743 745
+ 7374 710
= 13160 1
= 711 143
refl 755
law 13163
subst 13162 745 17 3008 13164
+ 1 710
= 13160 13166
refl 13159
law 13168
subst 13167 743 127 3008 13169
subst 13161 755 2421 13165 13170
* 709 25
+ 7374 712
= 13172 13173
* 1001 8
+ 4259 4341
= 13175 13176
all 13177
spec 74 142 3008
spec 13178 5 13179
spec 13174 1 13180
subst 13158 13159 2421 13171 13181
mp 13155 13156 13182
intro 13183
mp 13153 3008 13184
intro 13185
gen 13186
mp 13149 3008 13187
intro 13188
dne 13189
mp 13146 3008 13190
intro 13191
gen 13192
mp 333 3008 13193
intro 13194
dne 13195
intro 13196
intro 13197
gen 13198
gen 13199
gen 13200
mp 2420 13142 13201
intro 13202
* 1438 1829
= 184 13204
imp 13205 89
all 13206
imp 13207 89
imp 13208 1986
all 13209
all 13210
* 1260 840
s 13212
* 13213 5
s 13214
= 435 13215
imp 13216 89
all 13217
imp 13218 89
* 1 13215
+ 13220 142
= 17 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13219 13226
imp 13227 89
imp 13228 89
imp 13211 13229
imp 13230 89
imp 13231 89
imp 981 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13208 1749
all 13241
all 13242
= 2024 13215
imp 13244 89
all 13245
imp 13246 89
+ 13220 2022
= 17 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
imp 13255 89
imp 13243 13256
imp 13257 89
imp 13258 89
imp 981 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 1864 13267
imp 13240 13268
all 13269
all 13270
imp 2052 13271
all 13272
* 1405 0
= 184 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 2598
all 13279
all 13280
* 1001 0
s 13282
* 13283 5
s 13284
= 435 13285
imp 13286 89
all 13287
imp 13288 89
* 1 13285
+ 13290 142
= 17 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13289 13296
imp 13297 89
imp 13298 89
imp 13281 13299
imp 13300 89
imp 13301 89
imp 981 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 13278 1485
all 13311
all 13312
= 2024 13285
imp 13314 89
all 13315
imp 13316 89
+ 13290 2022
= 17 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 13325 89
imp 13313 13326
imp 13327 89
imp 13328 89
imp 981 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 10229 13337
imp 13310 13338
all 13339
all 13340
ind 2052
imp 10337 1811
imp 13343 89
imp 13344 89
imp 981 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
= 2024 1754
imp 13354 89
all 13355
imp 13356 89
+ 1759 2022
= 17 13358
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
imp 13357 13363
imp 13364 89
imp 13365 89
imp 1752 13366
imp 13367 89
imp 13368 89
imp 981 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 10256 13377
imp 13353 13378
all 13379
all 13380
* 5 0
* 17 0
= 1 13383
mul0 5
law 13385
refl 13382
law 13387
subst 13384 13382 0 13386 13388
= 1 18
= 13 5
imp 10182 9670
imp 13392 89
imp 13393 89
imp 981 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 985 1986
all 13403
all 13404
imp 13405 1718
imp 13406 89
imp 13407 89
imp 981 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
imp 13416 206
spec 1731 812 3008
spec 13417 5 13418
mp 13402 13419 3008
subst 515 5 0 13420 9395
spec 3 1 3008
subst 13391 0 5 13421 13422
refl 8
law 13424
subst 13390 8 1 13423 13425
subst 10256 1 8 13426 3008
intro 13427
intro 13428
gen 13429
gen 13430
subst 13381 0 13382 13389 13431
mp 13341 13342 13432
= 127 208
imp 13434 89
all 13435
spec 213 17 3008
= 0 17
spec 3526 17 3527
spec 3538 17 3543
mp 3536 13440 3545
mp 1959 3008 3008
intro 13442
intro 13443
mp 1964 3008 13444
intro 13445
dne 13446
mp 1959 13441 13447
mp 621 13439 13448
subst 616 17 0 3008 9632
mp 13438 13449 13450
intro 13451
mp 1579 13437 13452
* 1972 2235
= 184 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 2146
all 13459
all 13460
* 1405 1504
s 13462
* 13463 5
s 13464
= 435 13465
imp 13466 89
all 13467
imp 13468 89
* 1 13465
+ 13470 142
= 17 13471
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 13469 13476
imp 13477 89
imp 13478 89
imp 13461 13479
imp 13480 89
imp 13481 89
imp 981 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13458 2189
all 13491
all 13492
= 2024 13465
imp 13494 89
all 13495
imp 13496 89
+ 13470 2022
= 17 13498
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 13497 13503
imp 13504 89
imp 13505 89
imp 13493 13506
imp 13507 89
imp 13508 89
imp 981 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 2370 13517
imp 13490 13518
all 13519
all 13520
imp 1736 2855
all 13522
all 13523
imp 13524 1811
imp 13525 89
imp 13526 89
imp 981 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 11286 13366
imp 13536 89
imp 13537 89
imp 981 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 10453 13546
imp 13535 13547
all 13548
all 13549
+ 163 208
* 127 6
+ 8852 6
* 1 183
= 13553 13554
subst 2558 127 208 3008 9489
+ 10972 6
= 13557 1
+ 1 11892
+ 51 13559
* 208 6
* 6 183
= 1 13562
= 13562 1
* 298 10914
* 10914 10916
= 13566 1
+ 1 64
+ 10914 13568
+ 5 4204
+ 10916 13570
= 13571 1
+ 5 13568
+ 51 13573
+ 17 13570
+ 51 13575
= 13576 298
= 13575 1
+ 1 11889
+ 5 10919
= 13580 8
refl 13579
law 13582
subst 13581 11889 11892 11897 13583
+ 127 8
+ 5 128
= 13585 13586
all 13587
spec 34 5 3008
spec 13588 1 13589
spec 32 64 13590
subst 13578 13579 13559 13584 13591
refl 13574
law 13593
subst 13577 13573 13559 13592 13594
+ 10916 1
+ 51 25
= 13596 13597
+ 10914 1
= 13599 12938
all 13600
spec 23 51 3008
spec 13601 5 13602
spec 13598 13568 13603
subst 13572 13574 13560 13595 13604
* 51 10914
* 1 10914
+ 13606 13607
* 51 10916
* 5 10916
+ 13609 13610
= 13611 1
+ 10914 13607
+ 10916 13610
= 13614 13596
= 13610 1
+ 52 64
* 5 51
+ 13618 4204
= 13619 11899
refl 13617
law 13621
subst 13620 52 1 9423 13622
* 5 298
+ 13618 59
= 13624 13625
spec 74 1 3008
spec 73 51 13627
spec 13626 5 13628
subst 13616 13617 13568 13623 13629
refl 13613
law 13631
subst 13615 13607 13568 13630 13632
+ 1 13610
= 13611 13634
= 13609 1
+ 350 967
+ 350 10924
= 13638 1
+ 51 967
+ 51 10924
= 13641 298
refl 13640
law 13643
subst 13642 967 5 11901 13644
+ 1 10924
= 13638 13646
spec 56 51 3008
refl 13637
law 13649
subst 13647 350 51 13648 13650
subst 13639 13640 10914 13645 13651
* 51 298
+ 350 55
= 13653 13654
* 51 8
+ 967 55
= 13656 13657
all 13658
spec 74 51 3008
spec 13659 51 13660
spec 13655 5 13661
subst 13636 13637 10914 13652 13662
refl 13608
law 13664
subst 13635 13606 10914 13663 13665
subst 13612 13613 13569 13633 13666
spec 10939 10914 11818
subst 13567 13608 13569 13667 13668
subst 13567 13569 13560 13605 13669
* 298 6
* 10914 183
= 13672 10937
refl 13671
law 13674
subst 13673 6 10914 10971 13675
= 13562 13554
refl 13561
law 13678
subst 13677 208 298 11843 13679
subst 13564 13671 13565 13676 13680
subst 13564 13565 13560 13670 13681
subst 13563 13561 13560 13682 13679
+ 11892 298
+ 10895 10914
= 13685 1
+ 51 13
+ 64 13687
+ 51 11239
+ 4204 13689
= 13690 1
+ 64 13
+ 51 13692
+ 4204 11239
+ 51 13694
= 13695 298
+ 4204 8
+ 4204 1
+ 5 13698
= 13697 13699
+ 1621 8
+ 5 10897
= 13701 13702
all 13703
spec 34 64 3008
spec 13704 1 13705
spec 13700 5 13706
refl 13693
law 13708
subst 13696 13692 13559 13707 13709
+ 4204 298
+ 51 13698
= 13711 13712
spec 13704 51 13705
spec 13713 13 13714
subst 13691 13693 13560 13710 13715
+ 64 12937
+ 17 10914
+ 4204 13718
= 13719 13698
= 13718 1
+ 51 18
= 13722 298
spec 10949 1 10950
refl 12938
law 13725
subst 13723 8 13 13724 13726
+ 17 298
= 13728 13597
spec 13588 51 13589
spec 13729 1 13730
subst 13721 12938 13687 13727 13731
refl 13717
law 13733
subst 13720 12937 13687 13732 13734
+ 10895 1
+ 4204 25
= 13736 13737
+ 1621 5
+ 13739 1
= 13740 13701
all 13741
spec 23 64 3008
spec 13742 5 13743
spec 13738 298 13744
subst 13686 13717 13688 13735 13745
subst 13686 13688 13560 13716 13746
+ 11892 208
+ 10895 6
= 13749 13736
refl 13748
law 13751
subst 13750 208 298 11843 13752
+ 1 6
= 13557 13754
+ 11890 208
refl 13756
law 13757
subst 13755 11890 11892 11912 13758
subst 13558 13748 13684 13753 13759
subst 13558 13684 13560 13747 13760
subst 13558 13560 13561 13683 13761
subst 13555 208 127 13556 13762
+ 8158 1829
= 184 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 2855
all 13769
all 13770
+ 1967 840
s 13772
* 13773 5
s 13774
= 435 13775
imp 13776 89
all 13777
imp 13778 89
* 1 13775
+ 13780 142
= 17 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13779 13786
imp 13787 89
imp 13788 89
imp 13771 13789
imp 13790 89
imp 13791 89
imp 981 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13768 2952
all 13801
all 13802
= 2024 13775
imp 13804 89
all 13805
imp 13806 89
+ 13780 2022
= 17 13808
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 13807 13813
imp 13814 89
imp 13815 89
imp 13803 13816
imp 13817 89
imp 13818 89
imp 981 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
imp 10453 13827
imp 13800 13828
all 13829
all 13830
imp 873 13831
= 184 2308
imp 13833 89
all 13834
imp 13835 89
imp 13836 2146
all 13837
all 13838
s 2317
* 13840 5
s 13841
= 435 13842
imp 13843 89
all 13844
imp 13845 89
* 1 13842
+ 13847 142
= 17 13848
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
imp 13846 13853
imp 13854 89
imp 13855 89
imp 13839 13856
imp 13857 89
imp 13858 89
imp 981 13859
imp 13860 89
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13836 2189
all 13868
all 13869
= 2024 13842
imp 13871 89
all 13872
imp 13873 89
+ 13847 2022
= 17 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13874 13880
imp 13881 89
imp 13882 89
imp 13870 13883
imp 13884 89
imp 13885 89
imp 981 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 10757 13894
imp 13867 13895
all 13896
all 13897
= 7 1001
imp 13899 89
all 13900
imp 13901 89
* 2841 1405
+ 13903 1829
= 184 13904
imp 13905 89
all 13906
imp 13907 89
imp 7808 1006
all 13909
imp 13910 1026
imp 13910 89
imp 13912 1040
imp 13913 89
imp 13911 13914
imp 13915 89
imp 1000 13916
imp 13908 13917
all 13918
all 13919
* 1972 1001
+ 13921 840
s 13922
* 13923 5
s 13924
= 435 13925
imp 13926 89
all 13927
imp 13928 89
* 1 13925
+ 13930 142
= 17 13931
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 13929 13936
imp 13937 89
imp 13938 89
imp 13920 13939
imp 13940 89
imp 13941 89
imp 981 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 2239 2904
all 13951
all 13952
imp 13953 2359
imp 13954 89
imp 13955 89
imp 981 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13908 2904
all 13965
all 13966
= 2024 13925
imp 13968 89
all 13969
imp 13970 89
+ 13930 2022
= 17 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13971 13977
imp 13978 89
imp 13979 89
imp 13967 13980
imp 13981 89
imp 13982 89
imp 981 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13964 13991
imp 13950 13992
all 13993
all 13994
imp 13902 13995
all 13996
imp 11483 13997
imp 10978 13998
imp 1644 13999
imp 10594 89
= 7 1260
imp 14002 89
all 14003
imp 14004 89
+ 11061 1829
= 184 14006
imp 14007 89
all 14008
imp 14009 89
* 3191 1972
= 59 14011
imp 14012 89
all 14013
imp 14014 89
imp 14015 1006
all 14016
imp 14017 1026
imp 14017 89
imp 14019 1040
imp 14020 89
imp 14018 14021
imp 14022 89
imp 1000 14023
imp 14010 14024
all 14025
all 14026
* 2132 1001
+ 14028 840
s 14029
* 14030 5
s 14031
= 435 14032
imp 14033 89
all 14034
imp 14035 89
* 1 14032
+ 14037 142
= 17 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 14036 14043
imp 14044 89
imp 14045 89
imp 14027 14046
imp 14047 89
imp 14048 89
imp 981 14049
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
imp 14010 2189
all 14058
all 14059
= 2024 14032
imp 14061 89
all 14062
imp 14063 89
+ 14037 2022
= 17 14065
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 14064 14070
imp 14071 89
imp 14072 89
imp 14060 14073
imp 14074 89
imp 14075 89
imp 981 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 2370 14084
imp 14057 14085
all 14086
all 14087
imp 14005 14088
all 14089
imp 11560 14090
imp 14001 14091
imp 10988 14092
all 14093
spec 2408 127 3008
spec 14094 17 14095
spec 14000 5 14096
mp 2564 14097 3008
mp 2565 14098 3008
mp 13898 14099 3008
spec 13832 1 14100
imp 11823 201
spec 125 208 3008
spec 14102 127 14103
mp 2639 14104 13556
mp 811 14101 14105
subst 13550 13551 13552 13763 14106
mp 13521 3008 14107
intro 14108
gen 14109
mp 13436 13453 14110
intro 14111
dne 14112
intro 14113
gen 14114
mp 13273 13433 14115
intro 14116
intro 14117
gen 14118
gen 14119
mp 2415 13203 14120
intro 14121
= 1010 142
imp 14123 89
all 14124
imp 14125 89
+ 2308 10426
= 184 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 2146
all 14132
all 14133
+ 2317 1837
s 14135
* 14136 5
s 14137
= 435 14138
imp 14139 89
all 14140
imp 14141 89
* 1 14138
+ 14143 142
= 17 14144
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
imp 14142 14149
imp 14150 89
imp 14151 89
imp 14134 14152
imp 14153 89
imp 14154 89
imp 981 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 14131 2189
all 14164
all 14165
= 2024 14138
imp 14167 89
all 14168
imp 14169 89
+ 14143 2022
= 17 14171
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14170 14176
imp 14177 89
imp 14178 89
imp 14166 14179
imp 14180 89
imp 14181 89
imp 981 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 2370 14190
imp 14163 14191
all 14192
all 14193
imp 14126 14194
imp 2402 14195
all 14196
+ 1967 51
= 184 14198
imp 14199 89
all 14200
imp 14201 89
imp 14202 1986
all 14203
all 14204
+ 1990 51
s 14206
* 14207 5
s 14208
= 435 14209
imp 14210 89
all 14211
imp 14212 89
* 1 14209
+ 14214 142
= 17 14215
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 14213 14220
imp 14221 89
imp 14222 89
imp 14205 14223
imp 14224 89
imp 14225 89
imp 981 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14202 1749
all 14235
all 14236
= 2024 14209
imp 14238 89
all 14239
imp 14240 89
+ 14214 2022
= 17 14242
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 14241 14247
imp 14248 89
imp 14249 89
imp 14237 14250
imp 14251 89
imp 14252 89
imp 981 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 1864 14261
imp 14234 14262
all 14263
all 14264
imp 621 14265
ind 2402
imp 1736 2146
all 14268
all 14269
imp 14270 1811
imp 14271 89
imp 14272 89
imp 981 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 2192 13366
imp 14282 89
imp 14283 89
imp 981 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
imp 2370 14292
imp 14281 14293
all 14294
all 14295
+ 70 51
s 163
= 14298 1
+ 51 8852
+ 163 51
= 1 14301
= 14301 1
+ 8852 51
+ 9003 1
= 14305 11813
spec 15 8852 3008
spec 14306 51 14307
= 14301 11824
spec 8501 1 8502
refl 14297
law 14311
subst 14309 70 8852 14310 14312
subst 14303 14304 14300 14308 14313
subst 14302 14297 14300 14314 14312
s 8852
+ 9003 51
= 1 14317
= 14317 1
+ 8852 0
s 14320
+ 9003 0
s 14322
= 14323 208
add0 8852
law 14325
refl 14321
law 14327
subst 14324 14320 8852 14326 14328
addS 8852 0
law 14330
subst 14319 14321 14316 14329 14331
refl 14304
law 14333
subst 14318 14304 14316 14332 14334
= 14298 208
refl 1160
law 14337
subst 14336 70 8852 14310 14338
subst 14299 14316 14304 14335 14339
subst 14299 14304 14300 14308 14340
subst 14299 14300 14297 14315 14341
* 1972 1260
= 184 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 2146
all 14348
all 14349
* 1405 709
s 14351
* 14352 5
s 14353
= 435 14354
imp 14355 89
all 14356
imp 14357 89
* 1 14354
+ 14359 142
= 17 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 14358 14365
imp 14366 89
imp 14367 89
imp 14350 14368
imp 14369 89
imp 14370 89
imp 981 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 14347 2189
all 14380
all 14381
= 2024 14354
imp 14383 89
all 14384
imp 14385 89
+ 14359 2022
= 17 14387
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 14386 14392
imp 14393 89
imp 14394 89
imp 14382 14395
imp 14396 89
imp 14397 89
imp 981 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 2203 14406
imp 14379 14407
all 14408
all 14409
s 14343
= 184 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 2146
all 14416
all 14417
s 14352
* 14419 5
s 14420
= 435 14421
imp 14422 89
all 14423
imp 14424 89
* 1 14421
+ 14426 142
= 17 14427
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 14425 14432
imp 14433 89
imp 14434 89
imp 14418 14435
imp 14436 89
imp 14437 89
imp 981 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 12423 1853
imp 14447 89
imp 14448 89
imp 981 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14415 2189
all 14458
all 14459
= 2024 14421
imp 14461 89
all 14462
imp 14463 89
+ 14426 2022
= 17 14465
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 14464 14470
imp 14471 89
imp 14472 89
imp 14460 14473
imp 14474 89
imp 14475 89
imp 981 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14457 14484
imp 14446 14485
all 14486
all 14487
imp 14410 14488
imp 2565 14489
imp 2564 14490
= 712 17
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
* 2841 1438
= 59 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 1006
all 14502
imp 14503 1026
imp 14503 89
imp 14505 1040
imp 14506 89
imp 14504 14507
imp 14508 89
imp 1000 14509
imp 11420 14510
all 14511
all 14512
imp 14513 11441
imp 14514 89
imp 14515 89
imp 981 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 11420 1749
all 14525
all 14526
imp 14527 11468
imp 14528 89
imp 14529 89
imp 981 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 1779 14538
imp 14524 14539
all 14540
all 14541
s 11416
= 184 14543
imp 14544 89
all 14545
imp 14546 89
imp 14547 14510
all 14548
all 14549
s 11425
* 14551 5
s 14552
= 435 14553
imp 14554 89
all 14555
imp 14556 89
* 1 14553
+ 14558 142
= 17 14559
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14557 14564
imp 14565 89
imp 14566 89
imp 14550 14567
imp 14568 89
imp 14569 89
imp 981 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14547 1749
all 14579
all 14580
= 2024 14553
imp 14582 89
all 14583
imp 14584 89
+ 14558 2022
= 17 14586
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 14585 14591
imp 14592 89
imp 14593 89
imp 14581 14594
imp 14595 89
imp 14596 89
imp 981 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 1864 14605
imp 14578 14606
all 14607
all 14608
imp 14542 14609
imp 14496 14610
imp 1644 14611
all 14612
spec 2124 17 3008
spec 14613 5 14614
spec 14491 1 14615
mp 1965 14616 3008
mp 1966 14617 3008
mp 2052 14618 3008
subst 14296 1160 14297 14342 14619
intro 14620
mp 14266 14267 14621
s 13551
s 208
+ 163 14624
+ 161 6
s 14626
= 14627 1
+ 51 11813
+ 51 14629
+ 161 1009
= 1 14631
= 14631 1
+ 51 298
+ 9003 14634
+ 51 10914
+ 1616 14636
= 14637 1
+ 9003 298
+ 51 14639
+ 1616 10914
+ 51 14641
= 14642 298
= 14641 1
+ 51 14305
+ 1616 5
+ 51 14646
= 14647 298
+ 1616 1
+ 1 1616
= 14649 14650
spec 15 9003 3008
spec 14651 1 14652
refl 14645
law 14654
subst 14648 14305 11813 14653 14655
+ 1616 298
+ 51 14649
= 14657 14658
+ 2521 8
+ 2521 1
+ 5 14661
= 14660 14662
all 14663
spec 34 9003 3008
spec 14664 51 14665
spec 14659 1 14666
subst 14644 14645 14629 14656 14667
refl 14640
law 14669
subst 14643 14639 14629 14668 14670
spec 14659 298 14666
subst 14638 14640 14630 14671 14672
+ 9003 14624
+ 1616 1009
= 14675 14649
= 1009 1
+ 298 51
+ 10914 51
= 14679 1
+ 51 11824
+ 51 10948
= 14682 298
refl 14681
law 14684
subst 14683 11824 298 11826 14685
spec 13601 1 13602
spec 13600 51 14687
subst 14680 14681 14634 14686 14688
s 298
= 1 14679
+ 298 0
s 14692
+ 10914 0
s 14694
= 14695 208
add0 298
law 14697
refl 14693
law 14699
subst 14696 14692 298 14698 14700
addS 298 0
law 14702
subst 14680 14693 14690 14701 14703
refl 14678
law 14705
subst 14691 14678 14690 14704 14706
= 1009 208
refl 14624
law 14709
subst 14708 208 298 11843 14710
subst 14677 14690 14678 14707 14711
subst 14677 14678 14634 14689 14712
refl 14674
law 14714
subst 14676 14624 14634 14713 14715
+ 1 1009
= 14631 14717
spec 6528 5 6529
refl 14625
law 14720
subst 14718 163 9003 14719 14721
subst 14633 14674 14635 14716 14722
subst 14633 14635 14630 14673 14723
subst 14632 14625 14630 14724 14721
+ 14629 51
+ 5 1616
+ 51 14727
+ 14728 51
= 14729 1
+ 11813 51
+ 51 14731
+ 14727 51
+ 51 14733
= 14734 298
= 14733 1
+ 51 9003
+ 1 14737
spec 12939 9003 12941
+ 1 14317
+ 1616 51
+ 5 14741
= 14742 8
spec 14651 51 14652
refl 14740
law 14745
subst 14743 14317 14737 14744 14746
+ 14727 1
+ 5 14649
= 14748 14749
spec 22 9003 12952
spec 14750 51 14751
subst 14736 14740 14738 14747 14752
subst 14736 14738 14629 14739 14753
refl 14732
law 14755
subst 14735 14731 14629 14754 14756
+ 14728 1
+ 51 14748
= 14758 14759
spec 13601 11813 13602
spec 14760 51 14761
subst 14730 14732 14630 14757 14762
s 14629
= 1 14729
+ 14629 0
s 14766
+ 14728 0
s 14768
= 14769 208
add0 14629
law 14771
refl 14767
law 14773
subst 14770 14766 14629 14772 14774
addS 14629 0
law 14776
subst 14730 14767 14764 14775 14777
refl 14726
law 14779
subst 14765 14726 14764 14778 14780
= 14627 208
= 14626 1
+ 9003 208
+ 1616 6
= 14785 14649
refl 14784
law 14787
subst 14786 208 298 11843 14788
= 14626 13754
refl 13551
law 14791
subst 14790 163 9003 14719 14792
subst 14783 14784 14639 14789 14793
subst 14783 14639 14629 14668 14794
refl 14623
law 14796
subst 14782 13551 14629 14795 14797
subst 14628 14764 14726 14781 14798
subst 14628 14726 14630 14763 14799
subst 14628 14630 14625 14725 14800
+ 10990 183
= 59 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 259
imp 783 14807
all 14808
+ 11144 394
= 59 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 259
imp 1005 14815
all 14816
+ 8158 2235
= 184 14818
imp 14819 89
all 14820
imp 14821 89
imp 14822 2855
all 14823
all 14824
+ 1967 1504
s 14826
* 14827 5
s 14828
= 435 14829
imp 14830 89
all 14831
imp 14832 89
* 1 14829
+ 14834 142
= 17 14835
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 14833 14840
imp 14841 89
imp 14842 89
imp 14825 14843
imp 14844 89
imp 14845 89
imp 981 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14822 2952
all 14855
all 14856
= 2024 14829
imp 14858 89
all 14859
imp 14860 89
+ 14834 2022
= 17 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14861 14867
imp 14868 89
imp 14869 89
imp 14857 14870
imp 14871 89
imp 14872 89
imp 981 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 11308 14881
imp 14854 14882
all 14883
all 14884
s 14818
= 184 14886
imp 14887 89
all 14888
imp 14889 89
imp 14890 2855
all 14891
all 14892
s 14827
* 14894 5
s 14895
= 435 14896
imp 14897 89
all 14898
imp 14899 89
* 1 14896
+ 14901 142
= 17 14902
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 14900 14907
imp 14908 89
imp 14909 89
imp 14893 14910
imp 14911 89
imp 14912 89
imp 981 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
imp 14890 2952
all 14922
all 14923
= 2024 14896
imp 14925 89
all 14926
imp 14927 89
+ 14901 2022
= 17 14929
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
imp 14928 14934
imp 14935 89
imp 14936 89
imp 14924 14937
imp 14938 89
imp 14939 89
imp 981 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 11308 14948
imp 14921 14949
all 14950
all 14951
imp 14885 14952
imp 14817 14953
imp 2131 13917
all 14955
all 14956
imp 14957 2165
imp 14958 89
imp 14959 89
imp 981 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 2131 2904
all 14969
all 14970
imp 14971 2219
imp 14972 89
imp 14973 89
imp 981 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 9188 14982
imp 14968 14983
all 14984
all 14985
imp 2239 13917
all 14987
all 14988
imp 14989 2259
imp 14990 89
imp 14991 89
imp 981 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 13953 2286
imp 15001 89
imp 15002 89
imp 981 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 9188 15011
imp 15000 15012
all 15013
all 15014
imp 14986 15015
imp 1695 15016
all 15017
imp 2131 14024
all 15019
all 15020
imp 15021 2165
imp 15022 89
imp 15023 89
imp 981 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 2231
all 15033
all 15034
imp 2239 14024
all 15036
all 15037
imp 15038 2259
imp 15039 89
imp 15040 89
imp 981 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 2298
all 15050
all 15051
imp 15035 15052
imp 1478 15053
all 15054
all 15055
spec 2306 127 3008
spec 15056 17 15057
spec 15018 13551 15058
spec 14954 6 15059
= 712 14802
imp 15061 89
all 15062
imp 15063 89
+ 1011 1
= 15065 183
imp 15066 89
all 15067
imp 15068 89
spec 196 6 3008
= 12595 183
imp 15071 89
all 15072
imp 15073 89
= 15065 709
imp 15075 89
all 15076
imp 15077 89
= 400 1001
imp 15079 89
all 15080
imp 15081 89
= 12607 5
imp 15083 89
all 15084
imp 15085 89
= 400 5
imp 15087 89
all 15088
imp 15089 89
imp 15086 15090
imp 15082 15091
+ 1512 1
= 15093 17
imp 15094 89
all 15095
imp 15096 89
= 15093 5
imp 15098 89
all 15099
imp 15100 89
imp 123 15101
imp 15097 15102
all 15103
spec 140 1009 3008
spec 15104 142 15105
spec 15092 6 15106
mp 15078 15107 3008
= 6 0
imp 15109 89
= 712 183
imp 15111 89
all 15112
imp 15113 89
imp 207 15086
imp 5721 15115
spec 312 142 3008
spec 15116 6 15117
= 712 10990
imp 15119 89
all 15120
imp 15121 89
= 4341 11144
imp 15123 89
all 15124
imp 15125 89
+ 11144 5
= 4341 15127
imp 15128 89
all 15129
imp 15130 89
imp 15131 5721
imp 15126 15132
= 4632 18
imp 15134 89
all 15135
imp 15136 89
= 4632 5
imp 15138 89
all 15139
imp 15140 89
imp 15137 15141
imp 10726 15142
all 15143
spec 690 142 3008
spec 15144 161 15145
spec 15133 6 15146
= 161 161
spec 15120 17 3008
refl 161
law 15150
mp 15148 15149 15151
intro 15152
mp 15122 15147 15153
mp 15064 15154 3008
mp 15114 15118 15155
nz 5
law 15157
mp 15110 15156 15158
mp 15074 15108 15159
mp 15069 15070 15160
intro 15161
mp 1641 3008 3008
intro 15163
intro 15164
mp 1643 3008 15165
intro 15166
dne 15167
spec 1640 1 15168
mp 783 15169 3008
mp 260 15170 3008
subst 14814 1 142 15171 3008
mp 15064 15162 15172
intro 15173
dne 15174
intro 15175
intro 15176
gen 15177
mp 14809 15060 15178
= 7 1009
imp 15180 89
all 15181
imp 15182 89
= 184 1011
imp 15184 89
all 15185
imp 15186 89
= 15065 5
imp 15188 89
all 15189
imp 15190 89
imp 15191 201
imp 15187 15192
spec 3038 14624 3039
spec 15193 127 15194
spec 190 1 3008
spec 189 208 15196
spec 117 1 3008
mp 117 15197 15198
mp 15183 15195 15199
mp 14126 15200 3008
mp 811 3008 15201
mp 2401 15179 15202
subst 13550 14623 14625 14801 15203
intro 15204
intro 15205
gen 15206
mp 14197 14622 15207
intro 15208
intro 15209
intro 15210
gen 15211
gen 15212
gen 15213
mp 2409 14122 15214
intro 15215
imp 2805 2855
all 15217
all 15218
imp 15219 7885
imp 15220 89
imp 15221 89
imp 981 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 1398 13917
all 15233
all 15234
imp 15235 1489
imp 15236 89
imp 15237 89
imp 981 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
spec 1577 1662 3008
spec 15249 127 15250
+ 709 142
s 15252
+ 15253 1
= 15254 10428
imp 15255 89
all 15256
imp 15257 89
+ 10433 15252
= 17 15259
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15258 15264
imp 15265 89
imp 15266 89
imp 10425 15267
imp 15268 89
imp 15269 89
imp 981 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
= 11173 2811
imp 15279 89
all 15280
imp 15281 89
+ 2816 11171
= 17 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 15282 15288
imp 15289 89
imp 15290 89
imp 10394 15291
imp 15292 89
imp 15293 89
imp 981 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
= 184 3136
imp 15303 89
all 15304
imp 15305 89
imp 15306 2904
all 15307
all 15308
s 2235
* 15310 5
s 15311
= 480 15312
imp 15313 89
all 15314
imp 15315 89
* 1 15312
+ 15317 127
= 17 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15316 15323
imp 15324 89
imp 15325 89
imp 15309 15326
imp 15327 89
imp 15328 89
imp 981 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
= 11239 42
imp 10153 10454
all 15339
imp 15340 89
= 17 208
imp 15340 15342
imp 15341 880
imp 15344 89
imp 15343 15345
imp 10422 2855
all 15347
all 15348
= 2859 10428
imp 15350 89
all 15351
imp 15352 89
+ 10433 709
= 17 15354
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
imp 15353 15359
imp 15360 89
imp 15361 89
imp 15349 15362
imp 15363 89
imp 15364 89
imp 981 15365
imp 15366 89
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 2939 13917
all 15374
all 15375
imp 15376 9149
imp 15377 89
imp 15378 89
imp 981 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15306 13917
all 15388
all 15389
imp 15390 15326
imp 15391 89
imp 15392 89
imp 981 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 1693 259
imp 2589 15402
all 15403
imp 15404 1865
imp 15404 89
imp 15406 261
imp 15407 89
imp 15405 15408
imp 15409 89
imp 15401 15410
imp 15387 15411
imp 6326 1006
all 15413
imp 15414 1026
imp 15414 89
imp 15416 1040
imp 15417 89
imp 15415 15418
imp 15419 89
imp 1000 15420
imp 2891 15421
all 15422
all 15423
imp 15424 2924
imp 15425 89
imp 15426 89
imp 981 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
= 184 3258
imp 15436 89
all 15437
imp 15438 89
imp 15439 15421
all 15440
all 15441
s 2908
* 15443 5
s 15444
= 480 15445
imp 15446 89
all 15447
imp 15448 89
* 1 15445
+ 15450 127
= 17 15451
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
imp 15449 15456
imp 15457 89
imp 15458 89
imp 15442 15459
imp 15460 89
imp 15461 89
imp 981 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 1476 259
imp 1977 15471
all 15472
imp 15473 1865
imp 15473 89
imp 15475 261
imp 15476 89
imp 15474 15477
imp 15478 89
imp 15470 15479
imp 15435 15480
all 15481
imp 1736 3347
all 15483
all 15484
imp 15485 1811
imp 15486 89
imp 15487 89
imp 981 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 1833 3347
all 15497
all 15498
imp 15499 1853
imp 15500 89
imp 15501 89
imp 981 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 2137 1780
all 15511
imp 15512 1865
imp 15512 89
imp 15514 261
imp 15515 89
imp 15513 15516
imp 15517 89
imp 15510 15518
imp 15496 15519
all 15520
all 15521
spec 1875 1667 3008
spec 15522 142 15523
spec 15482 1 15524
spec 15412 17 15525
mp 15230 15526 3008
mp 15373 15527 3008
mp 15344 3008 3008
intro 15529
intro 15530
mp 15346 15528 15531
intro 15532
dne 15533
= 4341 3500
imp 15535 89
all 15536
imp 15537 89
= 4632 2580
imp 15539 89
all 15540
imp 15541 89
imp 2589 1877
all 15543
imp 15544 10695
imp 15542 15545
= 4730 17
imp 15547 89
all 15548
imp 15549 89
imp 1740 1877
all 15551
imp 1879 15552
imp 15550 15553
all 15554
spec 1885 709 3008
spec 15555 1667 15556
spec 15546 142 15557
= 4225 1667
spec 15536 1001 3008
= 1 3500
= 4632 7522
spec 66 1001 3008
spec 15562 709 15563
refl 1667
law 15565
subst 15561 1667 4225 15564 15566
mp 15559 15560 15567
intro 15568
mp 15538 15558 15569
mp 15340 15570 3008
mp 10456 3008 15571
intro 15572
mp 15341 15534 15573
subst 616 17 1 15574 9632
refl 13
law 15576
subst 15338 1 17 15575 15577
imp 2939 2904
all 15579
all 15580
imp 15581 2971
imp 15582 89
imp 15583 89
imp 981 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 1476 15402
all 15593
imp 15594 89
imp 15595 15337
imp 15592 15596
imp 1398 3132
all 15598
all 15599
imp 15600 1489
imp 15601 89
imp 15602 89
imp 981 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 1508 3132
all 15612
all 15613
imp 15614 1528
imp 15615 89
imp 15616 89
imp 981 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 1744 15625
imp 15611 15626
all 15627
spec 1543 709 3008
spec 15628 142 15629
spec 15597 13 15630
mp 15302 15631 3008
mp 10458 15632 3008
subst 15337 13 18 15578 15633
mp 15278 3008 15634
intro 15635
s 13
s 11239
= 15638 42
mp 15343 3008 3008
intro 15640
intro 15641
mp 15346 15528 15642
intro 15643
dne 15644
imp 12502 10458
imp 15646 89
imp 15340 15647
imp 15647 15340
imp 15649 89
imp 15648 15650
imp 10695 89
imp 15552 15652
imp 15653 89
imp 15544 15654
imp 15654 15544
imp 15656 89
imp 15655 15657
imp 15658 89
* 1972 127
= 59 15660
imp 15661 89
all 15662
imp 15663 89
imp 15664 1877
all 15665
imp 2180 1877
all 15667
imp 15668 1945
imp 15669 89
imp 15666 15670
imp 15670 15666
imp 15672 89
imp 15671 15673
imp 15674 89
all 15675
spec 1954 1001 3008
spec 15676 709 15677
spec 15659 142 15678
mp 15649 3008 3008
intro 15680
intro 15681
mp 15651 15679 15682
intro 15683
dne 15684
mp 12502 3008 3008
mp 10456 15686 3008
intro 15687
mp 15647 15685 15688
mp 15340 15645 15689
subst 616 17 208 15690 9632
= 15638 1
+ 208 5
+ 6 17
= 1 15694
= 15694 1
+ 298 5
spec 13600 5 14687
= 15694 42
refl 15693
law 15700
subst 15699 208 298 11843 15701
subst 15696 15697 13687 15698 15702
subst 15695 15693 13687 15703 15701
+ 13 51
+ 11239 51
= 15706 1
+ 1 10914
spec 12939 5 12941
+ 1 10948
+ 5 10952
= 15711 8
refl 15710
law 15713
subst 15712 10948 10914 10951 15714
+ 11239 1
= 15716 31
spec 22 5 12952
spec 15717 51 15718
subst 15707 15710 15708 15715 15719
subst 15707 15708 13687 15709 15720
= 1 15706
+ 13 0
s 15723
+ 11239 0
s 15725
= 15726 208
add0 13
law 15728
refl 15724
law 15730
subst 15727 15723 13 15729 15731
addS 13 0
law 15733
subst 15707 15724 15637 15732 15734
refl 15705
law 15736
subst 15722 15705 15637 15735 15737
subst 15692 15705 13687 15721 15738
subst 15692 13687 15693 15704 15739
subst 15639 208 17 15691 15740
= 400 15312
imp 15742 89
all 15743
imp 15744 89
+ 15317 394
= 17 15746
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
imp 15745 15751
imp 15752 89
imp 15753 89
imp 15309 15754
imp 15755 89
imp 15756 89
imp 981 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
imp 15594 15765
imp 15592 15766
imp 15614 1557
imp 15768 89
imp 15769 89
imp 981 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 1742 15778
imp 15611 15779
all 15780
spec 1572 709 3008
spec 15781 142 15782
spec 15767 13 15783
mp 15302 15784 3008
mp 10456 15785 3008
subst 15337 15637 18 15741 15786
mp 15278 3008 15787
intro 15788
mp 10458 15636 15789
intro 15790
dne 15791
intro 15792
imp 12475 7885
imp 15794 89
imp 15795 89
imp 981 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
= 2024 2957
imp 15805 89
all 15806
imp 15807 89
+ 2962 2022
= 17 15809
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 15808 15814
imp 15815 89
imp 15816 89
imp 15581 15817
imp 15818 89
imp 15819 89
imp 981 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15804 15828
imp 15387 15829
imp 2939 3132
all 15831
all 15832
imp 15833 2971
imp 15834 89
imp 15835 89
imp 981 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 2891 3132
all 15845
all 15846
= 2024 2910
imp 15848 89
all 15849
imp 15850 89
+ 2915 2022
= 17 15852
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
imp 15851 15857
imp 15858 89
imp 15859 89
imp 15847 15860
imp 15861 89
imp 15862 89
imp 981 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 15844 15871
imp 15435 15872
all 15873
spec 15874 1 3008
spec 15830 5 15875
mp 15230 15876 3008
mp 12448 15877 3008
mp 15302 15793 15878
mp 15278 3008 15879
intro 15880
gen 15881
mp 15232 15251 15882
intro 15883
dne 15884
intro 15885
intro 15886
gen 15887
gen 15888
intro 15889
intro 15890
gen 15891
gen 15892
gen 15893
gen 15894
mp 2307 15216 15895
intro 15896
= 480 13842
imp 15898 89
all 15899
imp 15900 89
+ 13847 127
= 17 15902
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
imp 15901 15907
imp 15908 89
imp 15909 89
imp 13839 15910
imp 15911 89
imp 15912 89
imp 981 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
all 15922
imp 10555 89
all 15924
imp 15925 89
spec 1577 864 3008
spec 15926 161 15927
= 184 3088
imp 15929 89
all 15930
imp 15931 89
imp 15932 2189
all 15933
all 15934
s 13840
* 15936 5
s 15937
= 15254 15938
imp 15939 89
all 15940
imp 15941 89
* 1 15938
+ 15943 15252
= 17 15944
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 15942 15949
imp 15950 89
imp 15951 89
imp 15935 15952
imp 15953 89
imp 15954 89
imp 981 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 10394 7885
imp 15964 89
imp 15965 89
imp 981 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
all 15975
imp 12805 89
all 15977
imp 15978 89
spec 1577 142 3008
spec 15979 127 15980
s 8158
= 184 15982
imp 15983 89
all 15984
imp 15985 89
imp 15986 2952
all 15987
all 15988
+ 1001 709
s 15990
+ 15991 1
s 2053
* 15993 5
s 15994
= 15992 15995
imp 15996 89
all 15997
imp 15998 89
* 1 15995
+ 16000 15990
= 17 16001
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
imp 15999 16006
imp 16007 89
imp 16008 89
imp 15989 16009
imp 16010 89
imp 16011 89
imp 981 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
= 184 8158
imp 16021 89
all 16022
imp 16023 89
imp 16024 2952
all 16025
all 16026
* 2053 5
s 16028
= 2024 16029
imp 16030 89
all 16031
imp 16032 89
* 1 16029
+ 16034 2022
= 17 16035
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 16033 16040
imp 16041 89
imp 16042 89
imp 16027 16043
imp 16044 89
imp 16045 89
imp 981 16046
imp 16047 89
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
s 3065
= 184 16055
imp 16056 89
all 16057
imp 16058 89
imp 16059 2904
all 16060
all 16061
s 3088
* 16063 5
s 16064
= 480 16065
imp 16066 89
all 16067
imp 16068 89
* 1 16065
+ 16070 127
= 17 16071
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 16069 16076
imp 16077 89
imp 16078 89
imp 16062 16079
imp 16080 89
imp 16081 89
imp 981 16082
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
= 18 10920
= 59 2317
imp 16092 89
all 16093
imp 16094 89
imp 16095 259
imp 10153 16096
all 16097
imp 16098 89
= 127 6
imp 16098 16100
imp 16099 879
imp 16102 89
imp 16101 16103
imp 15986 2855
all 16105
all 16106
= 2809 15995
imp 16108 89
all 16109
imp 16110 89
+ 16000 1001
= 17 16112
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 16111 16117
imp 16118 89
imp 16119 89
imp 16107 16120
imp 16121 89
imp 16122 89
imp 981 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16024 2855
all 16132
all 16133
= 435 16029
imp 16135 89
all 16136
imp 16137 89
+ 16034 142
= 17 16139
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
imp 16138 16144
imp 16145 89
imp 16146 89
imp 16134 16147
imp 16148 89
imp 16149 89
imp 981 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 3069 13917
all 16159
all 16160
imp 16161 3104
imp 16162 89
imp 16163 89
imp 981 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 16059 13917
all 16173
all 16174
imp 16175 16079
imp 16176 89
imp 16177 89
imp 981 16178
imp 16179 89
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
= 59 1967
imp 16187 89
all 16188
imp 16189 89
imp 16190 259
imp 2589 16191
all 16192
imp 16193 10908
imp 16193 89
imp 16195 515
imp 16196 89
imp 16194 16197
imp 16198 89
imp 16186 16199
imp 16172 16200
= 184 3071
imp 16202 89
all 16203
imp 16204 89
imp 16205 15421
all 16206
all 16207
* 15982 5
s 16209
= 435 16210
imp 16211 89
all 16212
imp 16213 89
* 1 16210
+ 16215 142
= 17 16216
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 16214 16221
imp 16222 89
imp 16223 89
imp 16208 16224
imp 16225 89
imp 16226 89
imp 981 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
s 3071
= 184 16236
imp 16237 89
all 16238
imp 16239 89
imp 16240 15421
all 16241
all 16242
s 15982
* 16244 5
s 16245
= 480 16246
imp 16247 89
all 16248
imp 16249 89
* 1 16246
+ 16251 127
= 17 16252
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
imp 16250 16257
imp 16258 89
imp 16259 89
imp 16243 16260
imp 16261 89
imp 16262 89
imp 981 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
= 59 2308
imp 16272 89
all 16273
imp 16274 89
imp 16275 259
imp 1977 16276
all 16277
imp 16278 1865
imp 16278 89
imp 16280 261
imp 16281 89
imp 16279 16282
imp 16283 89
imp 16271 16284
imp 16235 16285
all 16286
spec 15522 11144 15523
spec 16287 5 16288
spec 16201 127 16289
mp 16158 16290 3008
mp 16131 16291 3008
mp 16102 3008 3008
intro 16293
intro 16294
mp 16104 16292 16295
intro 16296
dne 16297
= 4632 1990
imp 16299 89
all 16300
imp 16301 89
= 1001 51
= 51 1001
= 51 1
imp 16305 89
imp 254 16306
spec 204 51 3008
spec 16307 1001 16308
mp 10999 3008 3008
intro 16310
intro 16311
mp 11004 3008 16312
intro 16313
dne 16314
mp 10999 16309 16315
subst 3586 1001 51 3008 4202
mp 16304 16316 16317
intro 16318
= 4632 1260
imp 16320 89
all 16321
imp 16322 89
imp 1476 16096
= 4632 3500
imp 16325 89
all 16326
imp 16327 89
= 4730 2580
imp 16329 89
all 16330
imp 16331 89
imp 15544 15552
imp 16332 16333
= 4878 17
imp 16335 89
all 16336
imp 16337 89
imp 1879 15668
imp 16338 16339
all 16340
spec 1885 1001 3008
spec 16341 1667 16342
spec 16334 11144 16343
= 1667 1667
spec 16326 709 3008
mp 16345 16346 15566
intro 16347
mp 16328 16344 16348
mp 16098 16349 3008
spec 16324 1001 16350
spec 92 1001 3008
mp 16323 16351 16352
mp 16302 16353 3008
mp 16303 16319 16354
intro 16355
= 11144 11144
spec 16300 142 3008
refl 11144
law 16359
mp 16357 16358 16360
intro 16361
mp 16302 16356 16362
intro 16363
mp 16099 16298 16364
subst 2558 127 5 16365 9489
= 18 25
imp 10456 15342
imp 10458 880
imp 16369 89
imp 16368 16370
imp 10425 15362
imp 16372 89
imp 16373 89
imp 981 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 15581 9149
imp 16383 89
imp 16384 89
imp 981 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 15594 1865
imp 15595 261
imp 16395 89
imp 16394 16396
imp 16397 89
imp 15337 16398
imp 16393 16399
imp 15847 2924
imp 16401 89
imp 16402 89
imp 981 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
imp 15439 3132
all 16412
all 16413
imp 16414 15459
imp 16415 89
imp 16416 89
imp 981 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
imp 1740 15471
all 16426
imp 16427 1865
imp 16427 89
imp 16429 261
imp 16430 89
imp 16428 16431
imp 16432 89
imp 16425 16433
imp 16411 16434
all 16435
imp 1833 3254
all 16437
all 16438
imp 16439 1853
imp 16440 89
imp 16441 89
imp 981 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 2180 1780
all 16451
imp 16452 1865
imp 16452 89
imp 16454 261
imp 16455 89
imp 16453 16456
imp 16457 89
imp 16450 16458
imp 9582 16459
all 16460
all 16461
spec 1875 709 3008
spec 16462 142 16463
spec 16436 1 16464
spec 16400 17 16465
mp 15974 16466 3008
mp 16382 16467 3008
mp 16369 3008 3008
intro 16469
intro 16470
mp 16371 16468 16471
intro 16472
dne 16473
mp 10458 16474 3008
subst 616 17 1 16475 9632
subst 16367 1 17 16476 13425
subst 16091 5 127 16366 16477
imp 1693 16096
all 16479
imp 16480 89
imp 3069 2904
all 16482
all 16483
= 480 3090
imp 16485 89
all 16486
imp 16487 89
+ 3095 127
= 17 16489
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 16488 16494
imp 16495 89
imp 16496 89
imp 16484 16497
imp 16498 89
imp 16499 89
imp 981 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 1476 16191
all 16509
imp 16510 89
imp 16511 16090
imp 16508 16512
spec 15628 11144 15629
spec 16513 8 16514
mp 16054 16515 3008
imp 1005 15402
all 16517
imp 258 15402
all 16519
imp 10596 16520
spec 1890 142 3008
spec 16521 709 16522
imp 16095 15402
all 16524
= 712 1990
imp 16526 89
all 16527
imp 16528 89
= 4341 2317
imp 16530 89
all 16531
imp 16532 89
imp 16190 1877
all 16534
imp 16535 10596
imp 16533 16536
spec 10729 11144 10730
spec 16537 709 16538
= 11859 11144
spec 16527 1001 3008
= 1 1990
spec 15562 142 15563
subst 16542 11144 11859 16543 16360
mp 16540 16541 16544
intro 16545
mp 16529 16539 16546
imp 258 15471
all 16548
imp 10695 16549
spec 1890 709 3008
spec 16550 11144 16551
mp 16480 16552 3008
mp 16525 16547 16553
mp 16518 16523 16554
mp 10456 3008 16555
intro 16556
mp 16481 16516 16557
subst 16090 8 2421 16478 16558
mp 16020 3008 16559
intro 16560
s 18
= 16562 10920
= 16562 25
mp 16368 3008 3008
intro 16565
intro 16566
mp 16371 16468 16567
intro 16568
dne 16569
mp 10456 16570 3008
subst 616 17 208 16571 9632
= 16562 1
+ 5 208
+ 17 6
= 1 16575
= 16575 1
= 16575 25
refl 16574
law 16579
subst 16578 208 298 11843 16580
subst 16577 12937 13687 13732 16581
subst 16576 16574 13687 16582 16580
= 16562 208
refl 9
law 16585
subst 16584 8 13 13724 16586
subst 16573 15637 15705 15738 16587
subst 16573 15705 13687 15721 16588
subst 16573 13687 16574 16583 16589
subst 16564 208 17 16572 16590
subst 16563 5 127 16366 16591
= 400 16065
imp 16593 89
all 16594
imp 16595 89
+ 16070 394
= 17 16597
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
imp 16596 16602
imp 16603 89
imp 16604 89
imp 16062 16605
imp 16606 89
imp 16607 89
imp 981 16608
imp 16609 89
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16510 16616
imp 16508 16617
spec 15781 11144 15782
spec 16618 8 16619
mp 16054 16620 3008
imp 258 16191
all 16622
imp 16535 16623
spec 1890 11144 3008
spec 16624 709 16625
imp 16518 89
imp 15594 16627
imp 16628 89
imp 16525 16629
imp 16629 16525
imp 16631 89
imp 16630 16632
imp 10596 89
imp 15552 16634
imp 16635 89
imp 16535 16636
imp 16636 16535
imp 16638 89
imp 16637 16639
imp 16640 89
spec 15676 142 15677
spec 16641 709 16642
mp 16631 3008 3008
intro 16644
intro 16645
mp 16633 16643 16646
intro 16647
dne 16648
= 4730 1260
imp 16650 89
all 16651
imp 16652 89
mp 11047 3008 3008
intro 16654
intro 16655
mp 11049 3008 16656
intro 16657
dne 16658
spec 11046 1 16659
mp 1476 16660 3008
mp 260 16661 3008
subst 1476 1 1260 16662 3008
mp 16653 3008 16663
intro 16664
dne 16665
intro 16666
intro 16667
gen 16668
mp 15594 3008 16669
spec 16550 142 16551
mp 10456 16671 3008
mp 16518 16670 16672
intro 16673
mp 16629 16649 16674
mp 16525 16626 16675
mp 16480 16621 16676
subst 16090 9 2421 16592 16677
mp 16020 3008 16678
intro 16679
mp 10458 16561 16680
intro 16681
dne 16682
intro 16683
= 2474 3090
imp 16685 89
all 16686
imp 16687 89
+ 3095 2472
= 17 16689
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 16688 16694
imp 16695 89
imp 16696 89
imp 16484 16697
imp 16698 89
imp 16699 89
imp 981 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 15592 16708
imp 16172 16709
imp 15847 8799
imp 16711 89
imp 16712 89
imp 981 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16205 3132
all 16722
all 16723
= 2024 16210
imp 16725 89
all 16726
imp 16727 89
+ 16215 2022
= 17 16729
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 16728 16734
imp 16735 89
imp 16736 89
imp 16724 16737
imp 16738 89
imp 16739 89
imp 981 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
imp 16721 16748
imp 16235 16749
all 16750
spec 16751 5 3008
spec 16710 1 16752
mp 16158 16753 3008
mp 15974 16754 3008
mp 16054 16684 16755
mp 16020 3008 16756
intro 16757
gen 16758
mp 15976 15981 16759
intro 16760
dne 16761
mp 15963 3008 16762
intro 16763
gen 16764
mp 15923 15928 16765
intro 16766
dne 16767
intro 16768
intro 16769
gen 16770
gen 16771
intro 16772
intro 16773
intro 16774
gen 16775
gen 16776
gen 16777
mp 2125 15897 16778
intro 16779
= 330 812
imp 16781 89
all 16782
imp 16783 89
= 745 864
imp 16785 89
all 16786
imp 16787 89
imp 1666 1877
all 16789
imp 783 1877
all 16791
imp 16790 16792
imp 16788 16793
imp 1879 10588
imp 14495 16795
all 16796
spec 1885 17 3008
spec 16797 69 16798
spec 16794 1 16799
= 69 69
spec 16782 5 3008
mp 16801 16802 7518
intro 16803
mp 16784 16800 16804
mp 1944 16805 3008
mp 1881 3008 16806
= 70 812
imp 16808 89
all 16809
imp 16810 89
= 330 864
imp 16812 89
all 16813
imp 16814 89
imp 16790 1881
imp 16815 16816
imp 13149 89
imp 1879 16792
imp 16818 16819
all 16820
spec 1885 5 3008
spec 16821 69 16822
spec 16817 1 16823
= 4204 69
spec 16809 17 3008
subst 7190 69 4204 8503 7518
mp 16825 16826 16827
intro 16828
mp 16811 16824 16829
mp 1944 16830 3008
mp 1879 16807 16831
intro 16832
intro 16833
mp 1948 3008 16834
imp 1942 510
imp 510 1942
imp 16837 89
imp 16836 16838
imp 258 10454
all 16840
imp 1666 660
imp 660 1666
imp 16843 89
imp 16842 16844
imp 16845 89
imp 16841 16846
= 59 4868
imp 16848 89
all 16849
imp 16850 89
imp 16851 258
imp 258 16851
imp 16853 89
imp 16852 16854
imp 16855 89
imp 16520 16856
all 16857
spec 1937 127 3008
spec 16858 17 16859
spec 16847 1 16860
imp 510 10081
all 16862
imp 1881 1879
imp 1652 16864
spec 1885 1 3008
spec 1884 5 16866
spec 16865 127 16867
mp 258 16868 3008
imp 10588 16841
spec 1890 127 3008
spec 16870 5 16871
mp 2127 16872 3008
mp 16863 16869 16873
mp 10083 16861 16874
mp 16836 3008 3008
intro 16876
intro 16877
mp 16839 16875 16878
intro 16879
dne 16880
mp 1942 16881 3008
mp 510 13123 16882
mp 258 16883 3008
intro 16884
intro 16885
gen 16886
intro 16887
mp 1879 3008 3008
intro 16889
intro 16890
mp 1946 3008 16891
intro 16892
dne 16893
mp 1879 16888 16894
intro 16895
mp 1881 3008 3008
intro 16897
intro 16898
mp 1946 3008 16899
intro 16900
dne 16901
mp 1881 16896 16902
intro 16903
mp 1947 16904 3008
intro 16905
mp 1949 16835 16906
intro 16907
gen 16908
gen 16909
gen 16910
mp 1955 16780 16911
intro 16912
imp 1625 258
imp 258 1625
imp 16915 89
imp 16914 16916
= 59 2518
imp 16918 89
all 16919
imp 16920 89
imp 16921 510
imp 510 16921
imp 16923 89
imp 16922 16924
imp 16925 89
imp 10083 16926
imp 10087 660
imp 660 10087
imp 16929 89
imp 16928 16930
imp 16931 89
imp 1888 16932
all 16933
spec 1926 5 3008
spec 16934 17 16935
spec 16927 1 16936
mp 1929 16937 3008
mp 16914 3008 3008
intro 16939
intro 16940
mp 16917 16938 16941
intro 16942
dne 16943
subst 291 69 4204 8503 3008
mp 1625 16944 16945
intro 16946
mp 1930 3008 16947
= 70 163
imp 16949 89
all 16950
imp 16951 89
imp 1652 16952
spec 1076 1 3008
spec 1075 5 16954
spec 16953 17 16955
mp 258 16956 3008
subst 291 4204 69 16827 16957
intro 16958
mp 1931 16948 16959
intro 16960
intro 16961
gen 16962
gen 16963
gen 16964
mp 1938 16913 16965
intro 16966
* 17 51
spec 53 17 3008
= 59 163
imp 16970 89
all 16971
imp 16972 89
imp 510 1902
imp 258 16974
all 16975
imp 16976 89
imp 1898 16977
imp 16978 89
imp 16979 89
imp 97 16980
imp 16981 89
= 55 127
imp 16983 89
all 16984
imp 16985 89
imp 660 1902
imp 510 16987
all 16988
imp 16989 89
imp 16986 16990
imp 16991 89
imp 16992 89
imp 1898 16993
imp 16994 89
* 142 51
= 59 16996
imp 16997 89
all 16998
imp 16999 89
imp 1942 17000
imp 10087 17001
imp 16995 17002
= 55 142
imp 17004 89
all 17005
imp 17006 89
imp 783 1902
imp 660 17008
all 17009
imp 17010 89
imp 17007 17011
imp 17012 89
imp 17013 89
imp 16986 17014
imp 17015 89
= 59 16968
imp 17017 89
all 17018
imp 17019 89
imp 1620 17020
imp 1625 17021
imp 17016 17022
all 17023
imp 1005 660
imp 783 17025
all 17026
imp 17027 89
imp 1597 17028
imp 17029 89
imp 17030 89
imp 1601 17031
imp 17032 89
imp 1615 1625
imp 1620 17034
imp 17033 17035
all 17036
all 17037
spec 1632 1 3008
spec 1631 5 17039
spec 17038 51 17040
spec 17024 17 17041
spec 17003 1 17042
spec 1913 1 3008
spec 1912 5 17044
mp 1888 17045 3008
mp 16982 17043 17046
= 8852 70
spec 16971 17 3008
= 1 163
refl 70
law 17051
subst 17050 70 8852 14310 17052
mp 17048 17049 17053
intro 17054
mp 16973 17047 17055
mp 1918 17056 3008
subst 291 16968 17 16969 17057
intro 17058
mp 1919 3008 17059
= 70 743
imp 17061 89
all 17062
imp 17063 89
imp 1648 17064
spec 1075 17 16954
spec 17065 5 17066
mp 510 17067 3008
intro 17068
mp 1920 17060 17069
intro 17070
intro 17071
gen 17072
gen 17073
gen 17074
mp 1927 16967 17075
intro 17076
spec 97 5 3008
mp 1898 3008 17078
mp 97 3008 10017
spec 1893 1 3008
spec 1892 51 17081
mp 258 13124 3008
mp 259 17082 17083
intro 17084
intro 17085
gen 17086
mp 1905 17080 17087
intro 17088
mp 1908 17079 17089
intro 17090
intro 17091
gen 17092
gen 17093
mp 1914 17077 17094
intro 17095
spec 92 5 3008
subst 338 5 1 3008 17097
intro 17098
gen 17099
gen 17100
mp 1894 17096 17101
intro 17102
intro 17083
intro 17104
gen 17105
intro 17106
gen 17107
gen 17108
mp 1891 17103 17109
intro 17110
= 70 709
imp 17112 89
all 17113
imp 17114 89
imp 11487 291
imp 17115 17116
spec 342 1 3008
spec 341 127 17118
spec 17117 17 17119
mp 660 17120 3008
mp 770 17121 3008
mp 510 13123 17122
mp 258 17123 3008
intro 17124
intro 17125
gen 17126
intro 17127
intro 17128
gen 17129
gen 17130
gen 17131
mp 1886 17111 17132
intro 17133
= 15093 1839
imp 17135 89
all 17136
imp 17137 89
+ 1844 434
= 17 17139
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
imp 17138 17144
imp 17145 89
imp 17146 89
imp 1836 17147
imp 17148 89
imp 17149 89
imp 981 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
imp 2273 2259
imp 17159 89
imp 17160 89
imp 981 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 2370 119
imp 17169 17170
= 435 10428
imp 17172 89
all 17173
imp 17174 89
+ 10433 142
= 17 17176
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 17175 17181
imp 17182 89
imp 17183 89
imp 10425 17184
imp 17185 89
imp 17186 89
imp 981 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 10453 119
imp 17195 17196
all 17197
spec 9192 183 9193
spec 17198 1 17199
spec 17171 6 17200
mp 1864 17201 3008
imp 2273 10639
imp 17203 89
imp 17204 89
imp 981 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
imp 17210 89
all 17211
imp 17212 89
imp 10383 17213
imp 10757 17214
imp 1508 2952
all 17216
all 17217
imp 17218 1557
imp 17219 89
imp 17220 89
imp 981 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
imp 1695 17229
imp 7731 17230
all 17231
spec 1572 127 3008
spec 17232 17 17233
spec 17215 5 17234
mp 1822 17235 3008
mp 1782 17236 3008
mp 17158 17202 17237
intro 17238
mp 1866 3008 17239
spec 17171 5 17200
mp 1864 17241 3008
imp 10385 2370
imp 10757 17243
imp 17218 1528
imp 17245 89
imp 17246 89
imp 981 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 1697 17255
imp 7731 17256
all 17257
spec 1543 127 3008
spec 17258 17 17259
spec 17244 5 17260
mp 1822 17261 3008
mp 1784 17262 3008
mp 10370 17242 17263
intro 17264
mp 1867 17240 17265
intro 17266
intro 17267
intro 17268
gen 17269
gen 17270
gen 17271
gen 17272
mp 1876 17134 17273
intro 17274
imp 1864 119
imp 10370 17276
all 17277
all 17278
imp 1826 17279
all 17280
imp 10207 9670
imp 17282 89
imp 17283 89
imp 981 17284
imp 17285 89
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 10229 119
imp 17292 17293
all 17294
all 17295
ind 1826
imp 10256 206
spec 1731 17 3008
spec 17298 1 17299
mp 10229 17300 3008
subst 261 1 0 17301 9363
spec 17298 5 17299
mp 17292 17303 3008
subst 880 0 1 17302 17304
intro 17305
intro 17306
gen 17307
gen 17308
mp 17296 17297 17309
imp 10383 15342
imp 10385 880
imp 17312 89
imp 17311 17313
imp 17314 89
imp 17315 89
imp 10757 17316
imp 17317 89
imp 17318 89
all 17319
imp 10456 209
imp 10458 119
imp 17322 89
imp 17321 17323
imp 17324 89
imp 17325 89
imp 15974 17326
imp 17327 89
imp 17328 89
all 17329
imp 17330 89
imp 2370 17331
imp 10481 209
imp 10483 119
imp 17334 89
imp 17333 17335
imp 17336 89
imp 17337 89
imp 9188 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17255 17343
all 17344
spec 1797 127 3008
spec 17345 17 17346
spec 17332 5 17347
mp 10370 17348 3008
imp 16371 89
imp 17350 89
imp 15974 17351
imp 17352 89
imp 17353 89
all 17354
imp 15594 209
imp 15595 119
imp 17357 89
imp 17356 17358
imp 17359 89
imp 17360 89
imp 15592 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 10453 17366
imp 12527 209
imp 12529 119
imp 17369 89
imp 17368 17370
imp 17371 89
imp 17372 89
imp 8838 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
imp 12819 17378
all 17379
spec 1797 142 3008
spec 17380 127 17381
spec 17367 5 17382
mp 17169 17383 3008
= 127 17
= 142 1
mp 16371 3008 16471
intro 17387
dne 17388
mp 10458 17389 3008
subst 616 17 1 17390 9632
imp 15581 9503
imp 17392 89
imp 17393 89
imp 981 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 15592 880
imp 17402 17403
imp 16721 119
imp 16411 17405
all 17406
spec 17407 5 3008
spec 17404 1 17408
mp 10418 17409 3008
mp 15974 17410 3008
subst 880 1 17 17391 17411
imp 10456 16100
imp 10458 879
imp 17414 89
imp 17413 17415
mp 17414 3008 3008
intro 17417
intro 17418
mp 17416 3008 17419
intro 17420
dne 17421
mp 10458 17422 3008
subst 17386 5 17 17412 17423
mp 17385 3008 17424
intro 17425
mp 16371 3008 16567
intro 17427
dne 17428
mp 10456 17429 3008
subst 616 17 208 17430 9632
= 183 208
subst 17432 5 1 17411 10910
subst 10947 208 17 17431 17433
mp 17413 3008 3008
intro 17435
intro 17436
mp 17416 3008 17437
intro 17438
dne 17439
mp 10456 17440 3008
subst 17386 6 17 17434 17441
mp 17385 3008 17442
intro 17443
mp 10458 17426 17444
intro 17445
dne 17446
intro 17447
mp 17350 3008 3008
intro 17449
intro 17450
mp 17352 3008 17451
intro 17452
dne 17453
mp 17350 17448 17454
intro 17455
mp 15974 3008 3008
intro 17457
intro 17458
mp 17352 3008 17459
intro 17460
dne 17461
mp 15974 17456 17462
intro 17463
mp 17353 17464 3008
mp 17385 3008 17465
intro 17466
gen 17467
mp 17355 17384 17468
intro 17469
dne 17470
intro 17471
mp 17315 3008 3008
intro 17473
intro 17474
mp 17317 3008 17475
intro 17476
dne 17477
mp 17315 17472 17478
intro 17479
mp 10757 3008 3008
intro 17481
intro 17482
mp 17317 3008 17483
intro 17484
dne 17485
mp 10757 17480 17486
intro 17487
mp 17318 17488 3008
mp 37 3008 17489
intro 17490
gen 17491
mp 17320 17349 17492
intro 17493
dne 17494
intro 17495
intro 17496
gen 17497
gen 17498
intro 17499
gen 17500
mp 17281 17310 17501
gen 17502
mp 1828 17275 17503
intro 17504
imp 17320 89
imp 10456 13434
imp 10458 9539
imp 17508 89
imp 17507 17509
imp 17510 89
imp 17511 89
imp 15974 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
* 840 17
s 17518
= 7 17519
imp 17520 89
all 17521
imp 17522 89
* 1 17519
+ 17524 5
= 127 17525
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
imp 17523 17530
imp 17531 89
imp 17532 89
all 17533
= 709 993
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
imp 991 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
all 17544
spec 1114 5 3008
spec 17545 1 17546
spec 1112 127 17547
= 142 208
imp 15594 17549
imp 15595 17386
imp 17551 89
imp 17550 17552
imp 17553 89
imp 17554 89
imp 15592 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
spec 17558 1 3008
= 142 974
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 972 17566
imp 17567 89
= 1001 993
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 991 17573
imp 17574 89
= 1001 1019
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
imp 1017 17580
imp 17581 89
imp 2182 17582
= 1001 1033
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
imp 1032 17588
imp 17589 89
imp 2184 17590
imp 17591 89
imp 17583 17592
imp 17593 89
imp 17575 17594
imp 2131 17595
all 17596
all 17597
= 184 2151
imp 17599 89
all 17600
imp 17601 89
+ 2156 17
= 142 17603
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 17602 17608
imp 17609 89
imp 17610 89
imp 17598 17611
imp 17612 89
imp 17613 89
imp 17568 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
spec 15972 17 3008
s 10924
= 298 17621
imp 17622 89
all 17623
imp 17624 89
* 1 17621
+ 17626 0
= 127 17627
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
imp 17625 17632
imp 17633 89
* 1011 142
s 17635
= 1010 17636
imp 17637 89
all 17638
imp 17639 89
* 1 17636
+ 17641 6
= 709 17642
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
imp 17640 17647
imp 17648 89
imp 1742 17649
= 7 17636
imp 17651 89
all 17652
imp 17653 89
+ 17641 5
= 709 17655
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
imp 17654 17660
imp 17661 89
imp 1744 17662
imp 17663 89
imp 17650 17664
imp 17665 89
imp 1462 17666
imp 1736 17667
all 17668
all 17669
imp 17670 17533
imp 17671 89
imp 17672 89
imp 17634 17673
imp 17674 89
spec 17617 5 3008
mp 17634 3008 3008
= 480 2235
imp 17678 89
all 17679
imp 17680 89
= 7 1142
imp 17682 89
all 17683
imp 17684 89
* 1 1142
+ 17686 5
= 1001 17687
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
imp 17685 17692
imp 17693 89
* 399 709
s 17695
= 1010 17696
imp 17697 89
all 17698
imp 17699 89
* 1 17696
+ 17701 6
= 1001 17702
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
imp 17700 17707
imp 17708 89
imp 16452 17709
= 7 17696
imp 17711 89
all 17712
imp 17713 89
+ 17701 5
= 1001 17715
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
imp 17714 17720
imp 17721 89
imp 16454 17722
imp 17723 89
imp 17710 17724
imp 17725 89
imp 17694 17726
imp 17681 17727
* 1011 1001
s 17729
= 1010 17730
imp 17731 89
all 17732
imp 17733 89
* 1 17730
+ 17735 6
= 1260 17736
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
imp 17734 17741
imp 17742 89
imp 2945 17743
= 7 17730
imp 17745 89
all 17746
imp 17747 89
+ 17735 5
= 1260 17749
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
imp 17748 17754
imp 17755 89
imp 2947 17756
imp 17757 89
imp 17744 17758
imp 17759 89
imp 1269 17760
imp 10422 17761
all 17762
spec 17763 5 3008
spec 17728 1 17764
+ 1260 1
= 17766 1829
imp 17767 89
all 17768
imp 17769 89
= 480 1405
imp 17771 89
all 17772
imp 17773 89
+ 1405 1
= 17775 5
imp 17776 89
all 17777
imp 17778 89
imp 17779 3035
imp 17774 17780
= 435 17
imp 17782 89
all 17783
imp 17784 89
= 435 5
imp 17786 89
all 17787
imp 17788 89
imp 123 17789
imp 17785 17790
all 17791
spec 140 6 3008
spec 17792 1001 17793
spec 17781 1504 17794
mp 1736 17795 3008
spec 117 1001 3008
mp 17770 17796 17797
mp 1833 17765 17798
mp 1462 17799 3008
intro 17800
intro 17801
gen 17802
gen 17803
mp 17670 3008 17804
mp 17532 17805 3008
intro 17806
mp 17672 17677 17807
intro 17808
mp 17675 17676 17809
intro 17810
mp 17619 17620 17811
intro 17812
mp 15974 3008 17813
* 1837 17
s 17815
= 1010 17816
imp 17817 89
all 17818
imp 17819 89
* 1 17816
+ 17821 6
= 127 17822
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 17820 17827
imp 17828 89
= 435 17816
imp 17830 89
all 17831
imp 17832 89
+ 17821 142
= 127 17834
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
imp 17833 17839
imp 17840 89
* 2243 127
s 17842
= 2859 17843
imp 17844 89
all 17845
imp 17846 89
* 1 17843
+ 17848 709
= 142 17849
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
imp 17847 17854
imp 17855 89
= 7 17843
imp 17857 89
all 17858
imp 17859 89
+ 17848 5
= 142 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17860 17866
imp 17867 89
imp 17868 17386
imp 17856 17869
* 10426 142
s 17871
= 184 17872
imp 17873 89
all 17874
imp 17875 89
* 1 17872
+ 17877 17
= 709 17878
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
imp 17876 17883
imp 17884 89
= 7 17872
imp 17886 89
all 17887
imp 17888 89
+ 17877 5
= 709 17890
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
imp 17889 17895
imp 17896 89
imp 17897 119
imp 17885 17898
all 17899
= 184 1142
imp 17901 89
all 17902
imp 17903 89
+ 17686 17
= 1001 17905
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 17904 17910
imp 17911 89
imp 17694 119
imp 17912 17913
all 17914
all 17915
= 1260 1212
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
imp 1210 17921
imp 17922 89
= 1260 1333
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
imp 1332 17928
imp 17929 89
imp 17930 119
imp 17923 17931
all 17932
all 17933
all 17934
spec 1346 17 3008
spec 17935 5 17936
spec 17916 434 17937
spec 17900 127 17938
spec 17870 208 17939
mp 17841 17940 3008
imp 10456 17829
= 7 17816
imp 17943 89
all 17944
imp 17945 89
+ 17821 5
= 127 17947
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
imp 17946 17952
imp 17953 89
imp 10458 17954
imp 17955 89
imp 17942 17956
= 2859 840
imp 17958 89
all 17959
imp 17960 89
= 2809 1504
imp 17962 89
all 17963
imp 17964 89
* 1504 127
s 17966
= 7 17967
imp 17968 89
all 17969
imp 17970 89
* 1 17967
+ 17972 5
= 142 17973
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
imp 17971 17978
imp 17979 89
= 1010 17843
imp 17981 89
all 17982
imp 17983 89
+ 17848 6
= 142 17985
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
imp 17984 17990
imp 17991 89
imp 15594 17992
imp 15595 17868
imp 17994 89
imp 17993 17995
imp 17996 89
imp 17980 17997
imp 17965 17998
imp 1833 17667
all 18000
spec 18001 142 3008
spec 17999 1 18002
spec 107 434 3008
mp 17961 18003 18004
mp 17532 18005 3008
mp 17942 3008 3008
intro 18007
intro 18008
mp 17957 18006 18009
intro 18010
dne 18011
mp 10456 18012 3008
mp 17829 17941 18013
intro 18014
mp 17507 3008 18015
spec 17870 1 17939
mp 17841 18017 3008
mp 17955 3008 3008
intro 18019
intro 18020
mp 17957 18006 18021
intro 18022
dne 18023
mp 10458 18024 3008
mp 17954 18018 18025
intro 18026
mp 17508 18016 18027
intro 18028
mp 17511 17814 18029
intro 18030
mp 17514 17561 18031
intro 18032
mp 17560 3008 18033
intro 18034
gen 18035
mp 17534 17548 18036
intro 18037
dne 18038
intro 18039
mp 1527 3008 3008
intro 18041
intro 18042
mp 1529 3008 18043
intro 18044
dne 18045
mp 1527 18040 18046
intro 18047
mp 1511 3008 3008
intro 18049
intro 18050
mp 1529 3008 18051
intro 18052
dne 18053
mp 1511 18048 18054
intro 18055
mp 1530 3008 3008
intro 18057
intro 18058
mp 1532 3008 18059
intro 18060
dne 18061
mp 1530 18056 18062
intro 18063
mp 981 3008 3008
intro 18065
intro 18066
mp 1532 3008 18067
intro 18068
dne 18069
mp 981 18064 18070
intro 18071
mp 1533 18072 3008
mp 17517 3008 18073
intro 18074
gen 18075
mp 1535 3008 18076
intro 18077
dne 18078
mp 17506 3008 18079
intro 18080
gen 18081
mp 1538 3008 18082
intro 18083
dne 18084
intro 18085
gen 18086
gen 18087
gen 18088
mp 1798 17505 18089
intro 18090
= 435 17621
imp 18092 89
all 18093
imp 18094 89
+ 17626 142
= 127 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
imp 18095 18101
imp 18102 89
= 7 17621
imp 18104 89
all 18105
imp 18106 89
+ 17626 5
= 127 18108
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
imp 18107 18113
imp 18114 89
imp 18115 9539
imp 18103 18116
s 10926
= 184 18118
imp 18119 89
all 18120
imp 18121 89
* 1 18118
+ 18123 17
= 142 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18122 18129
imp 18130 89
= 7 18118
imp 18132 89
all 18133
imp 18134 89
+ 18123 5
= 142 18136
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 18135 18141
imp 18142 89
imp 18143 119
imp 18131 18144
all 18145
= 1001 1212
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
imp 1210 18151
imp 18152 89
= 1001 1333
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
imp 1332 18158
imp 18159 89
imp 18160 119
imp 18153 18161
all 18162
all 18163
all 18164
spec 1346 5 3008
spec 18165 1 18166
spec 1344 0 18167
spec 18146 17 18168
spec 18117 0 18169
mp 1717 18170 3008
mp 981 18171 3008
intro 18172
mp 1717 3008 3008
intro 18174
intro 18175
mp 1719 3008 18176
intro 18177
dne 18178
mp 1717 18173 18179
intro 18180
mp 1705 3008 3008
intro 18182
intro 18183
mp 1719 3008 18184
intro 18185
dne 18186
mp 1705 18181 18187
intro 18188
mp 1720 3008 3008
intro 18190
intro 18191
mp 1722 3008 18192
intro 18193
dne 18194
mp 1720 18189 18195
intro 18196
mp 1722 3008 18067
intro 18198
dne 18199
mp 981 18197 18200
intro 18201
mp 1723 18202 3008
mp 615 3008 18203
intro 18204
gen 18205
mp 1725 3008 18206
intro 18207
dne 18208
mp 292 3008 18209
intro 18210
gen 18211
mp 1728 3008 18212
intro 18213
dne 18214
intro 18215
gen 18216
gen 18217
mp 1732 18091 18218
intro 18219
= 70 1662
imp 18221 89
all 18222
imp 18223 89
mp 1676 3008 3008
intro 18225
intro 18226
mp 1678 3008 18227
intro 18228
dne 18229
mp 1673 3008 3008
intro 18231
intro 18232
mp 1675 18230 18233
intro 18234
dne 18235
spec 1672 5 18236
= 330 710
imp 18238 89
all 18239
imp 18240 89
imp 1597 18241
= 745 69
imp 18243 89
all 18244
imp 18245 89
imp 16818 18246
all 18247
spec 1076 5 3008
spec 18248 127 18249
spec 18242 142 18250
mp 1648 3008 3008
intro 18252
intro 18253
mp 1660 3008 18254
intro 18255
dne 18256
mp 1648 18251 18257
subst 338 2518 864 10608 18258
mp 18224 18237 18259
mp 1658 3008 3008
intro 18261
intro 18262
mp 1660 3008 18263
intro 18264
dne 18265
mp 1652 3008 3008
intro 18267
intro 18268
mp 1657 18266 18269
intro 18270
dne 18271
mp 1652 18260 18272
= 5 7374
* 1001 127
= 330 18275
mp 10985 3008 3008
intro 18277
intro 18278
mp 10987 3008 18279
intro 18280
dne 18281
spec 10984 1 18282
= 4299 5348
imp 18284 89
all 18285
imp 18286 89
imp 917 89
* 161 1
= 18289 743
imp 18290 89
all 18291
imp 18292 89
imp 18293 291
imp 18288 18294
= 142 0
imp 18296 89
* 7374 1
= 18298 710
imp 18299 89
all 18300
imp 18301 89
imp 18302 291
imp 18297 18303
all 18304
spec 1588 17 3008
spec 18305 1 18306
spec 18295 709 18307
mp 1579 18308 3008
= 18289 5
imp 18310 89
all 18311
imp 18312 89
spec 4342 17 4343
* 1260 142
= 59 18315
imp 18316 89
all 18317
imp 18318 89
subst 17050 70 5 3008 17052
= 70 11144
imp 18321 89
all 18322
imp 18323 89
= 70 1667
imp 18325 89
all 18326
imp 18327 89
= 745 1001
imp 18329 89
all 18330
imp 18331 89
= 745 709
imp 18333 89
all 18334
imp 18335 89
imp 1005 783
imp 1693 18337
all 18338
imp 18339 89
imp 18336 18340
imp 18341 89
imp 18342 89
imp 18332 18343
imp 18344 89
= 59 1990
imp 18346 89
all 18347
imp 18348 89
imp 18349 18319
imp 10536 18350
imp 18345 18351
* 17 1260
= 59 18353
imp 18354 89
all 18355
imp 18356 89
= 59 3582
imp 18358 89
all 18359
imp 18360 89
imp 18361 1615
imp 18357 18362
imp 2801 18363
all 18364
= 330 1405
imp 18366 89
all 18367
imp 18368 89
= 330 1260
imp 18370 89
all 18371
imp 18372 89
imp 1476 660
imp 1740 18374
all 18375
imp 18376 89
imp 18373 18377
imp 18378 89
imp 18379 89
imp 18369 18380
imp 18381 89
* 17 1405
= 59 18383
imp 18384 89
all 18385
imp 18386 89
imp 18357 1625
imp 18387 18388
imp 18382 18389
all 18390
all 18391
= 330 1438
imp 18393 89
all 18394
imp 18395 89
imp 2180 1602
all 18397
imp 18398 89
imp 1601 18399
imp 18400 89
imp 18401 89
imp 18396 18402
imp 18403 89
* 17 1438
= 59 18405
imp 18406 89
all 18407
imp 18408 89
imp 18409 1626
imp 18404 18410
all 18411
all 18412
all 18413
spec 1632 142 3008
spec 18414 127 18415
spec 18392 17 18416
spec 18365 709 18417
spec 18352 5 18418
mp 1610 18419 3008
imp 783 510
imp 10536 18421
all 18422
imp 18423 89
imp 1648 18424
imp 18425 89
imp 18426 89
imp 18328 18427
mp 18328 3008 3008
intro 18429
intro 18430
mp 18428 3008 18431
intro 18432
dne 18433
mp 18328 18420 18434
= 1 11144
spec 4342 127 4343
refl 10990
law 18438
subst 18436 10990 2521 18437 18439
spec 18242 709 18250
mp 18426 3008 3008
intro 18442
intro 18443
mp 18428 3008 18444
intro 18445
dne 18446
mp 18425 18447 18254
intro 18448
dne 18449
mp 1648 18441 18450
subst 338 2521 10990 18440 18451
mp 18324 18435 18452
subst 18319 5 70 18320 18453
subst 18313 7374 1611 18314 18454
mp 18287 18309 18455
mp 1005 18283 18456
= 330 127
subst 18458 51 1 9364 16969
subst 880 70 17 18459 18320
mp 918 3008 18460
intro 18461
mp 260 18457 18462
subst 261 1 709 18463 9363
= 1 18275
refl 7374
law 18466
subst 18465 7374 1611 18314 18467
subst 18276 709 1 18464 18468
subst 880 70 7374 18469 18320
mp 18274 3008 18470
intro 18471
gen 18472
mp 290 18273 18473
intro 18474
dne 18475
intro 18476
subst 258 5 0 3008 18273
mp 285 10062 18478
subst 119 0 5 10041 18479
mp 261 3008 18480
intro 18481
mp 293 18477 18482
intro 18483
intro 18484
intro 18485
intro 18486
gen 18487
gen 18488
gen 18489
gen 18490
gen 18491
mp 1689 18220 18492
intro 18493
= 59 5348
imp 18495 89
all 18496
imp 18497 89
= 59 2521
imp 18499 89
all 18500
imp 18501 89
* 142 1260
= 59 18503
imp 18504 89
all 18505
imp 18506 89
= 59 11859
imp 18508 89
all 18509
imp 18510 89
imp 18511 258
imp 18507 18512
all 18513
imp 18514 89
imp 18502 18515
imp 18516 89
imp 18517 89
imp 18498 18518
imp 18519 89
imp 18520 89
all 18521
= 59 11574
imp 18523 89
all 18524
imp 18525 89
imp 18526 661
all 18527
imp 18528 89
imp 258 18529
imp 18530 89
imp 18531 89
imp 18507 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
spec 965 5759 3008
spec 18537 9003 18538
= 70 2518
imp 18540 89
all 18541
imp 18542 89
= 330 2521
imp 18544 89
all 18545
imp 18546 89
= 330 5348
imp 18548 89
all 18549
imp 18550 89
mp 18517 3008 3008
intro 18552
intro 18553
mp 18519 3008 18554
intro 18555
dne 18556
mp 18514 3008 3008
intro 18558
intro 18559
mp 18516 18557 18560
intro 18561
dne 18562
spec 18513 17 18563
= 1611 1611
spec 18549 709 3008
refl 1611
law 18567
mp 18565 18566 18568
intro 18569
mp 18551 18564 18570
= 1616 1616
spec 18545 142 3008
refl 1616
law 18574
mp 18572 18573 18575
intro 18576
mp 18547 18571 18577
= 330 4222
imp 18579 89
all 18580
imp 18581 89
= 70 4222
imp 18583 89
all 18584
imp 18585 89
= 745 5
imp 18587 89
all 18588
imp 18589 89
imp 338 18590
imp 770 18591
imp 291 11487
imp 14495 18593
all 18594
spec 342 17 3008
spec 18595 5 18596
spec 18592 2518 18597
= 330 11859
imp 18599 89
all 18600
imp 18601 89
= 330 18503
imp 18603 89
all 18604
imp 18605 89
= 59 2510
imp 18607 89
all 18608
imp 18609 89
imp 18610 510
imp 18526 18611
= 70 11859
imp 18613 89
all 18614
imp 18615 89
all 18612
imp 18617 89
imp 18616 18618
= 70 18503
imp 18620 89
all 18621
imp 18622 89
imp 18619 89
imp 18624 89
imp 18623 18625
mp 18624 3008 3008
intro 18627
intro 18628
mp 18626 3008 18629
intro 18630
dne 18631
mp 18617 3008 3008
intro 18633
intro 18634
mp 18619 18632 18635
intro 18636
dne 18637
spec 18612 17 18638
mp 18606 18639 3008
mp 18602 18640 3008
mp 334 18598 18641
= 59 4225
imp 18643 89
all 18644
imp 18645 89
imp 291 18302
* 4868 1
= 18648 4259
imp 18649 89
all 18650
imp 18651 89
imp 291 18652
all 18653
spec 1592 127 3008
spec 18654 1 18655
spec 18647 142 18656
mp 2798 3008 3008
intro 18658
intro 18659
mp 2800 3008 18660
intro 18661
dne 18662
mp 2795 3008 3008
intro 18664
intro 18665
mp 2797 18663 18666
intro 18667
dne 18668
spec 2794 1 18669
= 6497 18503
imp 18671 89
all 18672
imp 18673 89
= 709 0
imp 18675 89
imp 18652 291
imp 18676 18677
all 18678
spec 1588 127 3008
spec 18679 1 18680
spec 18304 1001 18681
mp 18288 18682 3008
refl 330
law 18684
subst 1680 330 5 3008 18685
mp 18623 3008 3008
intro 18687
intro 18688
mp 18626 3008 18689
intro 18690
dne 18691
subst 18526 5 330 18686 18692
mp 18674 18683 18693
mp 1693 18670 18694
= 6497 11859
imp 18696 89
all 18697
imp 18698 89
spec 18304 709 18681
mp 18288 18700 3008
mp 18616 3008 3008
intro 18702
intro 18703
mp 18619 18632 18704
intro 18705
dne 18706
subst 18610 5 330 18686 18707
mp 18699 18701 18708
mp 1005 18695 18709
mp 783 18657 18710
subst 18646 330 5 3008 18711
mp 18586 18642 18712
mp 18582 3008 18713
intro 18714
gen 18715
mp 337 18578 18716
intro 18717
dne 18718
mp 18543 3008 18719
intro 18720
gen 18721
mp 18522 18539 18722
intro 18723
dne 18724
mp 1625 3008 18725
intro 18726
= 1 1621
= 5324 0
spec 49 17 3008
subst 18729 0 5 10041 18730
refl 4204
law 18732
subst 18728 4204 0 18731 18733
spec 102 1 3008
subst 291 0 4204 18734 18735
mp 1625 3008 18736
intro 18737
mp 293 18727 18738
intro 18739
dne 18740
intro 18741
intro 18742
intro 18743
gen 18744
gen 18745
gen 18746
gen 18747
gen 18748
mp 1633 18494 18749
intro 18750
= 6558 161
imp 18752 89
all 18753
imp 18754 89
spec 18753 1 3008
* 864 5
= 18757 1
* 142 163
= 18759 745
refl 8530
law 18761
subst 18760 70 5 3008 18762
= 1 18759
= 18759 1
subst 18760 70 8852 14310 18762
subst 18765 9023 9006 9029 18766
subst 18764 8530 9006 18767 18762
* 2518 5
= 18769 1
* 17 5324
* 127 5759
= 18772 1
* 8852 127
* 9003 1
* 5 330
= 18775 18776
spec 85 17 4332
spec 18777 127 18778
* 70 127
* 163 142
= 18781 6506
refl 18780
law 18783
subst 18782 70 8852 14310 18784
= 1 18781
spec 6500 1 6501
spec 4301 127 18787
subst 18786 18780 18771 18788 18784
subst 18773 18780 18774 18785 18789
subst 18773 18774 9006 18779 18790
* 127 743
= 18792 330
refl 8519
law 18794
subst 18793 330 5324 9018 18795
spec 6548 1 6549
subst 18770 8519 18771 18796 18797
subst 18770 18771 9006 18791 18798
= 18757 64
refl 1580
law 18801
subst 18800 812 1621 6530 18802
subst 18758 8518 9006 18799 18803
subst 18758 9006 8530 18768 18804
subst 18758 8530 163 18763 18805
mp 1581 18756 18806
intro 18807
mp 18755 3008 18808
intro 18809
gen 18810
mp 290 3008 18811
intro 18812
dne 18813
intro 18814
gen 18815
gen 18816
gen 18817
mp 1593 18751 18818
intro 18819
spec 332 1 3008
imp 17549 89
all 18822
spec 213 127 3008
mp 18288 18824 3008
= 163 17
* 163 208
= 18827 235
* 161 208
* 127 208
= 18829 18830
= 161 127
imp 18831 18832
* 10990 208
= 18834 236
= 10990 5
imp 18835 18836
all 18837
spec 244 163 3008
spec 18838 17 18839
spec 18833 1 18840
= 18289 330
* 161 709
= 18843 1
* 1662 17
= 18845 1
spec 7062 17 7063
subst 18846 161 1616 18847 3008
* 5 2518
= 1 18845
* 4222 17
= 18851 1
* 142 1611
= 18853 1
* 9003 142
* 1616 1
* 17 745
= 18856 18857
spec 4302 127 4303
spec 18858 142 18859
= 18843 6606
refl 18781
law 18862
subst 18861 163 9003 14719 18863
= 1 18843
* 142 70
= 18289 18866
spec 6564 5 6565
spec 18867 142 18868
subst 18865 18781 18772 18869 18863
subst 18854 18781 18855 18864 18870
subst 18854 18855 18849 18860 18871
* 142 7374
= 18873 745
spec 7062 5 7063
refl 18792
law 18876
subst 18874 743 5759 18875 18877
spec 7098 5 7099
subst 18852 18792 18772 18878 18879
subst 18852 18772 18849 18872 18880
= 18845 8852
refl 18757
law 18883
subst 18882 864 2518 7064 18884
subst 18846 18769 18849 18881 18885
subst 18850 18757 18849 18886 18884
subst 18844 18855 18849 18860 18864
subst 18844 18849 18757 18887 18888
subst 18844 18757 1616 18848 18889
subst 18842 142 208 3008 18890
mp 18828 18841 18891
mp 18826 3008 18892
intro 18893
gen 18894
mp 18823 18825 18895
intro 18896
dne 18897
mp 288 18821 18898
intro 18899
mp 334 3008 18900
intro 18901
gen 18902
mp 1583 3008 18903
intro 18904
dne 18905
intro 18906
intro 18907
gen 18908
gen 18909
gen 18910
mp 1589 18820 18911
intro 18912
imp 1539 89
all 18914
imp 18915 89
imp 1576 18916
all 18917
imp 1729 89
all 18919
imp 18920 89
ind 1576
spec 18919 0 3008
spec 1060 1 3008
mp 1060 18923 18924
intro 18925
mp 18921 18922 18926
imp 1864 89
all 18928
imp 18929 89
spec 18928 1 3008
imp 1784 1864
imp 1779 18932
imp 1508 2189
all 18934
all 18935
imp 18936 1528
imp 18937 89
imp 18938 89
imp 981 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 1028 18947
imp 10302 18948
all 18949
spec 1543 17 3008
spec 18950 5 18951
spec 18933 1 18952
mp 1500 18953 3008
mp 1503 18954 3008
mp 1539 18931 18955
intro 18956
mp 18930 3008 18957
intro 18958
spec 18928 208 3008
= 400 1839
imp 18961 89
all 18962
imp 18963 89
+ 1844 394
= 17 18965
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 18964 18970
imp 18971 89
imp 18972 89
imp 1836 18973
imp 18974 89
imp 18975 89
imp 981 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 1782 18984
imp 1779 18985
imp 18936 1557
imp 18987 89
imp 18988 89
imp 981 18989
imp 18990 89
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
all 18995
imp 18996 89
imp 1008 18997
imp 10302 18998
all 18999
spec 1572 17 3008
spec 19000 5 19001
spec 18986 1 19002
mp 1500 19003 3008
mp 1502 19004 3008
mp 1568 18960 19005
intro 19006
mp 18930 3008 19007
intro 19008
mp 1503 18959 19009
intro 19010
dne 19011
mp 18930 3008 19012
intro 19013
gen 19014
mp 1575 3008 19015
intro 19016
dne 19017
intro 19018
gen 19019
mp 18918 18927 19020
gen 19021
mp 1578 18913 19022
intro 19023
+ 1837 1
= 19025 2245
imp 19026 89
all 19027
imp 19028 89
+ 2250 840
= 17 19030
imp 19031 89
all 19032
imp 19033 89
imp 19034 89
imp 19029 19035
imp 19036 89
imp 19037 89
imp 2273 19038
imp 19039 89
imp 19040 89
imp 981 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
= 7 1139
imp 19050 89
all 19051
imp 19052 89
* 1 1139
+ 19054 5
= 1001 19055
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
imp 19053 19060
imp 19061 89
imp 19062 1000
imp 2239 19063
all 19064
all 19065
imp 19066 89
imp 19037 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
all 19073
imp 1269 1000
imp 10422 19075
all 19076
all 19077
imp 19078 89
imp 10441 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
= 1438 1407
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
imp 1404 19092
imp 19093 89
imp 19094 1000
imp 1398 19095
all 19096
all 19097
imp 19098 89
imp 1394 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
all 19107
all 19108
spec 1430 5 3008
spec 19109 1 19110
spec 1428 394 19111
spec 19087 183 19112
+ 2243 1
= 19114 10428
imp 19115 89
all 19116
imp 19117 89
+ 10433 1504
= 17 19119
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
imp 19118 19124
imp 19125 89
imp 19126 89
imp 10425 19127
imp 19128 89
imp 19129 89
imp 981 19130
imp 19131 89
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
all 19136
imp 19137 89
+ 10426 1
= 19139 15312
imp 19140 89
all 19141
imp 19142 89
+ 15317 1829
= 17 19144
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
imp 19143 19149
imp 19150 89
imp 19151 89
imp 15309 19152
imp 19153 89
imp 19154 89
imp 981 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
all 19161
imp 19162 89
imp 15594 19037
= 2859 2245
imp 19165 89
all 19166
imp 19167 89
+ 2250 709
= 17 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19168 19174
imp 19175 89
imp 15595 19176
imp 19177 89
imp 19164 19178
imp 19179 89
= 127 974
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 972 19185
imp 19186 89
= 709 1019
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
imp 1017 19192
imp 19193 89
imp 2945 19194
= 709 1033
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
imp 1032 19200
imp 19201 89
imp 2947 19202
imp 19203 89
imp 19195 19204
imp 19205 89
imp 17541 19206
imp 10422 19207
all 19208
all 19209
= 127 19119
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
imp 19118 19215
imp 19216 89
imp 19217 89
imp 19210 19218
imp 19219 89
imp 19220 89
imp 19187 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
spec 19161 5 3008
spec 19224 1 3008
= 298 18118
imp 19229 89
all 19230
imp 19231 89
+ 18123 0
= 142 19233
imp 19234 89
all 19235
imp 19236 89
imp 19237 89
imp 19232 19238
imp 19239 89
= 298 1504
imp 19241 89
all 19242
imp 19243 89
= 298 1829
imp 19245 89
all 19246
imp 19247 89
* 51 142
s 19249
= 7 19250
imp 19251 89
all 19252
imp 19253 89
* 1 19250
+ 19255 5
= 709 19256
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 19254 19261
imp 19262 89
imp 19263 18115
imp 19248 19264
spec 19065 0 3008
spec 19265 0 19266
spec 577 709 3008
mp 19244 19267 19268
mp 19240 19269 3008
mp 981 3008 19270
= 5 1260
imp 19272 89
* 1011 709
s 19274
= 1010 19275
imp 19276 89
all 19277
imp 19278 89
* 1 19275
+ 19280 6
= 1001 19281
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
imp 19279 19286
imp 19287 89
= 15065 2235
imp 19289 89
all 19290
imp 19291 89
= 400 2908
imp 19293 89
all 19294
imp 19295 89
* 399 1001
s 19297
= 7 19298
imp 19299 89
all 19300
imp 19301 89
* 1 19298
+ 19303 5
= 1260 19304
imp 19305 89
all 19306
imp 19307 89
imp 19308 89
imp 19302 19309
imp 19310 89
* 399 142
s 19312
= 7 19313
imp 19314 89
all 19315
imp 19316 89
* 1 19313
+ 19318 5
= 709 19319
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
imp 19317 19324
imp 19325 89
imp 19311 19326
imp 19296 19327
imp 1414 19062
imp 15306 19329
all 19330
spec 19331 6 3008
spec 19328 208 19332
= 400 6
imp 19334 89
all 19335
imp 19336 89
imp 3035 19337
spec 190 6 3008
spec 19338 1260 19339
mp 2131 19340 3008
mp 19292 19333 19341
imp 2182 19288
= 7 19275
imp 19344 89
all 19345
imp 19346 89
+ 19280 5
= 1001 19348
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
imp 19347 19353
imp 19354 89
imp 2184 19355
imp 19356 89
imp 19343 19357
= 480 1438
imp 19359 89
all 19360
imp 19361 89
* 394 1001
s 19363
= 7 19364
imp 19365 89
all 19366
imp 19367 89
* 1 19364
+ 19369 5
= 1260 19370
imp 19371 89
all 19372
imp 19373 89
imp 19374 89
imp 19368 19375
imp 19376 89
imp 2943 1780
all 19378
= 1010 19298
imp 19380 89
all 19381
imp 19382 89
+ 19303 6
= 1260 19384
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
imp 19383 19389
imp 19390 89
imp 19379 19391
imp 19379 89
imp 19393 19311
imp 19394 89
imp 19392 19395
imp 19396 89
imp 19377 19397
imp 19362 19398
* 1011 1260
s 19400
= 1010 19401
imp 19402 89
all 19403
imp 19404 89
* 1 19401
+ 19406 6
= 1405 19407
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
imp 19405 19412
imp 19413 89
imp 2897 19414
= 7 19401
imp 19416 89
all 19417
imp 19418 89
+ 19406 5
= 1405 19420
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
imp 19419 19425
imp 19426 89
imp 2899 19427
imp 19428 89
imp 19415 19429
imp 19430 89
imp 1414 19431
imp 2939 19432
all 19433
spec 19434 5 3008
spec 19399 1 19435
mp 2131 19436 3008
all 19331
imp 15439 1448
all 19439
all 19440
= 480 2908
imp 19442 89
all 19443
imp 19444 89
imp 1340 19377
imp 19445 19446
imp 19441 19447
= 184 5426
imp 19449 89
all 19450
imp 19451 89
* 183 1438
s 19453
= 7 19454
imp 19455 89
all 19456
imp 19457 89
* 1 19454
+ 19459 5
= 1972 19460
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
imp 19458 19465
imp 19466 89
imp 19467 1414
imp 19452 19468
all 19469
all 19470
imp 19062 1414
imp 15306 19472
imp 19471 19473
all 19474
* 183 1972
s 19476
= 7 19477
imp 19478 89
all 19479
imp 19480 89
* 1 19477
+ 19482 5
= 2132 19483
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
imp 19481 19488
imp 19489 89
imp 19490 1447
imp 1253 19491
all 19492
all 19493
imp 1269 1447
imp 1455 19495
imp 19494 19496
all 19497
all 19498
* 183 2132
s 19500
= 7 19501
imp 19502 89
all 19503
imp 19504 89
* 1 19501
+ 19506 5
= 2841 19507
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
imp 19505 19512
imp 19513 89
= 1972 1262
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
imp 1259 19519
imp 19520 89
imp 19514 19521
imp 1253 19522
all 19523
all 19524
= 1405 1359
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 1357 19530
imp 19531 89
imp 19532 19467
imp 1455 19533
imp 19525 19534
all 19535
all 19536
all 19537
* 183 2841
s 19539
= 7 19540
imp 19541 89
all 19542
imp 19543 89
* 1 19540
+ 19545 5
= 3070 19546
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
imp 19544 19551
imp 19552 89
imp 19553 1269
imp 1253 19554
all 19555
all 19556
imp 1462 19490
imp 1455 19558
imp 19557 19559
all 19560
all 19561
all 19562
all 19563
= 3191 1440
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
imp 1437 19569
imp 19570 89
imp 19571 1269
imp 1253 19572
all 19573
all 19574
= 2841 1262
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
imp 1259 19580
imp 19581 89
imp 1462 19582
imp 1455 19583
imp 19575 19584
all 19585
all 19586
all 19587
all 19588
all 19589
spec 1471 709 3008
spec 19590 142 19591
spec 19564 127 19592
spec 19538 17 19593
spec 19499 1829 19594
spec 19475 5 19595
spec 19448 1 19596
mp 19438 19597 3008
mp 2239 19598 3008
mp 1000 19599 3008
mp 19062 19437 19600
mp 19343 3008 3008
intro 19602
intro 19603
mp 19358 19601 19604
intro 19605
dne 19606
mp 2182 19607 3008
mp 19288 19342 19608
intro 19609
mp 2183 3008 19610
spec 19328 1 19332
mp 19292 19612 19341
mp 19356 3008 3008
intro 19614
intro 19615
mp 19358 19601 19616
intro 19617
dne 19618
mp 2184 19619 3008
mp 19355 19613 19620
intro 19621
mp 2185 19611 19622
intro 19623
intro 19624
= 25 1405
imp 19626 89
all 19627
imp 19628 89
imp 881 3035
imp 136 19630
spec 225 5 3008
spec 19631 1260 19632
spec 9761 1260 9762
mp 2239 19634 3008
mp 19629 19633 19635
mp 19273 19636 3008
mp 2131 19625 19637
mp 2188 3008 19638
intro 19639
imp 2943 1877
all 19641
* 1009 142
s 19643
= 15065 19644
imp 19645 89
all 19646
imp 19647 89
* 1 19644
+ 19649 183
= 709 19650
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
imp 19648 19655
imp 19656 89
imp 19642 19657
imp 19642 89
= 184 19644
imp 19660 89
all 19661
imp 19662 89
+ 19649 17
= 709 19664
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
imp 19663 19669
imp 19670 89
imp 19659 19671
imp 19672 89
imp 19658 19673
imp 19674 89
subst 515 5 1260 3008 9395
imp 2180 259
imp 2943 19677
all 19678
* 15443 142
s 19680
= 1010 19681
imp 19682 89
all 19683
imp 19684 89
* 1 19681
+ 19686 6
= 709 19687
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
imp 19685 19692
imp 19693 89
imp 19679 19694
imp 19679 89
= 7 19681
imp 19697 89
all 19698
imp 19699 89
+ 19686 5
= 709 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 19700 19706
imp 19707 89
imp 19696 19708
imp 19709 89
imp 19695 19710
imp 19711 89
* 2235 127
s 19713
= 7 19714
imp 19715 89
all 19716
imp 19717 89
* 1 19714
+ 19719 5
= 142 19720
imp 19721 89
all 19722
imp 19723 89
imp 19724 89
imp 19718 19725
imp 19726 89
= 4552 19714
imp 19728 89
all 19729
imp 19730 89
+ 19719 1260
= 142 19732
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 19731 19737
imp 19738 89
* 2908 142
s 19740
= 4445 19741
imp 19742 89
all 19743
imp 19744 89
* 1 19741
+ 19746 1405
= 709 19747
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 19745 19752
imp 19753 89
= 7 19741
imp 19755 89
all 19756
imp 19757 89
+ 19746 5
= 709 19759
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 19758 19764
imp 19765 89
imp 19766 3738
imp 19754 19767
* 3136 709
s 19769
= 184 19770
imp 19771 89
all 19772
imp 19773 89
* 1 19770
+ 19775 17
= 1001 19776
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
imp 19774 19781
imp 19782 89
= 7 19770
imp 19784 89
all 19785
imp 19786 89
+ 19775 5
= 1001 19788
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
imp 19787 19793
imp 19794 89
imp 19795 119
imp 19783 19796
all 19797
= 184 19364
imp 19799 89
all 19800
imp 19801 89
+ 19369 17
= 1260 19803
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 19802 19808
imp 19809 89
imp 19377 119
imp 19810 19811
all 19812
all 19813
= 1405 1212
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
imp 1210 19819
imp 19820 89
= 1405 1333
imp 19822 89
all 19823
imp 19824 89
imp 19825 89
imp 1332 19826
imp 19827 89
imp 19828 119
imp 19821 19829
all 19830
all 19831
all 19832
spec 1346 127 3008
spec 19833 17 19834
spec 19814 1260 19835
spec 19798 1001 19836
spec 19768 1 19837
* 2235 709
s 19839
= 4552 19840
imp 19841 89
all 19842
imp 19843 89
* 1 19840
+ 19845 1260
= 1001 19846
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
imp 19844 19851
imp 19852 89
= 4445 2235
imp 19854 89
all 19855
imp 19856 89
= 3638 2908
imp 19858 89
all 19859
imp 19860 89
* 2908 1001
s 19862
= 7 19863
imp 19864 89
all 19865
imp 19866 89
* 1 19863
+ 19868 5
= 1260 19869
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
imp 19867 19874
imp 19875 89
imp 19876 19766
imp 19861 19877
spec 19331 1260 3008
spec 19878 1001 19879
spec 107 1829 3008
mp 19857 19880 19881
mp 19853 19882 3008
mp 19739 19838 19883
= 184 1175
imp 19885 89
all 19886
imp 19887 89
* 1 1175
+ 19889 17
= 709 19890
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
imp 19888 19895
imp 19896 89
subst 19897 5 1260 3008 3008
mp 19727 19884 19898
subst 19712 1001 1 19899 3008
subst 19675 1260 5 19676 19900
mp 2188 3008 19901
intro 19902
mp 19273 19640 19903
intro 19904
dne 19905
intro 19906
intro 19907
gen 19908
gen 19909
mp 2273 3008 19910
mp 19037 19911 3008
intro 19912
mp 19040 19271 19913
intro 19914
mp 19043 19228 19915
intro 19916
mp 19226 19227 19917
intro 19918
intro 19919
mp 19164 3008 9993
mp 15594 3008 3008
intro 19922
dne 19923
intro 19924
mp 19177 19921 19925
intro 19926
mp 19180 19920 19927
intro 19928
mp 19066 3008 3008
intro 19930
intro 19931
mp 19068 3008 19932
intro 19933
dne 19934
mp 19066 19929 19935
intro 19936
mp 19037 3008 3008
intro 19938
intro 19939
mp 19068 3008 19940
intro 19941
dne 19942
mp 19037 19937 19943
intro 19944
mp 19069 19945 3008
mp 19163 3008 19946
intro 19947
gen 19948
mp 19071 3008 19949
intro 19950
dne 19951
mp 19138 3008 19952
intro 19953
gen 19954
mp 19074 19113 19955
intro 19956
dne 19957
intro 19958
mp 1394 3008 3008
intro 19960
intro 19961
mp 1490 3008 19962
intro 19963
dne 19964
mp 1394 19959 19965
intro 19966
mp 1488 3008 3008
intro 19968
intro 19969
mp 1490 3008 19970
intro 19971
dne 19972
mp 1488 19967 19973
intro 19974
mp 1491 3008 3008
intro 19976
intro 19977
mp 1493 3008 19978
intro 19979
dne 19980
mp 1491 19975 19981
intro 19982
mp 1493 3008 18067
intro 19984
dne 19985
mp 981 19983 19986
intro 19987
mp 1494 19988 3008
mp 19049 3008 19989
intro 19990
gen 19991
mp 1496 3008 19992
intro 19993
dne 19994
mp 17158 3008 19995
intro 19996
gen 19997
mp 1499 3008 19998
intro 19999
dne 20000
intro 20001
intro 20002
gen 20003
gen 20004
gen 20005
mp 1573 19024 20006
intro 20007
imp 19176 89
imp 2273 20009
imp 20010 89
imp 20011 89
imp 981 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 19176 19067
imp 20021 89
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
all 20026
spec 19087 17 19112
= 2809 10428
imp 20029 89
all 20030
imp 20031 89
+ 10433 1001
= 17 20033
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
imp 20032 20038
imp 20039 89
imp 20040 89
imp 10425 20041
imp 20042 89
imp 20043 89
imp 981 20044
imp 20045 89
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
= 4552 15312
imp 20053 89
all 20054
imp 20055 89
+ 15317 1260
= 17 20057
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
imp 20056 20062
imp 20063 89
imp 20064 89
imp 15309 20065
imp 20066 89
imp 20067 89
imp 981 20068
imp 20069 89
imp 20070 89
all 20071
imp 20072 89
imp 20073 89
all 20074
imp 20075 89
= 127 20033
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
imp 20032 20081
imp 20082 89
imp 20083 89
imp 19210 20084
imp 20085 89
imp 20086 89
imp 19187 20087
imp 20088 89
imp 20089 89
all 20090
imp 20091 89
spec 20074 5 3008
spec 20090 1 3008
mp 19176 19911 3008
intro 20095
mp 20011 19271 20096
intro 20097
mp 20014 20094 20098
intro 20099
mp 20092 20093 20100
intro 20101
intro 20102
mp 19164 3008 19925
mp 19177 20104 9993
intro 20105
mp 19180 20103 20106
intro 20107
mp 20021 3008 19932
intro 20109
dne 20110
mp 19066 20108 20111
intro 20112
mp 19176 3008 3008
intro 20114
intro 20115
mp 20021 3008 20116
intro 20117
dne 20118
mp 19176 20113 20119
intro 20120
mp 20022 20121 3008
mp 20076 3008 20122
intro 20123
gen 20124
mp 20024 3008 20125
intro 20126
dne 20127
mp 20052 3008 20128
intro 20129
gen 20130
mp 20027 20028 20131
intro 20132
dne 20133
intro 20134
mp 1394 20135 19965
intro 20136
mp 1488 20137 19973
intro 20138
mp 1491 20139 19981
intro 20140
mp 981 20141 19986
intro 20142
mp 1494 20143 3008
mp 20020 3008 20144
intro 20145
gen 20146
mp 1496 3008 20147
intro 20148
dne 20149
mp 10370 3008 20150
intro 20151
gen 20152
mp 1499 3008 20153
intro 20154
dne 20155
intro 20156
intro 20157
gen 20158
gen 20159
gen 20160
mp 1544 20008 20161
intro 20162
* 394 1260
s 20164
= 7 20165
imp 20166 89
all 20167
imp 20168 89
* 1 20165
+ 20170 5
= 1405 20171
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
imp 20169 20176
imp 20177 89
imp 20178 89
all 20179
imp 1447 89
all 20181
imp 20182 89
= 1972 993
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
imp 991 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
all 20193
spec 1114 1001 3008
spec 20194 709 20195
spec 20183 5 20196
= 184 20165
imp 20198 89
all 20199
imp 20200 89
+ 20170 17
= 1405 20202
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
imp 20201 20207
imp 20208 89
* 434 1405
s 20210
= 7 20211
imp 20212 89
all 20213
imp 20214 89
* 1 20211
+ 20216 5
= 1438 20217
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
imp 20215 20222
imp 20223 89
* 434 1001
s 20225
= 184 20226
imp 20227 89
all 20228
imp 20229 89
* 1 20226
+ 20231 17
= 1260 20232
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
imp 20230 20237
imp 20238 89
= 7 20226
imp 20240 89
all 20241
imp 20242 89
+ 20231 5
= 1260 20244
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
imp 20243 20249
imp 20250 89
imp 20251 119
imp 20239 20252
s 11650
= 184 20254
imp 20255 89
all 20256
imp 20257 89
* 1 20254
+ 20259 17
= 1405 20260
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
imp 20258 20265
imp 20266 89
= 7 20254
imp 20268 89
all 20269
imp 20270 89
+ 20259 5
= 1405 20272
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
imp 20271 20277
imp 20278 89
imp 20279 119
imp 20267 20280
all 20281
* 394 1405
s 20283
= 184 20284
imp 20285 89
all 20286
imp 20287 89
* 1 20284
+ 20289 17
= 1438 20290
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
imp 20288 20295
imp 20296 89
= 7 20284
imp 20298 89
all 20299
imp 20300 89
+ 20289 5
= 1438 20302
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
imp 20301 20307
imp 20308 89
imp 20309 119
imp 20297 20310
all 20311
all 20312
= 1972 1212
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
imp 1210 20318
imp 20319 89
= 1972 1333
imp 20321 89
all 20322
imp 20323 89
imp 20324 89
imp 1332 20325
imp 20326 89
imp 20327 119
imp 20320 20328
all 20329
all 20330
all 20331
spec 1346 709 3008
spec 20332 142 20333
spec 20313 17 20334
spec 20282 1 20335
spec 20253 5 20336
= 480 142
imp 20338 89
all 20339
imp 20340 89
= 435 709
imp 20342 89
all 20343
imp 20344 89
imp 20224 20251
imp 20345 20346
imp 1398 19468
all 20348
spec 20349 17 3008
spec 20347 1 20350
mp 20341 20351 3008
mp 20178 20352 3008
mp 17694 20337 20353
mp 17912 20354 3008
subst 20224 1 5 20355 3008
mp 20209 3008 20356
intro 20357
gen 20358
mp 20180 20197 20359
intro 20360
dne 20361
intro 20362
intro 20363
intro 20364
gen 20365
gen 20366
gen 20367
gen 20368
gen 20369
gen 20370
gen 20371
mp 1472 20163 20372
intro 20373
imp 1134 258
imp 302 20375
all 20376
+ 709 17
+ 20378 1
= 20379 5
imp 20380 89
all 20381
imp 20382 89
imp 20383 89
imp 20377 20384
imp 20385 89
imp 20386 89
imp 302 20387
imp 20388 89
imp 20389 89
all 20390
+ 11983 1
= 20392 5
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
imp 1084 20397
imp 20398 89
imp 20399 89
imp 302 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
spec 1094 128 3008
spec 20405 5 20406
imp 1447 1000
imp 1736 20408
all 20409
all 20410
imp 20411 89
imp 1810 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
all 20418
imp 20419 89
imp 1414 1366
imp 1398 20421
all 20422
all 20423
imp 20424 89
all 20425
= 12595 5
imp 20427 89
all 20428
imp 20429 89
= 8 709
imp 20431 89
all 20432
imp 20433 89
imp 20434 258
imp 302 20435
all 20436
imp 1447 1366
imp 1736 20438
all 20439
all 20440
imp 20441 89
all 20442
imp 20443 89
imp 15086 20444
imp 20437 20445
imp 302 20446
= 17766 5
imp 20448 89
all 20449
imp 20450 89
imp 19467 1366
imp 1253 20452
all 20453
all 20454
imp 20455 89
all 20456
imp 20457 89
imp 20451 20458
imp 1084 20459
imp 302 20460
all 20461
= 2132 1262
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
imp 1259 20467
imp 20468 89
imp 20469 1366
imp 1253 20470
all 20471
all 20472
imp 20473 89
all 20474
imp 20475 89
imp 17779 20476
imp 1084 20477
imp 302 20478
all 20479
all 20480
spec 1379 142 3008
spec 20481 127 20482
spec 20462 17 20483
spec 20447 1 20484
mp 302 20485 3008
mp 20377 20486 3008
= 12595 20378
imp 20488 89
all 20489
imp 20490 89
= 12607 11983
imp 20492 89
all 20493
imp 20494 89
imp 20396 15086
imp 20495 20496
= 17766 17
imp 20498 89
all 20499
imp 20500 89
imp 123 20451
imp 20501 20502
all 20503
spec 140 142 3008
spec 20504 12666 20505
spec 20497 1 20506
= 12666 12666
spec 20489 5 3008
refl 12666
law 20510
mp 20508 20509 20511
intro 20512
mp 20491 20507 20513
mp 20383 20514 3008
mp 20430 20487 20515
imp 19467 1000
imp 2131 20517
all 20518
all 20519
imp 20520 89
imp 7283 20521
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
all 20527
imp 20528 89
* 840 127
s 20530
= 435 20531
imp 20532 89
all 20533
imp 20534 89
* 1 20531
+ 20536 142
= 5 20537
imp 20538 89
all 20539
imp 20540 89
imp 20541 89
imp 20535 20542
imp 20543 89
= 142 19055
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
imp 19053 20549
imp 20550 89
= 127 19055
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 19053 20556
imp 20557 89
imp 20551 20558
imp 1736 20559
all 20560
all 20561
imp 20562 89
imp 20544 20563
imp 20564 89
imp 20565 89
all 20566
imp 20434 510
imp 302 20568
all 20569
= 8 1001
imp 20571 89
all 20572
imp 20573 89
imp 20574 660
imp 302 20575
all 20576
* 1504 142
s 20578
= 184 20579
imp 20580 89
all 20581
imp 20582 89
* 1 20579
+ 20584 17
= 5 20585
imp 20586 89
all 20587
imp 20588 89
imp 20589 89
imp 20583 20590
imp 20591 89
= 709 1262
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
imp 1259 20597
imp 20598 89
imp 20599 1276
imp 2131 20600
all 20601
all 20602
imp 20603 89
imp 20592 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 1081 20609
imp 20577 20610
imp 621 20611
imp 1081 783
imp 302 20613
all 20614
= 5 17905
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
imp 17904 20620
imp 20621 89
= 1001 1407
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
imp 1404 20627
imp 20628 89
= 127 1407
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
imp 1404 20634
imp 20635 89
imp 20629 20636
imp 1253 20637
all 20638
all 20639
imp 20640 89
imp 20622 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 1134 20646
imp 20615 20647
imp 923 20648
all 20649
spec 1292 1 3008
spec 1291 5 20651
spec 20650 127 20652
spec 20612 17 20653
mp 443 20654 3008
mp 20570 20655 3008
= 20392 17
imp 20657 89
all 20658
imp 20659 89
= 128 11983
imp 20661 89
all 20662
imp 20663 89
= 143 11986
imp 20665 89
all 20666
imp 20667 89
+ 11986 1
= 20669 5
imp 20670 89
all 20671
imp 20672 89
imp 20673 1351
imp 20668 20674
= 12595 17
imp 20676 89
all 20677
imp 20678 89
imp 123 20430
imp 20679 20680
all 20681
spec 140 17 3008
spec 20682 20378 20683
spec 20675 5 20684
+ 17 709
= 20686 20378
spec 20662 709 3008
spec 10921 709 10922
mp 20687 20688 20689
intro 20690
mp 20664 20685 20691
mp 20660 20692 3008
mp 132 20656 20693
imp 19490 1000
imp 2805 20695
all 20696
all 20697
imp 20698 89
imp 2824 20699
imp 20700 89
imp 20701 89
all 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
spec 20705 1 3008
imp 1447 20558
imp 1736 20709
all 20710
all 20711
imp 20712 89
imp 20544 20713
imp 20714 89
spec 20524 17 3008
mp 20544 3008 3008
= 709 19370
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
imp 19368 20722
imp 20723 89
= 142 19370
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
imp 19368 20729
imp 20730 89
imp 20724 20731
imp 17774 20732
= 709 1407
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
imp 1404 20738
imp 20739 89
imp 20629 20740
imp 2805 20741
all 20742
spec 20743 5 3008
spec 20733 1 20744
mp 1736 20745 3008
* 394 1438
s 20747
= 7 20748
imp 20749 89
all 20750
imp 20751 89
* 1 20748
+ 20753 5
= 1972 20754
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
imp 20752 20759
imp 20760 89
imp 20761 20724
imp 17774 20762
imp 19490 20629
imp 2805 20764
all 20765
spec 20766 5 3008
spec 20763 1 20767
mp 1736 20768 3008
mp 1447 20769 3008
mp 20551 20746 20770
intro 20771
intro 20772
gen 20773
gen 20774
mp 20712 20717 20775
intro 20776
mp 20715 20716 20777
intro 20778
mp 20526 20708 20779
intro 20780
intro 20781
mp 20562 3008 3008
intro 20783
intro 20784
mp 20564 3008 20785
intro 20786
dne 20787
mp 20562 20782 20788
intro 20789
intro 20717
intro 20791
mp 20564 3008 20792
intro 20793
dne 20794
mp 20544 20790 20795
intro 20796
mp 20565 20797 3008
mp 20707 3008 20798
intro 20799
gen 20800
mp 20567 20694 20801
intro 20802
dne 20803
mp 20529 3008 20804
intro 20805
gen 20806
mp 20426 20516 20807
intro 20808
dne 20809
intro 20810
mp 20383 3008 3008
intro 20812
intro 20813
mp 20385 3008 20814
intro 20815
dne 20816
mp 20383 20811 20817
intro 20818
mp 20377 3008 3008
intro 20820
intro 20821
mp 20385 3008 20822
intro 20823
dne 20824
mp 20377 20819 20825
intro 20826
mp 20386 3008 3008
intro 20828
intro 20829
mp 20388 3008 20830
intro 20831
dne 20832
mp 20386 20827 20833
intro 20834
mp 302 3008 3008
intro 20836
intro 20837
mp 20388 3008 20838
intro 20839
dne 20840
mp 302 20835 20841
intro 20842
mp 20389 20843 3008
mp 20420 3008 20844
intro 20845
gen 20846
mp 20391 20407 20847
intro 20848
dne 20849
gen 20850
gen 20851
gen 20852
gen 20853
mp 1431 20374 20854
intro 20855
imp 1414 20558
imp 927 20857
all 20858
all 20859
imp 20860 89
all 20861
imp 20862 89
imp 1081 20863
all 20864
= 25 17
imp 20866 89
all 20867
imp 20868 89
spec 20864 5 3008
spec 107 5 3008
mp 20869 20870 20871
intro 20872
= 184 434
imp 20874 89
all 20875
imp 20876 89
imp 20877 20857
all 20878
all 20879
imp 20880 89
all 20881
imp 20882 89
imp 600 20883
imp 20864 20884
all 20885
= 2 17
imp 20887 89
all 20888
imp 20889 89
imp 985 1367
all 20891
all 20892
imp 20893 89
all 20894
imp 20895 89
imp 20890 20896
ind 20864
= 0 993
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
imp 991 20903
imp 20904 89
imp 19062 20905
imp 985 20906
all 20907
all 20908
spec 20894 0 3008
= 184 17
imp 20911 89
all 20912
imp 20913 89
spec 196 5 3008
= 480 0
imp 20916 89
all 20917
imp 20918 89
imp 112 3035
imp 20919 20920
spec 17792 0 17793
spec 20921 5 20922
mp 985 20923 3008
spec 112 5 3008
mp 20890 20924 20925
mp 20914 20915 20926
intro 20927
dne 20928
intro 20929
intro 20930
gen 20931
gen 20932
mp 20909 20910 20933
intro 20934
intro 20935
mp 20897 20898 20936
mp 1081 3008 3008
= 184 840
imp 20939 89
all 20940
imp 20941 89
imp 1447 1276
imp 20942 20943
all 20944
all 20945
imp 20946 89
all 20947
imp 20948 89
imp 19377 89
all 20950
imp 1414 89
all 20952
imp 20953 89
= 1438 993
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 991 20959
imp 20960 89
imp 20961 89
all 20962
imp 20963 89
all 20964
spec 1114 709 3008
spec 20965 142 20966
spec 20954 5 20967
imp 19467 20636
imp 1508 20969
all 20970
all 20971
imp 20972 89
all 20973
imp 20974 89
= 184 11773
imp 20976 89
all 20977
imp 20978 89
* 1 11773
+ 20980 17
= 5 20981
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
imp 20979 20986
imp 20987 89
imp 20740 20636
imp 1398 20989
all 20990
all 20991
imp 20992 89
imp 20988 20993
imp 20994 89
imp 20995 89
all 20996
= 298 709
imp 20998 89
all 20999
imp 21000 89
imp 20434 1005
imp 302 21002
all 21003
* 840 1001
s 21005
= 184 21006
imp 21007 89
all 21008
imp 21009 89
* 1 21006
+ 21011 17
= 5 21012
imp 21013 89
all 21014
imp 21015 89
imp 21016 89
imp 21010 21017
imp 21018 89
= 1001 1440
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
imp 1437 21024
imp 21025 89
= 127 1440
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
imp 1437 21031
imp 21032 89
imp 21026 21033
imp 1736 21034
all 21035
all 21036
imp 21037 89
imp 21019 21038
imp 21039 89
imp 21040 89
all 21041
imp 21042 89
imp 20434 21043
imp 21004 21044
imp 21001 21045
= 298 1001
imp 21047 89
all 21048
imp 21049 89
imp 1081 1693
imp 302 21051
all 21052
= 5 20202
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 20201 21058
imp 21059 89
= 1260 19460
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
imp 19458 21065
imp 21066 89
= 127 19460
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
imp 19458 21072
imp 21073 89
imp 21067 21074
imp 1253 21075
all 21076
all 21077
imp 21078 89
imp 21060 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 20574 21084
imp 21053 21085
imp 21050 21086
all 21087
= 1405 1262
imp 21089 89
all 21090
imp 21091 89
imp 21092 89
imp 1259 21093
imp 21094 89
imp 21095 1276
imp 1253 21096
all 21097
all 21098
imp 21099 89
imp 1249 21100
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
imp 1081 21105
imp 1242 21106
imp 621 21107
all 21108
all 21109
spec 1292 5 3008
spec 21110 127 21111
spec 21088 17 21112
spec 21046 1 21113
mp 923 21114 3008
= 8 1260
imp 21116 89
all 21117
imp 21118 89
imp 21119 1005
imp 302 21120
spec 21121 1 3008
mp 302 21122 3008
= 143 1001
imp 21124 89
all 21125
imp 21126 89
= 25 709
imp 21128 89
all 21129
imp 21130 89
imp 20430 123
imp 21131 21132
spec 140 1 3008
spec 139 127 21134
spec 21133 709 21135
mp 1134 21136 3008
mp 21127 21137 3008
mp 20574 21123 21138
intro 21139
intro 21140
gen 21141
mp 1137 21115 21142
= 17766 142
imp 21144 89
all 21145
imp 21146 89
imp 17779 123
imp 19629 21148
spec 139 1001 21134
spec 21149 127 21150
* 434 1260
s 21152
= 7 21153
imp 21154 89
all 21155
imp 21156 89
* 1 21153
+ 21158 5
= 1405 21159
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
imp 21157 21164
imp 21165 89
= 8 1405
imp 21167 89
all 21168
imp 21169 89
imp 21166 21170
= 8 1438
imp 21172 89
all 21173
imp 21174 89
imp 1447 21175
all 21176
= 8 1972
imp 21178 89
all 21179
imp 21180 89
imp 20190 21181
all 21182
all 21183
spec 1297 1001 3008
spec 21184 709 21185
spec 21177 17 21186
spec 21171 1 21187
mp 19377 21188 3008
mp 21119 21151 21189
mp 21147 21190 3008
mp 1134 21143 21191
imp 19490 21033
imp 1833 21193
all 21194
all 21195
imp 21196 89
all 21197
imp 21198 89
spec 21197 1 3008
= 5 709
imp 21201 89
= 480 1260
imp 21203 89
all 21204
imp 21205 89
= 1001 20302
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
imp 20301 21211
imp 21212 89
= 142 20302
imp 21214 89
all 21215
imp 21216 89
imp 21217 89
imp 20301 21218
imp 21219 89
imp 21213 21220
imp 21206 21221
= 709 19460
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
imp 19458 21227
imp 21228 89
imp 21067 21229
imp 2131 21230
all 21231
spec 21232 5 3008
spec 21222 1 21233
mp 1398 21234 3008
* 394 1972
s 21236
= 7 21237
imp 21238 89
all 21239
imp 21240 89
* 1 21237
+ 21242 5
= 2132 21243
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
imp 21241 21248
imp 21249 89
imp 21250 21213
imp 21206 21251
imp 19514 21067
imp 2131 21253
all 21254
spec 21255 5 3008
spec 21252 1 21256
mp 1398 21257 3008
mp 19467 21258 3008
mp 20740 21235 21259
intro 21260
= 25 1001
imp 21262 89
all 21263
imp 21264 89
spec 19631 709 19632
spec 9761 709 9762
mp 1508 21267 3008
mp 21265 21266 21268
mp 21202 21269 3008
mp 1398 21261 21270
mp 20636 3008 21271
intro 21272
* 6 1405
s 21274
= 184 21275
imp 21276 89
all 21277
imp 21278 89
* 1 21275
+ 21280 17
= 142 21281
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
imp 21279 21286
imp 21287 89
subst 515 5 709 3008 9395
* 1504 1438
s 21290
= 7 21291
imp 21292 89
all 21293
imp 21294 89
* 1 21291
+ 21296 5
= 1972 21297
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
imp 21295 21302
imp 21303 89
* 1829 1405
s 21305
= 7 21306
imp 21307 89
all 21308
imp 21309 89
* 1 21306
+ 21311 5
= 142 21312
imp 21313 89
all 21314
imp 21315 89
imp 21316 89
imp 21310 21317
imp 21318 89
= 435 21291
imp 21320 89
all 21321
imp 21322 89
+ 21296 142
= 1972 21324
imp 21325 89
all 21326
imp 21327 89
imp 21328 89
imp 21323 21329
imp 21330 89
* 1829 1972
s 21332
= 2859 21333
imp 21334 89
all 21335
imp 21336 89
* 1 21333
+ 21338 709
= 2132 21339
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
imp 21337 21344
imp 21345 89
= 7 21333
imp 21347 89
all 21348
imp 21349 89
+ 21338 5
= 2132 21351
imp 21352 89
all 21353
imp 21354 89
imp 21355 89
imp 21350 21356
imp 21357 89
imp 21358 17386
imp 21346 21359
* 2235 2132
s 21361
= 184 21362
imp 21363 89
all 21364
imp 21365 89
* 1 21362
+ 21367 17
= 2841 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21366 21373
imp 21374 89
= 7 21362
imp 21376 89
all 21377
imp 21378 89
+ 21367 5
= 2841 21380
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 21379 21385
imp 21386 89
imp 21387 119
imp 21375 21388
all 21389
* 394 2841
s 21391
= 184 21392
imp 21393 89
all 21394
imp 21395 89
* 1 21392
+ 21397 17
= 3070 21398
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
imp 21396 21403
imp 21404 89
= 7 21392
imp 21406 89
all 21407
imp 21408 89
+ 21397 5
= 3070 21410
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
imp 21409 21415
imp 21416 89
imp 21417 119
imp 21405 21418
all 21419
all 21420
= 3191 1212
imp 21422 89
all 21423
imp 21424 89
imp 21425 89
imp 1210 21426
imp 21427 89
= 3191 1333
imp 21429 89
all 21430
imp 21431 89
imp 21432 89
imp 1332 21433
imp 21434 89
imp 21435 119
imp 21428 21436
all 21437
all 21438
all 21439
spec 1346 1438 3008
spec 21440 1405 21441
spec 21421 709 21442
spec 21390 127 21443
spec 21360 1 21444
mp 21331 21445 3008
mp 21304 21446 3008
subst 21319 127 1 21447 3008
intro 21448
* 6 1972
s 21450
= 184 21451
imp 21452 89
all 21453
imp 21454 89
* 1 21451
+ 21456 17
= 2132 21457
imp 21458 89
all 21459
imp 21460 89
imp 21461 89
imp 21455 21462
imp 21463 89
subst 6610 709 5 21289 6894
subst 21464 5 709 21465 3008
mp 21304 21449 21466
subst 21288 709 5 21289 21467
mp 20636 3008 21468
intro 21469
mp 21202 21273 21470
intro 21471
dne 21472
intro 21473
intro 21474
gen 21475
gen 21476
mp 20972 21200 21477
intro 21478
intro 21479
mp 20992 3008 3008
intro 21481
intro 21482
mp 20994 3008 21483
intro 21484
dne 21485
mp 20992 21480 21486
intro 21487
mp 20988 3008 3008
intro 21489
intro 21490
mp 20994 3008 21491
intro 21492
dne 21493
mp 20988 21488 21494
intro 21495
mp 20995 21496 3008
mp 21199 3008 21497
intro 21498
gen 21499
mp 20997 21192 21500
intro 21501
dne 21502
mp 20975 3008 21503
intro 21504
gen 21505
mp 20951 20968 21506
intro 21507
dne 21508
mp 20949 3008 21509
intro 21510
gen 21511
mp 20862 20938 21512
intro 21513
dne 21514
intro 21515
= 25 183
imp 21517 89
all 21518
imp 21519 89
imp 201 123
imp 21520 21521
spec 139 208 21134
spec 21522 17 21523
mp 117 21524 15198
mp 600 21525 3008
mp 1081 21516 21526
intro 21527
intro 21528
gen 21529
mp 20886 20937 21530
mp 20865 20873 21531
intro 21532
intro 21533
intro 21534
gen 21535
gen 21536
gen 21537
gen 21538
mp 1380 20856 21539
intro 21540
+ 1220 5
= 21542 709
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
imp 1332 21547
imp 21548 89
+ 1220 17
= 21550 709
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
imp 1210 21555
imp 21556 89
= 480 11773
imp 21558 89
all 21559
imp 21560 89
* 11773 1
+ 21562 127
= 21563 1001
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
imp 21561 21568
imp 21569 89
= 7 11773
imp 21571 89
all 21572
imp 21573 89
+ 21562 5
= 21575 1001
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
imp 21574 21580
imp 21581 89
imp 21582 880
imp 21570 21583
* 21006 1
+ 21585 17
= 21586 1260
imp 21587 89
all 21588
imp 21589 89
imp 21590 89
imp 21010 21591
imp 21592 89
= 7 21006
imp 21594 89
all 21595
imp 21596 89
+ 21585 5
= 21598 1260
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
imp 21597 21603
imp 21604 89
imp 21605 119
imp 21593 21606
all 21607
= 1303 1405
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
imp 1302 21613
imp 21614 89
= 584 1405
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
imp 582 21620
imp 21621 89
imp 21622 119
imp 21615 21623
all 21624
all 21625
spec 1322 142 3008
spec 21626 986 21627
spec 21608 5 21628
spec 21584 1 21629
+ 20980 5
= 1001 21631
imp 21632 89
all 21633
imp 21634 89
imp 21635 89
imp 21574 21636
imp 21637 89
imp 21638 21582
* 1255 1
+ 21640 5
= 21641 1260
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
imp 1259 21646
imp 21647 89
imp 1269 21648
all 21649
= 1405 993
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
imp 991 21655
imp 21656 89
= 1097 1405
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
imp 991 21662
imp 21663 89
imp 21657 21664
all 21665
all 21666
spec 1327 142 3008
spec 21667 127 21668
spec 21650 17 21669
spec 21639 5 21670
mp 1219 21671 3008
mp 21557 21630 21672
spec 21639 1 21670
mp 1340 21674 3008
mp 21549 21673 21675
intro 21676
intro 21677
gen 21678
gen 21679
gen 21680
gen 21681
gen 21682
mp 1347 21541 21683
intro 21684
mp 991 3008 3008
intro 21686
intro 21687
mp 999 3008 21688
intro 21689
dne 21690
mp 991 3008 21691
mp 997 3008 3008
intro 21693
intro 21694
mp 999 3008 21695
intro 21696
dne 21697
spec 21552 1 3008
* 1178 5
+ 21700 17
= 21701 1
subst 1638 142 993 3008 9419
= 21701 42
= 1220 1211
spec 66 987 3008
spec 21705 1 21706
refl 1097
law 21708
subst 21704 1096 992 21707 21709
subst 21702 993 142 21703 21710
mp 1098 21699 21711
intro 21712
mp 21554 3008 21713
intro 21714
gen 21715
mp 996 21698 21716
intro 21717
dne 21718
mp 1101 21692 21719
intro 21720
intro 21721
gen 21722
gen 21723
gen 21724
gen 21725
mp 1328 21685 21726
intro 21727
imp 850 89
all 21729
+ 845 17
= 846 21731
= 12908 10920
= 142 127
imp 21733 21734
= 12596 13
= 709 5
imp 21736 21737
all 21738
spec 46 127 3008
spec 21739 17 21740
spec 21735 845 21741
+ 17518 142
= 21743 1
* 840 1
+ 21745 127
+ 17518 127
= 21746 21747
= 480 840
imp 21749 89
all 21750
imp 21751 89
= 435 1504
imp 21753 89
all 21754
imp 21755 89
+ 1753 127
= 21757 1001
+ 21745 142
= 21759 1001
imp 21760 219
imp 21758 21761
imp 21756 21762
= 2859 1829
imp 21764 89
all 21765
imp 21766 89
+ 2150 142
= 21768 1260
* 1504 1
+ 21770 709
= 21771 1260
imp 21772 219
imp 21769 21773
imp 21767 21774
all 21775
= 2809 2235
imp 21777 89
all 21778
imp 21779 89
+ 2810 709
= 21781 1405
* 1829 1
+ 21783 17
= 21784 1405
imp 21785 219
imp 21782 21786
imp 21780 21787
all 21788
all 21789
= 435 2908
imp 21791 89
all 21792
imp 21793 89
+ 2956 127
= 21795 1438
* 2235 1
+ 21797 17
= 21798 1438
imp 21799 219
imp 21796 21800
imp 21794 21801
all 21802
all 21803
all 21804
= 846 1972
= 849 1972
imp 21807 219
imp 21806 21808
imp 844 21809
all 21810
all 21811
all 21812
all 21813
spec 858 709 3008
spec 21814 142 21815
spec 21805 17 21816
spec 21790 127 21817
spec 21776 1 21818
spec 21763 5 21819
mp 21752 21820 3008
mp 850 21821 3008
mp 847 21822 3008
mp 123 10026 21823
= 2859 1504
imp 21825 89
all 21826
imp 21827 89
= 21743 1001
= 21746 1001
imp 21830 1081
imp 21829 21831
imp 21828 21832
= 2809 1829
imp 21834 89
all 21835
imp 21836 89
+ 2150 709
= 21838 1260
+ 21770 142
= 21840 1260
imp 21841 219
imp 21839 21842
imp 21837 21843
all 21844
= 4552 2235
imp 21846 89
all 21847
imp 21848 89
+ 2810 1001
= 21850 1405
imp 21851 21786
imp 21849 21852
all 21853
all 21854
spec 21805 127 21816
spec 21855 17 21856
spec 21845 5 21857
spec 21833 1 21858
mp 844 21859 3008
mp 847 21860 3008
mp 850 21861 3008
mp 219 21824 21862
subst 515 5 1 21863 9395
subst 261 1 5 21864 9363
refl 21731
law 21866
subst 21748 5 1 21865 21867
= 1 21757
refl 849
law 21870
subst 21869 849 709 3008 21871
subst 6662 849 21731 21868 21872
subst 21744 709 21731 21873 3008
mp 21732 21742 21874
mp 17385 3008 21875
intro 21876
gen 21877
mp 21730 3008 21878
intro 21879
dne 21880
mp 37 3008 21881
intro 21882
gen 21883
mp 1306 3008 21884
intro 21885
dne 21886
intro 21887
mp 1314 3008 3008
intro 21889
intro 21890
mp 1316 3008 21891
intro 21892
dne 21893
mp 1314 21888 21894
intro 21895
mp 582 3008 3008
intro 21897
intro 21898
mp 1316 3008 21899
intro 21900
dne 21901
mp 582 21896 21902
intro 21903
mp 1317 21904 3008
intro 21905
mp 1307 3008 3008
intro 21907
intro 21908
mp 1309 3008 21909
intro 21910
dne 21911
mp 1307 21906 21912
intro 21913
mp 1302 3008 3008
intro 21915
intro 21916
mp 1309 3008 21917
intro 21918
dne 21919
mp 1302 21914 21920
intro 21921
mp 1310 21922 3008
intro 21923
intro 21924
gen 21925
gen 21926
gen 21927
gen 21928
mp 1323 21728 21929
intro 21930
+ 5 992
= 21932 142
spec 21129 992 3008
* 5 1178
+ 17 21935
= 21936 1
spec 10949 992 10950
subst 21937 993 142 21703 21938
mp 21933 21934 21939
intro 21940
mp 21131 3008 21941
intro 21942
gen 21943
mp 996 21698 21944
intro 21945
dne 21946
intro 21947
gen 21948
gen 21949
gen 21950
gen 21951
mp 1298 21931 21952
intro 21953
* 6 709
s 21955
* 21956 1
* 11773 17
s 21958
= 21957 21959
imp 21960 89
all 21961
imp 21962 89
imp 811 21963
all 21964
imp 21965 89
all 21966
imp 219 783
imp 302 21968
all 21969
* 6 1001
s 21971
* 21972 1
* 19364 17
s 21974
= 21973 21975
imp 21976 89
all 21977
imp 21978 89
imp 600 21979
all 21980
imp 21981 89
all 21982
imp 21983 89
imp 21970 21984
imp 923 21985
spec 1192 17 3008
spec 21986 5 21987
mp 621 21988 3008
mp 1242 21989 3008
+ 20980 127
= 5 21991
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
imp 21561 21996
imp 21997 89
imp 1414 20636
imp 1398 21999
all 22000
all 22001
imp 22002 89
imp 21998 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
s 21700
* 1177 709
+ 22010 17
* 22009 22011
+ 709 22012
= 22013 1212
imp 22014 89
all 22015
imp 22016 89
imp 22017 89
imp 1210 22018
imp 22019 89
* 21006 127
s 22021
* 21005 1260
+ 22023 142
* 22022 22024
+ 1260 22025
= 22026 1262
imp 22027 89
all 22028
imp 22029 89
imp 22030 89
imp 1259 22031
imp 22032 89
imp 1269 22033
imp 1253 22034
all 22035
all 22036
imp 22037 89
imp 22020 22038
imp 22039 89
s 1096
* 986 142
+ 22042 5
* 22041 22043
+ 142 22044
spec 22006 22045 3008
= 25 1177
imp 22047 89
all 22048
imp 22049 89
imp 136 9760
spec 190 5 3008
spec 22051 986 22052
= 143 1177
imp 22054 89
all 22055
imp 22056 89
= 25 142
imp 22058 89
all 22059
imp 22060 89
= 128 709
imp 22062 89
all 22063
imp 22064 89
imp 20430 136
imp 22065 22066
= 143 17
imp 22068 89
all 22069
imp 22070 89
imp 123 1351
imp 22071 22072
all 22073
spec 140 5 3008
spec 22074 127 22075
spec 22067 986 22076
mp 22061 22077 3008
+ 19249 1
= 22079 1177
imp 22080 89
all 22081
imp 22082 89
= 143 19249
imp 22084 89
all 22085
imp 22086 89
= 12595 9626
imp 22088 89
all 22089
imp 22090 89
+ 9626 1
= 22092 5
imp 22093 89
all 22094
imp 22095 89
imp 22096 20430
imp 22091 22097
= 12607 17
imp 22099 89
all 22100
imp 22101 89
imp 123 15086
imp 22102 22103
all 22104
spec 140 127 3008
spec 22105 10926 22106
spec 22098 986 22107
= 127 10926
imp 17386 20430
spec 125 127 3008
spec 22110 10926 22111
= 1 19249
spec 56 127 3008
refl 10926
law 22115
subst 22113 10926 127 22114 22116
mp 22109 22112 22117
mp 22087 22108 22118
= 143 142
imp 22120 89
all 22121
imp 22122 89
= 298 394
imp 22124 89
all 22125
imp 22126 89
= 298 434
imp 22128 89
all 22129
imp 22130 89
= 22092 845
imp 22132 89
all 22133
imp 22134 89
imp 20430 22135
imp 22131 22136
= 298 840
imp 22138 89
all 22139
imp 22140 89
+ 10924 1
= 22142 1753
imp 22143 89
all 22144
imp 22145 89
imp 123 22146
imp 22141 22147
all 22148
= 22142 163
imp 22150 89
all 22151
imp 22152 89
imp 123 22153
imp 621 22154
all 22155
all 22156
spec 172 51 3008
spec 22157 183 22158
spec 22149 127 22159
spec 22137 127 22160
spec 577 17 3008
mp 22127 22161 22162
spec 107 127 3008
mp 22123 22163 22164
mp 22083 22119 22165
mp 22057 22078 22166
mp 22050 22053 22167
mp 1210 3008 22168
* 1 22043
+ 22170 142
* 22171 987
+ 22172 5
= 22045 22173
spec 22015 22171 3008
s 1220
* 22176 22011
+ 709 22177
* 1 22011
+ 22179 709
* 22180 1178
+ 22181 17
= 22178 22182
s 21562
* 11772 1001
+ 22185 5
* 22184 22186
+ 1001 22187
* 1 22186
+ 22189 1001
* 22190 11773
+ 22191 5
= 22188 22192
all 22193
s 21585
* 21005 17
+ 22196 5
* 22195 22197
+ 17 22198
* 1 22197
+ 22200 17
* 22201 21006
+ 22202 5
= 22199 22203
all 22204
all 22205
spec 1205 986 3008
spec 22206 142 22207
spec 22194 5 22208
spec 22183 1 22209
mp 22174 22175 22210
intro 22211
mp 22017 22169 22212
intro 22213
mp 22020 3008 22214
= 21640 22025
imp 22216 89
all 22217
imp 22218 89
* 20165 1
= 22220 5
imp 22221 89
all 22222
imp 22223 89
+ 1405 5
= 22225 20202
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
imp 20201 22230
imp 22231 89
imp 22224 22232
imp 20209 22233
+ 22185 127
* 21959 22235
= 184 20211
imp 22237 89
all 22238
imp 22239 89
+ 20216 17
= 1438 22241
imp 22242 89
all 22243
imp 22244 89
imp 22245 89
imp 22240 22246
imp 22247 89
* 20211 1
= 22249 5
imp 22250 89
all 22251
imp 22252 89
+ 1438 5
= 22254 22241
imp 22255 89
all 22256
imp 22257 89
imp 22258 89
imp 22240 22259
imp 22260 89
imp 22253 22261
imp 22248 22262
all 22263
= 184 20748
imp 22265 89
all 22266
imp 22267 89
+ 20753 17
= 1972 22269
imp 22270 89
all 22271
imp 22272 89
imp 22273 89
imp 22268 22274
imp 22275 89
* 20748 1
= 22277 5
imp 22278 89
all 22279
imp 22280 89
+ 1972 5
= 22282 22269
imp 22283 89
all 22284
imp 22285 89
imp 22286 89
imp 22268 22287
imp 22288 89
imp 22281 22289
imp 22276 22290
all 22291
all 22292
= 2132 1212
imp 22294 89
all 22295
imp 22296 89
imp 22297 89
imp 1210 22298
imp 22299 89
+ 2132 5
= 22301 1212
imp 22302 89
all 22303
imp 22304 89
imp 22305 89
imp 1210 22306
imp 22307 89
imp 1224 22308
imp 22300 22309
all 22310
all 22311
all 22312
spec 1238 1001 3008
spec 22313 709 22314
spec 22293 5 22315
spec 22264 1 22316
spec 22234 22236 22317
mp 1269 22318 3008
= 21640 22022
imp 22320 89
all 22321
imp 22322 89
* 1504 1260
s 22324
* 22325 142
s 22326
= 22220 22327
imp 22328 89
all 22329
imp 22330 89
* 22327 5
= 22220 22332
imp 22333 89
all 22334
imp 22335 89
imp 22331 22336
= 22249 17
imp 22338 89
all 22339
imp 22340 89
= 22249 69
imp 22342 89
all 22343
imp 22344 89
imp 22341 22345
all 22346
spec 1076 21956 3008
spec 22347 21959 22348
spec 22337 22235 22349
* 6 1260
s 22351
* 22352 1
= 22353 22327
imp 22354 89
all 22355
imp 22356 89
imp 13902 22357
spec 22358 5 3008
mp 1253 22359 3008
mp 22323 22350 22360
mp 22219 22319 22361
intro 22362
intro 22363
gen 22364
gen 22365
mp 22037 22215 22366
intro 22367
mp 22040 22046 22368
intro 22369
mp 22008 3008 22370
intro 22371
gen 22372
mp 21967 21990 22373
intro 22374
dne 22375
intro 22376
intro 22377
intro 22378
gen 22379
gen 22380
gen 22381
gen 22382
mp 1293 21954 22383
intro 22384
mp 1210 3008 3008
intro 22386
intro 22387
mp 1218 3008 22388
intro 22389
dne 22390
mp 1210 3008 22391
mp 1216 3008 3008
intro 22393
intro 22394
mp 1218 3008 22395
intro 22396
dne 22397
+ 1001 17
= 22399 21991
imp 22400 89
all 22401
imp 22402 89
= 21562 17
imp 22404 89
all 22405
+ 21011 142
= 12386 22407
imp 22408 89
all 22409
imp 22410 89
* 8 11773
+ 22412 127
= 22399 22413
spec 22409 8 3008
* 18 21006
+ 22416 142
= 10920 22417
* 5 11773
+ 22419 127
subst 3586 1001 22420 3008 4202
* 17 21006
+ 22422 142
+ 22423 1
= 22424 22417
* 21006 5
= 1 22426
refl 21562
law 22428
subst 22427 21562 17 3008 22429
subst 616 17 21562 22430 9632
+ 22423 22426
= 22432 1
+ 3575 127
+ 4223 22434
+ 5 22435
+ 6606 22436
+ 7037 22437
+ 1 22438
= 1 22417
= 22417 1
+ 4223 3575
+ 5 22442
+ 6606 22443
+ 7037 22444
+ 1 22445
+ 22446 127
* 5 4225
* 5 1001
+ 4226 3582
+ 17 22450
+ 22449 22451
+ 22448 22452
+ 5 22453
+ 22454 142
= 22455 1
+ 22445 127
+ 1 22457
+ 22453 142
+ 5 22459
= 22460 8
= 22459 1
+ 22444 127
+ 7037 22463
+ 22452 142
+ 22448 22465
+ 22448 1
= 22466 22467
= 22465 1
+ 22443 127
+ 6606 22470
+ 22451 142
+ 22449 22472
+ 22449 1
= 22473 22474
= 22472 1
+ 22442 127
+ 5 22477
+ 22450 142
+ 17 22479
= 22480 25
+ 22450 1
+ 3582 1
+ 4226 22483
= 22482 22484
* 1001 1260
* 127 22486
+ 22487 5
+ 22488 1
+ 22487 8
= 22489 22490
all 22491
spec 23 4223 3008
spec 22492 3575 22493
spec 22485 127 22494
refl 22478
law 22496
subst 22481 22477 22435 22495 22497
+ 22451 1
+ 17 22482
= 22499 22500
= 174 13585
all 22502
spec 23 5 3008
spec 22503 22442 22504
spec 22501 127 22505
subst 22476 22478 22436 22498 22506
refl 22471
law 22508
subst 22475 22470 22436 22507 22509
+ 22452 1
+ 22449 22499
= 22511 22512
+ 18353 5
+ 22514 1
+ 18353 8
= 22515 22516
all 22517
spec 23 6606 3008
spec 22518 22443 22519
spec 22513 127 22520
subst 22469 22471 22437 22510 22521
refl 22464
law 22523
subst 22468 22463 22437 22522 22524
+ 22453 1
+ 22448 22511
= 22526 22527
* 17 22486
+ 22529 5
+ 22530 1
+ 22529 8
= 22531 22532
all 22533
spec 23 7037 3008
spec 22534 22444 22535
spec 22528 127 22536
subst 22462 22464 22438 22525 22537
refl 22458
law 22539
subst 22461 22457 22438 22538 22540
+ 22454 1
+ 5 22526
= 22542 22543
spec 22 22445 12952
spec 22544 127 22545
subst 22456 22458 22439 22541 22546
= 22417 12908
= 22416 1
+ 4222 709
+ 51 22550
* 13 22551
+ 4225 1001
+ 51 22553
* 11239 22554
= 22555 1
+ 7037 6606
+ 1 22557
+ 22558 22443
+ 22448 22449
+ 5 22560
+ 22561 22451
= 22562 1
+ 22557 22443
+ 1 22564
+ 22560 22451
+ 5 22566
= 22567 8
+ 22560 1
+ 22448 22474
= 22569 22570
spec 22534 6606 22535
spec 22571 22443 22572
refl 22565
law 22574
subst 22568 22564 22445 22573 22575
+ 22561 1
+ 5 22569
= 22577 22578
spec 22 22557 12952
spec 22579 22443 22580
subst 22563 22565 22446 22576 22581
* 1 22551
* 5 22551
+ 22583 22584
* 5 22554
* 17 22554
+ 22586 22587
= 22588 1
+ 22558 22584
+ 22561 22587
= 22591 22577
= 22587 1
* 5 22550
+ 13618 22594
* 17 22553
+ 16968 22596
= 22597 1
+ 5 22594
+ 17 22596
= 22600 25
+ 4225 1
* 17 22602
+ 4226 70
= 22603 22604
* 127 8
+ 163 330
= 22606 22607
all 22608
spec 74 5 3008
spec 22609 4222 22610
spec 22605 709 22611
refl 22599
law 22613
subst 22601 22594 22442 22612 22614
+ 1 22596
= 22597 22616
spec 53 5 3008
refl 22595
law 22619
subst 22617 13618 5 22618 22620
subst 22598 22599 22443 22615 22621
* 17 298
+ 16968 70
= 22623 22624
spec 22609 51 22610
spec 22625 22550 22626
subst 22593 22595 22443 22622 22627
refl 22590
law 22629
subst 22592 22584 22443 22628 22630
+ 1 22587
= 22588 22632
= 22586 1
* 1 22550
+ 52 22635
* 5 22553
+ 13618 22637
= 22638 1
+ 1 22635
+ 5 22637
= 22641 8
* 5 22602
+ 22448 59
= 22643 22644
spec 73 4222 13627
spec 22645 709 22646
refl 22640
law 22648
subst 22642 22635 22557 22647 22649
+ 1 22637
= 22638 22651
refl 22636
law 22653
subst 22652 52 1 9423 22654
subst 22639 22640 22558 22650 22655
spec 13626 22550 13628
subst 22634 22636 22558 22656 22657
refl 22585
law 22659
subst 22633 22583 22558 22658 22660
subst 22589 22590 22559 22631 22661
* 11239 1
+ 59 70
= 22663 22664
spec 80 1 3008
spec 79 5 22666
spec 22665 22551 22667
subst 22556 22585 22559 22662 22668
subst 22556 22559 22446 22582 22669
* 13 11773
* 11239 21006
= 22672 22663
= 21006 1
+ 22550 51
+ 22553 51
= 22676 1
+ 51 709
+ 4222 22678
+ 4225 298
+ 51 22602
= 22680 22681
+ 22486 8
+ 22486 1
+ 5 22684
= 22683 22685
all 22686
spec 34 4222 3008
spec 22687 51 22688
spec 22682 709 22689
+ 4222 12656
+ 1001 51
+ 4225 22692
= 22693 22602
+ 1 1001
= 12607 22695
spec 15 709 3008
spec 22696 51 22697
refl 22691
law 22699
subst 22694 12656 22678 22698 22700
+ 22553 1
+ 4225 12607
= 22702 22703
+ 22486 5
+ 22705 1
= 22706 22683
all 22707
spec 23 4222 3008
spec 22708 709 22709
spec 22704 51 22710
subst 22677 22691 22679 22701 22711
subst 22677 22679 22551 22690 22712
s 22550
= 1 22676
+ 22550 0
s 22716
+ 22553 0
s 22718
= 22719 208
add0 22550
law 22721
refl 22717
law 22723
subst 22720 22716 22550 22722 22724
addS 22550 0
law 22726
subst 22677 22717 22714 22725 22727
refl 22675
law 22729
subst 22715 22675 22714 22728 22730
= 21006 208
= 21005 1
* 12642 709
* 22678 1001
= 22735 1
+ 709 4222
spec 22696 4222 22697
+ 9626 4222
* 51 1001
+ 22740 4225
+ 1 4225
= 22741 22742
refl 22739
law 22744
subst 22743 9626 709 9627 22745
* 22678 1
+ 55 712
= 22747 22748
spec 10940 142 10941
spec 22749 709 22750
subst 22736 22739 22737 22746 22751
subst 22736 22737 22550 22738 22752
= 21005 3580
= 840 1
= 1 12656
= 12656 1
+ 142 0
s 22758
= 12138 208
add0 142
law 22761
refl 22759
law 22763
subst 22760 22758 142 22762 22764
addS 142 0
law 22766
subst 22757 22759 434 22765 22767
refl 12654
law 22769
subst 22756 12654 434 22768 22770
subst 22755 12654 12642 12659 22771
refl 11772
law 22773
subst 22754 434 12642 22772 22774
subst 22733 22734 22550 22753 22775
refl 11773
law 22777
subst 22732 11772 22550 22776 22778
subst 22674 22714 22675 22731 22779
subst 22674 22675 22551 22713 22780
refl 22671
law 22782
subst 22673 11773 22551 22781 22783
= 22416 21011
refl 22412
law 22786
subst 22785 8 13 13724 22787
subst 22549 22671 22552 22784 22788
subst 22549 22552 22446 22670 22789
refl 22413
law 22791
subst 22548 22412 22446 22790 22792
subst 22441 22447 22439 22547 22793
subst 22440 22413 22439 22794 22792
+ 22436 22558
+ 3582 142
+ 4226 22797
+ 17 22798
+ 22799 22561
= 22800 1
+ 6606 22435
+ 7037 22802
+ 1 22803
+ 5 22804
+ 22449 22798
+ 22448 22806
+ 5 22807
+ 17 22808
= 22809 1
+ 5 22803
+ 1 22811
+ 17 22807
+ 5 22813
= 22814 8
= 22813 1
+ 5 22802
+ 7037 22817
+ 17 22806
+ 22448 22819
= 22820 22467
+ 17 22474
+ 22449 25
= 22822 22823
spec 13588 6606 13589
spec 22824 22435 22825
refl 22818
law 22827
subst 22821 22817 22437 22826 22828
+ 17 22467
+ 22448 25
= 22830 22831
spec 13588 7037 13589
spec 22832 22802 22833
subst 22816 22818 22438 22829 22834
refl 22812
law 22836
subst 22815 22811 22438 22835 22837
spec 32 22803 13590
subst 22810 22812 22439 22838 22839
+ 22435 22558
+ 5 22841
+ 22798 22561
+ 17 22843
= 22844 25
= 22843 1
+ 6606 22434
+ 7037 22847
+ 1 22848
+ 4223 22849
+ 22449 22797
+ 22448 22851
+ 5 22852
+ 4226 22853
= 22854 1
+ 4223 22848
+ 1 22856
+ 4226 22852
+ 5 22858
= 22859 8
= 22858 1
+ 4223 22847
+ 7037 22862
+ 4226 22851
+ 22448 22864
= 22865 22467
+ 4226 22474
+ 4226 1
+ 22449 22868
= 22867 22869
+ 22487 1
+ 5 22871
= 22490 22872
all 22873
spec 34 4223 3008
spec 22874 6606 22875
spec 22870 22434 22876
refl 22863
law 22878
subst 22866 22862 22802 22877 22879
+ 4226 22467
+ 22448 22868
= 22881 22882
spec 22874 7037 22875
spec 22883 22847 22884
subst 22861 22863 22803 22880 22885
refl 22857
law 22887
subst 22860 22856 22803 22886 22888
+ 4226 8
+ 5 22868
= 22890 22891
spec 22874 1 22875
spec 22892 22848 22893
subst 22855 22857 22804 22889 22894
+ 22434 22558
+ 4223 22896
+ 22797 22561
+ 4226 22898
= 22899 22868
= 22898 1
+ 6606 127
+ 7037 22902
+ 1 22903
+ 3575 22904
+ 22449 142
+ 22448 22906
+ 5 22907
+ 3582 22908
= 22909 1
+ 3575 22903
+ 1 22911
+ 3582 22907
+ 5 22913
= 22914 8
= 22913 1
+ 3575 22902
+ 7037 22917
+ 3582 22906
+ 22448 22919
= 22920 22467
+ 3582 22474
+ 22449 22483
= 22922 22923
+ 5649 8
+ 5649 1
+ 5 22926
= 22925 22927
all 22928
spec 34 3575 3008
spec 22929 6606 22930
spec 22924 127 22931
refl 22918
law 22933
subst 22921 22917 22847 22932 22934
+ 3582 22467
+ 22448 22483
= 22936 22937
spec 22929 7037 22930
spec 22938 22902 22939
subst 22916 22918 22848 22935 22940
refl 22912
law 22942
subst 22915 22911 22848 22941 22943
+ 3582 8
+ 5 22483
= 22945 22946
spec 22929 1 22930
spec 22947 22903 22948
subst 22910 22912 22849 22944 22949
+ 127 22558
+ 3575 22951
+ 142 22561
+ 3582 22953
= 22954 22483
= 22953 1
+ 127 22557
+ 1 22957
+ 142 22560
+ 5 22959
= 22960 8
= 22959 1
+ 127 6606
+ 7037 22963
+ 142 22449
+ 22448 22965
= 22966 22467
spec 12909 6606 12910
refl 22964
law 22969
subst 22967 22963 22902 22968 22970
+ 142 22467
+ 22448 143
= 22972 22973
spec 12921 7037 12922
spec 22974 6606 22975
subst 22962 22964 22903 22971 22976
refl 22958
law 22978
subst 22961 22957 22903 22977 22979
spec 12921 1 12922
spec 12649 22557 22981
subst 22956 22958 22904 22980 22982
refl 22952
law 22984
subst 22955 22951 22904 22983 22985
+ 22797 1
+ 3582 143
= 22987 22988
+ 5649 5
+ 22990 1
= 22991 22925
all 22992
spec 23 3575 3008
spec 22993 127 22994
spec 22989 22558 22995
subst 22901 22952 22905 22986 22996
subst 22901 22905 22849 22950 22997
refl 22897
law 22999
subst 22900 22896 22849 22998 23000
+ 22798 1
+ 4226 22987
= 23002 23003
spec 22492 22434 22493
spec 23004 22558 23005
subst 22846 22897 22850 23001 23006
subst 22846 22850 22804 22895 23007
refl 22842
law 23009
subst 22845 22841 22804 23008 23010
+ 22799 1
+ 17 23002
= 23012 23013
spec 22503 22435 22504
spec 23014 22558 23015
subst 22801 22842 22805 23011 23016
subst 22801 22805 22439 22840 23017
+ 22436 21562
+ 22799 22426
= 23020 23012
= 22426 1
* 22551 1
* 22554 5
= 23024 1
* 22550 1
+ 55 23026
* 22553 5
+ 967 23028
= 23029 1
+ 1 23026
+ 5 23028
= 23032 8
= 23028 1
+ 7096 712
* 4225 5
+ 23036 4259
= 23037 1
+ 7037 712
+ 22448 4259
= 23040 22467
spec 4342 1 4343
refl 23039
law 23043
subst 23041 712 6606 23042 23044
+ 1 4259
= 23037 23046
= 23036 1
* 142 6606
* 709 22449
= 23050 1
* 6506 709
spec 7070 709 7071
* 745 709
* 710 1001
= 23055 3580
spec 7062 1 7063
refl 23054
law 23058
subst 23056 745 6506 23057 23059
= 1 23055
spec 4263 1 4264
spec 6563 709 23062
subst 23061 23054 23049 23063 23059
subst 23051 23054 23052 23060 23064
subst 23051 23052 7037 23053 23065
* 709 4259
= 23067 712
refl 7097
law 23069
subst 23068 712 6606 23042 23070
spec 4379 1 4380
subst 23048 7097 23049 23071 23072
subst 23048 23049 7037 23066 23073
refl 23035
law 23075
subst 23047 7096 7037 23074 23076
subst 23038 23039 22557 23045 23077
* 22553 1
+ 4377 4341
= 23079 23080
* 22705 1
* 22486 1
+ 23083 59
= 23082 23084
all 23085
spec 80 4222 3008
spec 23086 709 23087
spec 23081 1 23088
subst 23034 23035 22557 23078 23089
refl 23031
law 23091
subst 23033 23026 22557 23090 23092
+ 1 23028
= 23029 23094
refl 23027
law 23096
subst 23095 55 1 9425 23097
subst 23030 23031 22558 23093 23098
* 22554 1
+ 55 23079
= 23100 23101
spec 10940 22550 10941
spec 23102 1 23103
subst 23025 23027 22558 23099 23104
= 22426 64
subst 23106 11773 22551 22781 22429
subst 23022 23023 22558 23105 23107
refl 23019
law 23109
subst 23021 21562 22558 23108 23110
+ 1 22426
= 22432 23112
= 22423 1
= 22423 12908
= 22422 1
= 22422 70
refl 22419
law 23118
subst 23117 11773 22551 22781 23119
subst 23116 22584 22443 22628 23120
refl 22420
law 23122
subst 23115 22419 22443 23121 23123
subst 23114 22470 22436 22507 23124
+ 22420 21562
refl 23126
law 23127
subst 23113 22420 22436 23125 23128
subst 22433 23019 22796 23111 23129
subst 22433 22796 22439 23018 23130
subst 22433 22439 22413 22795 23131
subst 22425 21562 17 22431 23132
subst 22418 22420 1001 22421 23133
mp 22414 22415 23134
intro 23135
mp 22411 3008 23136
intro 23137
gen 23138
mp 22406 3008 23139
intro 23140
dne 23141
mp 22403 3008 23142
intro 23143
gen 23144
mp 1215 22398 23145
intro 23146
dne 23147
mp 1229 22392 23148
intro 23149
intro 23150
intro 23151
gen 23152
gen 23153
gen 23154
gen 23155
gen 23156
mp 1239 22385 23157
intro 23158
* 1381 865
+ 127 23160
= 23161 1
* 1 9003
* 127 127
* 17 23164
* 1 23165
+ 17 1621
+ 5 23167
+ 23166 23168
+ 9006 23169
+ 23163 23170
+ 64 23171
* 5 865
+ 23173 127
* 23174 434
+ 23175 17
= 1 23176
= 23176 1
+ 23166 23167
+ 9006 23179
+ 23163 23180
+ 64 23181
+ 23182 5
* 5 1616
* 142 142
* 127 23185
* 5 23186
+ 127 2518
+ 23187 23188
+ 18849 23189
+ 23184 23190
+ 4204 23191
+ 23192 17
= 23193 1
+ 23181 5
+ 64 23195
+ 23191 17
+ 4204 23197
= 23198 13698
= 23197 1
+ 23180 5
+ 23163 23201
+ 23190 17
+ 23184 23203
+ 23184 1
= 23204 23205
= 23203 1
+ 23179 5
+ 9006 23208
+ 23189 17
+ 18849 23210
+ 18849 1
= 23211 23212
= 23210 1
+ 23167 5
+ 23166 23215
+ 23188 17
+ 23187 23217
+ 23187 1
= 23218 23219
= 23217 1
+ 5 1621
+ 17 23222
+ 127 25
+ 17 128
= 23224 23225
spec 12650 5 12651
spec 23226 1621 23227
+ 17 13739
+ 2518 17
+ 127 23230
= 23231 128
+ 2518 1
+ 1 2518
= 23233 23234
spec 15 1621 3008
spec 23235 5 23236
refl 23229
law 23238
subst 23232 13739 23222 23237 23239
+ 23188 1
+ 127 23233
= 23241 23242
spec 12669 1621 12670
spec 23243 5 23244
subst 23221 23229 23223 23240 23245
subst 23221 23223 23168 23228 23246
refl 23216
law 23248
subst 23220 23215 23168 23247 23249
+ 23189 1
+ 23187 23241
= 23251 23252
* 709 709
* 142 23254
* 17 23255
+ 23256 5
+ 23257 1
+ 23256 8
= 23258 23259
all 23260
spec 23 23166 3008
spec 23261 23167 23262
spec 23253 5 23263
subst 23214 23216 23169 23250 23264
refl 23209
law 23266
subst 23213 23208 23169 23265 23267
+ 23190 1
+ 18849 23251
= 23269 23270
* 17 4222
+ 23272 5
+ 23273 1
+ 23272 8
= 23274 23275
all 23276
spec 23 9006 3008
spec 23277 23179 23278
spec 23271 5 23279
subst 23207 23209 23170 23268 23280
refl 23202
law 23282
subst 23206 23201 23170 23281 23283
+ 23191 1
+ 23184 23269
= 23285 23286
* 17 2521
+ 23288 5
+ 23289 1
+ 23288 8
= 23290 23291
all 23292
spec 23 23163 3008
spec 23293 23180 23294
spec 23287 5 23295
subst 23200 23202 23171 23284 23296
refl 23196
law 23298
subst 23199 23195 23171 23297 23299
+ 23192 1
+ 4204 23285
= 23301 23302
spec 13742 23181 13743
spec 23303 5 23304
subst 23194 23196 23172 23300 23305
= 23176 42
= 23175 1
+ 9006 17
+ 64 23309
* 23310 12589
+ 18849 127
+ 4204 23312
* 23313 12642
= 23314 1
+ 64 23163
+ 23316 23180
+ 4204 23184
+ 23318 1
+ 4204 23205
= 23319 23320
spec 13742 23163 13743
spec 23321 23180 23322
* 64 12589
* 23309 12589
+ 23324 23325
* 4204 12642
* 23312 12642
+ 23327 23328
= 23329 1
+ 23316 23325
+ 23318 23328
= 23332 23319
= 23328 1
+ 9006 23166
+ 23335 23167
+ 18849 23187
+ 23337 1
+ 18849 23219
= 23338 23339
spec 23277 23166 23278
spec 23340 23167 23341
* 9006 12589
* 17 12589
+ 23343 23344
* 18849 12642
* 127 12642
+ 23346 23347
= 23348 1
+ 23335 23344
+ 23337 23347
= 23351 23338
= 23347 1
+ 16968 1621
* 127 51
+ 23355 2518
= 23356 23234
refl 23354
law 23358
subst 23357 16968 17 16969 23359
* 127 298
+ 23355 330
= 23361 23362
= 13154 13159
all 23364
spec 74 17 3008
spec 23365 51 23366
spec 23363 127 23367
subst 23353 23354 23167 23360 23368
refl 23350
law 23370
subst 23352 23344 23167 23369 23371
+ 1 23347
= 23348 23373
= 23346 1
* 9006 51
* 9006 127
+ 23376 23377
* 18849 51
* 18849 142
+ 23379 23380
= 23381 1
+ 9006 23377
+ 18849 23380
= 23384 23212
= 23380 1
* 1621 127
* 1 23387
* 2518 142
* 5 23389
= 23390 59
spec 6548 127 6549
refl 23388
law 23393
subst 23391 23387 23165 23392 23394
* 18849 1
* 5 6546
= 23396 23397
spec 85 1621 4332
spec 23398 127 23399
subst 23386 23388 23166 23395 23400
refl 23383
law 23402
subst 23385 23377 23166 23401 23403
+ 1 23380
= 23381 23405
spec 53 9006 3008
refl 23378
law 23408
subst 23406 23376 9006 23407 23409
subst 23382 23383 23335 23404 23410
* 18849 298
+ 23379 23396
= 23412 23413
* 23272 8
* 23272 5
* 23272 1
+ 23416 23417
= 23415 23418
all 23419
spec 74 9006 3008
spec 23420 51 23421
spec 23414 127 23422
subst 23375 23378 23335 23411 23423
refl 23345
law 23425
subst 23374 23343 23335 23424 23426
subst 23349 23350 23336 23372 23427
* 23312 1
+ 23396 330
= 23429 23430
* 23273 1
+ 23417 59
= 23432 23433
all 23434
spec 80 9006 3008
spec 23435 17 23436
spec 23431 12589 23437
subst 23334 23345 23336 23428 23438
subst 23334 23336 23180 23342 23439
refl 23331
law 23441
subst 23333 23325 23180 23440 23442
+ 1 23328
= 23329 23444
= 23327 1
* 64 51
* 64 127
+ 23447 23448
* 4204 51
* 4204 142
+ 23450 23451
= 23452 1
+ 64 23448
+ 4204 23451
= 23455 13698
spec 4428 127 4429
refl 23454
law 23458
subst 23456 23448 23163 23457 23459
+ 1 23451
= 23452 23461
spec 53 64 3008
refl 23449
law 23464
subst 23462 23447 64 23463 23465
subst 23453 23454 23316 23460 23466
* 4204 298
+ 23450 4426
= 23468 23469
* 1621 8
* 1621 5
+ 23472 8518
= 23471 23473
all 23474
spec 74 64 3008
spec 23475 51 23476
spec 23470 127 23477
subst 23446 23449 23316 23467 23478
refl 23326
law 23480
subst 23445 23324 23316 23479 23481
subst 23330 23331 23317 23443 23482
* 23313 1
+ 4426 23429
= 23484 23485
* 13739 1
+ 8518 59
= 23487 23488
all 23489
spec 80 64 3008
spec 23490 23309 23491
spec 23486 12589 23492
subst 23315 23326 23317 23483 23493
subst 23315 23317 23182 23323 23494
* 23310 394
* 23313 434
= 23497 23484
= 434 1
= 1 12654
= 12654 1
= 22759 208
add0 127
law 23503
refl 12621
law 23505
subst 23502 12278 127 23504 23506
addS 127 0
law 23508
subst 23501 12621 394 23507 23509
refl 12618
law 23511
subst 23500 12618 394 23510 23512
subst 23499 12618 12589 12946 23513
refl 23496
law 23515
subst 23498 394 12589 23514 23516
* 1 434
= 23175 23518
= 23174 1
+ 64 9006
+ 23521 17
+ 4204 18849
+ 23523 1
+ 4204 23212
= 23524 23525
spec 13742 9006 13743
spec 23526 17 23527
= 23174 10920
= 23173 1
* 1 23222
* 5 25
+ 4204 59
= 23532 23533
spec 73 5 13627
spec 23534 1621 23535
= 23173 59
= 865 1
= 865 42
refl 1195
law 23540
subst 23539 812 1621 6530 23541
subst 23538 13739 23222 23237 23542
refl 1198
law 23544
subst 23537 1195 23222 23543 23545
subst 23530 23531 23521 23536 23546
refl 1199
law 23548
subst 23529 1198 23521 23547 23549
subst 23520 23522 23310 23528 23550
refl 1200
law 23552
subst 23519 1199 23310 23551 23553
subst 23308 23496 23311 23517 23554
subst 23308 23311 23182 23495 23555
refl 1201
law 23557
subst 23307 1200 23182 23556 23558
subst 23178 23183 23172 23306 23559
subst 23177 1201 23172 23560 23558
+ 23166 23222
+ 9006 23562
+ 23163 23563
+ 64 23564
+ 17 23565
+ 17 2518
+ 23187 23567
+ 18849 23568
+ 23184 23569
+ 4204 23570
+ 127 23571
= 23572 1
+ 17 23564
+ 64 23574
+ 127 23570
+ 4204 23576
= 23577 13698
= 23576 1
+ 17 23563
+ 23163 23580
+ 127 23569
+ 23184 23582
= 23583 23205
= 23582 1
+ 17 23562
+ 9006 23586
+ 127 23568
+ 18849 23588
= 23589 23212
= 23588 1
+ 23166 23223
+ 127 23567
+ 23187 23593
= 23594 23219
refl 23592
law 23596
subst 23595 23223 23168 23228 23597
+ 127 23219
+ 23187 128
= 23599 23600
spec 12650 23166 12651
spec 23601 23222 23602
subst 23591 23592 23169 23598 23603
refl 23587
law 23605
subst 23590 23586 23169 23604 23606
+ 127 23212
+ 18849 128
= 23608 23609
spec 12650 9006 12651
spec 23610 23562 23611
subst 23585 23587 23170 23607 23612
refl 23581
law 23614
subst 23584 23580 23170 23613 23615
+ 127 23205
+ 23184 128
= 23617 23618
spec 12650 23163 12651
spec 23619 23563 23620
subst 23579 23581 23171 23616 23621
refl 23575
law 23623
subst 23578 23574 23171 23622 23624
+ 127 13698
+ 4204 128
= 23626 23627
spec 12650 64 12651
spec 23628 23564 23629
subst 23573 23575 23172 23625 23630
= 23161 128
= 23160 1
+ 1 5324
+ 51 23634
* 23635 23222
+ 5 5759
+ 51 23637
* 23638 23567
= 23639 1
+ 23163 23335
+ 64 23641
+ 23222 23642
+ 23184 23337
+ 4204 23644
+ 23567 23645
= 23646 1
+ 23166 1621
+ 9006 23648
+ 23163 23649
+ 64 23650
+ 5 23651
+ 23187 2518
+ 18849 23653
+ 23184 23654
+ 4204 23655
+ 17 23656
= 23657 1
+ 5 23650
+ 64 23659
+ 17 23655
+ 4204 23661
= 23662 13698
= 23661 1
+ 5 23649
+ 23163 23665
+ 17 23654
+ 23184 23667
= 23668 23205
= 23667 1
+ 5 23648
+ 9006 23671
+ 17 23653
+ 18849 23673
= 23674 23212
+ 17 23219
+ 23187 25
= 23676 23677
spec 13588 23166 13589
spec 23678 1621 23679
refl 23672
law 23681
subst 23675 23671 23562 23680 23682
+ 17 23212
+ 18849 25
= 23684 23685
spec 13588 9006 13589
spec 23686 23648 23687
subst 23670 23672 23563 23683 23688
refl 23666
law 23690
subst 23669 23665 23563 23689 23691
+ 17 23205
+ 23184 25
= 23693 23694
spec 13588 23163 13589
spec 23695 23649 23696
subst 23664 23666 23564 23692 23697
refl 23660
law 23699
subst 23663 23659 23564 23698 23700
+ 17 13698
= 23702 13737
spec 13588 64 13589
spec 23703 23650 23704
subst 23658 23660 23565 23701 23705
+ 1621 23642
+ 5 23707
+ 2518 23645
+ 17 23709
= 23710 25
= 23709 1
+ 1621 23641
+ 64 23713
+ 2518 23644
+ 4204 23715
= 23716 13698
= 23715 1
+ 1621 23335
+ 23163 23719
+ 2518 23337
+ 23184 23721
= 23722 23205
= 23721 1
+ 1621 23166
+ 9006 23725
+ 2518 23187
+ 18849 23727
= 23728 23212
spec 23235 23166 23236
refl 23726
law 23731
subst 23729 23725 23648 23730 23732
+ 2518 23212
+ 18849 23233
= 23734 23735
+ 4222 8
+ 4222 1
+ 5 23738
= 23737 23739
all 23740
spec 34 1621 3008
spec 23741 9006 23742
spec 23736 23166 23743
subst 23724 23726 23649 23733 23744
refl 23720
law 23746
subst 23723 23719 23649 23745 23747
+ 2518 23205
+ 23184 23233
= 23749 23750
spec 23741 23163 23742
spec 23751 23335 23752
subst 23718 23720 23650 23748 23753
refl 23714
law 23755
subst 23717 23713 23650 23754 23756
+ 2518 13698
+ 4204 23233
= 23758 23759
spec 23741 64 23742
spec 23760 23641 23761
subst 23712 23714 23651 23757 23762
refl 23708
law 23764
subst 23711 23707 23651 23763 23765
+ 23567 1
+ 17 23233
= 23767 23768
spec 22503 1621 22504
spec 23769 23642 23770
subst 23647 23708 23652 23766 23771
subst 23647 23652 23565 23706 23772
* 51 23222
* 23634 23222
+ 23774 23775
* 51 23567
* 23637 23567
+ 23777 23778
= 23779 1
+ 23222 23775
+ 23567 23778
= 23782 23767
= 23778 1
+ 23163 23166
+ 23521 23785
+ 23184 23187
+ 23523 23787
= 23788 1
+ 9006 23785
+ 64 23790
+ 18849 23787
+ 4204 23792
= 23793 13698
+ 18849 23205
+ 23184 23212
= 23795 23796
+ 23272 1
+ 5 23798
= 23275 23799
all 23800
spec 34 9006 3008
spec 23801 23163 23802
spec 23797 23166 23803
refl 23791
law 23805
subst 23794 23790 23641 23804 23806
spec 23526 23785 23527
subst 23789 23791 23642 23807 23808
* 5324 23222
+ 23531 23810
* 5 23567
* 5759 23567
+ 23812 23813
= 23814 1
+ 23521 23810
+ 23523 23813
= 23817 23524
= 23813 1
* 5324 5
* 5324 1621
+ 23820 23821
* 5759 17
* 5759 2518
+ 23823 23824
= 23825 1
+ 23163 23821
+ 23184 23824
= 23828 23205
= 23824 1
* 127 1621
* 1 23831
* 142 2518
* 5 23833
= 23834 59
= 23833 1
* 812 127
* 864 142
= 23838 6506
refl 23837
law 23840
subst 23839 812 1621 6530 23841
= 1 23838
spec 6560 127 6566
subst 23843 23837 23831 23844 23841
subst 23836 23837 23387 23842 23845
subst 23836 23387 23165 23392 23846
refl 23832
law 23848
subst 23835 23831 23165 23847 23849
spec 6575 1621 6576
subst 23830 23832 23166 23850 23851
refl 23827
law 23853
subst 23829 23821 23166 23852 23854
+ 1 23824
= 23825 23856
= 23823 1
* 1 163
* 5 161
= 23860 59
refl 23859
law 23862
subst 23861 163 9003 14719 23863
spec 6575 5 6576
subst 23858 23859 23163 23864 23865
refl 23822
law 23867
subst 23857 23820 23163 23866 23868
subst 23826 23827 23785 23855 23869
* 5759 25
+ 23823 5760
= 23871 23872
* 1611 8
* 1611 5
* 1611 1
+ 23875 23876
= 23874 23877
all 23878
spec 74 5324 3008
spec 23879 5 23880
spec 23873 1621 23881
subst 23819 23822 23785 23870 23882
refl 23816
law 23884
subst 23818 23810 23785 23883 23885
+ 1 23813
= 23814 23887
refl 23811
law 23889
subst 23888 23531 23521 23536 23890
subst 23815 23816 23786 23886 23891
* 23637 1
+ 59 5760
= 23893 23894
spec 79 5324 22666
spec 23895 23222 23896
subst 23784 23811 23786 23892 23897
subst 23784 23786 23642 23809 23898
refl 23781
law 23900
subst 23783 23775 23642 23899 23901
+ 1 23778
= 23779 23903
= 23777 1
* 51 1621
+ 967 23906
* 51 2518
+ 10924 23908
= 23909 1
+ 5 23906
+ 17 23908
= 23912 25
spec 56 1621 3008
refl 23911
law 23915
subst 23913 23906 1621 23914 23916
+ 1 23908
= 23909 23918
refl 23907
law 23920
subst 23919 967 5 11901 23921
subst 23910 23911 23222 23917 23922
* 51 25
+ 10924 55
= 23924 23925
spec 13659 5 13660
spec 23926 1621 23927
subst 23905 23907 23222 23923 23928
refl 23776
law 23930
subst 23904 23774 23222 23929 23931
subst 23780 23781 23643 23902 23932
* 23638 1
+ 55 23893
= 23934 23935
spec 10940 23634 10941
spec 23936 23222 23937
subst 23640 23776 23643 23933 23938
subst 23640 23643 23565 23773 23939
* 23635 1195
* 23638 865
= 23942 23934
refl 23941
law 23944
subst 23943 1195 23222 23543 23945
* 1 865
= 23160 23947
= 1381 1
+ 23634 51
+ 23637 51
= 23951 1
+ 51 5324
+ 1 23953
spec 12939 5324 12941
+ 5324 51
+ 1 23956
+ 5759 51
+ 5 23958
= 23959 8
+ 5759 1
+ 1 5759
= 23961 23962
spec 15 5324 3008
spec 23963 51 23964
refl 23957
law 23966
subst 23960 23956 23953 23965 23967
+ 23637 1
+ 5 23961
= 23969 23970
spec 22 5324 12952
spec 23971 51 23972
subst 23952 23957 23954 23968 23973
subst 23952 23954 23635 23955 23974
s 23634
= 1 23951
+ 23634 0
s 23978
+ 23637 0
s 23980
= 23981 208
add0 23634
law 23983
refl 23979
law 23985
subst 23982 23978 23634 23984 23986
addS 23634 0
law 23988
subst 23952 23979 23976 23987 23989
refl 23950
law 23991
subst 23977 23950 23976 23990 23992
= 1381 208
= 845 1
* 12589 1
* 12642 5
= 23997 1
+ 55 330
+ 967 743
= 24000 1
+ 1 330
+ 5 743
= 24003 8
refl 24002
law 24005
subst 24004 330 5324 9018 24006
+ 1 743
= 24000 24008
refl 23999
law 24010
subst 24009 55 1 9425 24011
subst 24001 24002 23634 24007 24012
* 12642 1
+ 55 745
= 24014 24015
spec 10940 127 10941
spec 24016 1 24017
subst 23998 23999 23634 24013 24018
= 845 64
refl 583
law 24021
subst 24020 394 12589 23514 24022
subst 23995 23996 23634 24019 24023
refl 1194
law 24025
subst 23994 583 23634 24024 24026
subst 23949 23976 23950 23993 24027
subst 23949 23950 23635 23975 24028
refl 1196
law 24030
subst 23948 1194 23635 24029 24031
subst 23633 23941 23636 23946 24032
subst 23633 23636 23565 23940 24033
refl 1197
law 24035
subst 23632 1196 23565 24034 24036
subst 23162 23566 23172 23631 24037
subst 23162 23172 1201 23561 24038
gen 24039
gen 24040
gen 24041
gen 24042
mp 1206 23159 24043
intro 24044
imp 600 21963
all 24046
imp 24047 89
all 24048
imp 24049 89
imp 219 24050
all 24051
spec 24051 1 3008
spec 107 1 3008
mp 107 24053 24054
intro 24055
imp 582 21963
all 24057
imp 24058 89
all 24059
imp 24060 89
imp 317 24061
imp 24051 24062
all 24063
imp 3021 1184
all 24065
imp 24066 89
all 24067
imp 24068 89
imp 112 24069
ind 24051
s 11804
* 24072 1
* 987 0
s 24074
= 24073 24075
imp 24076 89
all 24077
imp 24078 89
imp 3021 24079
all 24080
spec 24067 0 3008
mp 24081 24082 3049
intro 24083
intro 24084
mp 24070 24071 24085
spec 21522 5 21523
mp 117 24087 15198
mp 317 24088 3008
mp 219 3008 24089
= 7 434
imp 24091 89
all 24092
imp 24093 89
* 21006 17
s 24095
= 21973 24096
imp 24097 89
all 24098
imp 24099 89
imp 24094 24100
all 24101
imp 24102 89
all 24103
imp 24104 89
= 11659 22184
imp 24106 89
all 24107
imp 24108 89
imp 24109 89
all 24110
= 128 127
imp 24112 89
all 24113
imp 24114 89
* 1255 5
= 24116 22195
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
all 24121
imp 24122 89
imp 811 24123
imp 22123 24124
imp 21004 24125
imp 21001 24126
imp 20574 1693
imp 302 24128
all 24129
* 1400 5
s 22220
= 24131 24132
imp 24133 89
all 24134
imp 24135 89
imp 24136 89
all 24137
imp 24138 89
imp 317 24139
imp 21131 24140
imp 24130 24141
imp 21050 24142
all 24143
= 298 1260
imp 24145 89
all 24146
imp 24147 89
imp 1134 1476
imp 302 24149
all 24150
* 1433 5
* 20284 1
s 24153
= 24152 24154
imp 24155 89
all 24156
imp 24157 89
imp 24158 89
all 24159
imp 24160 89
imp 317 24161
imp 957 24162
imp 24151 24163
imp 24148 24164
all 24165
all 24166
spec 1158 127 3008
spec 24167 17 24168
spec 24144 17 24169
spec 24127 5 24170
mp 923 24171 3008
mp 1137 24172 3008
spec 107 17 3008
mp 24115 24173 24174
mp 1455 24175 3008
= 7 840
imp 24177 89
all 24178
imp 24179 89
* 22325 17
s 24181
= 22353 24182
imp 24183 89
all 24184
imp 24185 89
imp 24180 24186
all 24187
imp 24188 89
all 24189
imp 24190 89
= 7 1504
imp 24192 89
all 24193
imp 24194 89
* 21275 1
* 21306 17
s 24197
= 24196 24198
imp 24199 89
all 24200
imp 24201 89
imp 24195 24202
all 24203
imp 24204 89
all 24205
imp 24206 89
* 142 24182
+ 24208 17
* 22325 24209
s 24210
= 22353 24211
imp 24212 89
all 24213
imp 24214 89
imp 24180 24215
all 24216
* 17 22184
+ 24218 1
spec 24205 24219 3008
* 1433 1
= 24221 5
imp 24222 89
all 24223
imp 24224 89
s 22426
* 22022 24226
* 127 24226
+ 24228 5
* 21006 24229
s 24230
= 1 24211
* 22325 1
s 24233
* 142 24234
+ 24235 1
* 22325 24236
s 24237
* 22327 24234
= 24238 24239
* 21306 1
s 24241
* 5 24242
+ 24243 1
* 21306 24244
s 24245
* 21306 5
s 24247
* 24248 24242
= 24246 24249
all 24250
spec 1169 21006 3008
spec 24251 127 24252
spec 24240 5 24253
refl 24231
law 24255
subst 24232 24231 24227 24254 24256
* 22327 24182
= 22353 24258
imp 24259 89
all 24260
imp 24261 89
* 21306 709
s 24263
= 24221 24264
imp 24265 89
all 24266
imp 24267 89
* 24264 5
= 24221 24269
imp 24270 89
all 24271
imp 24272 89
imp 24268 24273
= 22277 17
imp 24275 89
all 24276
imp 24277 89
= 22277 69
imp 24279 89
all 24280
imp 24281 89
imp 24278 24282
all 24283
* 208 1001
s 24285
spec 1076 24286 3008
spec 24284 22022 24287
spec 24274 24226 24288
= 24196 24264
imp 24290 89
all 24291
imp 24292 89
imp 13902 24293
spec 24294 1 3008
spec 225 1 3008
spec 224 142 24296
spec 247 1 3008
spec 246 142 24298
mp 24180 24299 3008
mp 20434 24297 24300
mp 8597 24301 3008
mp 873 24295 24302
mp 22357 24289 24303
mp 24262 3008 24304
intro 24305
* 21306 127
s 24307
* 24264 24308
= 24196 24309
imp 24310 89
all 24311
imp 24312 89
subst 261 1 142 3008 9363
* 1504 1405
s 24315
* 24316 1
= 24317 5
imp 24318 89
all 24319
imp 24320 89
* 24226 22022
= 1 24258
* 22327 1
* 1 22327
= 24324 24325
spec 66 22022 3008
spec 24326 24226 24327
refl 24227
law 24329
subst 24323 24227 24322 24328 24330
* 20254 1
= 24332 24182
imp 24333 89
all 24334
imp 24335 89
= 24317 24308
imp 24337 89
all 24338
imp 24339 89
* 24308 5
= 24317 24341
imp 24342 89
all 24343
imp 24344 89
imp 24340 24345
* 1829 1438
s 24347
* 24348 1
= 24349 17
imp 24350 89
all 24351
imp 24352 89
= 24349 69
imp 24354 89
all 24355
imp 24356 89
imp 24353 24357
all 24358
spec 1076 20226 3008
spec 24359 24226 24360
spec 24346 22022 24361
* 20226 17
= 24363 24226
spec 24334 17 3008
mp 24364 24365 3008
intro 24366
mp 24336 24362 24367
subst 24321 24322 24227 24331 24368
subst 24313 142 1 24314 24369
mp 24262 3008 24370
intro 24371
mp 8597 24306 24372
intro 24373
dne 24374
subst 24225 24227 24231 24257 24375
intro 24376
gen 24377
mp 24217 24220 24378
intro 24379
mp 24207 3008 24380
intro 24381
gen 24382
mp 24108 3008 24383
intro 24384
dne 24385
mp 24191 3008 24386
intro 24387
gen 24388
mp 24111 24176 24389
intro 24390
dne 24391
mp 24105 3008 24392
intro 24393
gen 24394
mp 24049 24090 24395
intro 24396
dne 24397
intro 24398
intro 24399
gen 24400
mp 24064 24086 24401
mp 24052 24056 24402
intro 24403
intro 24404
gen 24405
gen 24406
mp 1193 24045 24407
intro 24408
* 17 14298
+ 24410 5
* 127 24411
s 24412
= 24413 1
* 5 470
* 1 24415
+ 8852 4204
+ 24416 24417
+ 51 24418
s 812
* 24420 14298
= 1 24421
= 24421 1
+ 51 4204
* 24424 14300
+ 51 1621
* 24426 14737
= 24427 1
+ 24416 4204
+ 14300 24429
* 5 23165
+ 24431 1621
+ 14737 24432
= 24433 1
+ 8852 24429
+ 51 24435
+ 9003 24432
+ 51 24437
= 24438 298
+ 24431 1
+ 9003 24440
+ 24431 14305
= 24441 24442
+ 1616 8
= 24444 14749
all 24445
spec 34 8852 3008
spec 24446 24416 24447
spec 24443 4204 24448
refl 24436
law 24450
subst 24439 24435 24418 24449 24451
+ 14737 1
= 24453 14645
spec 13601 8852 13602
spec 24454 24429 24455
subst 24434 24436 24419 24452 24456
* 51 14300
* 4204 14300
+ 24458 24459
* 51 14737
* 1621 14737
+ 24461 24462
= 24463 1
+ 14300 24459
+ 14737 24462
= 24466 24453
= 24462 1
+ 4204 24416
= 10897 10928
spec 15 4204 3008
spec 24470 24416 24471
* 4204 8852
+ 23450 24473
* 1621 51
* 1621 9003
+ 24475 24476
= 24477 1
+ 4204 24473
+ 1621 24476
= 24480 10897
= 24476 1
* 1 470
* 5 24483
* 5 23164
* 17 24485
= 24486 1
* 64 470
spec 4428 470 4429
* 59 470
* 69 23164
* 1 23164
= 24491 24492
refl 24490
law 24494
subst 24493 59 64 9320 24495
= 1 24491
spec 4302 1 4303
spec 84 470 24498
subst 24497 24490 24484 24499 24495
subst 24487 24490 24488 24496 24500
subst 24487 24488 24416 24489 24501
* 17 8852
* 5 24503
* 127 9003
* 17 24505
= 24506 70
= 24505 1
* 8852 17
spec 18777 17 18778
* 70 17
* 163 127
= 24512 5324
refl 24511
law 24514
subst 24513 70 8852 14310 24515
= 1 24512
spec 4301 17 18787
subst 24517 24511 24503 24518 24515
subst 24508 24511 24509 24516 24519
subst 24508 24509 24483 24510 24520
refl 24504
law 24522
subst 24507 24503 24483 24521 24523
spec 8520 8852 8521
subst 24482 24504 24484 24524 24525
subst 24482 24484 24416 24502 24526
refl 24479
law 24528
subst 24481 24473 24416 24527 24529
+ 1 24476
= 24477 24531
spec 53 4204 3008
refl 24474
law 24534
subst 24532 23450 4204 24533 24535
subst 24478 24479 24469 24530 24536
* 1621 298
+ 24475 8518
= 24538 24539
* 2518 8
+ 18769 6546
= 24541 24542
all 24543
spec 74 4204 3008
spec 24544 51 24545
spec 24540 8852 24546
subst 24468 24474 24469 24537 24547
subst 24468 24469 24429 24472 24548
refl 24465
law 24550
subst 24467 24459 24429 24549 24551
+ 1 24462
= 24463 24553
= 24461 1
* 51 8852
+ 350 24556
* 51 9003
+ 350 24558
= 24559 1
+ 51 24556
+ 51 24558
= 24562 298
spec 56 8852 3008
refl 24561
law 24565
subst 24563 24556 8852 24564 24566
+ 1 24558
= 24559 24568
refl 24557
law 24570
subst 24569 350 51 13648 24571
subst 24560 24561 14300 24567 24572
spec 13655 8852 13661
subst 24555 24557 14300 24573 24574
refl 24460
law 24576
subst 24554 24458 14300 24575 24577
subst 24464 24465 24430 24552 24578
* 24426 1
+ 55 8518
= 24580 24581
spec 10940 4204 10941
spec 24582 14300 24583
subst 24428 24460 24430 24579 24584
subst 24428 24430 24419 24457 24585
* 24424 1160
* 24426 14298
= 24588 24580
refl 24587
law 24590
subst 24589 1160 14300 14341 24591
* 1 14298
= 24421 24593
= 24420 1
+ 4204 51
spec 24470 51 24471
s 4204
+ 1621 51
= 1 24599
= 24599 1
+ 4204 0
s 24602
+ 1621 0
s 24604
= 24605 208
add0 4204
law 24607
refl 24603
law 24609
subst 24606 24602 4204 24608 24610
addS 4204 0
law 24612
subst 24601 24603 24598 24611 24613
refl 24596
law 24615
subst 24600 24596 24598 24614 24616
= 24420 208
refl 1165
law 24619
subst 24618 69 4204 8503 24620
subst 24595 24598 24596 24617 24621
subst 24595 24596 24424 24597 24622
refl 1166
law 24624
subst 24594 1165 24424 24623 24625
subst 24423 24587 24425 24592 24626
subst 24423 24425 24419 24586 24627
subst 24422 1166 24419 24628 24625
+ 24418 51
+ 9003 1621
+ 24431 24631
+ 24632 51
= 24633 1
+ 51 24417
+ 24416 24635
+ 24431 298
+ 51 24440
= 24637 24638
* 17 23186
+ 24640 8
+ 24640 1
+ 5 24642
= 24641 24643
all 24644
spec 34 24416 3008
spec 24645 51 24646
spec 24639 24417 24647
+ 24417 51
+ 24416 24649
+ 24631 51
+ 24431 24651
= 24652 24440
= 24651 1
+ 8852 24424
= 14639 14645
spec 24446 51 24447
spec 24656 4204 24657
+ 8852 24596
+ 9003 24599
= 24660 14305
refl 24659
law 24662
subst 24661 24596 24424 24597 24663
+ 24631 1
+ 9003 10897
= 24665 24666
+ 14646 1
= 24668 24444
all 24669
spec 23 8852 3008
spec 24670 4204 24671
spec 24667 51 24672
subst 24654 24659 24655 24664 24673
subst 24654 24655 24635 24658 24674
refl 24650
law 24676
subst 24653 24649 24635 24675 24677
+ 24632 1
+ 24431 24665
= 24679 24680
+ 24640 5
+ 24682 1
= 24683 24641
all 24684
spec 23 24416 3008
spec 24685 24417 24686
spec 24681 51 24687
subst 24634 24650 24636 24678 24688
subst 24634 24636 24419 24648 24689
s 24418
= 1 24633
+ 24418 0
s 24693
+ 24632 0
s 24695
= 24696 208
add0 24418
law 24698
refl 24694
law 24700
subst 24697 24693 24418 24699 24701
addS 24418 0
law 24703
subst 24634 24694 24691 24702 24704
refl 24630
law 24706
subst 24692 24630 24691 24705 24707
= 24413 208
= 24412 1
* 1 4204
+ 24711 5
+ 1 24712
* 17 24713
* 5 1621
+ 24715 17
+ 5 24716
* 127 24717
= 24718 1
* 17 24712
+ 70 24720
* 127 24716
+ 163 24722
= 24723 1
+ 8852 24720
+ 9003 24722
= 24726 14305
= 24722 1
* 17 24711
+ 24729 69
* 127 24715
+ 24731 812
= 24732 1
+ 24416 69
+ 24431 812
= 24735 24440
refl 24734
law 24737
subst 24736 69 4204 8503 24738
+ 1 812
= 24732 24740
= 24731 1
* 17 4204
* 1 24743
* 5 23831
= 24745 59
= 23831 1
* 4204 17
spec 8520 17 8521
* 69 17
= 23837 5324
refl 24750
law 24752
subst 24751 69 4204 8503 24753
= 1 23837
spec 8531 17 8532
subst 24755 24750 24743 24756 24753
subst 24747 24750 24748 24754 24757
subst 24747 24748 24415 24749 24758
refl 24744
law 24760
subst 24746 24743 24415 24759 24761
* 8852 4204
spec 18777 4204 18778
* 70 4204
* 163 1621
= 24766 9006
refl 24765
law 24768
subst 24767 70 8852 14310 24769
= 1 24766
spec 4301 4204 18787
subst 24771 24765 24729 24772 24769
subst 24742 24765 24763 24770 24773
subst 24742 24763 24744 24764 24774
subst 24742 24744 24416 24762 24775
refl 24730
law 24777
subst 24741 24729 24416 24776 24778
subst 24733 24734 24429 24739 24779
+ 24715 1
* 127 24781
+ 24731 330
= 24782 24783
spec 23365 24711 23366
spec 24784 5 24785
subst 24728 24730 24429 24780 24786
refl 24725
law 24788
subst 24727 24720 24429 24787 24789
+ 1 24722
= 24723 24791
refl 24721
law 24793
subst 24792 70 8852 14310 24794
subst 24724 24725 24435 24790 24795
spec 23365 1 23366
spec 22608 24712 24797
subst 24719 24721 24435 24796 24798
subst 24719 24435 24418 24449 24799
= 24412 330
= 24411 1
+ 24712 1
+ 24716 5
= 24804 1
+ 24711 13
+ 24715 8
+ 5 24781
= 24807 24808
* 17 2518
+ 24810 8
+ 24810 1
+ 5 24812
= 24811 24813
all 24814
spec 34 24711 3008
spec 24815 1 24816
spec 24809 5 24817
+ 24711 8
+ 24715 18
= 24820 24781
refl 24819
law 24822
subst 24821 8 13 13724 24823
+ 24716 1
+ 24715 25
= 24825 24826
+ 24810 5
+ 24828 1
= 24829 24811
all 24830
spec 23 24711 3008
spec 24831 5 24832
spec 24827 1 24833
subst 24805 24819 24806 24824 24834
subst 24805 24806 24713 24818 24835
= 24411 13
= 24410 1
* 5 14300
* 17 14737
= 24840 1
+ 5 24711
spec 10949 24711 10950
* 5 8852
+ 13618 24844
* 17 9003
+ 16968 24846
= 24847 1
+ 5 24844
+ 17 24846
= 24850 25
= 24846 1
* 64 17
spec 4428 17 4429
* 59 17
* 69 127
= 24856 5324
refl 24855
law 24858
subst 24857 59 64 9320 24859
= 1 24856
spec 84 17 24498
subst 24861 24855 24844 24862 24859
subst 24852 24855 24853 24860 24863
subst 24852 24853 24711 24854 24864
refl 24849
law 24866
subst 24851 24844 24711 24865 24867
+ 1 24846
= 24847 24869
refl 24845
law 24871
subst 24870 13618 5 22618 24872
subst 24848 24849 24842 24868 24873
spec 22625 8852 22626
subst 24841 24845 24842 24874 24875
subst 24841 24842 24712 24843 24876
= 24410 70
refl 1161
law 24879
subst 24878 1160 14300 14341 24880
subst 24838 24839 24712 24877 24881
refl 1162
law 24883
subst 24837 1161 24712 24882 24884
subst 24802 24803 24713 24836 24885
refl 1163
law 24887
subst 24801 1162 24713 24886 24888
subst 24710 24714 24418 24800 24889
refl 1164
law 24891
subst 24709 1163 24418 24890 24892
subst 24414 24691 24630 24708 24893
subst 24414 24630 24419 24690 24894
subst 24414 24419 1166 24629 24895
gen 24896
gen 24897
gen 24898
mp 1170 24409 24899
intro 24900
* 19364 5
* 20226 1
s 24903
= 24902 24904
imp 24905 89
all 24906
imp 24907 89
imp 24908 89
all 24909
imp 24910 89
= 58 709
imp 24912 89
all 24913
spec 21003 208 3008
spec 577 1 3008
mp 577 24915 24916
= 128 142
imp 24918 89
all 24919
imp 24920 89
imp 1351 201
imp 927 24922
spec 3038 17 3039
spec 24923 127 24924
= 15693 17
spec 598 5 3008
+ 183 5
= 1 24928
= 24928 1
+ 10916 5
= 24931 1
spec 13598 1 13603
subst 24932 12938 13687 13727 24933
= 24928 13
refl 7
law 24936
subst 24935 6 10914 10971 24937
subst 24930 13599 13687 24934 24938
subst 24929 7 13687 24939 24937
subst 15696 13687 7 24940 15703
subst 15696 7 17 3008 24941
mp 24926 24927 24942
intro 24943
mp 600 24925 24944
mp 24921 24945 3008
mp 811 24917 24946
* 21153 5
s 24332
= 24948 24949
imp 24950 89
all 24951
imp 24952 89
imp 24953 89
all 24954
imp 24955 89
* 19364 1
* 19363 19363
* 19363 24958
s 24959
= 24957 24960
imp 24961 89
all 24962
= 298 19363
imp 24964 89
all 24965
imp 24966 89
spec 1122 1138 3008
= 298 845
imp 24969 89
all 24970
imp 24971 89
imp 302 24972
imp 22131 24973
spec 1068 183 3008
spec 24974 709 24975
mp 22127 24976 22162
mp 21050 24977 3008
mp 24967 24968 24978
* 840 1405
s 24980
* 24981 5
s 24317
= 24982 24983
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
* 434 17
* 434 21152
* 24991 24992
+ 24993 5
* 21153 24994
= 24995 24949
imp 24996 89
all 24997
imp 24998 89
* 394 19363
* 5610 25000
+ 25001 1
spec 24988 25002 3008
* 19364 25002
* 20226 25001
s 25005
= 25004 25006
spec 24997 25001 3008
= 24995 1
* 19364 25001
+ 25010 24957
* 21153 24993
+ 25012 24948
= 25013 1
+ 25010 24960
* 21152 21152
* 21152 25016
s 25017
+ 25012 25018
= 25019 1
* 1254 25001
s 25021
+ 25010 25022
* 20164 24993
s 25024
+ 25012 25025
= 25026 1
+ 19364 1254
* 25028 25001
s 25029
+ 21153 20164
* 25031 24993
s 25032
* 1 24993
s 25034
= 25033 25035
= 1 20254
= 20254 1
+ 394 183
* 25039 1001
s 25040
+ 434 394
* 25042 1260
s 25043
= 25044 1
+ 19363 1254
s 25046
= 1 25031
+ 21153 1
+ 21152 1
s 25050
= 25049 25051
spec 11 19363 3008
spec 25052 1254 25053
refl 25028
law 25055
subst 25048 25028 25047 25054 25056
= 25044 208
* 25042 1
+ 848 583
= 25059 25060
+ 840 5
* 25062 1
+ 21745 59
= 25063 25064
all 25065
spec 80 394 3008
spec 25066 183 25067
spec 25061 1001 25068
refl 25041
law 25070
subst 25058 25040 25046 25069 25071
subst 25045 25047 25028 25057 25072
s 7522
= 20254 25074
+ 394 17
s 25076
= 1 25042
addS 394 17
law 25079
refl 25039
law 25081
subst 25078 25039 25077 25080 25082
= 840 208
+ 434 127
= 1 25085
refl 25076
law 25087
subst 25086 25076 142 3008 25088
refl 434
law 25090
subst 25084 142 25076 25089 25091
subst 22755 25077 25039 25083 25092
refl 20226
law 25094
subst 25075 434 25039 25093 25095
subst 25038 25041 25028 25073 25096
subst 25037 20226 25028 25097 25095
refl 25030
law 25099
subst 25036 25028 20226 25098 25100
+ 25010 25021
s 25102
+ 25012 25024
s 25104
= 25105 208
= 1 25032
* 25031 1
* 21153 1
* 20164 1
+ 25109 25110
= 25108 25111
+ 24981 5
* 25113 1
* 24981 1
+ 25115 59
= 25114 25116
all 25117
spec 80 19364 3008
spec 25118 1254 25119
spec 25112 25001 25120
refl 25029
law 25122
subst 25107 25029 25102 25121 25123
refl 25103
law 25125
subst 25106 25102 25029 25124 25126
addS 25010 25021
law 25128
subst 25027 25103 25030 25127 25129
subst 25027 25030 25006 25101 25130
+ 25012 208
= 25019 25132
= 1 25024
= 25024 1
* 183 5610
* 1001 25000
* 25136 25137
* 1260 24992
* 1 25139
= 25140 25017
* 394 24991
= 1 25142
= 25142 1
* 183 5
* 394 25145
* 394 17
* 434 25147
= 25148 848
refl 25146
law 25150
subst 25149 25145 1001 3008 25151
+ 24715 9003
+ 4204 25153
+ 5 25154
= 1 25148
= 25148 1
* 12589 13570
* 12642 23167
= 25159 1
+ 13570 25153
+ 23167 1
+ 17 10897
= 25162 25163
spec 22503 4204 22504
spec 25164 25153 25165
* 51 13570
* 127 13570
+ 25167 25168
* 51 23167
* 142 23167
+ 25170 25171
= 25172 1
+ 13570 25168
+ 23167 25171
= 25175 25162
= 25171 1
+ 9003 24715
spec 14651 24715 14652
* 127 4204
+ 163 25180
* 142 1621
+ 161 25182
= 25183 1
+ 9003 25180
+ 1616 25182
= 25186 14649
= 25182 1
* 5 812
* 17 864
= 25190 70
refl 25189
law 25192
subst 25191 812 1621 6530 25193
* 9003 17
spec 18858 17 18859
* 163 17
* 161 127
= 25198 5324
refl 25197
law 25200
subst 25199 163 9003 14719 25201
= 1 25198
spec 18867 17 18868
subst 25203 25197 25180 25204 25201
subst 25188 25197 25195 25202 25205
subst 25188 25195 25189 25196 25206
subst 25188 25189 24715 25194 25207
refl 25185
law 25209
subst 25187 25180 24715 25208 25210
+ 1 25182
= 25183 25212
refl 25181
law 25214
subst 25213 163 9003 14719 25215
subst 25184 25185 25178 25211 25216
* 142 25
+ 161 745
= 25218 25219
* 709 8
+ 710 712
= 25221 25222
all 25223
spec 74 127 3008
spec 25224 5 25225
spec 25220 4204 25226
subst 25177 25181 25178 25217 25227
subst 25177 25178 25153 25179 25228
refl 25174
law 25230
subst 25176 25168 25153 25229 25231
+ 1 25171
= 25172 25233
= 25170 1
* 51 4204
+ 967 25236
+ 10924 23906
= 25238 1
+ 5 25236
+ 17 23906
= 25241 25
spec 56 4204 3008
refl 25240
law 25244
subst 25242 25236 4204 25243 25245
+ 1 23906
= 25238 25247
refl 25237
law 25249
subst 25248 967 5 11901 25250
subst 25239 25240 13570 25246 25251
spec 23926 4204 23927
subst 25235 25237 13570 25252 25253
refl 25169
law 25255
subst 25234 25167 13570 25254 25256
subst 25173 25174 25161 25232 25257
spec 24016 13570 24017
subst 25160 25169 25161 25258 25259
subst 25160 25161 25155 25166 25260
* 12589 25145
* 12642 25147
= 25263 24014
= 25147 1
* 10916 5
* 12589 17
= 25267 1
+ 967 69
+ 10924 812
= 25270 1
+ 5 69
+ 17 812
= 25273 25
refl 25272
law 25275
subst 25274 69 4204 8503 25276
= 25270 24740
refl 25269
law 25279
subst 25278 967 5 11901 25280
subst 25271 25272 13570 25277 25281
= 23996 23999
spec 10940 17 10941
spec 25283 5 25284
subst 25268 25269 13570 25282 25285
= 25147 8852
refl 25145
law 25288
subst 25287 183 10916 12632 25289
subst 25265 25266 13570 25286 25290
refl 25262
law 25292
subst 25264 25145 13570 25291 25293
* 1 25147
= 25148 25295
subst 25296 394 12589 23514 25151
subst 25157 25262 25158 25294 25297
subst 25157 25158 25155 25261 25298
subst 25156 25146 25155 25299 25151
+ 5 9003
* 10916 25301
+ 17 1616
* 12589 25303
= 25304 1
+ 4204 24715
+ 25301 25306
+ 1621 24810
+ 25303 25308
= 25309 1
+ 9003 25306
+ 5 25311
+ 1616 25308
+ 17 25313
= 25314 25
= 25313 1
+ 4204 25178
+ 1616 24810
+ 1621 25318
= 25319 10897
refl 25317
law 25321
subst 25320 25178 25153 25179 25322
+ 1616 10897
+ 1621 14649
= 25324 25325
spec 14664 4204 14665
spec 25326 24715 25327
subst 25316 25317 25154 25323 25328
refl 25312
law 25330
subst 25315 25311 25154 25329 25331
+ 25303 1
+ 17 14649
= 25333 25334
spec 22503 9003 22504
spec 25335 25306 25336
subst 25310 25312 25155 25332 25337
* 51 25301
* 17 25301
+ 25339 25340
* 51 25303
* 127 25303
+ 25342 25343
= 25344 1
+ 25301 25340
+ 25303 25343
= 25347 25333
= 25343 1
+ 69 24846
* 127 1616
+ 812 25351
= 25352 1
+ 4204 24846
+ 1621 25351
= 25355 10897
= 25351 1
* 4204 127
spec 8520 127 8521
* 812 142
= 25360 6506
refl 24856
law 25362
subst 25361 69 4204 8503 25363
= 1 25360
spec 8531 127 8532
subst 25365 24856 24846 25366 25363
subst 25357 24856 25358 25364 25367
subst 25357 25358 24715 25359 25368
refl 25354
law 25370
subst 25356 24846 24715 25369 25371
+ 1 25351
= 25352 25373
refl 25350
law 25375
subst 25374 69 4204 8503 25376
subst 25353 25354 25306 25372 25377
* 127 25
+ 812 330
= 25379 25380
spec 23365 5 23366
spec 25381 9003 25382
subst 25349 25350 25306 25378 25383
refl 25346
law 25385
subst 25348 25340 25306 25384 25386
+ 1 25343
= 25344 25388
= 25342 1
+ 967 24558
* 51 1616
+ 10924 25392
= 25393 1
+ 5 24558
+ 17 25392
= 25396 25
spec 56 9003 3008
refl 25395
law 25399
subst 25397 24558 9003 25398 25400
+ 1 25392
= 25393 25402
refl 25391
law 25404
subst 25403 967 5 11901 25405
subst 25394 25395 25301 25401 25406
spec 23926 9003 23927
subst 25390 25391 25301 25407 25408
refl 25341
law 25410
subst 25389 25339 25301 25409 25411
subst 25345 25346 25307 25387 25412
spec 25283 25301 25284
subst 25305 25341 25307 25413 25414
subst 25305 25307 25155 25338 25415
* 10916 5610
* 12589 24991
= 25418 23996
= 24991 1
* 12589 5
* 12642 17
= 25422 1
+ 967 163
+ 10924 161
= 25425 1
+ 5 163
+ 17 161
= 25428 25
refl 25427
law 25430
subst 25429 163 9003 14719 25431
+ 1 161
= 25425 25433
refl 25424
law 25435
subst 25434 967 5 11901 25436
subst 25426 25427 25301 25432 25437
spec 24016 5 24017
subst 25423 25424 25301 25438 25439
= 24991 8852
refl 5610
law 25442
subst 25441 394 12589 23514 25443
subst 25420 25421 25301 25440 25444
refl 25417
law 25446
subst 25419 5610 25301 25445 25447
* 1 24991
= 25142 25449
refl 25136
law 25451
subst 25450 183 10916 12632 25452
subst 25144 25417 25302 25448 25453
subst 25144 25302 25155 25416 25454
subst 25144 25155 25146 25300 25455
subst 25144 25146 19363 25152 25456
subst 25143 25136 19363 25457 25452
* 21152 1
= 25459 25017
= 1 25139
= 25139 1
* 1001 394
* 25463 19363
* 1260 434
* 25465 21152
* 1 21152
= 25466 25467
spec 15562 394 15563
refl 25464
law 25470
subst 25468 25463 19363 25469 25471
= 1 25466
* 25465 1
* 1260 848
= 25474 25475
* 1405 5
* 25477 1
* 1405 59
= 25478 25479
all 25480
spec 86 1001 3008
spec 25481 394 25482
spec 25476 19363 25483
subst 25473 25464 25137 25484 25471
subst 25462 25464 24958 25472 25485
refl 25137
law 25487
subst 25461 25137 24958 25486 25488
refl 24959
law 25490
subst 25460 24958 25137 25489 25491
subst 25141 19363 25136 25458 25492
* 24991 1
* 20164 25494
* 25142 4632
= 25495 25496
* 20210 59
* 845 4730
= 25498 25499
all 25500
* 17518 59
* 1753 70
= 25502 25503
all 25504
all 25505
spec 1129 183 3008
spec 25506 1001 25507
spec 25501 5610 25508
spec 25497 25000 25509
subst 25135 25138 24959 25493 25510
refl 25021
law 25512
subst 25134 25021 24959 25511 25513
refl 25015
law 25515
subst 25133 24959 25021 25514 25516
subst 25020 25023 25006 25131 25517
+ 25012 1
= 25013 25519
refl 25011
law 25521
subst 25520 24957 24960 3008 25522
subst 25014 25015 25006 25518 25523
+ 24993 1
* 21153 25525
+ 25012 25109
= 25526 25527
* 24981 8
+ 24982 25115
= 25529 25530
all 25531
spec 74 19364 3008
spec 25532 25001 25533
spec 25528 1 25534
subst 25009 25011 25006 25524 25535
mp 25007 25008 25536
intro 25537
mp 24999 25003 25538
intro 25539
mp 24990 3008 25540
intro 25541
gen 25542
mp 24963 24979 25543
intro 25544
dne 25545
mp 24956 3008 25546
intro 25547
gen 25548
mp 24914 24947 25549
intro 25550
dne 25551
mp 24911 3008 25552
intro 25553
gen 25554
mp 316 3008 25555
intro 25556
dne 25557
intro 25558
intro 25559
intro 25560
intro 25561
gen 25562
gen 25563
gen 25564
gen 25565
mp 1159 24901 25566
intro 25567
* 864 69
= 25569 1
* 127 83
* 127 69
* 142 25572
= 25573 1
* 127 4427
* 161 163
= 1 25576
spec 18867 70 18868
refl 1125
law 25579
subst 25577 1125 25575 25578 25580
= 25573 745
= 25572 1
* 17 163
= 1 25584
= 25584 1
= 25584 70
refl 4427
law 25588
subst 25587 70 8852 14310 25589
subst 25586 24844 24711 24865 25590
subst 25585 4427 24711 25591 25589
* 17 64
= 25180 1
* 1 69
= 25189 59
refl 25595
law 25597
subst 25596 69 4204 8503 25598
* 8852 5
spec 18777 5 18778
* 70 5
= 25197 8852
refl 25602
law 25604
subst 25603 70 8852 14310 25605
= 1 25197
spec 4301 5 18787
subst 25607 25602 25593 25608 25605
subst 25594 25602 25600 25606 25609
subst 25594 25600 25595 25601 25610
subst 25594 25595 24711 25599 25611
= 25572 330
refl 83
law 25614
subst 25613 59 64 9320 25615
subst 25583 25593 24711 25612 25616
subst 25583 24711 4427 25592 25617
refl 25571
law 25619
subst 25582 83 4427 25618 25620
subst 25574 25575 1125 25581 25621
spec 6560 59 6566
subst 25570 25571 1125 25622 25623
gen 25624
gen 25625
gen 25626
gen 25627
mp 1130 25568 25628
intro 25629
spec 572 1 3008
mp 302 25631 3008
* 183 1
* 17 470
s 25634
= 25633 25635
imp 25636 89
all 25637
imp 25638 89
s 59
* 6 25640
= 25641 1117
spec 25637 25640 3008
s 64
* 208 25644
* 1 1
* 1 25646
s 25647
= 25645 25648
subst 515 5 208 3008 9395
* 6 5
s 25651
* 1009 25652
= 25653 1
+ 25646 25647
+ 25646 25655
+ 25646 25656
+ 1 25657
+ 1 25658
+ 1 25659
+ 51 25660
+ 51 25661
* 208 208
* 208 25663
s 25664
* 6 368
s 25666
= 1 25667
= 25667 1
+ 25661 51
+ 365 1116
+ 365 25671
+ 365 25672
+ 5 25673
+ 5 25674
+ 5 25675
+ 51 25676
+ 25677 51
= 25678 1
+ 25660 51
+ 51 25680
+ 25676 51
+ 51 25682
= 25683 298
= 25682 1
+ 51 25659
+ 1 25686
spec 12939 25659 12941
+ 25659 51
+ 1 25689
+ 25675 51
+ 5 25691
= 25692 8
= 25691 1
+ 51 25658
+ 1 25695
spec 12939 25658 12941
+ 25658 51
+ 1 25698
+ 25674 51
+ 5 25700
= 25701 8
= 25700 1
+ 51 25657
+ 1 25704
spec 12939 25657 12941
+ 25657 51
+ 1 25707
+ 25673 51
+ 5 25709
= 25710 8
= 25709 1
+ 51 25656
+ 25646 25713
+ 365 298
+ 51 374
= 25715 25716
+ 470 8
+ 5 471
= 25718 25719
all 25720
spec 34 25646 3008
spec 25721 51 25722
spec 25717 25656 25723
+ 25656 51
+ 25646 25725
+ 25672 51
+ 365 25727
= 25728 374
= 25727 1
+ 51 25655
+ 25646 25731
spec 25717 25655 25723
+ 25655 51
+ 25646 25734
+ 25671 51
+ 365 25736
= 25737 374
= 25736 1
+ 51 25647
+ 25646 25740
spec 25717 25647 25723
+ 25647 51
+ 25646 25743
+ 1116 51
+ 365 25745
= 25746 374
+ 1116 1
+ 1 1116
= 25748 25749
spec 15 25647 3008
spec 25750 51 25751
refl 25744
law 25753
subst 25747 25743 25740 25752 25754
+ 25671 1
+ 365 25748
= 25756 25757
+ 470 5
+ 25759 1
= 25760 25718
all 25761
spec 23 25646 3008
spec 25762 25647 25763
spec 25758 51 25764
subst 25739 25744 25741 25755 25765
subst 25739 25741 25731 25742 25766
refl 25735
law 25768
subst 25738 25734 25731 25767 25769
+ 25672 1
+ 365 25756
= 25771 25772
spec 25762 25655 25763
spec 25773 51 25774
subst 25730 25735 25732 25770 25775
subst 25730 25732 25713 25733 25776
refl 25726
law 25778
subst 25729 25725 25713 25777 25779
+ 25673 1
+ 365 25771
= 25781 25782
spec 25762 25656 25763
spec 25783 51 25784
subst 25712 25726 25714 25780 25785
subst 25712 25714 25704 25724 25786
refl 25708
law 25788
subst 25711 25707 25704 25787 25789
+ 25674 1
+ 5 25781
= 25791 25792
spec 22 25657 12952
spec 25793 51 25794
subst 25703 25708 25705 25790 25795
subst 25703 25705 25695 25706 25796
refl 25699
law 25798
subst 25702 25698 25695 25797 25799
+ 25675 1
+ 5 25791
= 25801 25802
spec 22 25658 12952
spec 25803 51 25804
subst 25694 25699 25696 25800 25805
subst 25694 25696 25686 25697 25806
refl 25690
law 25808
subst 25693 25689 25686 25807 25809
+ 25676 1
+ 5 25801
= 25811 25812
spec 22 25659 12952
spec 25813 51 25814
subst 25685 25690 25687 25810 25815
subst 25685 25687 25661 25688 25816
refl 25681
law 25818
subst 25684 25680 25661 25817 25819
+ 25677 1
+ 51 25811
= 25821 25822
spec 13601 25660 13602
spec 25823 51 25824
subst 25679 25681 25662 25820 25825
s 25661
= 1 25678
+ 25661 0
s 25829
+ 25677 0
s 25831
= 25832 208
add0 25661
law 25834
refl 25830
law 25836
subst 25833 25829 25661 25835 25837
addS 25661 0
law 25839
subst 25679 25830 25827 25838 25840
refl 25670
law 25842
subst 25828 25670 25827 25841 25843
= 25667 208
= 25666 1
+ 1 25646
+ 1 25847
+ 51 25848
* 298 25849
+ 5 365
+ 5 25851
+ 51 25852
* 10914 25853
= 25854 1
+ 1 25656
+ 25849 25856
+ 5 25672
+ 25853 25858
= 25859 1
+ 25848 25856
+ 51 25861
+ 25852 25858
+ 51 25863
= 25864 298
= 25863 1
+ 25847 25856
+ 1 25867
+ 25851 25858
+ 5 25869
= 25870 8
= 25869 1
+ 25646 25856
+ 1 25873
+ 365 25858
+ 5 25875
= 25876 8
+ 365 8
+ 5 374
= 25878 25879
spec 25721 1 25722
spec 25880 25656 25881
refl 25874
law 25883
subst 25877 25873 25658 25882 25884
+ 25851 1
= 25886 25879
spec 22 25646 12952
spec 25887 25856 25888
subst 25872 25874 25659 25885 25889
refl 25868
law 25891
subst 25871 25867 25659 25890 25892
+ 25852 1
+ 5 25886
= 25894 25895
spec 22 25847 12952
spec 25896 25856 25897
subst 25866 25868 25660 25893 25898
refl 25862
law 25900
subst 25865 25861 25660 25899 25901
+ 25853 1
+ 51 25894
= 25903 25904
spec 13601 25848 13602
spec 25905 25856 25906
subst 25860 25862 25661 25902 25907
* 51 25849
* 1 25849
+ 25909 25910
* 51 25853
* 5 25853
+ 25912 25913
= 25914 1
+ 25849 25910
+ 25853 25913
= 25917 25903
= 25913 1
* 1 25848
+ 52 25920
* 5 25852
+ 13618 25922
= 25923 1
+ 1 25920
+ 5 25922
= 25926 8
= 25922 1
* 1 25847
+ 25646 25929
* 5 25851
+ 365 25931
= 25932 374
* 5 8
+ 365 59
= 25934 25935
spec 73 1 13627
spec 25936 25646 25937
refl 25930
law 25939
subst 25933 25929 25655 25938 25940
spec 25936 25847 25937
subst 25928 25930 25656 25941 25942
refl 25925
law 25944
subst 25927 25920 25656 25943 25945
+ 1 25922
= 25923 25947
refl 25921
law 25949
subst 25948 52 1 9423 25950
subst 25924 25925 25856 25946 25951
spec 13626 25848 13628
subst 25919 25921 25856 25952 25953
refl 25916
law 25955
subst 25918 25910 25856 25954 25956
+ 1 25913
= 25914 25958
= 25912 1
* 51 25848
+ 350 25961
* 51 25852
+ 350 25963
= 25964 1
+ 51 25961
+ 51 25963
= 25967 298
= 25963 1
* 51 25847
+ 55 25970
* 51 25851
+ 967 25972
= 25973 1
+ 1 25970
+ 5 25972
= 25976 8
= 25972 1
* 51 25646
+ 55 25979
* 51 365
+ 967 25981
= 25982 1
+ 1 25979
+ 5 25981
= 25985 8
spec 56 25646 3008
refl 25984
law 25988
subst 25986 25979 25646 25987 25989
+ 1 25981
= 25982 25991
refl 25980
law 25993
subst 25992 55 1 9425 25994
subst 25983 25984 25847 25990 25995
spec 13659 1 13660
spec 13658 25646 25997
subst 25978 25980 25847 25996 25998
refl 25975
law 26000
subst 25977 25970 25847 25999 26001
+ 1 25972
= 25973 26003
refl 25971
law 26005
subst 26004 55 1 9425 26006
subst 25974 25975 25848 26002 26007
spec 13658 25847 25997
subst 25969 25971 25848 26008 26009
refl 25966
law 26011
subst 25968 25961 25848 26010 26012
+ 1 25963
= 25964 26014
refl 25962
law 26016
subst 26015 350 51 13648 26017
subst 25965 25966 25849 26013 26018
spec 13655 25848 13661
subst 25960 25962 25849 26019 26020
refl 25911
law 26022
subst 25959 25909 25849 26021 26023
subst 25915 25916 25857 25957 26024
spec 10939 25849 11818
subst 25855 25911 25857 26025 26026
subst 25855 25857 25661 25908 26027
* 298 25663
* 10914 368
= 26030 10937
= 368 1
* 298 298
* 10914 10914
= 26034 1
+ 298 25847
spec 13600 25847 14687
* 1 298
+ 13653 26038
* 5 10914
+ 13606 26040
= 26041 1
+ 298 26038
+ 10914 26040
= 26044 13599
= 26040 1
+ 52 25646
+ 13618 365
+ 1 365
= 26048 26049
refl 26047
law 26051
subst 26050 52 1 9423 26052
spec 13626 1 13628
subst 26046 26047 25847 26053 26054
refl 26043
law 26056
subst 26045 26038 25847 26055 26057
+ 1 26040
= 26041 26059
= 13606 1
= 13637 1
+ 51 55
= 13640 298
refl 26063
law 26065
subst 26064 55 1 9425 26066
+ 1 967
= 13637 26068
refl 13654
law 26070
subst 26069 350 51 13648 26071
subst 26062 26063 298 26067 26072
spec 13655 1 13661
subst 26061 13654 298 26073 26074
refl 26039
law 26076
subst 26060 13653 298 26075 26077
subst 26042 26043 26036 26058 26078
spec 10939 298 11818
subst 26035 26039 26036 26079 26080
subst 26035 26036 25849 26037 26081
* 298 208
* 10914 6
= 26084 10937
refl 26083
law 26086
subst 26085 208 298 11843 26087
* 1 6
= 368 26089
refl 25663
law 26091
subst 26090 208 298 11843 26092
subst 26032 26083 26033 26088 26093
subst 26032 26033 25849 26082 26094
refl 26029
law 26096
subst 26031 25663 25849 26095 26097
* 1 368
= 25666 26099
refl 25664
law 26101
subst 26100 208 298 11843 26102
subst 25846 26029 25850 26098 26103
subst 25846 25850 25661 26028 26104
refl 25665
law 26106
subst 25845 25664 25661 26105 26107
subst 25669 25827 25670 25844 26108
subst 25669 25670 25662 25826 26109
subst 25668 25665 25662 26110 26107
+ 51 25847
* 14634 26112
+ 51 25851
* 14636 26114
= 26115 1
+ 1 25856
+ 51 26117
+ 26112 26118
+ 5 25858
+ 51 26120
+ 26114 26121
= 26122 1
+ 25847 26118
+ 51 26124
+ 25851 26121
+ 51 26126
= 26127 298
= 26126 1
+ 25646 26118
+ 1 26130
+ 365 26121
+ 5 26132
= 26133 8
= 26132 1
+ 25646 26117
+ 51 26136
+ 365 26120
+ 51 26138
= 26139 298
= 26138 1
spec 25880 25856 25881
subst 26141 25874 25659 25885 26142
refl 26137
law 26144
subst 26140 26136 25659 26143 26145
spec 25717 26117 25723
subst 26135 26137 25686 26146 26147
refl 26131
law 26149
subst 26134 26130 25686 26148 26150
spec 25887 26118 25888
subst 26129 26131 25687 26151 26152
subst 26129 25687 25661 25688 26153
refl 26125
law 26155
subst 26128 26124 25661 26154 26156
+ 26114 1
+ 51 25886
= 26158 26159
spec 13601 25847 13602
spec 26160 26118 26161
subst 26123 26125 25662 26157 26162
* 51 26112
* 298 26112
+ 26164 26165
* 51 26114
* 10914 26114
+ 26167 26168
= 26169 1
+ 26112 26165
+ 26114 26168
= 26172 26158
= 26168 1
+ 1 25655
+ 26112 26175
+ 5 25671
+ 26114 26177
= 26178 1
+ 25847 26175
+ 51 26180
+ 25851 26177
+ 51 26182
= 26183 298
= 26182 1
+ 25646 26175
+ 1 26186
+ 365 26177
+ 5 26188
= 26189 8
spec 25880 25655 25881
refl 26187
law 26192
subst 26190 26186 25856 26191 26193
spec 25887 26175 25888
subst 26185 26187 26117 26194 26195
refl 26181
law 26197
subst 26184 26180 26117 26196 26198
spec 26160 26175 26161
subst 26179 26181 26118 26199 26200
* 1 26112
+ 26164 26202
* 5 26114
+ 26167 26204
= 26205 1
+ 26112 26202
+ 26114 26204
= 26208 26158
= 26204 1
+ 52 25929
+ 13618 25931
= 26212 1
+ 1 25929
+ 5 25931
= 26215 8
refl 26214
law 26217
subst 26216 25929 25655 25938 26218
+ 1 25931
= 26212 26220
refl 26211
law 26222
subst 26221 52 1 9423 26223
subst 26213 26214 26175 26219 26224
spec 13626 25847 13628
subst 26210 26211 26175 26225 26226
refl 26207
law 26228
subst 26209 26202 26175 26227 26229
+ 1 26204
= 26205 26231
= 26167 1
+ 350 25970
+ 350 25972
= 26235 1
+ 51 25970
+ 51 25972
= 26238 298
refl 26237
law 26240
subst 26239 25970 25847 25999 26241
= 26235 26003
refl 26234
law 26244
subst 26243 350 51 13648 26245
subst 26236 26237 26112 26242 26246
spec 13655 25847 13661
subst 26233 26234 26112 26247 26248
refl 26203
law 26250
subst 26232 26164 26112 26249 26251
subst 26206 26207 26176 26230 26252
spec 10939 26112 11818
subst 26174 26203 26176 26253 26254
subst 26174 26176 26118 26201 26255
refl 26171
law 26257
subst 26173 26165 26118 26256 26258
+ 1 26168
= 26169 26260
refl 26166
law 26262
subst 26261 26164 26112 26249 26263
subst 26170 26171 26119 26259 26264
* 14636 1
+ 55 10937
= 26266 26267
spec 10940 298 10941
spec 26268 26112 26269
subst 26116 26166 26119 26265 26270
subst 26116 26119 25662 26163 26271
* 208 1
s 26273
* 14634 26274
* 14636 25652
= 26276 26266
= 25652 1
+ 25847 51
+ 25851 51
= 26280 1
+ 51 25646
+ 1 26282
spec 12939 25646 12941
+ 25646 51
+ 1 26285
+ 365 51
+ 5 26287
= 26288 8
= 374 26049
spec 15 25646 3008
spec 26290 51 26291
refl 26286
law 26293
subst 26289 26285 26282 26292 26294
spec 25887 51 25888
subst 26281 26286 26283 26295 26296
subst 26281 26283 26112 26284 26297
s 25847
= 1 26280
+ 25847 0
s 26301
+ 25851 0
s 26303
= 26304 208
add0 25847
law 26306
refl 26302
law 26308
subst 26305 26301 25847 26307 26309
addS 25847 0
law 26311
subst 26281 26302 26299 26310 26312
refl 26279
law 26314
subst 26300 26279 26299 26313 26315
= 25652 208
= 25651 1
* 298 1
* 10914 5
= 26320 1
+ 55 25646
+ 967 365
= 26323 26049
refl 26322
law 26325
subst 26324 55 1 9425 26326
spec 10939 1 11818
subst 26321 26322 25847 26327 26328
= 25651 64
refl 26273
law 26331
subst 26330 208 298 11843 26332
subst 26318 26319 25847 26329 26333
refl 26274
law 26335
subst 26317 26273 25847 26334 26336
subst 26278 26299 26279 26316 26337
subst 26278 26279 26112 26298 26338
refl 26275
law 26340
subst 26277 26274 26112 26339 26341
* 1 25652
= 25653 26343
* 14624 26274
refl 26345
law 26346
subst 26344 14624 14634 14713 26347
subst 25654 26275 26113 26342 26348
subst 25654 26113 25662 26272 26349
subst 25654 25662 25665 26111 26350
subst 25649 208 5 25650 26351
mp 25642 25643 26352
intro 26353
mp 25639 3008 26354
intro 26355
gen 26356
mp 211 25632 26357
intro 26358
dne 26359
intro 26360
gen 26361
mp 1123 25630 26362
intro 26363
imp 1104 89
all 26365
= 21542 17
imp 26367 89
all 26368
imp 26369 89
imp 26370 89
imp 1332 26371
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
spec 595 11890 3008
spec 26376 17 26377
imp 1340 89
all 26379
imp 26380 89
spec 26379 1 3008
imp 21549 1340
* 1139 1
+ 26384 5
= 26385 1001
imp 26386 89
all 26387
imp 26388 89
imp 26389 89
imp 19053 26390
imp 26391 89
imp 26392 19062
all 26393
= 1097 1260
imp 26395 89
all 26396
imp 26397 89
imp 26398 89
imp 991 26399
imp 26400 89
= 1260 993
imp 26402 89
all 26403
imp 26404 89
imp 26405 89
imp 991 26406
imp 26407 89
imp 26401 26408
all 26409
all 26410
spec 1108 127 3008
spec 26411 17 26412
spec 26394 5 26413
spec 26383 1 26414
mp 1104 26415 3008
mp 1000 26382 26416
intro 26417
mp 26381 3008 26418
intro 26419
gen 26420
mp 26366 26378 26421
intro 26422
dne 26423
gen 26424
gen 26425
gen 26426
mp 1115 26364 26427
intro 26428
mp 1103 3008 21688
intro 26430
dne 26431
mp 991 3008 26432
mp 1101 3008 3008
intro 26434
intro 26435
mp 1103 3008 26436
intro 26437
dne 26438
spec 1214 1 3008
= 709 1
= 1 21701
subst 26442 1097 142 3008 21709
subst 26441 1097 993 21710 26443
mp 994 26440 26444
intro 26445
mp 1216 3008 26446
intro 26447
gen 26448
mp 1100 26439 26449
intro 26450
dne 26451
mp 997 26433 26452
intro 26453
intro 26454
gen 26455
gen 26456
gen 26457
gen 26458
mp 1109 26429 26459
intro 26460
= 8 394
imp 26462 89
all 26463
imp 26464 89
imp 26465 258
imp 302 26466
all 26467
imp 26468 1085
imp 26469 89
imp 26470 89
imp 302 26471
imp 26472 89
imp 26473 89
all 26474
imp 26475 89
imp 1093 26476
all 26477
imp 559 258
imp 302 26479
all 26480
imp 26481 215
imp 26482 89
imp 26483 89
imp 302 26484
imp 26485 89
imp 26486 89
all 26487
imp 26488 89
ind 1093
= 59 183
imp 26491 89
all 26492
imp 26493 89
imp 559 26494
imp 302 26495
all 26496
imp 117 89
imp 26497 26498
imp 26499 89
imp 26500 89
imp 577 26501
imp 26502 89
spec 26487 208 3008
mp 577 3008 24916
= 298 0
imp 26506 89
all 26507
imp 26508 89
spec 196 0 3008
spec 3541 1 3542
spec 3540 0 26511
mp 302 26512 3008
mp 559 26513 3008
mp 26509 26510 26514
intro 26515
dne 26516
intro 26517
intro 26518
gen 26519
mp 26497 3008 26520
mp 117 26521 15198
intro 26522
mp 26500 26505 26523
intro 26524
mp 26503 26504 26525
intro 26526
mp 26489 26490 26527
= 8 434
imp 26529 89
all 26530
imp 26531 89
imp 26532 258
imp 302 26533
all 26534
imp 1351 89
imp 26535 26536
imp 26537 89
imp 26538 89
imp 302 26539
imp 26540 89
imp 26541 89
all 26542
imp 26543 89
* 5 183
= 298 26545
imp 26546 89
all 26547
imp 26548 89
* 17 394
= 59 26550
imp 26551 89
all 26552
imp 26553 89
imp 26465 26554
imp 302 26555
all 26556
= 128 26545
imp 26558 89
all 26559
imp 26560 89
imp 26561 89
imp 26557 26562
imp 26563 89
imp 26564 89
imp 26549 26565
imp 26566 89
spec 26542 26089 3008
= 298 183
imp 26569 89
all 26570
imp 26571 89
spec 1068 1 3008
spec 1067 6 26573
mp 302 26574 3008
spec 577 5 3008
mp 26572 26575 26576
mp 26549 3008 26577
imp 10908 89
spec 16953 183 16955
imp 1134 510
imp 302 26581
spec 26582 1 3008
mp 302 26583 3008
spec 246 17 24298
spec 224 183 24296
mp 26465 26586 3008
mp 26579 26587 3008
mp 582 26585 26588
mp 1081 26584 26589
mp 258 26580 26590
mp 26554 3008 26591
intro 26592
= 64 26545
spec 26552 5 3008
= 8852 26550
subst 261 1 183 3008 9363
* 1 394
= 583 26598
spec 66 183 3008
spec 26599 5 26600
subst 26596 183 1 26597 26601
mp 26594 26595 26602
intro 26603
mp 26554 3008 26604
intro 26605
mp 26579 26593 26606
intro 26607
dne 26608
intro 26609
intro 26610
gen 26611
mp 26557 3008 26612
= 8 26545
imp 26614 89
all 26615
imp 26616 89
spec 20682 1 20683
spec 22073 26089 26618
mp 136 26619 3008
spec 308 1 3008
spec 307 6 26621
mp 26572 26622 26576
mp 26617 26620 26623
mp 26561 26613 26624
intro 26625
mp 26564 26578 26626
intro 26627
mp 26567 26568 26628
intro 26629
intro 26630
mp 136 3008 3008
intro 26632
intro 26633
mp 1086 3008 26634
intro 26635
dne 26636
mp 136 26631 26637
intro 26638
mp 1084 3008 3008
intro 26640
intro 26641
mp 1086 3008 26642
intro 26643
dne 26644
mp 1084 26639 26645
intro 26646
mp 1087 3008 3008
intro 26648
intro 26649
mp 1089 3008 26650
intro 26651
dne 26652
mp 1087 26647 26653
intro 26654
mp 1089 3008 20838
intro 26656
dne 26657
mp 302 26655 26658
intro 26659
mp 1090 26660 3008
mp 26544 3008 26661
intro 26662
gen 26663
mp 1092 3008 26664
intro 26665
dne 26666
intro 26667
gen 26668
mp 26478 26528 26669
gen 26670
mp 1095 26461 26671
intro 26672
= 745 812
imp 26674 89
all 26675
imp 26676 89
* 127 64
= 26678 69
spec 26675 64 3008
* 142 4204
= 26681 1
* 330 5
* 743 17
= 26684 8852
refl 26683
law 26686
subst 26685 330 17 3008 26687
= 1 26684
spec 6499 5 9024
subst 26689 26683 26678 26690 26687
subst 26682 26683 69 26688 26691
mp 26679 26680 26692
intro 26693
mp 26677 3008 26694
intro 26695
gen 26696
mp 333 3008 26697
intro 26698
dne 26699
intro 26700
gen 26701
gen 26702
gen 26703
mp 1077 26673 26704
intro 26705
+ 350 1
= 26707 69
imp 26708 89
all 26709
imp 26710 89
= 26707 5
imp 26712 89
all 26713
imp 26714 89
imp 26715 302
imp 354 26716
spec 3541 350 3542
spec 26717 59 26718
= 51 350
imp 16305 302
spec 125 51 3008
spec 26721 350 26722
= 1 350
refl 350
law 26725
subst 26724 350 51 13648 26726
mp 26720 26723 26727
mp 354 26719 26728
= 26707 163
imp 26730 89
all 26731
imp 26732 89
imp 302 26733
imp 621 26734
= 22142 743
imp 26736 89
all 26737
imp 26738 89
imp 123 26739
imp 923 26740
all 26741
spec 22157 5 22158
spec 26742 51 26743
spec 26735 1 26744
mp 443 26745 3008
mp 302 26746 3008
mp 26711 26729 26747
intro 26748
intro 26749
gen 26750
gen 26751
mp 1069 26706 26752
intro 26753
= 0 974
imp 26755 89
all 26756
imp 26757 89
imp 26758 89
imp 972 26759
imp 26760 89
= 0 1019
imp 26762 89
all 26763
imp 26764 89
imp 26765 89
imp 1017 26766
imp 26767 89
imp 2127 26768
imp 2127 89
= 0 1033
imp 26771 89
all 26772
imp 26773 89
imp 26774 89
imp 1032 26775
imp 26776 89
imp 26770 26777
imp 26778 89
imp 26769 26779
imp 26780 89
imp 20905 26781
imp 985 26782
all 26783
all 26784
imp 26761 89
imp 26785 26786
imp 26787 89
imp 26788 89
imp 26761 26789
imp 26790 89
imp 26791 89
all 26792
imp 26793 89
spec 1058 0 3008
* 51 0
s 26796
= 298 26797
imp 26798 89
all 26799
imp 26800 89
* 1 26797
+ 26802 0
= 0 26803
imp 26804 89
all 26805
imp 26806 89
imp 26807 89
imp 26801 26808
imp 26809 89
* 183 0
s 26811
= 7 26812
imp 26813 89
all 26814
imp 26815 89
* 1 26812
+ 26817 5
= 0 26818
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
imp 26816 26823
imp 26824 89
* 1011 0
s 26826
= 1010 26827
imp 26828 89
all 26829
imp 26830 89
* 1 26827
+ 26832 6
= 0 26833
imp 26834 89
all 26835
imp 26836 89
imp 26837 89
imp 26831 26838
imp 26839 89
imp 1502 26840
= 7 26827
imp 26842 89
all 26843
imp 26844 89
+ 26832 5
= 0 26846
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
imp 26845 26851
imp 26852 89
imp 1503 26853
imp 26854 89
imp 26841 26855
imp 26856 89
imp 26825 26857
imp 985 26858
all 26859
all 26860
imp 26810 89
imp 26861 26862
imp 26863 89
imp 26864 89
imp 26810 26865
imp 26866 89
spec 26792 0 3008
+ 51 0
= 26869 26797
spec 26799 0 3008
= 26869 1
= 1 26797
= 26797 208
mul0 51
law 26875
refl 26797
law 26877
subst 26874 26796 0 26876 26878
subst 26873 26797 51 26879 26878
add0 51
law 26881
subst 26872 51 26797 26880 26882
mp 26870 26871 26883
intro 26884
mp 26801 3008 26885
* 0 26797
+ 26887 0
= 0 26888
spec 26805 0 3008
= 1 26888
= 26888 1
+ 0 0
add0 0
law 26894
= 26888 11829
= 26887 1
* 0 51
spec 49 51 3008
= 26887 48
refl 26887
law 26901
subst 26900 26797 51 26879 26902
subst 26897 26898 0 26899 26903
refl 26888
law 26905
subst 26896 26887 0 26904 26906
subst 26892 26893 0 26895 26907
subst 26891 26888 0 26908 26906
mp 26889 26890 26909
intro 26910
mp 26807 26886 26911
intro 26912
mp 26810 3008 26913
mp 26861 3008 20933
mp 26810 26915 26913
intro 26916
mp 26864 26914 26917
intro 26918
mp 26867 26868 26919
intro 26920
mp 26794 26795 26921
intro 26922
gen 26923
mp 1061 26754 26924
intro 26925
imp 783 661
all 26927
imp 26928 89
imp 258 26929
imp 26930 89
imp 26931 89
imp 660 26932
imp 26933 89
imp 26934 89
all 26935
imp 26936 89
imp 24115 26937
imp 22061 960
all 26939
spec 963 5 3008
spec 26940 5 26941
spec 26938 1 26942
mp 20869 26943 20871
gen 26944
gen 26945
mp 966 26926 26946
intro 26947
= 25 394
imp 26949 89
all 26950
imp 26951 89
imp 26952 960
all 26953
all 26954
imp 963 26955
all 26956
= 25 0
imp 26958 89
all 26959
imp 26960 89
imp 26961 960
all 26962
all 26963
ind 963
imp 510 562
all 26966
imp 26967 89
imp 92 26968
imp 26969 89
imp 26970 89
imp 258 26971
imp 26972 89
spec 958 1 3008
= 70 17
imp 26975 89
all 26976
imp 26977 89
imp 510 510
imp 258 26979
all 26980
imp 26981 89
imp 26978 26982
imp 26983 89
imp 26984 89
imp 291 26985
imp 26986 89
spec 560 5 3008
mp 26961 26988 3008
subst 515 5 0 26989 9395
spec 570 1 3008
subst 26987 0 5 26990 26991
mp 26973 26974 26992
intro 26993
intro 26994
gen 26995
gen 26996
mp 26964 26965 26997
imp 615 261
= 622 17
imp 27000 89
all 27001
imp 27002 89
imp 27003 89
imp 600 27004
imp 27005 89
imp 621 27006
imp 27007 89
imp 26999 27008
imp 27009 89
imp 27010 89
all 27011
spec 655 1 3008
spec 654 5 27013
imp 947 89
all 27015
imp 27016 89
imp 800 89
all 27018
imp 21131 960
imp 21265 960
all 27021
spec 27022 1 3008
spec 27020 17 27023
spec 246 127 24298
= 128 434
imp 27026 89
all 27027
imp 27028 89
spec 24923 394 24924
mp 27007 3008 3008
intro 27031
intro 27032
mp 27009 3008 27033
intro 27034
dne 27035
imp 13438 89
= 2 127
imp 27038 89
all 27039
imp 27040 89
imp 3525 302
imp 112 27042
spec 225 0 3008
spec 27043 17 27044
spec 112 17 3008
mp 27041 27045 27046
refl 0
law 27048
subst 206 0 17 3008 27049
mp 615 3008 27050
intro 27051
mp 27037 27047 27052
mp 621 27036 27053
mp 600 3008 3008
intro 27055
intro 27056
mp 27005 27054 27057
intro 27058
dne 27059
mp 600 27030 27060
mp 27029 27061 3008
mp 24094 27025 27062
mp 1134 27024 27063
imp 1005 784
all 27065
imp 27066 89
imp 660 27067
imp 27068 89
imp 27069 89
imp 783 27070
imp 27071 89
imp 27072 89
all 27073
imp 27074 89
spec 27073 1 3008
= 17 127
imp 18296 27077
+ 712 127
= 27079 142
imp 27080 89
all 27081
imp 27082 89
imp 27083 89
imp 863 27084
imp 27085 89
imp 21001 27086
imp 27087 89
imp 27078 27088
imp 27089 89
imp 1005 258
imp 660 27091
all 27092
imp 27093 89
imp 783 27094
imp 27095 89
imp 27096 89
imp 510 27097
imp 27098 89
imp 27099 27072
imp 27090 27100
= 5 142
imp 18675 27102
+ 4341 17
= 27104 709
imp 27105 89
all 27106
imp 27107 89
imp 27108 89
imp 1398 27109
imp 27110 89
imp 21050 27111
imp 27112 89
imp 27103 27113
imp 27114 89
imp 1693 258
imp 510 27116
all 27117
imp 27118 89
imp 1005 27119
imp 27120 89
imp 27121 89
imp 258 27122
imp 27123 89
imp 1693 27091
all 27125
imp 27126 89
imp 783 27127
imp 27128 89
imp 27129 89
imp 1005 27130
imp 27131 89
imp 27124 27132
imp 27115 27133
all 27134
= 1001 0
imp 27136 918
+ 4632 17
= 27138 127
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
imp 1736 27143
imp 27144 89
imp 24148 27145
imp 27146 89
imp 27137 27147
imp 27148 89
imp 510 3296
all 27150
imp 27151 89
imp 1693 27152
imp 27153 89
imp 27154 89
imp 258 27155
imp 27156 89
imp 1476 670
all 27158
imp 27159 89
imp 510 27160
imp 27161 89
imp 27162 89
imp 1693 27163
imp 27164 89
imp 27157 27165
imp 27149 27166
all 27167
all 27168
spec 952 127 3008
spec 27169 17 27170
spec 27135 5 27171
spec 27101 1 27172
mp 939 27173 3008
mp 800 27174 3008
mp 947 27076 27175
intro 27176
mp 27075 3008 27177
intro 27178
gen 27179
mp 27019 27064 27180
intro 27181
dne 27182
mp 27017 3008 27183
intro 27184
gen 27185
mp 27012 27014 27186
intro 27187
dne 27188
mp 960 3008 27189
intro 27190
subst 26987 0 5 10041 26991
mp 26973 26974 27192
intro 27193
mp 960 3008 27194
intro 27195
mp 293 27191 27196
intro 27197
dne 27198
intro 27199
gen 27200
gen 27201
intro 27202
gen 27203
mp 26957 26998 27204
mp 964 26948 27205
intro 27206
imp 783 27091
all 27208
imp 27209 89
imp 783 27210
imp 27211 89
imp 27212 89
imp 660 27213
imp 27214 89
imp 27215 27072
imp 1005 661
all 27217
imp 27218 89
imp 258 27219
imp 27220 89
imp 27221 89
imp 783 27222
imp 27223 89
imp 510 27091
all 27225
imp 27226 89
imp 783 27227
imp 27228 89
imp 27229 89
imp 258 27230
imp 27231 89
imp 27224 27232
all 27233
spec 681 17 3008
spec 27234 127 27235
spec 27216 1 27236
+ 142 712
= 721 27238
imp 27239 89
all 27240
imp 27241 89
imp 27242 89
all 27243
imp 27244 89
+ 142 4259
+ 709 4341
= 27246 27247
imp 27248 89
all 27249
imp 27250 89
imp 27251 89
all 27252
imp 27253 89
imp 27099 27215
imp 27254 27255
+ 709 4392
+ 127 4632
= 27257 27258
imp 27259 89
all 27260
imp 27261 89
imp 27262 89
all 27263
imp 27264 89
imp 783 27116
all 27266
imp 27267 89
imp 1005 27268
imp 27269 89
imp 27270 89
imp 660 27271
imp 27272 89
imp 27273 27124
imp 27265 27274
all 27275
+ 142 25477
+ 127 4730
= 27277 27278
imp 27279 89
all 27280
imp 27281 89
imp 27282 89
all 27283
imp 27284 89
imp 660 3296
all 27286
imp 27287 89
imp 1693 27288
imp 27289 89
imp 27290 89
imp 510 27291
imp 27292 89
imp 27293 27157
imp 27285 27294
all 27295
all 27296
spec 805 127 3008
spec 27297 5 27298
spec 27276 17 27299
spec 27256 1 27300
imp 18296 616
+ 712 5
= 27303 142
imp 27304 89
all 27305
imp 27306 89
imp 27307 89
imp 873 27308
imp 27309 89
imp 21001 27310
imp 27311 89
imp 27302 27312
imp 27313 89
+ 17 4259
= 27315 27247
imp 27316 89
all 27317
imp 27318 89
imp 27319 89
all 27320
imp 27321 89
imp 27314 27322
imp 292 2558
= 640 709
imp 27325 89
all 27326
imp 27327 89
imp 27328 89
imp 317 27329
imp 27330 89
imp 443 27331
imp 27332 89
imp 27324 27333
imp 27334 89
+ 1001 330
= 697 27336
imp 27337 89
all 27338
imp 27339 89
imp 27340 89
all 27341
imp 27342 89
imp 27335 27343
all 27344
spec 915 17 3008
spec 27345 127 27346
spec 27323 5 27347
mp 939 27348 3008
mp 27245 27301 27349
mp 800 27350 3008
mp 792 27237 27351
intro 27352
intro 27353
gen 27354
gen 27355
gen 27356
gen 27357
mp 953 27207 27358
intro 27359
imp 615 206
+ 163 1
= 27362 142
imp 27363 89
imp 811 27364
imp 27365 89
imp 27366 89
all 27367
imp 27368 89
imp 621 27369
imp 27370 89
imp 27361 27371
imp 27372 89
imp 27373 89
all 27374
= 601 709
imp 27376 89
imp 600 27377
imp 27378 89
imp 27379 89
all 27380
imp 27381 89
imp 443 27382
imp 27383 89
imp 830 27384
imp 27385 89
imp 27386 89
all 27387
imp 27388 89
spec 838 17 3008
spec 27389 5 27390
+ 709 745
= 744 27392
imp 27393 89
all 27394
imp 27395 89
imp 27396 89
all 27397
imp 27398 89
spec 27397 1 3008
+ 5 70
+ 127 13383
= 27401 27402
spec 907 0 3008
= 697 1
+ 163 17
= 27406 1
* 127 0
+ 142 27408
= 1 27409
= 27409 1
= 27409 143
mul0 17
law 27413
refl 27402
law 27415
subst 27412 13383 0 27414 27416
subst 27411 12278 127 23504 27417
subst 27410 27402 127 27418 27416
= 5 127
imp 615 27420
+ 330 17
= 27422 142
imp 27423 89
all 27424
imp 27425 89
imp 27426 89
imp 1455 27427
imp 27428 89
imp 621 27429
imp 27430 89
imp 27421 27431
imp 27432 89
imp 917 292
= 162 709
imp 27435 89
imp 873 27436
imp 27437 89
imp 27438 89
all 27439
imp 27440 89
imp 923 27441
imp 27442 89
imp 27434 27443
imp 27444 89
imp 917 2558
+ 745 5
= 27447 709
imp 27448 89
all 27449
imp 27450 89
imp 27451 89
imp 811 27452
imp 27453 89
imp 923 27454
imp 27455 89
imp 27446 27456
imp 27457 89
imp 27458 27363
imp 27445 27459
imp 18296 292
+ 7374 1
= 27462 1001
imp 27463 89
imp 13902 27464
imp 27465 89
imp 27466 89
all 27467
imp 27468 89
imp 21001 27469
imp 27470 89
imp 27461 27471
imp 27472 89
imp 18296 1638
= 27303 1001
imp 27475 89
all 27476
imp 27477 89
imp 27478 89
imp 873 27479
imp 27480 89
imp 21001 27481
imp 27482 89
imp 27474 27483
imp 27484 89
imp 27485 875
imp 27473 27486
all 27487
= 813 1260
imp 27489 89
imp 811 27490
imp 27491 89
imp 27492 89
all 27493
imp 27494 89
imp 621 27495
imp 27496 89
imp 807 27497
imp 27498 89
imp 615 6610
= 622 1260
imp 27501 89
all 27502
imp 27503 89
imp 27504 89
imp 600 27505
imp 27506 89
imp 621 27507
imp 27508 89
imp 27500 27509
imp 27510 89
= 601 1001
imp 27511 27512
imp 27499 27513
all 27514
all 27515
spec 903 127 3008
spec 27516 17 27517
spec 27488 1 27518
spec 27460 5 27519
mp 27373 27520 3008
mp 27433 27521 3008
subst 27407 127 27402 27419 27522
+ 8852 5
= 1 27406
= 27406 42
refl 640
law 27527
subst 27526 70 8852 14310 27528
subst 27525 640 27524 27529 27528
+ 5 8852
spec 10949 8852 10950
= 697 25
refl 27401
law 27534
subst 27533 70 8852 14310 27535
subst 27405 27531 27524 27532 27536
subst 27405 27524 640 27530 27537
subst 27405 640 27402 27523 27538
mp 27403 27404 27539
intro 27540
mp 909 27400 27541
intro 27542
mp 27399 3008 27543
intro 27544
gen 27545
mp 27375 27391 27546
intro 27547
dne 27548
intro 27549
gen 27550
gen 27551
gen 27552
mp 916 27360 27553
intro 27554
imp 917 615
+ 864 1
= 27557 709
imp 27558 89
imp 873 27559
imp 27560 89
imp 27561 89
all 27562
imp 27563 89
imp 923 27564
imp 27565 89
imp 27556 27566
imp 27567 89
imp 27458 817
imp 27568 27569
imp 923 27570
imp 27485 878
imp 27473 27572
imp 21001 27573
all 27574
imp 27512 89
imp 600 27576
imp 27577 89
imp 27511 27578
imp 27499 27579
imp 621 27580
all 27581
all 27582
spec 897 127 3008
spec 27583 17 27584
spec 27575 5 27585
spec 27571 1 27586
mp 621 27587 27053
mp 824 27588 3008
mp 633 27589 3008
mp 602 3008 3008
intro 27591
intro 27592
mp 604 27590 27593
intro 27594
dne 27595
mp 602 3008 27596
intro 27597
= 1195 1
mp 617 3008 3008
intro 27600
intro 27601
mp 632 3008 27602
intro 27603
dne 27604
mp 615 27605 3008
= 1195 13
= 812 1
= 812 8852
subst 27609 17 0 3008 7518
subst 27608 9685 0 11758 27610
refl 601
law 27612
subst 27607 69 0 27611 27613
subst 27599 2 1 13422 27614
subst 27599 1 127 27606 27615
mp 602 3008 27616
intro 27617
mp 1579 27598 27618
intro 27619
dne 27620
intro 27621
intro 27622
gen 27623
gen 27624
gen 27625
gen 27626
mp 904 27555 27627
intro 27628
mp 821 3008 3008
intro 27630
intro 27631
mp 823 3008 27632
intro 27633
dne 27634
mp 621 27635 3008
= 1195 142
imp 27637 89
imp 927 27638
imp 27639 89
= 928 709
imp 27641 89
all 27642
imp 27643 89
imp 27644 89
imp 927 27645
imp 27646 89
imp 863 27642
imp 27648 89
+ 1662 1
= 27650 1001
imp 27651 89
imp 13902 27652
imp 27653 89
imp 918 89
imp 9539 27655
+ 864 5
= 27657 709
imp 27658 89
imp 1253 27659
imp 27660 89
= 480 1001
imp 27662 89
all 27663
imp 27664 89
+ 1662 17
= 27666 1001
imp 27667 89
imp 27665 27668
imp 27669 89
+ 710 1
= 27671 1001
imp 27672 89
imp 13902 27673
imp 27674 89
= 142 5
imp 27676 881
imp 27677 89
imp 27675 27678
imp 27670 27679
= 435 1260
imp 27681 89
all 27682
imp 27683 89
+ 1667 127
= 27685 1260
imp 27686 89
imp 27684 27687
imp 27688 89
+ 4259 1
= 27690 1260
imp 27691 89
imp 14005 27692
imp 27693 89
imp 9539 89
imp 21737 27695
imp 27696 89
imp 27694 27697
imp 27689 27698
all 27699
+ 3500 17
= 27701 1405
imp 27702 89
imp 17774 27703
imp 27704 89
= 7 1405
imp 27706 89
all 27707
imp 27708 89
+ 4392 1
= 27710 1405
imp 27711 89
imp 27709 27712
imp 27713 89
= 1001 5
imp 27715 881
imp 27716 89
imp 27714 27717
imp 27705 27718
all 27719
all 27720
+ 10687 17
= 27722 1438
imp 27723 89
imp 19362 27724
imp 27725 89
= 7 1438
imp 27727 89
all 27728
imp 27729 89
+ 25477 1
= 27731 1438
imp 27732 89
imp 27730 27733
imp 27734 89
imp 27735 883
imp 27726 27736
all 27737
all 27738
all 27739
= 865 1972
imp 27741 89
imp 863 27742
imp 27743 89
= 874 1972
imp 27745 89
imp 873 27746
imp 27747 89
imp 27748 883
imp 27744 27749
all 27750
all 27751
all 27752
all 27753
spec 890 709 3008
spec 27754 142 27755
spec 27740 127 27756
spec 27721 5 27757
spec 27700 1 27758
spec 27680 17 27759
mp 27661 27760 3008
mp 27649 27761 3008
mp 918 3008 3008
intro 27763
intro 27764
mp 27656 27762 27765
intro 27766
dne 27767
subst 27654 5 17 27768 3008
intro 27769
mp 863 3008 3008
mp 27641 27771 3008
intro 27772
mp 27649 27770 27773
mp 869 3008 27774
intro 27775
gen 27776
mp 27643 3008 27777
intro 27778
dne 27779
intro 27780
mp 27644 3008 3008
intro 27782
intro 27783
mp 27646 3008 27784
intro 27785
dne 27786
mp 27644 27781 27787
intro 27788
mp 927 3008 3008
intro 27790
intro 27791
mp 27646 3008 27792
intro 27793
dne 27794
mp 927 27789 27795
intro 27796
imp 917 27102
imp 923 27647
imp 27799 89
imp 27798 27800
mp 27799 3008 3008
intro 27802
intro 27803
mp 27801 3008 27804
intro 27805
dne 27806
mp 923 27807 3008
mp 27647 27797 27808
intro 27809
mp 814 3008 3008
intro 27811
intro 27812
mp 816 3008 27813
intro 27814
dne 27815
mp 814 27810 27816
intro 27817
mp 811 3008 3008
intro 27819
intro 27820
mp 816 3008 27821
intro 27822
dne 27823
mp 811 27818 27824
intro 27825
mp 817 27826 3008
mp 27640 3008 27827
intro 27828
gen 27829
mp 819 27636 27830
intro 27831
dne 27832
intro 27833
intro 27834
intro 27835
gen 27836
gen 27837
gen 27838
gen 27839
mp 898 27629 27840
intro 27841
= 709 208
imp 27843 89
all 27844
spec 572 142 3008
imp 17789 302
imp 22131 27847
spec 3541 183 3542
spec 27848 142 27849
imp 112 577
spec 190 0 3008
spec 27851 17 27852
mp 27041 27853 27046
mp 22127 27850 27854
intro 27771
intro 27856
mp 868 3008 27857
intro 27858
dne 27859
mp 863 27855 27860
mp 21001 27846 27861
= 142 17
imp 879 89
imp 27863 27864
imp 27865 89
= 435 6
imp 27867 89
all 27868
imp 27869 89
* 208 142
+ 27871 127
= 27872 1001
imp 27873 89
imp 27870 27874
imp 27875 89
+ 11800 5
= 27877 1001
imp 27878 89
imp 188 27879
imp 27880 89
= 12595 127
imp 27882 89
all 27883
imp 27884 89
imp 20574 26441
imp 15086 27886
spec 229 142 3008
spec 27887 17 27888
= 480 183
imp 27890 89
all 27891
imp 27892 89
+ 11804 17
= 27894 1260
+ 58 142
= 27896 1260
imp 27897 1134
imp 27895 27898
imp 27893 27899
= 435 394
imp 27901 89
all 27902
imp 27903 89
+ 25145 127
= 27905 1405
+ 25633 709
= 27907 1405
imp 27908 219
imp 27906 27909
imp 27904 27910
all 27911
= 2859 434
imp 27913 89
all 27914
imp 27915 89
+ 5610 142
= 27917 1438
= 1303 1438
imp 27919 219
imp 27918 27920
imp 27916 27921
all 27922
all 27923
= 846 2132
= 849 2132
imp 27926 219
imp 27925 27927
imp 844 27928
all 27929
all 27930
all 27931
all 27932
spec 858 1001 3008
spec 27933 1 27934
spec 21813 5 27935
spec 27924 127 27936
spec 27912 17 27937
spec 27900 142 27938
mp 188 27939 3008
mp 27878 27940 3008
mp 27873 27941 3008
mp 27885 27889 27942
= 2859 183
imp 27944 89
all 27945
imp 27946 89
+ 21955 142
= 27948 1260
+ 58 17
= 27950 1260
imp 27951 20574
imp 27949 27952
imp 27947 27953
= 2809 394
imp 27955 89
all 27956
imp 27957 89
+ 25145 709
= 27959 1405
+ 25633 127
= 27961 1405
imp 27962 219
imp 27960 27963
imp 27958 27964
all 27965
= 4552 434
imp 27967 89
all 27968
imp 27969 89
+ 5610 1001
= 27971 1438
imp 27972 27920
imp 27970 27973
all 27974
all 27975
spec 21813 127 27935
spec 27976 5 27977
spec 27966 142 27978
spec 27954 17 27979
mp 27870 27980 3008
mp 27873 27981 3008
mp 27878 27982 3008
mp 22065 27943 27983
mp 27863 3008 27984
+ 27871 5
= 27872 27986
= 12908 42
imp 27988 27863
spec 21739 5 21740
spec 27989 27871 27990
= 27948 1
= 27894 27950
subst 1638 142 17 27984 9419
refl 27877
law 27995
subst 27993 17 142 27994 27996
= 1 27894
subst 27998 27877 1001 3008 27996
subst 3738 27877 27986 27997 27999
subst 27992 1001 27986 28000 3008
mp 27987 27991 28001
mp 879 27985 28002
intro 28003
intro 28004
mp 27878 3008 3008
intro 28006
intro 28007
mp 27880 3008 28008
intro 28009
dne 28010
mp 27878 28005 28011
intro 28012
mp 188 3008 3008
intro 28014
intro 28015
mp 27880 3008 28016
intro 28017
dne 28018
mp 188 28013 28019
intro 28020
+ 5324 17
= 28022 1260
imp 28023 89
imp 3035 28024
imp 28025 89
subst 28026 709 208 3008 3008
mp 27881 28021 28027
intro 28028
mp 27873 3008 3008
intro 28030
intro 28031
mp 27875 3008 28032
intro 28033
dne 28034
mp 27873 28029 28035
intro 28036
mp 27870 3008 3008
intro 28038
intro 28039
mp 27875 3008 28040
intro 28041
dne 28042
mp 27870 28037 28043
intro 28044
= 2859 5
imp 28046 89
all 28047
imp 28048 89
+ 6606 142
= 28050 1260
imp 28051 89
imp 28049 28052
imp 28053 89
subst 28054 709 208 3008 3008
mp 27876 28045 28055
mp 27866 3008 28056
intro 28057
gen 28058
mp 27845 27862 28059
intro 28060
dne 28061
intro 28062
intro 28063
gen 28064
gen 28065
gen 28066
gen 28067
gen 28068
gen 28069
mp 891 27842 28070
intro 28071
s 21743
+ 28073 1
= 28074 21743
imp 28075 89
all 28076
imp 28077 89
spec 196 846 3008
+ 21757 1
= 28080 21743
imp 28081 89
all 28082
imp 28083 89
= 28074 21757
imp 28085 89
all 28086
imp 28087 89
+ 17966 709
s 28089
+ 28090 1
* 1504 17
+ 28092 142
= 28091 28093
imp 28094 89
all 28095
imp 28096 89
+ 28093 1
= 28098 5
imp 28099 89
all 28100
imp 28101 89
= 28091 5
imp 28103 89
all 28104
imp 28105 89
imp 28102 28106
imp 28097 28107
* 1829 142
+ 28109 1001
s 28110
+ 28111 1
= 28112 17
imp 28113 89
all 28114
imp 28115 89
= 28112 5
imp 28117 89
all 28118
imp 28119 89
imp 123 28120
imp 28116 28121
all 28122
s 846
spec 140 28124 3008
spec 28123 849 28125
spec 28108 846 28126
+ 17518 840
+ 28128 1
= 28129 21757
imp 28130 89
all 28131
imp 28132 89
= 28074 28128
imp 28134 89
all 28135
imp 28136 89
+ 17966 1504
= 28091 28138
imp 28139 89
all 28140
imp 28141 89
+ 28138 1
= 28143 5
imp 28144 89
all 28145
imp 28146 89
imp 28147 28106
imp 28142 28148
+ 845 434
spec 28123 28150 28125
spec 28149 849 28151
+ 17518 434
+ 28153 1
= 28154 28128
imp 28155 89
all 28156
imp 28157 89
= 28074 28153
imp 28159 89
all 28160
imp 28161 89
+ 17966 840
= 28091 28163
imp 28164 89
all 28165
imp 28166 89
+ 28163 1
= 28168 5
imp 28169 89
all 28170
imp 28171 89
imp 28172 28106
imp 28167 28173
+ 845 394
spec 28123 28175 28125
spec 28174 28150 28176
= 28124 28175
= 28073 1
imp 28179 28106
spec 125 28124 3008
spec 28180 28175 28181
= 1 28153
addS 845 127
law 28184
refl 28175
law 28186
subst 28183 28175 28124 28185 28187
mp 28178 28182 28188
mp 28162 28177 28189
+ 17518 1
= 28191 17518
imp 28192 89
all 28193
imp 28194 89
+ 17966 1
= 28196 17966
imp 28197 89
all 28198
imp 28199 89
+ 17966 5
= 28168 28201
imp 28202 89
all 28203
imp 28204 89
imp 28049 28205
imp 28200 28206
+ 28109 1
= 28208 28109
imp 28209 89
all 28210
imp 28211 89
+ 28109 17
+ 28213 1
+ 28109 5
= 28214 28215
imp 28216 89
all 28217
imp 28218 89
imp 123 28219
imp 28212 28220
all 28221
+ 19839 1
= 28223 127
imp 28224 89
all 28225
imp 28226 89
+ 19839 17
+ 28228 1
= 28229 150
imp 28230 89
all 28231
imp 28232 89
imp 123 28233
imp 28227 28234
all 28235
all 28236
spec 159 845 3008
spec 28237 845 28238
spec 28222 394 28239
spec 28207 434 28240
spec 107 845 3008
mp 28195 28241 28242
mp 844 28243 3008
mp 28158 28190 28244
mp 28137 28152 28245
+ 1753 1
= 28247 21757
imp 28248 89
all 28249
imp 28250 89
= 28129 1753
imp 28252 89
all 28253
imp 28254 89
= 28143 28092
imp 28256 89
all 28257
imp 28258 89
+ 28092 1
= 28260 5
imp 28261 89
all 28262
imp 28263 89
imp 28264 28147
imp 28259 28265
+ 28109 1829
+ 28267 1
= 28268 17
imp 28269 89
all 28270
imp 28271 89
= 28268 5
imp 28273 89
all 28274
imp 28275 89
imp 123 28276
imp 28272 28277
all 28278
spec 140 28150 3008
spec 28279 848 28280
spec 28266 849 28281
* 840 183
+ 28283 1
= 28284 1753
imp 28285 89
all 28286
imp 28287 89
= 28129 28283
imp 28289 89
all 28290
imp 28291 89
* 1504 394
= 28143 28293
imp 28294 89
all 28295
imp 28296 89
+ 28293 1
= 28298 5
imp 28299 89
all 28300
imp 28301 89
imp 28302 28147
imp 28297 28303
* 434 6
spec 28279 28305 28280
spec 28304 848 28306
= 28150 28305
= 28128 1
imp 28309 28147
spec 125 28150 3008
spec 28310 28305 28311
= 1 28283
mulS 434 5
law 28314
refl 28305
law 28316
subst 28313 28305 28150 28315 28317
mp 28308 28312 28318
mp 28292 28307 28319
= 28298 2150
imp 28321 89
all 28322
imp 28323 89
imp 3035 28324
imp 17965 28325
= 4552 1829
imp 28327 89
all 28328
imp 28329 89
* 1829 17
+ 28331 1
= 28332 2810
imp 28333 89
all 28334
imp 28335 89
imp 123 28336
imp 28330 28337
all 28338
= 4445 127
imp 28340 89
all 28341
imp 28342 89
* 2235 17
+ 28344 1
= 28345 163
imp 28346 89
all 28347
imp 28348 89
imp 123 28349
imp 28343 28350
all 28351
all 28352
spec 172 434 3008
spec 28353 434 28354
spec 28339 6 28355
spec 28326 1 28356
mp 17961 28357 18004
mp 201 28358 3008
mp 28288 28320 28359
mp 28255 28282 28360
= 849 849
spec 28249 17 3008
mp 28362 28363 21871
intro 28364
mp 28251 28361 28365
mp 28133 28246 28366
mp 28088 28127 28367
= 849 846
= 21757 1
imp 28370 28102
spec 125 849 3008
spec 28371 846 28372
= 1 21743
refl 846
law 28375
subst 28374 846 709 3008 28376
subst 28370 709 846 28377 3008
mp 28369 28373 28378
mp 28084 28368 28379
mp 28078 28079 28380
intro 28381
imp 219 89
spec 359 1 3008
spec 358 5 28384
mp 28383 28385 3008
mp 201 28382 28386
intro 28387
dne 28388
intro 28389
intro 28390
intro 28391
gen 28392
gen 28393
gen 28394
gen 28395
gen 28396
gen 28397
mp 859 28072 28398
intro 28399
= 601 142
imp 28401 89
imp 600 28402
imp 28403 89
imp 28404 89
all 28405
imp 28406 89
imp 28407 89
all 28408
imp 28409 89
imp 302 28410
spec 613 5 3008
spec 28411 1 28412
spec 27043 1 27044
mp 112 28414 3043
subst 206 0 1 3008 27049
mp 206 3008 28416
intro 28417
mp 3525 28415 28418
mp 302 28413 28419
imp 27375 89
imp 917 206
imp 878 89
all 28423
imp 28424 89
imp 923 28425
imp 28426 89
imp 28422 28427
imp 28428 89
imp 28429 89
all 28430
imp 28431 89
spec 28430 5 3008
imp 817 27568
imp 878 27473
all 28435
imp 27578 27499
all 28437
all 28438
spec 828 127 3008
spec 28439 17 28440
spec 28436 5 28441
spec 28434 1 28442
mp 605 28443 3008
mp 824 28433 28444
intro 28445
mp 28432 3008 28446
intro 28447
gen 28448
mp 607 3008 28449
intro 28450
dne 28451
mp 28421 3008 28452
intro 28453
gen 28454
mp 610 28420 28455
intro 28456
dne 28457
mp 837 3008 28458
intro 28459
= 0 0
imp 206 28461
+ 13382 1
= 28463 17
imp 28464 89
imp 317 28465
imp 28466 89
imp 28467 89
all 28468
imp 28469 89
imp 302 28470
imp 28471 89
imp 28462 28472
imp 28473 89
spec 835 0 3008
intro 27049
mp 28462 3008 28476
spec 3526 1 3527
mp 302 28478 3008
mp 3524 28479 9656
intro 28480
dne 28481
intro 28482
mp 28471 28477 28483
intro 28484
mp 28474 28475 28485
intro 28486
mp 837 3008 28487
intro 28488
mp 207 28460 28489
intro 28490
dne 28491
gen 28492
gen 28493
mp 839 28400 28494
intro 28495
imp 201 302
imp 26572 28497
spec 3541 208 3542
spec 28498 17 28499
spec 27851 1 27852
mp 112 28501 3043
mp 577 28500 28502
mp 604 3008 27057
intro 28504
dne 28505
mp 600 28503 28506
mp 621 13439 28507
mp 13438 28508 13450
intro 28509
dne 28510
intro 28511
mp 807 3008 28512
spec 818 1 3008
mp 605 28514 3008
intro 28515
intro 28516
mp 821 28513 28517
intro 28518
intro 28519
gen 28520
gen 28521
gen 28522
gen 28523
mp 829 28496 28524
intro 28525
+ 127 69
+ 0 70
= 28527 28528
imp 28529 89
all 28530
imp 28531 89
imp 28532 89
all 28533
imp 28534 89
spec 707 1 3008
spec 706 5 28536
+ 142 69
= 28538 28528
imp 28539 89
all 28540
imp 28541 89
imp 28542 89
all 28543
imp 28544 89
+ 142 70
= 28527 28546
imp 28547 89
all 28548
imp 28549 89
imp 28550 89
all 28551
imp 28552 89
+ 142 163
+ 709 330
= 28554 28555
imp 28556 89
all 28557
imp 28558 89
imp 28559 89
all 28560
imp 28561 89
+ 709 163
+ 17 330
= 28563 28564
imp 28565 89
all 28566
imp 28567 89
imp 28568 89
all 28569
imp 28570 89
= 28554 28564
imp 28572 89
all 28573
imp 28574 89
imp 28575 89
all 28576
imp 28577 89
imp 28571 28578
imp 28562 28579
+ 709 743
= 28581 755
imp 28582 89
all 28583
imp 28584 89
imp 28585 89
all 28586
imp 28587 89
= 28581 746
imp 28589 89
all 28590
imp 28591 89
imp 28592 89
all 28593
imp 28594 89
imp 753 28595
imp 28588 28596
all 28597
spec 741 1 3008
spec 740 5 28599
spec 28598 17 28600
spec 28580 0 28601
+ 127 70
= 28538 28603
imp 28604 89
all 28605
imp 28606 89
imp 28607 89
all 28608
imp 28609 89
= 697 28555
imp 28611 89
all 28612
imp 28613 89
imp 28614 89
all 28615
imp 28616 89
imp 28571 28617
spec 765 1 3008
spec 764 17 28619
spec 28618 5 28620
+ 709 4259
+ 17 4341
= 28622 28623
imp 28624 89
all 28625
imp 28626 89
imp 28627 89
all 28628
imp 28629 89
imp 28630 28571
imp 17115 28631
= 330 1001
imp 28633 89
all 28634
imp 28635 89
+ 127 4392
+ 17 4632
= 28637 28638
imp 28639 89
all 28640
imp 28641 89
imp 28642 89
all 28643
imp 28644 89
imp 28645 753
imp 28636 28646
all 28647
spec 775 1 3008
spec 774 127 28649
spec 28648 17 28650
spec 28632 5 28651
mp 789 3008 3008
intro 28653
intro 28654
mp 791 3008 28655
intro 28656
dne 28657
mp 660 3008 3008
intro 28659
intro 28660
mp 788 28658 28661
intro 28662
dne 28663
mp 660 28652 28664
mp 720 28665 3008
mp 28610 28621 28666
mp 28553 28602 28667
spec 778 1 3008
spec 777 17 28669
mp 510 3008 3008
intro 28671
intro 28672
mp 791 3008 28673
intro 28674
dne 28675
mp 510 28670 28676
mp 28545 28668 28677
mp 28535 28537 28678
mp 258 3008 28679
mp 660 3008 28664
imp 1005 510
imp 783 28682
all 28683
imp 28684 89
imp 17115 28685
imp 28686 89
imp 28687 89
imp 1648 28688
mp 28687 3008 3008
intro 28690
intro 28691
mp 28689 3008 28692
intro 28693
dne 28694
mp 28684 3008 3008
intro 28696
intro 28697
mp 28686 28695 28698
intro 28699
dne 28700
spec 28683 1 28701
+ 709 69
= 28703 28528
imp 28704 89
all 28705
imp 28706 89
imp 28707 89
all 28708
imp 28709 89
spec 706 127 28536
= 28703 28546
imp 28712 89
all 28713
imp 28714 89
imp 28715 89
all 28716
imp 28717 89
+ 1001 163
= 28719 28555
imp 28720 89
all 28721
imp 28722 89
imp 28723 89
all 28724
imp 28725 89
= 28719 28564
imp 28727 89
all 28728
imp 28729 89
imp 28730 89
all 28731
imp 28732 89
imp 28571 28733
imp 28726 28734
+ 1260 743
= 28736 755
imp 28737 89
all 28738
imp 28739 89
imp 28740 89
all 28741
imp 28742 89
= 28736 746
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
imp 753 28750
imp 28743 28751
all 28752
spec 740 127 28599
spec 28753 17 28754
spec 28735 0 28755
+ 709 70
= 28538 28757
imp 28758 89
all 28759
imp 28760 89
imp 28761 89
all 28762
imp 28763 89
spec 28618 127 28620
= 70 1001
imp 28766 89
all 28767
imp 28768 89
= 27257 28638
imp 28770 89
all 28771
imp 28772 89
imp 28773 89
all 28774
imp 28775 89
imp 28776 28571
imp 28769 28777
+ 127 25477
+ 17 4730
= 28779 28780
imp 28781 89
all 28782
imp 28783 89
imp 28784 89
all 28785
imp 28786 89
imp 28787 753
imp 18373 28788
all 28789
spec 774 142 28649
spec 28790 17 28791
spec 28778 127 28792
mp 783 28793 3008
+ 142 4341
= 28622 28795
imp 28796 89
all 28797
imp 28798 89
imp 28799 89
all 28800
imp 28801 89
+ 1001 4392
= 28803 28638
imp 28804 89
all 28805
imp 28806 89
imp 28807 89
all 28808
imp 28809 89
+ 17 4392
+ 1001 4632
= 28811 28812
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
all 28817
imp 28818 89
imp 28810 28819
+ 17 25477
= 28821 27278
imp 28822 89
all 28823
imp 28824 89
imp 28825 89
all 28826
imp 28827 89
imp 28787 28828
all 28829
spec 765 142 3008
spec 28830 127 28831
spec 28820 17 28832
mp 28802 28833 3008
mp 27254 28794 28834
mp 28764 28765 28835
mp 28718 28756 28836
mp 510 28670 3008
mp 28545 28837 28838
mp 28710 28711 28839
mp 660 28702 28840
mp 783 28841 3008
intro 28842
intro 28843
gen 28844
mp 794 28681 28845
intro 28846
mp 797 28680 28847
intro 28848
intro 28849
intro 28850
gen 28851
gen 28852
gen 28853
gen 28854
mp 806 28526 28855
intro 28856
+ 0 745
= 744 28858
imp 28859 89
all 28860
imp 28861 89
imp 28862 89
all 28863
imp 28864 89
+ 17 27408
= 28866 698
imp 28867 89
all 28868
imp 28869 89
spec 28863 0 3008
+ 5 13383
= 28872 28528
spec 28868 1 3008
= 28866 1
= 163 1
+ 0 163
= 1 28877
= 28877 1
+ 0 8852
spec 3 8852 3008
= 28877 2
refl 28528
law 28883
subst 28882 70 8852 14310 28884
subst 28879 28880 8852 28881 28885
subst 28878 28528 8852 28886 28884
subst 28876 8852 28528 28887 14310
subst 880 70 28528 28888 18320
= 28866 25
refl 28872
law 28891
subst 28890 13383 0 27414 28892
subst 28875 10955 5 10961 28893
subst 28875 5 28528 28889 28894
mp 28873 28874 28895
intro 28896
mp 28870 28871 28897
intro 28898
mp 28865 3008 28899
intro 28900
gen 28901
mp 290 3008 28902
intro 28903
dne 28904
intro 28905
gen 28906
gen 28907
mp 779 28857 28908
intro 28909
+ 127 4341
= 27246 28911
imp 28912 89
all 28913
imp 28914 89
imp 28915 89
all 28916
imp 28917 89
+ 142 4632
= 27257 28919
imp 28920 89
all 28921
imp 28922 89
imp 28923 89
all 28924
imp 28925 89
+ 1001 25477
+ 709 4730
= 28927 28928
imp 28929 89
all 28930
imp 28931 89
imp 28932 89
all 28933
imp 28934 89
* 1260 812
+ 709 28936
= 28937 28919
imp 28938 89
all 28939
imp 28940 89
spec 28933 69 3008
* 1001 69
+ 142 28943
* 1001 70
+ 127 28945
= 28944 28946
spec 28939 70 3008
= 28937 1
* 4868 5
+ 142 28950
* 1260 127
* 28952 17
+ 709 28953
= 28954 1
+ 709 4868
= 28956 1
= 27246 1
+ 127 18648
* 28952 5
+ 142 28960
= 28961 1
* 1 3582
+ 28963 127
* 1260 163
+ 142 28965
= 1 28966
= 28966 1
+ 127 28963
spec 12909 28963 12910
= 28966 143
= 28965 1
* 1001 8852
* 1260 9003
= 28974 1
* 1 4868
* 5 28952
= 28977 59
spec 15562 17 15563
refl 28976
law 28980
subst 28978 4868 3582 28979 28981
* 3580 17
* 5 1260
* 28984 1
* 5 4632
= 28985 28986
spec 85 1001 4332
spec 28987 17 28988
* 4341 17
* 4392 127
= 28991 5324
spec 15562 1 15563
refl 28990
law 28994
subst 28992 4341 3580 28993 28995
= 1 28991
spec 25481 1 25482
spec 4395 17 28998
subst 28997 28990 28973 28999 28995
subst 28975 28990 28983 28996 29000
subst 28975 28983 28976 28989 29001
subst 28975 28976 28963 28982 29002
= 28965 4632
refl 28945
law 29005
subst 29004 70 8852 14310 29006
subst 28972 28973 28963 29003 29007
refl 28946
law 29009
subst 28971 28945 28963 29008 29010
subst 28968 28969 28964 28970 29011
subst 28967 28946 28964 29012 29010
= 28961 143
= 28960 1
* 5649 5
= 29016 1
* 17 3580
* 127 28984
= 29019 1
* 8852 1001
spec 18777 1001 18778
* 70 1001
* 163 1260
= 29024 7522
refl 29023
law 29026
subst 29025 70 8852 14310 29027
= 1 29024
spec 4301 1001 18787
subst 29029 29023 29018 29030 29027
subst 29020 29023 29021 29028 29031
subst 29020 29021 28963 29022 29032
* 127 4392
= 29034 330
refl 4349
law 29036
subst 29035 4341 3580 28993 29037
* 5649 1
* 127 4632
= 29039 29040
spec 6500 1001 6501
spec 29041 1 29042
subst 29017 4349 29018 29038 29043
subst 29017 29018 28963 29033 29044
= 28960 64
refl 18648
law 29047
subst 29046 4868 3582 28979 29048
subst 29015 4348 28963 29045 29049
refl 28959
law 29051
subst 29014 18648 28963 29050 29052
subst 28962 28969 28964 28970 29053
subst 28962 28964 28946 29013 29054
+ 142 64
= 27246 29056
= 1 28952
refl 4868
law 29059
subst 29058 4868 709 3008 29060
refl 713
law 29062
subst 29057 709 4868 29061 29063
subst 28958 28959 28946 29055 29064
subst 28957 713 28946 29065 3008
+ 709 8852
= 28954 29067
refl 28951
law 29069
subst 29068 4868 709 3008 29070
subst 28955 711 28946 29066 29071
+ 4361 142
= 1 28954
+ 142 4361
spec 12597 4361 12598
= 28954 12595
= 28953 1
* 3582 5
* 5649 17
= 29080 1
* 17 22449
* 127 18353
= 29083 1
spec 8520 1001 8521
* 69 1001
* 812 1260
= 29087 7522
refl 29086
law 29089
subst 29088 69 4204 8503 29090
= 1 29087
spec 8531 1001 8532
subst 29092 29086 29082 29093 29090
subst 29084 29086 4205 29091 29094
subst 29084 4205 4361 29085 29095
* 17 4259
* 1260 17
* 127 29098
= 29099 330
spec 15562 5 15563
refl 29097
law 29102
subst 29100 4259 22449 29101 29103
spec 29041 5 29042
subst 29081 29097 29082 29104 29105
subst 29081 29082 4361 29096 29106
= 28953 8852
refl 28950
law 29109
subst 29108 4868 3582 28979 29110
subst 29078 29079 4361 29107 29111
subst 29077 28950 4361 29112 29070
subst 28955 29075 29073 29076 29113
subst 29074 28951 29073 29114 29070
= 28937 12595
= 28936 1
* 1001 4204
* 1260 1621
= 29119 1
* 5 4868
* 17 28952
= 29122 70
refl 29121
law 29124
subst 29123 4868 3582 28979 29125
* 22449 17
* 18353 1
* 17 4632
= 29128 29129
spec 4302 1001 4303
spec 29130 17 29131
* 4259 17
* 29098 127
= 29134 5324
refl 29133
law 29136
subst 29135 4259 22449 29101 29137
= 1 29134
* 29098 1
* 1260 70
= 29140 29141
spec 25481 5 25482
spec 29142 17 29143
subst 29139 29133 29118 29144 29137
subst 29120 29133 29127 29138 29145
subst 29120 29127 29121 29132 29146
subst 29120 29121 4361 29126 29147
= 28936 4632
refl 28943
law 29150
subst 29149 69 4204 8503 29151
subst 29117 29118 4361 29148 29152
refl 28944
law 29154
subst 29116 28943 4361 29153 29155
subst 28949 29075 29073 29076 29156
subst 28949 29073 28951 29115 29157
subst 28949 28951 28946 29072 29158
mp 28947 28948 29159
intro 29160
mp 28941 28942 29161
intro 29162
mp 28935 3008 29163
intro 29164
gen 29165
mp 716 3008 29166
intro 29167
dne 29168
mp 28926 3008 29169
intro 29170
gen 29171
mp 719 3008 29172
intro 29173
dne 29174
mp 28918 3008 29175
intro 29176
gen 29177
mp 769 3008 29178
intro 29179
dne 29180
intro 29181
intro 29182
gen 29183
gen 29184
gen 29185
gen 29186
mp 776 28910 29187
intro 29188
spec 27252 1 3008
= 746 744
spec 27240 5 3008
+ 142 7374
= 1 29193
refl 744
law 29195
subst 29194 744 746 3008 29196
mp 29191 29192 29197
intro 29198
mp 27242 29190 29199
intro 29200
mp 27254 3008 29201
intro 29202
gen 29203
mp 749 3008 29204
intro 29205
dne 29206
mp 27245 3008 29207
intro 29208
gen 29209
mp 752 3008 29210
intro 29211
dne 29212
intro 29213
gen 29214
gen 29215
gen 29216
mp 766 29189 29217
intro 29218
= 28622 28911
imp 29220 89
all 29221
imp 29222 89
imp 29223 89
all 29224
imp 29225 89
= 28803 28919
imp 29227 89
all 29228
imp 29229 89
imp 29230 89
all 29231
imp 29232 89
+ 1260 25477
= 29234 28928
imp 29235 89
all 29236
imp 29237 89
imp 29238 89
all 29239
imp 29240 89
* 1438 5
+ 1405 29242
+ 1001 4878
= 29243 29244
imp 29245 89
all 29246
imp 29247 89
imp 29248 89
all 29249
imp 29250 89
* 1405 148
+ 1260 29252
= 29253 28928
imp 29254 89
all 29255
imp 29256 89
spec 29249 150 3008
* 1260 150
+ 1001 29259
* 1260 25
+ 142 29261
= 29260 29262
spec 29255 25 3008
= 29253 1
+ 1001 28952
+ 29266 4392
* 1405 142
+ 1260 29268
* 1405 17
+ 29269 29270
= 29271 1
+ 709 29098
+ 29273 4392
+ 1001 10687
+ 29275 29270
= 29276 1
+ 27257 29098
+ 1001 29270
+ 29279 10687
= 29280 1
+ 28919 29098
+ 709 25477
+ 29283 10687
= 29284 1
+ 18353 142
+ 7522 29286
* 1405 150
+ 709 29288
= 1 29289
= 29289 1
+ 7522 18353
+ 142 29292
* 5 1405
+ 29294 7905
+ 709 29295
= 29296 1
+ 142 18353
+ 7522 29298
+ 709 7905
+ 29294 29300
+ 29294 1
= 29301 29302
spec 12597 18353 12598
refl 29299
law 29305
subst 29303 29298 29286 29304 29306
+ 709 29302
+ 29294 12595
= 29308 29309
spec 12610 7522 12611
spec 29310 18353 29311
subst 29297 29299 29287 29307 29312
= 29289 12595
= 29288 1
* 1260 42
* 1405 10904
= 29317 1
+ 4632 29098
+ 25477 10687
= 29320 1
+ 7522 29098
+ 29294 10687
= 29323 29302
= 4730 5322
spec 66 1260 3008
spec 29325 17 29326
refl 29322
law 29328
subst 29324 29098 18353 29327 29329
+ 1 10687
= 29320 29331
spec 29325 1 29326
refl 29319
law 29334
subst 29332 4632 7522 29333 29335
subst 29321 29322 29292 29330 29336
* 1405 8
+ 25477 4730
= 29338 29339
* 1438 8
+ 29242 4878
= 29341 29342
all 29343
spec 74 1260 3008
spec 29344 1 29345
spec 29340 17 29346
subst 29318 29319 29292 29337 29347
= 29288 4730
spec 10921 1 10922
refl 29261
law 29351
subst 29349 25 42 29350 29352
subst 29315 29316 29292 29348 29353
refl 29262
law 29355
subst 29314 29261 29292 29354 29356
subst 29291 29293 29287 29313 29357
subst 29290 29262 29287 29358 29356
+ 7522 142
+ 29360 18353
+ 29294 709
+ 29362 7905
= 29363 1
+ 29362 1
= 29365 29309
+ 18405 5
+ 29367 1
+ 18405 8
= 29368 29369
all 29370
spec 23 7522 3008
spec 29371 142 29372
spec 29366 18353 29373
subst 29364 29299 29287 29307 29374
+ 29360 29098
+ 29362 10687
= 29377 29365
refl 29376
law 29379
subst 29378 29098 18353 29327 29380
= 29284 29331
= 29283 1
+ 142 7522
spec 12597 7522 12598
= 29283 12595
refl 28919
law 29387
subst 29386 4632 7522 29333 29388
subst 29383 29384 29360 29385 29389
refl 29282
law 29391
subst 29382 28919 29360 29390 29392
subst 29285 29376 29361 29381 29393
subst 29285 29361 29287 29375 29394
subst 29285 29287 29262 29359 29395
= 29280 29331
refl 29278
law 29398
subst 29397 27257 28919 3008 29399
subst 29281 29282 29262 29396 29400
+ 18353 709
+ 28984 29402
= 1 29280
+ 28984 709
+ 29405 18353
+ 18383 1001
+ 29407 7905
= 29408 1
+ 709 18353
+ 28984 29410
+ 1001 7905
+ 18383 29412
+ 18383 1
= 29413 29414
spec 22696 18353 22697
refl 29411
law 29417
subst 29415 29410 29402 29416 29418
+ 29407 1
+ 18383 12607
= 29420 29421
* 127 1438
+ 29423 5
+ 29424 1
+ 29423 8
= 29425 29426
all 29427
spec 23 28984 3008
spec 29428 709 29429
spec 29422 18353 29430
subst 29409 29411 29403 29419 29431
+ 29405 29098
+ 29407 10687
= 29434 29420
refl 29433
law 29436
subst 29435 29098 18353 29327 29437
= 29279 1
+ 709 28984
spec 22696 28984 22697
= 29279 12607
spec 29325 5 29326
refl 27257
law 29444
subst 29442 4392 28984 29443 29445
subst 29439 29440 29405 29441 29446
subst 29397 27257 29405 29447 29399
subst 29281 29433 29406 29438 29448
subst 29281 29406 29403 29432 29449
subst 29404 29278 29403 29450 29399
+ 29402 28984
+ 7905 1001
+ 29453 18383
= 29454 1
+ 18353 29405
+ 7905 29414
+ 7905 1
+ 18383 29458
= 29457 29459
* 142 1438
+ 29461 8
+ 29461 1
+ 5 29463
= 29462 29464
all 29465
spec 34 18353 3008
spec 29466 28984 29467
spec 29460 709 29468
+ 18353 29440
+ 1001 18383
+ 7905 29471
= 29472 29458
refl 29470
law 29474
subst 29473 29440 29405 29441 29475
+ 29453 1
+ 7905 12607
= 29477 29478
+ 29461 5
+ 29480 1
= 29481 29462
all 29482
spec 23 18353 3008
spec 29483 709 29484
spec 29479 28984 29485
subst 29455 29470 29456 29476 29486
subst 29455 29456 29403 29469 29487
+ 29402 4392
+ 29453 29270
= 29490 29477
refl 29489
law 29492
subst 29491 4392 28984 29443 29493
+ 1 29270
= 29276 29495
= 29275 1
= 29275 12607
refl 29273
law 29499
subst 29498 29098 18353 29327 29500
subst 29497 29410 29402 29416 29501
refl 29274
law 29503
subst 29496 29273 29402 29502 29504
subst 29277 29489 29452 29494 29505
subst 29277 29452 29403 29488 29506
subst 29277 29403 29278 29451 29507
subst 29277 29278 29262 29401 29508
= 29271 29495
refl 29267
law 29511
subst 29510 29266 29273 3008 29512
subst 29272 29274 29262 29509 29513
+ 5649 1001
+ 28984 29515
= 1 29271
+ 29515 28984
* 142 1405
+ 29519 1260
+ 29520 18383
= 29521 1
+ 28984 1001
+ 5649 29523
+ 29519 29414
+ 29519 1
+ 18383 29526
= 29525 29527
+ 7838 8
+ 7838 1
+ 5 29530
= 29529 29531
all 29532
spec 34 5649 3008
spec 29533 28984 29534
spec 29528 1001 29535
+ 1001 28984
+ 5649 29537
+ 1260 18383
+ 29519 29539
= 29540 29526
+ 1 1260
= 17766 29542
spec 15 1001 3008
spec 29543 28984 29544
refl 29538
law 29546
subst 29541 29537 29523 29545 29547
+ 29520 1
+ 29519 17766
= 29549 29550
+ 7838 5
+ 29552 1
= 29553 29529
all 29554
spec 23 5649 3008
spec 29555 1001 29556
spec 29551 28984 29557
subst 29522 29538 29524 29548 29558
subst 29522 29524 29516 29536 29559
+ 29515 4392
+ 29520 29270
= 29562 29549
refl 29561
law 29564
subst 29563 4392 28984 29443 29565
= 29269 1
+ 1001 5649
spec 29543 5649 29544
= 29269 17766
spec 29325 127 29326
refl 29266
law 29572
subst 29570 28952 5649 29571 29573
subst 29567 29568 29515 29569 29574
subst 29510 29266 29515 29575 29512
subst 29272 29561 29518 29566 29576
subst 29272 29518 29516 29560 29577
subst 29517 29267 29516 29578 29512
+ 28984 5649
+ 1001 29580
+ 18383 29519
+ 1260 29582
= 29583 1
+ 28984 29568
+ 1260 29519
+ 18383 29586
= 29587 29414
refl 29585
law 29589
subst 29588 29568 29515 29569 29590
+ 1260 29414
+ 18383 17766
= 29592 29593
+ 1405 8
+ 5 17775
= 29595 29596
all 29597
spec 34 1001 3008
spec 29598 28984 29599
spec 29594 5649 29600
subst 29584 29585 29516 29591 29601
= 29253 17766
= 29252 1
* 1260 10904
* 1405 12583
= 29606 1
+ 4392 28952
+ 29270 29268
= 29609 1
+ 28984 28952
+ 18383 29268
= 29612 29414
refl 29611
law 29614
subst 29613 28952 5649 29571 29615
+ 1 29268
= 29609 29617
refl 29608
law 29619
subst 29618 4392 28984 29443 29620
subst 29610 29611 29580 29616 29621
* 1405 25
+ 29270 4730
= 29623 29624
spec 29344 5 29345
spec 29625 127 29626
subst 29607 29608 29580 29622 29627
= 29252 4730
spec 12909 5 12910
refl 29259
law 29631
subst 29629 150 10904 29630 29632
subst 29604 29605 29580 29628 29633
refl 29260
law 29635
subst 29603 29259 29580 29634 29636
subst 29265 29581 29516 29602 29637
subst 29265 29516 29267 29579 29638
subst 29265 29267 29262 29514 29639
mp 29263 29264 29640
intro 29641
mp 29257 29258 29642
intro 29643
mp 29251 3008 29644
intro 29645
gen 29646
mp 28922 3008 29647
intro 29648
dne 29649
mp 29241 3008 29650
intro 29651
gen 29652
mp 28925 3008 29653
intro 29654
dne 29655
mp 29233 3008 29656
intro 29657
gen 29658
mp 716 3008 29659
intro 29660
dne 29661
mp 29226 3008 29662
intro 29663
gen 29664
mp 719 3008 29665
intro 29666
dne 29667
intro 29668
intro 29669
gen 29670
gen 29671
gen 29672
gen 29673
mp 742 29219 29674
intro 29675
+ 127 161
= 745 29677
imp 29678 89
all 29679
imp 29680 89
= 745 161
imp 29682 89
all 29683
imp 29684 89
= 712 12666
imp 29686 89
all 29687
imp 29688 89
imp 29689 10716
imp 11487 29690
= 4341 18
imp 29692 89
all 29693
imp 29694 89
imp 29695 10594
imp 5721 29696
all 29697
spec 695 127 3008
spec 29698 17 29699
spec 29691 163 29700
= 163 163
spec 29683 5 3008
refl 163
law 29704
mp 29702 29703 29705
intro 29706
mp 29685 29701 29707
= 330 697
spec 29679 1 3008
= 743 1
= 1 29677
refl 697
law 29713
subst 29712 697 698 3008 29714
+ 0 743
= 1 29716
= 29716 1
+ 0 5324
spec 3 5324 3008
= 29716 2
refl 698
law 29722
subst 29721 330 5324 9018 29723
subst 29718 29719 5324 29720 29724
subst 29717 698 5324 29725 29723
subst 29711 5324 698 29726 9018
subst 29711 698 697 29715 29727
mp 29709 29710 29728
intro 29729
mp 29681 29708 29730
mp 770 3008 29731
intro 29732
gen 29733
mp 701 3008 29734
intro 29735
dne 29736
mp 334 3008 29737
intro 29738
gen 29739
mp 704 3008 29740
intro 29741
dne 29742
intro 29743
gen 29744
gen 29745
mp 708 29676 29746
intro 29747
= 330 11239
imp 29749 89
all 29750
imp 29751 89
= 745 18
imp 29753 89
all 29754
imp 29755 89
imp 29756 18590
imp 16818 29757
= 712 18
imp 29759 89
all 29760
imp 29761 89
imp 29762 11487
imp 14495 29763
all 29764
spec 690 17 3008
spec 29765 1 29766
spec 29758 5 29767
mp 338 29768 3008
subst 18590 8 13 13724 3008
mp 29752 29769 29770
intro 29771
intro 29772
gen 29773
gen 29774
gen 29775
mp 696 29748 29776
intro 29777
= 712 127
imp 29779 89
all 29780
imp 29781 89
+ 2022 1
= 29783 142
imp 29784 89
all 29785
imp 29786 89
spec 102 142 3008
subst 5721 0 17 13450 29788
intro 29789
= 128 0
imp 29791 89
all 29792
imp 29793 89
spec 560 17 3008
+ 11171 1
+ 0 142
= 29796 29797
imp 29798 89
all 29799
imp 29800 89
+ 0 5
= 12667 29802
imp 29803 89
all 29804
imp 29805 89
= 143 0
imp 29807 89
all 29808
imp 29809 89
imp 29806 29810
+ 1225 1
= 29812 18
imp 29813 89
all 29814
imp 29815 89
imp 29816 20679
all 29817
spec 181 17 3008
spec 29818 0 29819
spec 29811 127 29820
= 29783 29797
imp 29822 89
all 29823
imp 29824 89
= 29796 2022
imp 29826 89
all 29827
imp 29828 89
+ 11201 1
= 29830 15252
imp 29831 89
all 29832
imp 29833 89
+ 15252 1
= 29835 5
imp 29836 89
all 29837
imp 29838 89
= 29830 5
imp 29840 89
all 29841
imp 29842 89
imp 29839 29843
imp 29834 29844
+ 0 127
+ 709 1001
+ 29847 1
= 29848 17
imp 29849 89
all 29850
imp 29851 89
= 29848 5
imp 29853 89
all 29854
imp 29855 89
imp 123 29856
imp 29852 29857
all 29858
+ 17 127
spec 140 29860 3008
spec 29859 2421 29861
spec 29845 29846 29862
= 29860 2421
= 11171 1
imp 29865 29843
spec 125 29860 3008
spec 29866 2421 29867
= 1 2022
spec 12909 17 12910
refl 2421
law 29871
subst 29869 2421 29860 29870 29872
mp 29864 29868 29873
mp 29829 29863 29874
= 143 29797
imp 29876 89
all 29877
imp 29878 89
= 29835 709
imp 29880 89
all 29881
imp 29882 89
imp 20430 29839
imp 29883 29884
+ 15990 1
= 29886 17
imp 29887 89
all 29888
imp 29889 89
= 29886 5
imp 29891 89
all 29892
imp 29893 89
imp 123 29894
imp 29890 29895
all 29896
spec 140 2421 3008
spec 29897 127 29898
spec 29885 29846 29899
mp 29787 29900 3008
= 127 29846
spec 22110 29846 22111
= 1 29797
spec 3 127 3008
refl 29846
law 29906
subst 29904 29846 127 29905 29907
mp 29902 29903 29908
mp 29879 29901 29909
mp 29825 29875 29910
mp 29801 29821 29911
mp 29794 29795 29912
mp 615 29790 29913
intro 29914
= 27671 142
imp 29916 89
all 29917
imp 29918 89
= 29783 710
imp 29920 89
all 29921
imp 29922 89
= 29835 4868
imp 29924 89
all 29925
imp 29926 89
+ 4868 1
= 29928 5
imp 29929 89
all 29930
imp 29931 89
imp 29932 29839
imp 29927 29933
spec 29897 745 29898
spec 29934 127 29935
= 2421 745
= 2022 1
imp 29938 29839
spec 125 2421 3008
spec 29939 745 29940
= 1 710
refl 745
law 29943
subst 29942 745 2421 3008 29944
mp 29937 29941 29945
mp 29923 29936 29946
= 27462 142
imp 29948 89
all 29949
imp 29950 89
= 27671 7374
imp 29952 89
all 29953
imp 29954 89
= 29928 18275
imp 29956 89
all 29957
imp 29958 89
+ 18275 1
= 29960 5
imp 29961 89
all 29962
imp 29963 89
imp 29964 29932
imp 29959 29965
+ 28952 1
= 29967 17
imp 29968 89
all 29969
imp 29970 89
= 29967 5
imp 29972 89
all 29973
imp 29974 89
imp 123 29975
imp 29971 29976
all 29977
spec 140 745 3008
spec 29978 743 29979
spec 29966 127 29980
= 12595 709
imp 29982 89
all 29983
imp 29984 89
= 12607 1001
imp 29986 89
all 29987
imp 29988 89
= 29928 4259
imp 29990 89
all 29991
imp 29992 89
imp 123 29993
imp 29989 29994
= 17766 1260
imp 29996 89
all 29997
imp 29998 89
+ 29098 1
= 30000 4392
imp 30001 89
all 30002
imp 30003 89
imp 123 30004
imp 29999 30005
all 30006
= 17775 127
imp 30008 89
all 30009
imp 30010 89
+ 29270 1
= 30012 163
imp 30013 89
all 30014
imp 30015 89
imp 123 30016
imp 30011 30017
all 30018
all 30019
spec 172 142 3008
spec 30020 142 30021
spec 30007 1 30022
spec 29995 5 30023
spec 107 142 3008
mp 29985 30024 30025
imp 1085 1081
spec 221 5 3008
spec 30027 1 30028
mp 215 30029 3008
mp 219 30026 30030
mp 29955 29981 30031
= 743 127
= 7374 1
imp 30034 29964
spec 125 743 3008
spec 30035 127 30036
mp 30033 30037 3008
mp 29951 30032 30038
mp 29919 29947 30039
mp 29787 29915 30040
mp 29782 3008 30041
intro 30042
= 4341 142
imp 30044 89
all 30045
imp 30046 89
spec 30045 1 3008
= 27238 2022
= 23046 12908
= 4259 142
imp 30050 30051
+ 1 29098
= 30053 13
= 29098 5
imp 30054 30055
all 30056
spec 46 712 3008
spec 30057 127 30058
spec 30052 142 30059
= 28622 1
+ 18275 4259
= 30062 1
* 1001 150
= 30064 1
= 30064 4341
refl 13172
law 30067
subst 30066 25 5 3008 30068
subst 30065 710 2022 3008 30069
= 1 30064
* 1001 128
+ 18275 4341
= 30072 30073
* 1260 8
+ 4392 4632
= 30075 30076
all 30077
spec 74 709 3008
spec 30078 17 30079
spec 30074 1 30080
subst 30071 13172 13173 30081 30068
subst 30063 13172 2022 30070 30082
= 28622 23046
subst 18465 7374 142 3008 18467
refl 27238
law 30086
subst 30084 142 7374 30085 30087
subst 30061 13173 2022 30083 30088
mp 30049 30060 30089
mp 29779 30048 30090
intro 30091
mp 30047 3008 30092
intro 30093
gen 30094
mp 122 3008 30095
intro 30096
dne 30097
mp 29782 3008 30098
intro 30099
mp 215 30043 30100
intro 30101
dne 30102
mp 29782 3008 30103
intro 30104
gen 30105
mp 13145 3008 30106
intro 30107
dne 30108
mp 16818 3008 30109
intro 30110
gen 30111
mp 333 3008 30112
intro 30113
dne 30114
intro 30115
intro 30116
gen 30117
gen 30118
gen 30119
mp 691 29778 30120
intro 30121
mp 666 3008 3008
intro 30123
intro 30124
mp 668 3008 30125
intro 30126
dne 30127
mp 665 30128 9339
intro 30129
dne 30130
mp 258 3008 30131
mp 668 3008 28673
intro 30133
dne 30134
mp 510 3008 30135
mp 1655 3008 3008
intro 30137
intro 30138
mp 1657 18266 30139
intro 30140
dne 30141
spec 1654 1 30142
mp 660 30143 3008
mp 510 30144 3008
intro 30145
intro 30146
gen 30147
mp 672 30136 30148
intro 30149
mp 675 30132 30150
intro 30151
intro 30152
gen 30153
gen 30154
gen 30155
mp 682 30122 30156
intro 30157
imp 633 89
all 30159
imp 30160 89
imp 27458 89
all 30162
imp 30163 89
spec 30162 1 3008
imp 817 27458
imp 878 27485
all 30167
imp 27578 27511
all 30169
all 30170
spec 637 127 3008
spec 30171 17 30172
spec 30168 5 30173
spec 30166 1 30174
mp 605 30175 3008
mp 633 30165 30176
intro 30177
mp 30164 3008 30178
intro 30179
gen 30180
mp 607 3008 30181
intro 30182
dne 30183
mp 30161 3008 30184
intro 30185
gen 30186
mp 610 28420 30187
intro 30188
dne 30189
mp 654 3008 30190
intro 30191
= 5 5
imp 206 30193
+ 59 17
= 30195 17
imp 30196 89
all 30197
imp 30198 89
imp 30199 89
imp 201 30200
imp 30201 89
imp 302 30202
imp 30203 89
imp 30194 30204
imp 30205 89
spec 652 5 3008
intro 9395
mp 30194 3008 30208
mp 30203 30209 28483
intro 30210
mp 30206 30207 30211
intro 30212
mp 654 3008 30213
intro 30214
mp 207 30192 30215
intro 30216
dne 30217
gen 30218
gen 30219
mp 656 30158 30220
intro 30221
mp 617 3008 28512
mp 600 3008 28506
spec 624 5 3008
mp 604 3008 27593
intro 30226
dne 30227
mp 602 30225 30228
intro 30229
mp 626 30224 30230
intro 30231
intro 30232
mp 630 30223 30233
intro 30234
intro 30235
gen 30236
gen 30237
gen 30238
gen 30239
mp 638 30222 30240
intro 30241
imp 27369 89
all 30243
imp 30244 89
imp 27382 89
all 30246
imp 30247 89
+ 25633 5
= 30249 142
imp 30250 89
all 30251
imp 30252 89
imp 30253 89
imp 3006 30254
imp 30255 89
imp 30256 89
all 30257
spec 595 1 3008
spec 594 17 30259
+ 5610 1
= 30261 709
imp 30262 89
imp 24094 30263
imp 30264 89
imp 30265 89
all 30266
imp 30267 89
imp 30268 89
all 30269
imp 30270 89
+ 845 1
= 30272 1001
imp 30273 89
imp 24180 30274
imp 30275 89
imp 30276 89
all 30277
imp 30278 89
imp 30279 89
all 30280
imp 30281 89
spec 30280 1 3008
imp 1302 30251
imp 30284 89
spec 30266 5 3008
mp 30250 21915 3008
intro 30287
mp 30285 30286 30288
intro 30289
mp 30268 30283 30290
intro 30291
mp 30282 3008 30292
intro 30293
gen 30294
mp 30252 3008 30295
intro 30296
dne 30297
intro 30298
mp 30253 3008 3008
intro 30300
intro 30301
mp 30255 3008 30302
intro 30303
dne 30304
mp 30253 30299 30305
intro 30306
mp 3006 3008 3008
intro 30308
intro 30309
mp 30255 3008 30310
intro 30311
dne 30312
mp 3006 30307 30313
intro 30314
mp 30256 30315 3008
mp 30271 3008 30316
intro 30317
gen 30318
mp 30258 30260 30319
intro 30320
dne 30321
subst 30248 208 5 25650 30322
mp 30245 3008 30323
intro 30324
gen 30325
mp 211 25632 30326
intro 30327
dne 30328
intro 30329
gen 30330
gen 30331
mp 614 30242 30332
intro 30333
= 584 183
imp 30335 89
all 30336
imp 30337 89
imp 30338 89
imp 582 30339
imp 30340 89
imp 30341 89
all 30342
imp 30343 89
imp 594 30344
all 30345
= 30249 0
imp 30347 89
all 30348
imp 30349 89
imp 30350 89
imp 3006 30351
imp 30352 89
imp 30353 89
all 30354
imp 30355 89
ind 594
+ 58 0
= 30358 0
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
imp 577 30363
imp 30364 89
spec 30354 0 3008
* 208 0
+ 30367 0
= 30368 0
spec 30360 0 3008
* 6 0
+ 30371 0
= 30372 1
mul0 208
law 30374
add0 30367
law 30376
subst 30373 30367 0 30375 30377
mp 30369 30370 30378
intro 30379
mp 30362 26505 30380
intro 30381
mp 30365 30366 30382
intro 30383
mp 30356 30357 30384
+ 848 5
= 30386 394
imp 30387 89
all 30388
imp 30389 89
imp 30390 89
imp 24094 30391
imp 30392 89
imp 30393 89
all 30394
imp 30395 89
mp 588 3008 3008
intro 30397
intro 30398
mp 590 3008 30399
intro 30400
dne 30401
+ 21745 5
= 30403 434
imp 30404 89
all 30405
imp 30406 89
imp 30407 89
imp 24180 30408
imp 30409 89
imp 30410 89
all 30411
imp 30412 89
= 6 394
imp 30414 89
= 15065 434
imp 30416 89
all 30417
imp 30418 89
+ 848 183
= 30420 394
imp 30421 89
all 30422
imp 30423 89
imp 30424 89
imp 30419 30425
imp 30426 89
spec 30411 6 3008
imp 10947 89
imp 30429 15090
imp 3035 30430
spec 225 6 3008
spec 30431 394 30432
mp 20877 30433 3008
mp 30415 30434 3008
mp 30419 3008 30435
+ 583 6
= 30437 183
spec 30422 1 3008
+ 845 183
= 30440 1
s 584
s 21731
= 30443 208
refl 30442
law 30445
subst 30444 584 17 3008 30446
addS 583 5
law 30448
subst 30441 30442 183 30447 30449
mp 30438 30439 30450
intro 30451
mp 30424 30436 30452
intro 30453
mp 30427 30428 30454
intro 30455
mp 30413 3008 30456
intro 30457
+ 848 0
= 30459 394
imp 30460 89
all 30461
imp 30462 89
imp 30463 89
imp 22131 30464
imp 30465 89
spec 30411 0 3008
spec 577 127 3008
mp 22131 3008 30468
* 394 208
+ 30470 0
= 30471 183
spec 30461 208 3008
+ 28305 0
= 30474 1
+ 583 394
= 28150 1
+ 64 1
+ 64 183
= 30478 30479
= 1 434
subst 10908 6 394 3008 10910
refl 394
law 30483
subst 30481 394 6 30482 30484
+ 58 6
refl 30486
law 30487
subst 30480 6 394 30485 30488
subst 30477 30437 183 30450 30489
mulS 394 1
law 30491
add0 30470
law 30493
subst 30475 30470 30476 30492 30494
subst 30475 30476 183 30490 30495
mp 30472 30473 30496
intro 30497
mp 30463 30469 30498
intro 30499
mp 30466 30467 30500
intro 30501
mp 30413 3008 30502
intro 30503
mp 30415 30458 30504
intro 30505
dne 30506
mp 30413 3008 30507
intro 30508
gen 30509
mp 587 30402 30510
intro 30511
dne 30512
intro 30513
mp 590 3008 21899
intro 30515
dne 30516
mp 582 30514 30517
mp 30396 3008 30518
intro 30519
gen 30520
mp 593 3008 30521
intro 30522
dne 30523
intro 30524
gen 30525
mp 30346 30385 30526
gen 30527
mp 596 30334 30528
intro 30529
gen 28502
mp 578 30530 30531
intro 30532
spec 213 1 3008
mp 207 30534 28481
intro 30535
gen 30536
mp 573 30533 30537
intro 30538
mp 102 3008 18735
spec 92 1 3008
mp 92 3008 30541
gen 10001
mp 564 30542 30543
intro 30544
mp 567 30540 30545
intro 30546
gen 30547
mp 571 30539 30548
intro 30549
spec 229 1 3008
spec 228 0 30551
mp 559 30552 3008
mp 112 30553 3043
intro 30554
gen 30555
mp 561 30550 30556
intro 30557
+ 968 1
= 30559 69
imp 30560 89
all 30561
imp 30562 89
= 7 968
imp 30564 89
all 30565
imp 30566 89
= 184 17621
imp 30568 89
all 30569
imp 30570 89
+ 17621 1
= 30572 5
imp 30573 89
all 30574
imp 30575 89
imp 30576 201
imp 30571 30577
s 55
spec 3038 30579 3039
spec 30578 59 30580
= 208 30579
spec 14102 30579 14103
= 1 968
= 968 1
= 968 208
refl 30579
law 30587
subst 30586 55 1 9425 30588
subst 30585 208 11824 11842 30589
subst 30585 11824 298 11826 30590
subst 30584 30579 298 30591 30588
subst 11823 298 30579 30592 11843
mp 30582 30583 30593
mp 30567 30581 30594
= 601 69
imp 30596 89
all 30597
imp 30598 89
= 30572 812
imp 30600 89
all 30601
imp 30602 89
= 813 5
imp 30604 89
all 30605
imp 30606 89
imp 30607 30576
imp 30603 30608
+ 18118 1
= 30610 17
imp 30611 89
all 30612
imp 30613 89
= 30610 5
imp 30615 89
all 30616
imp 30617 89
imp 123 30618
imp 30614 30619
all 30620
spec 140 30579 3008
spec 30621 59 30622
spec 30609 59 30623
= 30572 163
imp 30625 89
all 30626
imp 30627 89
imp 123 30628
imp 443 30629
imp 1959 30630
= 30572 743
imp 30632 89
all 30633
imp 30634 89
imp 123 30635
imp 443 30636
imp 2557 30637
all 30638
all 30631
all 30640
spec 455 51 3008
spec 30641 5 30642
spec 30639 1 30643
spec 30631 1 30644
mp 428 3008 3008
intro 30646
intro 30647
mp 520 3008 30648
intro 30649
dne 30650
mp 428 30645 30651
mp 302 30652 28419
mp 107 30653 24054
mp 30563 30624 30654
= 59 59
= 69 1
imp 30657 30607
spec 125 59 3008
spec 30658 59 30659
mp 30656 30660 9322
mp 30599 30655 30661
mp 30563 30595 30662
intro 30663
intro 30664
gen 30665
gen 30666
mp 556 30558 30667
intro 30668
imp 317 547
all 30670
all 30671
imp 3006 547
spec 30671 208 3008
spec 30673 1 30674
mp 3002 30675 3011
gen 30676
intro 30677
all 30673
imp 30671 30679
all 30680
imp 3021 547
all 30682
ind 30671
mp 30683 30684 3049
spec 328 1 3008
imp 16306 254
imp 302 30687
spec 225 51 3008
spec 30688 1 30689
mp 302 30690 28419
refl 51
law 30692
subst 259 51 1 3008 30693
mp 259 3008 30694
intro 30695
mp 16306 30691 30696
mp 254 30686 30697
mp 268 30698 3008
imp 267 511
imp 30700 89
imp 30701 89
all 30702
imp 30703 89
imp 600 547
spec 30705 1 3008
mp 317 30706 3008
spec 16307 1 16308
mp 254 30708 3008
mp 16305 30709 9364
intro 30710
mp 260 30707 30711
imp 660 89
imp 267 30713
imp 30714 89
imp 30715 89
all 30716
imp 30717 89
spec 30716 1 3008
imp 338 291
imp 1652 30720
spec 341 5 17118
spec 30721 17 30722
mp 258 30723 3008
mp 1652 30724 3008
mp 510 9345 30725
intro 30726
mp 30701 30719 30727
intro 30728
intro 30729
mp 258 30730 9342
intro 30731
mp 267 30732 9350
intro 30733
mp 543 30734 3008
mp 30718 3008 30735
intro 30736
gen 30737
mp 545 30712 30738
intro 30739
dne 30740
intro 30741
mp 317 3008 3008
intro 30743
intro 30744
mp 319 3008 30745
intro 30746
dne 30747
mp 317 30742 30748
intro 30749
mp 254 3008 3008
intro 30751
intro 30752
mp 319 3008 30753
intro 30754
dne 30755
mp 254 30750 30756
intro 30757
mp 320 3008 3008
intro 30759
intro 30760
mp 322 3008 30761
intro 30762
dne 30763
mp 320 30758 30764
intro 30765
mp 322 3008 9339
intro 30767
dne 30768
mp 258 30766 30769
intro 30770
mp 323 30771 3008
mp 30704 3008 30772
intro 30773
gen 30774
mp 325 30699 30775
intro 30776
dne 30777
mp 546 3008 30778
intro 30779
imp 92 89
imp 267 30781
imp 30782 89
spec 544 1 3008
mp 92 9345 30541
intro 30785
mp 30783 30784 30786
intro 30787
mp 546 3008 30788
intro 30789
mp 268 30780 30790
intro 30791
dne 30792
mp 546 3008 30793
intro 30794
* 249 1
= 30796 5
imp 30797 89
all 30798
imp 30799 89
imp 30800 89
imp 541 30801
imp 30802 89
spec 544 249 3008
mp 541 3008 3008
spec 102 249 3008
subst 30800 0 1 9656 30806
mp 30800 30805 30807
intro 30808
mp 30803 30804 30809
intro 30810
mp 546 3008 30811
intro 30812
mp 207 30795 30813
intro 30814
dne 30815
intro 30816
intro 30817
imp 811 547
spec 30819 1 3008
mp 600 30820 9765
intro 30821
gen 30822
mp 30671 30818 30823
intro 30824
gen 30825
intro 30826
gen 30827
mp 30681 30685 30828
mp 30672 30678 30829
mp 548 30669 30830
intro 30831
= 8 51
imp 30833 89
all 30834
imp 30835 89
imp 534 89
imp 30836 30837
imp 254 30838
all 30839
s 249
+ 30841 1
* 249 249
= 30842 30843
imp 30844 89
all 30845
imp 30846 89
= 30842 368
imp 30848 89
all 30849
imp 30850 89
imp 219 30837
imp 254 30852
all 30853
imp 30854 541
imp 30851 30855
imp 530 30856
spec 525 249 3008
spec 30857 51 30858
+ 249 0
= 30860 249
spec 528 0 3008
= 30860 1
+ 51 51
= 1 30864
= 30864 1
s 26869
= 30867 208
refl 30867
law 30869
subst 30868 26869 51 26882 30870
addS 51 0
law 30872
subst 30866 30867 249 30871 30873
refl 30864
law 30875
subst 30865 30864 249 30874 30876
refl 249
law 30878
subst 535 249 30864 30877 30879
+ 30864 0
add0 30864
law 30882
= 30860 11829
refl 30860
law 30885
subst 30884 249 30864 30877 30886
subst 30863 30881 30864 30883 30887
subst 30863 30864 249 30880 30888
mp 30861 30862 30889
intro 30890
mp 530 30859 30891
+ 30841 51
= 30893 30843
spec 30845 51 3008
= 30893 1
+ 51 30864
+ 51 30897
= 1 30843
= 30843 1
* 30864 30864
= 30901 1
+ 30864 30864
+ 30864 1
= 30904 14634
spec 13601 51 13602
spec 30905 30864 30906
* 51 30864
+ 30908 30908
= 30909 1
+ 30864 30908
= 30911 30904
= 30908 1
+ 350 350
= 30914 1
+ 51 350
= 30916 298
refl 30916
law 30918
subst 30917 350 51 13648 30919
+ 1 350
= 30914 30921
refl 30914
law 30923
subst 30922 350 51 13648 30924
subst 30915 30916 30864 30920 30925
spec 13655 51 13661
subst 30913 30914 30864 30926 30927
refl 30911
law 30929
subst 30912 30908 30864 30928 30930
+ 1 30908
= 30909 30932
refl 30909
law 30934
subst 30933 30908 30864 30928 30935
subst 30910 30911 30903 30931 30936
* 30864 1
+ 55 55
= 30938 30939
spec 10940 51 10941
spec 30940 30864 30941
subst 30902 30909 30903 30937 30942
subst 30902 30903 30898 30907 30943
* 30864 249
= 30945 30938
refl 30945
law 30947
subst 30946 249 30864 30877 30948
* 1 249
= 30843 30950
refl 30843
law 30952
subst 30951 249 30864 30877 30953
subst 30900 30945 30901 30949 30954
subst 30900 30901 30898 30944 30955
subst 30899 30843 30898 30956 30953
+ 30897 51
= 30958 1
+ 30864 51
+ 51 30960
= 30961 298
spec 30905 51 30906
refl 30961
law 30964
subst 30962 30960 30897 30963 30965
+ 30897 1
+ 51 30904
= 30967 30968
spec 13601 30864 13602
spec 30969 51 30970
subst 30959 30961 30898 30966 30971
= 30893 11824
= 30841 1
s 30864
= 1 30960
= 30960 1
s 30881
= 30978 208
refl 30978
law 30980
subst 30979 30881 30864 30883 30981
addS 30864 0
law 30983
subst 30977 30978 30975 30982 30984
refl 30960
law 30986
subst 30976 30960 30975 30985 30987
= 30841 208
refl 30841
law 30990
subst 30989 249 30864 30877 30991
subst 30974 30975 30960 30988 30992
subst 30974 30960 30897 30963 30993
refl 30893
law 30995
subst 30973 30841 30897 30994 30996
subst 30896 30958 30898 30972 30997
subst 30896 30898 30843 30957 30998
mp 30894 30895 30999
intro 31000
mp 30847 30892 31001
= 250 51
imp 31003 89
all 31004
imp 31005 89
spec 196 51 3008
imp 123 254
imp 428 31008
all 31009
spec 140 249 3008
spec 31010 1 31011
spec 31009 51 31012
mp 254 31013 3008
mp 30836 31014 3008
mp 31006 31007 31015
intro 31016
intro 31017
intro 31018
gen 31019
mp 30840 31002 31020
mp 541 30832 31021
intro 31022
= 374 142
imp 31024 89
all 31025
imp 31026 89
= 435 368
imp 31028 89
all 31029
imp 31030 89
imp 31031 89
imp 31027 31032
imp 31033 89
imp 31034 123
all 31035
imp 31036 511
imp 254 31037
all 31038
imp 31039 89
imp 428 31040
imp 31041 89
imp 521 31042
imp 31042 521
imp 31044 89
imp 31043 31045
spec 505 5 3008
mp 31044 3008 3008
intro 31048
intro 31049
mp 31046 31047 31050
intro 31051
dne 31052
imp 1081 30713
imp 254 31054
spec 31055 1 3008
mp 254 31056 3008
imp 3035 89
imp 31058 1081
spec 363 5 3008
spec 31059 1 31060
imp 31034 89
all 31062
spec 416 17 3008
= 435 142
imp 31065 89
all 31066
imp 31067 89
spec 196 127 3008
* 394 394
+ 31070 1
= 31071 142
imp 31072 89
all 31073
imp 31074 89
= 435 31070
imp 31076 89
all 31077
imp 31078 89
* 434 434
= 2859 31080
imp 31081 89
all 31082
imp 31083 89
+ 31080 1
= 31085 5
imp 31086 89
all 31087
imp 31088 89
imp 31089 28049
imp 31084 31090
= 2809 17
imp 31092 89
all 31093
imp 31094 89
= 2809 5
imp 31096 89
all 31097
imp 31098 89
imp 123 31099
imp 31095 31100
all 31101
* 183 183
spec 140 394 3008
spec 31102 31103 31104
spec 31091 127 31105
mp 31079 31106 3008
= 31071 365
imp 31108 89
all 31109
imp 31110 89
= 31085 470
imp 31112 89
all 31113
imp 31114 89
= 471 5
imp 31116 89
all 31117
imp 31118 89
imp 31119 31089
imp 31115 31120
* 840 840
+ 31122 1
= 31123 17
imp 31124 89
all 31125
imp 31126 89
= 31123 5
imp 31128 89
all 31129
imp 31130 89
imp 123 31131
imp 31127 31132
all 31133
spec 140 31103 3008
spec 31134 25646 31135
spec 31121 127 31136
= 31085 69
imp 31138 89
all 31139
imp 31140 89
imp 17789 31141
imp 17785 31142
= 2859 127
imp 31144 89
all 31145
imp 31146 89
= 28191 163
imp 31148 89
all 31149
imp 31150 89
imp 123 31151
imp 31147 31152
all 31153
= 2809 127
imp 31155 89
all 31156
imp 31157 89
= 28260 163
imp 31159 89
all 31160
imp 31161 89
imp 123 31162
imp 31158 31163
all 31164
all 31165
spec 172 183 3008
spec 31166 1 31167
spec 31154 183 31168
spec 31143 1 31169
imp 136 17789
imp 439 31171
= 2859 17
imp 31173 89
all 31174
imp 31175 89
imp 123 28049
imp 31176 31177
all 31178
spec 140 183 3008
spec 31179 5 31180
spec 31172 1 31181
mp 3031 31182 3008
= 374 709
imp 31184 89
all 31185
imp 31186 89
= 2859 368
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
imp 31187 31192
imp 31193 89
imp 31194 136
spec 31195 1 3008
mp 31034 31196 3008
mp 123 31183 31197
mp 3035 31170 31198
mp 3035 31199 31198
mp 31111 31137 31200
mp 31027 3008 3008
intro 31202
intro 31203
mp 31033 3008 31204
intro 31205
dne 31206
mp 31027 31201 31207
mp 31075 31107 31208
mp 31068 31069 31209
mp 89 3008 31210
intro 31211
gen 31212
mp 31063 31064 31213
intro 31214
dne 31215
intro 31216
mp 361 31061 31217
mp 219 31057 31218
mp 510 31219 3008
intro 31220
intro 31221
intro 31222
gen 31223
mp 31039 30646 31224
intro 31225
mp 31042 31053 31226
intro 31227
intro 31228
intro 31229
gen 31230
gen 31231
mp 526 31023 31232
intro 31233
mp 266 3008 30753
intro 31235
dne 31236
mp 254 3008 31237
imp 487 89
all 31239
spec 416 5 3008
imp 3035 268
imp 1959 31242
imp 338 31243
spec 432 5 3008
spec 31244 17 31245
mp 1652 31246 3008
mp 428 31247 3008
imp 201 3035
imp 27893 31249
spec 17792 208 17793
spec 31250 17 31251
spec 22051 1 22052
imp 31034 136
spec 31254 1 3008
mp 487 31255 3008
mp 123 31253 31256
mp 188 31252 31257
imp 31034 811
spec 468 17 3008
mp 1959 31260 13447
spec 31259 1 31261
mp 487 31262 3008
mp 600 31258 31263
mp 1455 31248 31264
mp 1965 31265 3008
mp 89 3008 31266
intro 31267
gen 31268
mp 31240 31241 31269
intro 31270
dne 31271
intro 31272
intro 31273
intro 31274
gen 31275
mp 497 31238 31276
intro 31277
intro 31278
mp 501 3008 31279
mp 254 30686 3008
mp 268 31281 3008
imp 31194 123
all 31283
imp 31284 30713
imp 254 31285
spec 31286 1 3008
mp 1959 13441 3008
mp 621 13439 31288
mp 13438 31289 13450
intro 31290
mp 1579 9327 31291
mp 206 31292 28416
intro 31293
mp 3525 28415 31294
mp 302 30690 31295
imp 3035 881
spec 204 5 3008
spec 31297 17 31298
mp 1455 31299 3008
subst 26975 51 1 9364 22618
subst 9317 59 5 31301 9322
subst 880 59 17 3008 31302
mp 918 31300 31303
intro 31304
mp 259 31305 30694
intro 31306
mp 16306 31296 31307
mp 254 31287 31308
= 471 142
imp 31310 89
all 31311
imp 31312 89
+ 23164 1
= 31314 709
imp 31315 89
all 31316
imp 31317 89
imp 31318 31195
= 471 1001
imp 31320 89
all 31321
imp 31322 89
= 374 1001
imp 31324 89
all 31325
imp 31326 89
= 2809 368
imp 31328 89
all 31329
imp 31330 89
imp 31331 89
imp 31327 31332
imp 31333 89
imp 31334 123
imp 31323 31335
all 31336
spec 491 127 3008
spec 31337 5 31338
spec 31319 1 31339
all 815
imp 31341 89
= 471 812
imp 31343 89
all 31344
imp 31345 89
= 31314 864
imp 31347 89
all 31348
imp 31349 89
= 27557 5
imp 31351 89
all 31352
imp 31353 89
= 31314 5
imp 31355 89
all 31356
imp 31357 89
imp 31354 31358
imp 31350 31359
+ 23185 1
= 31361 17
imp 31362 89
all 31363
imp 31364 89
= 31361 5
imp 31366 89
all 31367
imp 31368 89
imp 123 31369
imp 31365 31370
all 31371
spec 140 365 3008
spec 31372 69 31373
spec 31360 127 31374
= 31314 743
imp 31376 89
all 31377
imp 31378 89
imp 136 31379
imp 24921 31380
= 143 709
imp 31382 89
all 31383
imp 31384 89
= 162 710
imp 31386 89
all 31387
imp 31388 89
imp 123 31389
imp 31385 31390
all 31391
= 27462 163
imp 31393 89
all 31394
imp 31395 89
imp 123 31396
imp 27885 31397
all 31398
all 31399
spec 172 5 3008
spec 31400 17 31401
spec 31392 5 31402
spec 31381 5 31403
imp 132 89
imp 26536 1134
spec 221 17 3008
spec 31406 5 31407
mp 31405 31408 3008
mp 957 31404 31409
mp 20869 31410 20871
mp 31346 31375 31411
= 69 127
imp 27608 31354
spec 125 69 3008
spec 31414 127 31415
mp 31413 31416 3008
mp 31342 31412 31417
mp 31313 31340 31418
mp 31034 31419 3008
intro 31420
gen 31421
mp 31036 31309 31422
mp 510 31423 9326
mp 89 3008 31424
intro 31425
all 31254
spec 31286 5 3008
mp 428 31428 3008
= 31314 142
imp 31430 89
all 31431
imp 31432 89
= 31361 709
imp 31434 89
all 31435
imp 31436 89
imp 31194 1351
imp 31437 31438
spec 31337 17 31338
spec 31439 1 31440
= 31314 812
imp 31442 89
all 31443
imp 31444 89
= 31361 864
imp 31446 89
all 31447
imp 31448 89
imp 31354 31369
imp 31449 31450
+ 23254 1
= 31452 17
imp 31453 89
all 31454
imp 31455 89
= 31452 5
imp 31457 89
all 31458
imp 31459 89
imp 123 31460
imp 31456 31461
all 31462
spec 140 470 3008
spec 31463 69 31464
spec 31451 127 31465
= 31361 743
imp 31467 89
all 31468
imp 31469 89
imp 1351 31470
imp 22123 31471
= 27462 710
imp 31473 89
all 31474
imp 31475 89
imp 123 31476
imp 29985 31477
all 31478
= 12607 127
imp 31480 89
all 31481
imp 31482 89
= 29928 163
imp 31484 89
all 31485
imp 31486 89
imp 123 31487
imp 31483 31488
all 31489
all 31490
spec 172 17 3008
spec 31491 17 31492
spec 31479 17 31493
spec 31472 5 31494
mp 24115 31495 24174
mp 132 31496 3008
mp 31445 31466 31497
mp 31342 31498 31417
mp 31433 31441 31499
mp 31034 31500 3008
intro 31501
gen 31502
mp 31427 31429 31503
mp 1652 31504 3008
mp 89 3008 31505
intro 31506
mp 215 31426 31507
intro 31508
dne 31509
mp 89 3008 31510
intro 31511
gen 31512
mp 257 3008 31513
intro 31514
dne 31515
intro 31516
mp 317 31517 30748
intro 31518
mp 254 31519 30756
intro 31520
mp 320 31521 30764
intro 31522
mp 258 31523 30769
intro 31524
mp 323 31525 3008
mp 89 3008 31526
intro 31527
gen 31528
mp 325 31282 31529
intro 31530
dne 31531
intro 31532
dne 31533
intro 31534
mp 497 3008 3008
intro 31536
intro 31537
mp 499 3008 31538
intro 31539
dne 31540
mp 497 31535 31541
intro 31542
mp 499 3008 30753
intro 31544
dne 31545
mp 254 31543 31546
intro 31547
mp 500 31548 3008
intro 31549
mp 502 31280 31550
intro 31551
gen 31552
mp 506 31234 31553
intro 31554
spec 363 1 3008
spec 362 5 31556
= 480 127
imp 31558 89
all 31559
imp 31560 89
spec 196 17 3008
+ 368 1
= 31563 127
imp 31564 89
all 31565
imp 31566 89
= 435 31103
imp 31568 89
all 31569
imp 31570 89
+ 31103 1
= 31572 5
imp 31573 89
all 31574
imp 31575 89
imp 31576 17789
imp 31571 31577
spec 31179 25663 31180
spec 31578 17 31579
mp 484 3008 3008
intro 31581
intro 31582
mp 486 3008 31583
intro 31584
dne 31585
mp 484 31580 31586
= 31563 470
imp 31588 89
all 31589
imp 31590 89
= 31572 23164
imp 31592 89
all 31593
imp 31594 89
imp 31358 31576
imp 31595 31596
= 31071 17
imp 31598 89
all 31599
imp 31600 89
= 31071 5
imp 31602 89
all 31603
imp 31604 89
imp 123 31605
imp 31601 31606
all 31607
spec 140 25663 3008
spec 31608 365 31609
spec 31597 17 31610
= 31572 163
imp 31612 89
all 31613
imp 31614 89
imp 201 31615
imp 1455 31616
+ 25147 1
= 31618 743
imp 31619 89
all 31620
imp 31621 89
imp 123 31622
imp 20341 31623
all 31624
+ 24991 1
= 31626 163
imp 31627 89
all 31628
imp 31629 89
imp 123 31630
imp 439 31631
all 31632
all 31633
spec 172 208 3008
spec 31634 5 31635
spec 31625 208 31636
spec 31617 5 31637
mp 317 31638 3008
mp 317 31639 3008
mp 31591 31611 31640
mp 475 31641 3008
mp 31567 31587 31642
mp 31561 31562 31643
intro 31644
mp 318 31557 31645
intro 31646
intro 31647
gen 31648
gen 31649
gen 31650
mp 492 31555 31651
intro 31652
imp 487 600
imp 1959 31654
spec 465 5 3008
spec 31655 1 31656
mp 428 31657 3008
mp 393 31658 3008
intro 31659
gen 31660
intro 31661
gen 31662
mp 469 31653 31663
intro 31664
imp 1085 600
spec 359 5 3008
spec 31666 1 31667
= 471 17
imp 31669 89
all 31670
imp 31671 89
= 184 470
imp 31673 89
all 31674
imp 31675 89
= 480 23164
imp 31677 89
all 31678
imp 31679 89
imp 31358 3035
imp 31680 31681
spec 17792 365 17793
spec 31682 5 31683
spec 461 5 3008
mp 428 31685 3008
mp 31676 31684 31686
= 471 365
imp 31688 89
all 31689
imp 31690 89
= 31314 470
imp 31692 89
all 31693
imp 31694 89
imp 31119 31358
imp 31695 31696
spec 31372 25646 31373
spec 31697 5 31698
= 31314 69
imp 31700 89
all 31701
imp 31702 89
imp 136 31703
imp 132 31704
spec 31400 1 31401
spec 170 5 31706
spec 31705 1 31707
mp 123 31708 3008
mp 123 31709 3008
mp 31691 31699 31710
mp 386 3008 3008
intro 31712
intro 31713
mp 392 3008 31714
intro 31715
dne 31716
mp 386 31711 31717
mp 31672 31687 31718
mp 20914 20915 31719
intro 31720
mp 215 31668 31721
intro 31722
intro 31723
gen 31724
gen 31725
mp 466 31665 31726
intro 31727
= 30559 365
imp 31729 89
all 31730
imp 31731 89
spec 30578 25646 30580
mp 30567 31733 30594
= 30572 470
imp 31735 89
all 31736
imp 31737 89
imp 31119 30576
imp 31738 31739
spec 30621 25646 30622
spec 31740 25646 31741
= 30572 69
imp 31743 89
all 31744
imp 31745 89
imp 123 31746
imp 443 31747
imp 428 31748
spec 30641 1 30642
spec 30640 1 31750
spec 31749 1 31751
mp 254 31752 3008
spec 3538 1 3543
mp 3536 31754 3545
mp 254 31755 3008
mp 302 31753 31756
mp 107 31757 24054
mp 31732 31742 31758
= 25646 25646
= 365 1
imp 31761 31119
spec 125 25646 3008
spec 31762 25646 31763
refl 25646
law 31765
mp 31760 31764 31766
mp 378 31759 31767
mp 31732 31734 31768
intro 31769
gen 31770
mp 462 31728 31771
intro 31772
= 445 24991
imp 31774 89
all 31775
imp 31776 89
s 10990
+ 31778 1
= 31779 20530
imp 31780 89
all 31781
imp 31782 89
+ 20530 1
= 31784 5
imp 31785 89
all 31786
imp 31787 89
= 31779 5
imp 31789 89
all 31790
imp 31791 89
imp 31788 31792
imp 31783 31793
= 11146 17
imp 31795 89
all 31796
imp 31797 89
= 11146 5
imp 31799 89
all 31800
imp 31801 89
imp 123 31802
imp 31798 31803
all 31804
spec 140 14298 3008
spec 31805 5610 31806
spec 31794 70 31807
+ 161 51
+ 31809 1
= 31810 24991
imp 31811 89
all 31812
imp 31813 89
= 445 31809
imp 31815 89
all 31816
imp 31817 89
+ 10990 51
= 31779 31819
imp 31820 89
all 31821
imp 31822 89
+ 31819 1
= 31824 5
imp 31825 89
all 31826
imp 31827 89
imp 31828 31792
imp 31823 31829
spec 31805 14301 31806
spec 31830 5610 31831
= 14298 14301
= 444 1
imp 31834 31792
spec 125 14298 3008
spec 31835 14301 31836
= 1 31809
= 31809 1
= 31809 11824
refl 14301
law 31841
subst 31840 163 9003 14719 31842
subst 31839 14317 14737 14744 31843
subst 31838 14301 14737 31844 31842
s 9003
= 1 14741
= 14741 1
+ 1616 0
s 31849
= 31850 208
add0 9003
law 31852
refl 14323
law 31854
subst 31851 14322 9003 31853 31855
addS 9003 0
law 31857
subst 31848 14323 31846 31856 31858
refl 14317
law 31860
subst 31847 14317 31846 31859 31861
= 444 208
refl 14298
law 31864
subst 31863 163 9003 14719 31865
subst 31834 31846 14317 31862 31866
subst 31834 14317 14737 14744 31867
subst 31834 14737 14301 31845 31868
mp 31833 31837 31869
mp 31818 31832 31870
+ 161 17
+ 31872 1
= 31873 24991
imp 31874 89
all 31875
imp 31876 89
= 31810 31872
imp 31878 89
all 31879
imp 31880 89
+ 10990 127
= 31824 31882
imp 31883 89
all 31884
imp 31885 89
+ 31882 1
= 31887 5
imp 31888 89
all 31889
imp 31890 89
imp 31891 31828
imp 31886 31892
+ 11144 51
+ 31894 1
= 31895 17
imp 31896 89
all 31897
imp 31898 89
= 31895 5
imp 31900 89
all 31901
imp 31902 89
imp 123 31903
imp 31899 31904
all 31905
+ 163 5
spec 140 14301 3008
spec 31906 31907 31908
spec 31893 5610 31909
= 162 161
imp 31911 89
all 31912
imp 31913 89
+ 10990 1
= 31915 10990
imp 31916 89
all 31917
imp 31918 89
+ 10990 5
= 31824 31920
imp 31921 89
all 31922
imp 31923 89
imp 302 31924
imp 31919 31925
+ 11144 1
= 31927 11144
imp 31928 89
all 31929
imp 31930 89
+ 11144 17
+ 31932 1
= 31933 15127
imp 31934 89
all 31935
imp 31936 89
imp 123 31937
imp 31931 31938
all 31939
+ 1990 1
= 31941 127
imp 31942 89
all 31943
imp 31944 89
+ 1990 17
+ 31946 1
= 31947 150
imp 31948 89
all 31949
imp 31950 89
imp 123 31951
imp 31945 31952
all 31953
all 31954
spec 159 163 3008
spec 31955 163 31956
spec 31940 51 31957
spec 31926 5 31958
spec 107 163 3008
mp 31914 31959 31960
mp 443 31961 3008
mp 31881 31910 31962
= 31907 5610
= 31872 1
imp 31965 31891
spec 125 31907 3008
spec 31966 5610 31967
= 1 24991
subst 31969 5610 25301 25445 25443
+ 9003 5
spec 14651 5 14652
= 31872 42
refl 31907
law 31974
subst 31973 163 9003 14719 31975
subst 31965 31971 25301 31972 31976
subst 31965 25301 5610 31970 31977
mp 31964 31968 31978
mp 31877 31963 31979
mp 31814 31871 31980
mp 31777 31808 31981
= 2859 142
imp 31983 89
all 31984
imp 31985 89
= 31784 743
imp 31987 89
all 31988
imp 31989 89
imp 136 31990
imp 31986 31991
= 2809 709
imp 31993 89
all 31994
imp 31995 89
= 28260 710
imp 31997 89
all 31998
imp 31999 89
imp 123 32000
imp 31996 32001
all 32002
= 4552 127
imp 32004 89
all 32005
imp 32006 89
= 28332 163
imp 32008 89
all 32009
imp 32010 89
imp 123 32011
imp 32007 32012
all 32013
all 32014
spec 172 394 3008
spec 32015 17 32016
spec 32003 5 32017
spec 31992 1 32018
mp 439 32019 3008
mp 123 32020 3008
mp 31630 31982 32021
intro 32022
intro 32023
intro 32024
gen 32025
gen 32026
gen 32027
gen 32028
mp 456 31773 32029
intro 32030
= 17 51
imp 32032 89
imp 881 268
imp 32033 32034
imp 338 32035
spec 423 5 3008
spec 32036 1 32037
mp 291 32038 3008
= 51 5
spec 16307 5 16308
mp 428 32041 3008
subst 515 5 51 3008 9395
mp 32040 32042 32043
intro 32044
mp 419 32039 32045
spec 31297 1 31298
mp 201 32047 3008
mp 202 32046 32048
intro 32049
intro 32050
intro 32051
gen 32052
gen 32053
mp 433 32031 32054
intro 32055
mp 264 3008 3008
intro 32057
intro 32058
mp 266 3008 32059
intro 32060
dne 32061
spec 263 5 32062
mp 291 32063 3008
mp 419 32064 3008
mp 119 3008 32065
intro 32066
intro 32067
intro 32068
intro 32069
gen 32070
gen 32071
mp 424 32056 32072
intro 32073
= 374 183
imp 32075 89
all 32076
imp 32077 89
= 15065 368
imp 32079 89
all 32080
imp 32081 89
imp 32082 89
imp 32078 32083
imp 32084 89
imp 32085 89
all 32086
imp 32087 89
imp 416 32088
all 32089
= 374 0
imp 32091 89
all 32092
imp 32093 89
= 298 368
imp 32095 89
all 32096
imp 32097 89
imp 32098 89
imp 32094 32099
imp 32100 89
imp 32101 89
all 32102
imp 32103 89
ind 416
spec 32102 0 3008
mp 357 32106 3008
intro 32107
mp 32104 32105 32108
= 374 434
imp 32110 89
all 32111
imp 32112 89
= 15093 368
imp 32114 89
all 32115
imp 32116 89
imp 32117 89
imp 32113 32118
imp 32119 89
imp 32120 89
all 32121
imp 32122 89
imp 487 32123
spec 412 5 3008
spec 32124 1 32125
mp 393 32126 3008
mp 410 3008 32127
intro 32128
gen 32129
mp 415 3008 32130
intro 32131
dne 32132
intro 32133
gen 32134
mp 32090 32109 32135
mp 417 32074 32136
intro 32137
= 31563 183
imp 32139 89
all 32140
imp 32141 89
* 1009 1009
= 15065 32143
imp 32144 89
all 32145
imp 32146 89
imp 32147 89
imp 32142 32148
imp 32149 89
spec 408 208 3008
* 1011 1011
= 7 32152
imp 32153 89
all 32154
imp 32155 89
imp 32156 89
imp 31576 32157
imp 32158 89
= 8 31103
imp 32160 89
all 32161
imp 32162 89
imp 32163 26032
imp 31576 32164
spec 229 25663 3008
spec 32165 6 32166
imp 15090 89
imp 32168 26465
spec 363 6 3008
spec 32169 25663 32170
mp 32083 32171 3008
mp 32142 32167 32172
mp 390 3008 3008
intro 32174
intro 32175
mp 392 3008 32176
intro 32177
dne 32178
mp 390 32173 32179
spec 381 208 3008
subst 32159 25663 6 32180 32181
mp 32150 32151 32182
intro 32183
mp 410 3008 32184
intro 32185
spec 408 1 3008
imp 136 31119
imp 475 32188
= 31314 17
imp 32190 89
all 32191
imp 32192 89
imp 123 31358
imp 32193 32194
all 32195
spec 140 25646 3008
spec 32196 5 32197
spec 32189 6 32198
mp 386 32199 31717
spec 117 5 3008
mp 21520 32200 32201
mp 32078 3008 32202
mp 32082 32203 3008
intro 32204
mp 32085 32187 32205
intro 32206
mp 410 3008 32207
intro 32208
mp 32083 32186 32209
intro 32210
dne 32211
intro 32212
gen 32213
gen 32214
mp 413 32138 32215
intro 32216
spec 107 25646 3008
mp 378 3008 32218
spec 372 1 3008
mp 372 32219 32220
intro 32221
gen 32222
mp 382 32217 32223
intro 32224
s 25646
+ 1 1
+ 32226 32227
= 32228 25663
spec 370 32227 3008
+ 5 5
+ 366 32231
= 32232 1
= 1 368
subst 32234 25663 25849 26095 26092
+ 26282 32227
+ 51 365
+ 32237 32231
= 32238 1
+ 25646 32227
+ 51 32240
+ 365 32231
+ 51 32242
= 32243 298
= 32242 1
+ 25646 1
+ 1 32246
+ 365 5
+ 5 32248
= 32249 8
spec 26290 1 26291
refl 32247
law 32252
subst 32250 32246 25847 32251 32253
spec 25880 1 25881
subst 32245 32247 25848 32254 32255
refl 32241
law 32257
subst 32244 32240 25848 32256 32258
+ 32237 1
= 32260 25716
spec 13601 25646 13602
spec 32261 32227 32262
subst 32239 32241 25849 32259 32263
+ 1 32231
= 32232 32265
= 366 1
= 1 26287
= 26287 1
+ 25646 0
s 32270
+ 365 0
s 32272
= 32273 208
add0 25646
law 32275
refl 32271
law 32277
subst 32274 32270 25646 32276 32278
addS 25646 0
law 32280
subst 32269 32271 32226 32279 32281
refl 26285
law 32283
subst 32268 26285 32226 32282 32284
subst 32267 26285 26282 26292 32285
refl 32228
law 32287
subst 32266 32226 26282 32286 32288
subst 32233 32236 25849 32264 32289
subst 32233 25849 25663 32235 32290
mp 32229 32230 32291
intro 32292
gen 32293
mp 373 32225 32294
intro 32295
mp 201 3008 28386
intro 32297
dne 32298
intro 32299
gen 32300
gen 32301
mp 364 32296 32302
intro 32303
spec 224 5 24296
mp 219 32305 30030
imp 880 136
spec 125 5 3008
spec 32307 1 32308
subst 261 1 5 3008 9363
mp 119 32309 32310
mp 123 3008 32311
intro 32312
mp 269 32306 32313
intro 32314
gen 32315
gen 32316
mp 360 32304 32317
intro 32318
+ 344 0
= 32320 0
spec 347 0 3008
= 32320 1
= 32320 11829
mul0 0
law 32325
refl 32320
law 32327
subst 32324 344 0 32326 32328
subst 32323 26893 0 26895 32329
mp 32321 32322 32330
intro 32331
mp 349 3008 32332
= 26869 350
spec 352 0 3008
subst 26872 51 350 26727 26882
mp 32334 32335 32336
intro 32337
mp 354 32333 32338
intro 32339
mp 357 32319 32340
intro 32341
= 6498 17
spec 29780 59 3008
* 709 69
= 32345 1
* 7374 5
= 32347 1
= 32347 64
refl 6497
law 32350
subst 32349 743 127 3008 32351
subst 32348 330 17 3008 32352
= 1 32347
* 709 70
= 18298 32355
spec 4263 5 4264
spec 32356 1 32357
subst 32354 6497 6498 32358 32351
subst 32346 6497 17 32353 32359
mp 32343 32344 32360
intro 32361
mp 29782 3008 32362
intro 32363
gen 32364
mp 333 3008 32365
intro 32366
dne 32367
mp 16818 3008 32368
intro 32369
gen 32370
mp 333 3008 32371
intro 32372
dne 32373
intro 32374
intro 32375
gen 32376
gen 32377
gen 32378
mp 343 32342 32379
intro 32380
spec 280 1 3008
mp 254 32382 3008
mp 268 32383 3008
imp 600 89
imp 254 32385
imp 32386 89
imp 32387 89
imp 510 32388
imp 32389 89
imp 32390 89
all 32391
imp 32392 89
spec 32391 1 3008
spec 295 5 9312
mp 258 32395 3008
= 0 5
spec 3526 5 3527
spec 3538 5 3543
mp 3536 32399 3545
mp 428 32400 3008
mp 443 32398 32401
mp 32397 32402 10041
intro 32403
mp 293 32396 32404
mp 206 32405 28416
intro 32406
mp 3525 28415 32407
mp 302 30690 32408
mp 16306 32409 30696
mp 254 3008 32410
mp 293 10036 32404
mp 219 32305 32412
mp 269 32413 3008
mp 317 32411 32414
intro 32415
mp 320 9337 32416
intro 32417
mp 323 32394 32418
intro 32419
intro 32420
mp 269 3008 3008
intro 32422
intro 32423
mp 271 3008 32424
intro 32425
dne 32426
mp 269 32421 32427
intro 32428
mp 260 3008 3008
intro 32430
intro 32431
mp 271 3008 32432
intro 32433
dne 32434
mp 260 32429 32435
intro 32436
mp 272 3008 3008
intro 32438
intro 32439
mp 274 3008 32440
intro 32441
dne 32442
mp 272 32437 32443
intro 32444
mp 274 3008 9339
intro 32446
dne 32447
mp 258 32445 32448
intro 32449
mp 275 32450 3008
mp 32393 3008 32451
intro 32452
gen 32453
mp 277 32384 32454
intro 32455
dne 32456
intro 32457
intro 32458
gen 32459
mp 329 32381 32460
intro 32461
= 27362 17
imp 32463 89
all 32464
imp 32465 89
= 128 163
imp 32467 89
all 32468
imp 32469 89
= 143 161
imp 32471 89
all 32472
imp 32473 89
= 162 5
imp 32475 89
all 32476
imp 32477 89
imp 32478 1351
imp 32474 32479
spec 20682 70 20683
spec 32480 5 32481
= 143 743
imp 32483 89
all 32484
imp 32485 89
imp 302 32486
spec 308 17 3008
spec 32487 1 32488
mp 302 32489 28419
mp 32470 32482 32490
imp 28876 32478
spec 125 70 3008
spec 32492 5 32493
mp 288 32494 3008
mp 32466 32491 32495
intro 32496
= 163 330
subst 32498 1 0 3008 17052
subst 28876 13383 0 27414 32499
subst 880 70 0 32500 18320
mp 292 3008 32501
intro 32502
mp 207 32497 32503
mp 132 3008 32504
intro 32505
gen 32506
mp 290 3008 32507
intro 32508
dne 32509
intro 32510
intro 32511
gen 32512
gen 32513
mp 313 32462 32514
intro 32515
+ 16968 1
= 32517 69
imp 32518 89
all 32519
imp 32520 89
= 25 16968
imp 32522 89
all 32523
imp 32524 89
= 128 23355
imp 32526 89
all 32527
imp 32528 89
+ 23355 1
= 32530 5
imp 32531 89
all 32532
imp 32533 89
imp 32534 136
imp 32529 32535
spec 22074 13618 22075
spec 32536 59 32537
= 5 13618
spec 32307 13618 32308
= 1 16968
refl 13618
law 32542
subst 32541 13618 5 22618 32543
mp 32539 32540 32544
mp 32525 32538 32545
= 32530 163
imp 32547 89
all 32548
imp 32549 89
imp 302 32550
imp 24115 32551
= 162 743
imp 32553 89
all 32554
imp 32555 89
imp 123 32556
imp 22123 32557
all 32558
spec 31400 5 31401
spec 32559 51 32560
spec 32552 1 32561
mp 20869 32562 20871
mp 302 32563 3008
mp 32521 32546 32564
intro 32565
gen 32566
gen 32567
mp 309 32516 32568
intro 32569
mp 206 3008 10064
intro 32571
intro 32572
intro 32573
gen 32574
gen 32575
mp 297 32570 32576
intro 32577
subst 11762 48 5 3008 11764
subst 880 48 0 9691 32579
mp 292 3008 32580
intro 32581
gen 32582
mp 284 3008 32583
intro 32584
dne 32585
intro 32586
gen 32587
mp 287 32578 32588
intro 32589
imp 515 89
imp 32591 89
imp 260 32592
imp 32593 89
imp 32594 89
imp 510 32595
imp 32596 89
imp 32597 89
all 32598
imp 32599 89
spec 32598 1 3008
mp 269 32430 3008
intro 32602
mp 272 9337 32603
intro 32604
mp 275 32601 32605
intro 32606
mp 32600 3008 32607
intro 32608
dne 32609
intro 32610
intro 32611
gen 32612
mp 264 30751 32613
intro 32614
mp 267 3008 32615
intro 32616
dne 32617
intro 32618
intro 32619
gen 32620
mp 281 32590 32621
intro 32622
+ 10952 1
= 32624 10948
imp 32625 89
all 32626
imp 32627 89
= 12667 18
imp 32629 89
all 32630
imp 32631 89
imp 32632 22071
all 32633
spec 181 5 3008
spec 32634 1 32635
spec 179 51 32636
= 184 10948
imp 32638 89
all 32639
imp 32640 89
= 32624 183
imp 32642 89
all 32643
imp 32644 89
+ 12618 1
= 32646 394
imp 32647 89
all 32648
imp 32649 89
= 32646 5
imp 32651 89
all 32652
imp 32653 89
imp 3035 32654
imp 32650 32655
+ 12654 1
= 32657 17
imp 32658 89
all 32659
imp 32660 89
= 32657 5
imp 32662 89
all 32663
imp 32664 89
imp 123 32665
imp 32661 32666
all 32667
spec 140 10948 3008
spec 32668 6 32669
spec 32656 11824 32670
= 10948 6
imp 10954 32654
spec 125 10948 3008
spec 32673 6 32674
subst 10908 6 10914 10971 10910
subst 10954 10914 6 32676 10951
mp 32672 32675 32677
mp 32645 32671 32678
= 7 10948
imp 32680 89
all 32681
imp 32682 89
spec 31250 11824 31251
mp 188 32684 3008
= 208 11824
spec 14102 11824 14103
subst 11827 11824 298 11826 11841
subst 11823 298 11824 32688 11843
mp 32686 32687 32689
mp 32683 32685 32690
mp 32641 32679 32691
mp 32628 32637 32692
intro 32693
gen 32694
gen 32695
mp 248 32623 32696
intro 32697
= 236 235
= 235 18830
imp 32700 27077
imp 24921 32701
= 18830 236
imp 32703 879
imp 22071 32704
all 32705
spec 241 5 3008
spec 32706 17 32707
spec 32702 1 32708
mp 957 32709 31409
= 1 13552
refl 235
law 32712
subst 32711 235 236 3008 32713
mp 32699 32710 32714
subst 515 5 17 32715 9395
mp 37 3008 32716
intro 32717
= 18830 235
imp 32719 17385
imp 147 32720
* 142 208
= 32722 236
imp 32723 27676
imp 20679 32724
all 32725
spec 241 17 3008
spec 32726 5 32727
spec 32721 1 32728
mp 132 32729 3008
mp 237 32730 3008
mp 37 3008 32731
intro 32732
mp 31405 32718 32733
intro 32734
dne 32735
intro 32736
gen 32737
gen 32738
gen 32739
mp 245 32698 32740
intro 32741
= 26089 0
= 142 143
= 1 22758
refl 12278
law 32746
subst 32745 12278 127 23504 32747
subst 32744 0 1 9656 32748
subst 17386 128 17 3008 32749
intro 32750
= 30478 0
= 13698 0
imp 32753 206
spec 233 64 3008
spec 32754 1 32755
+ 4204 5
= 32757 1
= 1 26545
mulS 1 5
law 32760
refl 26089
law 32762
subst 32759 26089 30478 32761 32763
subst 32758 26089 0 3008 32764
mp 32752 32756 32765
mp 206 32751 32766
intro 32767
+ 13552 26089
+ 13552 0
= 32769 32770
+ 1 26545
= 32772 11829
= 26545 0
imp 32773 32774
+ 1 26550
= 32776 13
= 26550 5
imp 32777 32778
all 32779
spec 46 26089 3008
spec 32780 0 32781
spec 32775 13552 32782
* 142 183
+ 32784 26545
= 32785 1
* 128 6
* 12666 183
= 32788 1
* 17 6
* 127 183
= 32791 1
+ 32784 0
= 1 32793
add0 13552
law 32795
refl 32770
law 32797
subst 32794 32770 13552 32796 32798
= 1 32784
refl 13552
law 32801
subst 32800 13552 32790 3008 32802
subst 32792 13552 32770 32799 32803
= 32788 13554
refl 32787
law 32806
subst 32805 128 17 3008 32807
subst 32789 32790 32770 32804 32808
+ 9003 127
+ 64 32810
+ 1 32811
= 1 32788
* 10920 10914
* 12933 10916
= 32815 1
+ 13568 32810
+ 13570 1
= 32818 13699
spec 22 64 12952
spec 32819 32810 32820
* 127 10914
+ 13607 32822
* 142 10916
+ 13610 32824
= 32825 1
+ 13568 32822
+ 13570 32824
= 32828 32818
= 32824 1
spec 12909 9003 12910
+ 23355 163
+ 16996 161
= 32833 1
+ 127 163
+ 142 161
= 32836 143
refl 32835
law 32838
subst 32837 163 9003 14719 32839
= 32833 25433
spec 53 127 3008
refl 32832
law 32843
subst 32841 23355 127 32842 32844
subst 32834 32835 11801 32840 32845
* 142 298
+ 16996 745
= 32847 32848
spec 25224 51 25225
spec 32849 5 32850
subst 32830 32832 11801 32846 32851
subst 32830 11801 32810 32831 32852
refl 32827
law 32854
subst 32829 32822 32810 32853 32855
+ 1 32824
= 32825 32857
refl 32823
law 32859
subst 32858 13607 13568 13630 32860
subst 32826 32827 32817 32856 32861
* 12933 1
+ 59 745
= 32863 32864
spec 79 127 22666
spec 32865 10914 32866
subst 32816 32823 32817 32862 32867
subst 32816 32817 32812 32821 32868
* 10920 6
* 12933 183
= 32871 32863
refl 32870
law 32873
subst 32872 6 10914 10971 32874
subst 32805 128 10920 12911 32807
subst 32789 32870 32814 32875 32876
subst 32789 32814 32812 32869 32877
subst 32813 32787 32812 32878 32807
+ 32810 13568
+ 1616 142
+ 32881 13570
= 32882 1
+ 64 127
+ 1 32884
+ 9003 32885
+ 4204 142
+ 5 32887
+ 1616 32888
= 32889 1
+ 9003 32884
+ 1 32891
+ 1616 32887
+ 5 32893
= 32894 8
+ 1616 13698
+ 4204 14649
= 32896 32897
spec 14664 64 14665
spec 32898 127 32899
refl 32892
law 32901
subst 32895 32891 32811 32900 32902
spec 14664 1 14665
spec 24445 32884 32904
subst 32890 32892 32812 32903 32905
+ 127 13568
+ 9003 32907
+ 142 13570
+ 1616 32909
= 32910 14649
= 32909 1
+ 127 64
+ 1 32913
+ 142 4204
+ 5 32915
= 32916 8
spec 12909 64 12910
refl 32914
law 32919
subst 32917 32913 32884 32918 32920
spec 12649 64 22981
subst 32912 32914 32885 32921 32922
refl 32908
law 32924
subst 32911 32907 32885 32923 32925
+ 32881 1
+ 1616 143
= 32927 32928
+ 2521 5
+ 32930 1
= 32931 14660
all 32932
spec 23 9003 3008
spec 32933 127 32934
spec 32929 13568 32935
subst 32883 32908 32886 32926 32936
subst 32883 32886 32812 32906 32937
+ 32810 26089
+ 32881 26545
= 32940 32927
= 26545 1
= 26545 59
subst 32943 6 10914 10971 32763
subst 32942 13607 13568 13630 32944
refl 32939
law 32946
subst 32941 26089 13568 32945 32947
= 32785 32772
= 32784 1
= 32784 745
subst 32951 6 10914 10971 32802
subst 32950 32822 32810 32853 32952
refl 32769
law 32954
subst 32949 13552 32810 32953 32955
subst 32786 32939 32880 32948 32956
subst 32786 32880 32812 32938 32957
subst 32786 32812 32787 32879 32958
subst 32786 32787 32770 32809 32959
mp 32771 32783 32960
mp 32743 32768 32961
mp 17385 3008 32962
intro 32963
gen 32964
mp 131 3008 32965
intro 32966
dne 32967
intro 32968
intro 32969
gen 32970
gen 32971
gen 32972
mp 242 32742 32973
intro 32974
= 16574 0
= 208 0
imp 32976 32977
imp 232 32978
all 32979
= 11829 0
imp 32981 28461
ind 232
mp 32982 32983 28476
= 9 0
nz 8
law 32986
addS 5 1
law 32988
subst 16576 16574 9 32989 16580
subst 16573 16574 0 3008 32990
mp 32985 32987 32991
intro 32992
dne 32993
intro 32994
intro 32995
gen 32996
mp 32980 32984 32997
gen 32998
mp 234 32975 32999
intro 33000
spec 17792 1 17793
spec 3037 5 33002
spec 19631 1 19632
mp 123 33004 3008
mp 202 33005 3008
mp 201 33003 33006
mp 219 33007 3008
mp 20914 20915 33008
intro 33009
dne 33010
intro 33011
intro 33012
gen 33013
gen 33014
mp 230 33001 33015
intro 33016
mp 207 30534 3008
spec 437 1 3008
+ 434 5
= 33020 1
= 1 148
refl 150
law 33023
subst 33022 150 17 3008 33024
subst 616 17 150 33025 9632
= 33020 143
+ 12589 1
+ 12642 5
= 33029 1
+ 12642 1
= 33031 12916
spec 13601 127 13602
spec 33032 1 33033
subst 33030 12645 12900 12914 33034
= 33020 13
refl 480
law 33037
subst 33036 394 12589 23514 33038
subst 33021 33028 12900 33035 33039
subst 33021 12900 12897 12931 33040
subst 33027 208 5 25650 33041
subst 33021 150 17 33026 33042
mp 3028 33019 33043
intro 33044
mp 439 3008 33045
intro 33046
gen 33047
mp 211 33018 33048
intro 33049
dne 33050
mp 3031 3008 33051
intro 33052
= 127 128
subst 33054 0 1 9656 12284
subst 9539 25 5 3008 33055
mp 37 3008 33056
intro 33057
dne 33058
mp 3031 3008 33059
intro 33060
mp 207 33053 33061
intro 33062
dne 33063
mp 3031 3008 33064
intro 33065
gen 33066
mp 122 3008 33067
intro 33068
dne 33069
intro 33070
intro 33071
gen 33072
gen 33073
mp 226 33017 33074
intro 33075
= 8 183
imp 33077 89
all 33078
imp 33079 89
imp 361 33080
all 33081
imp 221 33082
all 33083
imp 112 89
imp 33085 559
all 33086
ind 221
mp 112 3008 3043
intro 33089
dne 33090
intro 33091
gen 33092
mp 33087 33088 33093
spec 189 17 15196
spec 31406 1 3008
imp 1351 27870
spec 190 17 3008
spec 33097 1 33098
mp 136 33099 3008
subst 17789 208 5 25650 33100
mp 3031 3008 33101
intro 33102
mp 1085 33096 33103
mp 1081 33095 33104
subst 26532 208 5 25650 33105
mp 26952 3008 33106
intro 33107
gen 33108
mp 211 33018 33109
intro 33110
dne 33111
mp 33080 3008 33112
intro 33113
spec 112 6 3008
subst 26465 0 1 9656 33115
mp 33080 3008 33116
intro 33117
mp 207 33114 33118
intro 33119
dne 33120
intro 33121
gen 33122
intro 33123
gen 33124
mp 33084 33094 33125
mp 222 33076 33126
intro 33127
imp 32977 89
= 6 208
imp 33130 89
all 33131
imp 33132 89
imp 33129 33133
imp 213 33134
all 33135
imp 28461 89
= 0 208
imp 33138 89
all 33139
imp 33140 89
imp 33137 33141
ind 213
mp 28461 3008 27049
intro 33144
dne 33145
intro 33146
mp 33142 33143 33147
= 208 208
spec 33131 1 3008
refl 208
law 33151
mp 33149 33150 33152
intro 33153
intro 33154
intro 33155
gen 33156
mp 33136 33148 33157
mp 214 33128 33158
intro 33159
mp 201 33003 3008
spec 125 1 3008
spec 124 5 33162
subst 515 5 1 3008 9395
mp 261 33163 33164
mp 219 33161 33165
mp 20914 20915 33166
intro 33167
intro 33168
gen 33169
gen 33170
mp 205 33160 33171
intro 33172
nz 1
law 33174
= 16574 10955
= 13754 11829
imp 33177 15109
+ 1 183
= 33179 13
= 183 5
imp 33180 33181
all 33182
spec 46 208 3008
spec 33183 0 33184
spec 33178 5 33185
subst 24930 5 10955 12288 3008
subst 16577 13687 7 24940 16582
subst 16577 7 10955 33187 33188
mp 33176 33186 33189
mp 32977 33175 33190
mp 89 3008 33191
intro 33192
gen 33193
mp 194 3008 33194
intro 33195
dne 33196
intro 33197
gen 33198
mp 197 33173 33199
intro 33200
spec 27891 1 3008
+ 394 5
= 33203 208
= 1 150
refl 25
law 33206
subst 33205 25 5 3008 33207
subst 515 5 25 33208 9395
= 33203 1
+ 51 42
s 25
s 150
= 1 33213
= 33213 1
+ 42 51
+ 10904 51
= 33217 1
+ 1 10916
spec 12939 17 12941
+ 1 10952
+ 5 12618
= 33222 8
refl 33221
law 33224
subst 33223 10952 10916 12617 33225
+ 10904 1
= 33227 13586
spec 22 17 12952
spec 33228 51 33229
subst 33218 33221 33219 33226 33230
subst 33218 33219 33211 33220 33231
s 42
= 1 33217
+ 42 0
s 33235
+ 10904 0
s 33237
= 33238 208
add0 42
law 33240
refl 33236
law 33242
subst 33239 33235 42 33241 33243
addS 42 0
law 33245
subst 33218 33236 33233 33244 33246
refl 33216
law 33248
subst 33234 33216 33233 33247 33249
= 33213 208
refl 33212
law 33252
subst 33251 25 42 29350 33253
subst 33215 33233 33216 33250 33254
subst 33215 33216 33211 33232 33255
subst 33214 33212 33211 33256 33253
+ 12589 5
= 33258 1
+ 51 150
= 33260 298
refl 13597
law 33262
subst 33261 25 42 29350 33263
= 33028 12645
spec 13601 17 13602
spec 33265 1 33266
subst 33259 13597 33211 33264 33267
= 33203 13
refl 184
law 33270
subst 33269 183 10916 12632 33271
subst 33210 13596 33211 33268 33272
subst 33210 33211 33212 33257 33273
subst 33204 25 5 33209 33274
mp 185 33202 33275
intro 33276
mp 27893 3008 33277
intro 33278
gen 33279
mp 122 3008 33280
intro 33281
dne 33282
intro 33283
gen 33284
gen 33285
mp 191 33201 33286
intro 33287
spec 145 1 3008
+ 128 5
= 33290 18
= 12667 128
= 12666 127
imp 33292 33293
= 20379 8
= 20378 5
imp 33295 33296
all 33297
spec 40 128 3008
spec 33298 17 33299
spec 33294 5 33300
+ 12666 17
= 33302 1
+ 1 10904
+ 148 5
= 1 33305
= 33305 1
+ 12583 5
= 33308 1
+ 5 10920
spec 32 127 13590
+ 17 12666
= 33312 25
refl 13586
law 33314
subst 33313 128 10920 12911 33315
+ 12583 1
+ 17 143
= 33317 33318
spec 22503 127 22504
spec 33319 1 33320
subst 33309 13586 33310 33316 33321
subst 33309 33310 33304 33311 33322
= 33305 13
refl 174
law 33325
subst 33324 150 10904 29630 33326
subst 33307 33227 33304 33323 33327
subst 33306 174 33304 33328 33326
+ 10920 5
+ 12933 17
= 33331 1
+ 1 150
+ 5 148
= 33334 8
refl 33333
law 33336
subst 33335 150 10904 29630 33337
spec 12951 5 12953
subst 33332 33333 33304 33338 33339
= 33302 42
refl 33290
law 33342
subst 33341 128 10920 12911 33343
subst 33303 33330 33304 33340 33344
subst 33303 33304 174 33329 33345
subst 33303 174 18 3008 33346
mp 33291 33301 33347
mp 129 33289 33348
intro 33349
mp 147 3008 33350
intro 33351
gen 33352
mp 177 3008 33353
intro 33354
dne 33355
intro 33356
gen 33357
gen 33358
gen 33359
mp 182 33288 33360
intro 33361
= 31915 161
imp 33363 89
all 33364
imp 33365 89
= 31927 10990
imp 33367 89
all 33368
imp 33369 89
+ 9003 745
+ 10990 33371
= 33372 161
spec 33368 33371 3008
+ 1616 64
+ 11144 33375
= 33376 5324
= 1 22399
refl 1225
law 33379
subst 33378 1225 142 3008 33380
subst 1638 142 1225 33381 9419
* 22399 5
+ 1616 33383
+ 11144 33384
* 22399 1
= 33385 33386
= 1 12666
subst 33388 128 17 3008 12739
subst 616 17 128 33389 9632
= 33385 1
+ 9003 2521
+ 6606 33392
+ 64 33393
* 1225 128
* 22399 12666
= 1 33396
= 33396 1
+ 5 709
* 33399 10920
+ 17 1001
* 33401 12933
= 33402 1
+ 64 9003
+ 6606 2521
+ 33404 33405
+ 4204 1616
+ 22449 11859
+ 33407 33408
= 33409 1
+ 9003 33405
+ 64 33411
+ 1616 33408
+ 4204 33413
= 33414 13698
+ 1616 22474
+ 22449 14649
= 33416 33417
spec 14664 6606 14665
spec 33418 2521 33419
refl 33412
law 33421
subst 33415 33411 33393 33420 33422
+ 33407 1
= 33424 32897
spec 13742 9003 13743
spec 33425 33405 33426
subst 33410 33412 33394 33423 33427
* 5 10920
* 709 10920
+ 33429 33430
* 17 12933
* 1001 12933
+ 33432 33433
= 33434 1
+ 33404 33430
+ 33407 33433
= 33437 33424
= 33433 1
+ 712 10990
+ 4259 11144
= 33441 1
+ 6606 10990
+ 22449 11144
= 33444 22474
refl 33443
law 33446
subst 33445 10990 2521 18437 33447
+ 1 11144
= 33441 33449
refl 33440
law 33451
subst 33450 712 6606 23042 33452
subst 33442 33443 33405 33448 33453
spec 30078 1 30079
spec 13177 127 33455
subst 33439 33440 33405 33454 33456
refl 33436
law 33458
subst 33438 33430 33405 33457 33459
+ 1 33433
= 33434 33461
= 33432 1
+ 59 9003
+ 69 1616
= 33465 14650
refl 33464
law 33467
subst 33466 59 64 9320 33468
spec 22609 1 22610
spec 72 127 33470
subst 33463 33464 33404 33469 33471
refl 33431
law 33473
subst 33462 33429 33404 33472 33474
subst 33435 33436 33406 33460 33475
* 33401 1
+ 70 4341
= 33477 33478
* 150 1
+ 330 59
= 33480 33481
all 33482
spec 80 5 3008
spec 33483 709 33484
spec 33479 10920 33485
subst 33403 33431 33406 33476 33486
subst 33403 33406 33394 33428 33487
* 33399 128
* 33401 12666
= 33490 33477
refl 33489
law 33492
subst 33491 128 10920 12911 33493
* 1 12666
= 33396 33495
spec 22696 5 22697
refl 33395
law 33498
subst 33496 1225 33399 33497 33499
subst 33398 33489 33400 33494 33500
subst 33398 33400 33394 33488 33501
subst 33397 33395 33394 33502 33499
+ 6606 9003
+ 64 33504
+ 2521 33505
+ 22449 1616
+ 4204 33507
+ 11859 33508
= 33509 1
+ 2521 33504
+ 64 33511
+ 11859 33507
+ 4204 33513
= 33514 13698
= 33513 1
+ 2521 9003
+ 6606 33517
+ 11859 1616
+ 22449 33519
= 33520 22474
+ 11859 1
+ 1 11859
= 33522 33523
spec 15 2521 3008
spec 33524 9003 33525
refl 33518
law 33527
subst 33521 33517 33392 33526 33528
+ 11859 22474
+ 22449 33522
= 33530 33531
+ 2510 8
+ 2510 1
+ 5 33534
= 33533 33535
all 33536
spec 34 2521 3008
spec 33537 6606 33538
spec 33532 9003 33539
subst 33516 33518 33393 33529 33540
refl 33512
law 33542
subst 33515 33511 33393 33541 33543
+ 11859 13698
+ 4204 33522
= 33545 33546
spec 33537 64 33538
spec 33547 33504 33548
subst 33510 33512 33394 33544 33549
* 1225 1
+ 9003 33551
+ 2521 33552
+ 11859 33384
= 33554 33522
= 33384 1
+ 64 6606
+ 9003 33557
+ 4204 22449
+ 1616 33559
= 33560 1
+ 9003 6606
+ 64 33562
+ 1616 22449
+ 4204 33564
= 33565 13698
spec 14651 6606 14652
refl 33563
law 33568
subst 33566 33562 33504 33567 33569
spec 32898 6606 32899
subst 33561 33563 33505 33570 33571
= 33384 14649
= 33383 1
* 33399 1
* 33401 5
= 33576 1
+ 59 712
+ 69 4259
= 33579 1
+ 64 712
+ 4204 4259
= 33582 13698
refl 33581
law 33584
subst 33583 712 6606 23042 33585
= 33579 23046
refl 33578
law 33588
subst 33587 59 64 9320 33589
subst 33580 33581 33557 33586 33590
spec 33479 1 33485
subst 33577 33578 33557 33591 33592
= 33383 64
refl 33551
law 33595
subst 33594 1225 33399 33497 33596
subst 33574 33575 33557 33593 33597
refl 33552
law 33599
subst 33573 33551 33557 33598 33600
subst 33556 33558 33505 33572 33601
refl 33553
law 33603
subst 33555 33552 33505 33602 33604
+ 1 33384
= 33385 33606
+ 10990 33552
refl 33608
law 33609
subst 33607 10990 2521 18437 33610
subst 33391 33553 33506 33605 33611
subst 33391 33506 33394 33550 33612
subst 33391 33394 33395 33503 33613
subst 33387 128 17 33390 33614
subst 33377 1225 142 33382 33615
mp 33373 33374 33616
intro 33617
mp 33370 3008 33618
intro 33619
gen 33620
mp 131 3008 33621
intro 33622
dne 33623
mp 33366 3008 33624
intro 33625
gen 33626
mp 146 3008 33627
intro 33628
dne 33629
intro 33630
intro 33631
gen 33632
gen 33633
gen 33634
gen 33635
mp 173 33362 33636
intro 33637
+ 2472 1
= 33639 148
imp 33640 89
all 33641
imp 33642 89
+ 2475 1
= 33644 2472
imp 33645 89
all 33646
imp 33647 89
+ 2472 8
= 33649 148
spec 33646 8 3008
+ 2475 18
= 33652 10920
+ 22399 1
= 33652 33654
= 33652 1
+ 5 12639
+ 1 33657
+ 1225 128
+ 22399 12666
= 1 33660
= 33660 1
+ 33399 10920
+ 33401 12933
= 33664 1
+ 1 12639
+ 5 33666
spec 32 12639 13590
+ 709 10920
+ 5 33669
+ 1001 12933
+ 17 33671
= 33672 25
= 33671 1
+ 1 2472
+ 5 2475
= 33676 8
spec 22696 127 22697
refl 33675
law 33679
subst 33677 2472 12639 33678 33680
+ 1260 8
+ 5 17766
= 33682 33683
all 33684
spec 34 709 3008
spec 33685 1 33686
spec 12609 127 33687
subst 33674 33675 33666 33681 33688
refl 33670
law 33690
subst 33673 33669 33666 33689 33691
+ 33401 1
+ 17 12607
= 33693 33694
spec 22503 709 22504
spec 33695 10920 33696
subst 33665 33670 33667 33692 33697
subst 33665 33667 33658 33668 33698
+ 33399 128
+ 33401 12666
= 33701 33693
refl 33700
law 33703
subst 33702 128 10920 12911 33704
+ 1 12666
= 33660 33706
refl 33659
law 33708
subst 33707 1225 33399 33497 33709
subst 33662 33700 33663 33705 33710
subst 33662 33663 33658 33699 33711
subst 33661 33659 33658 33712 33709
+ 12639 13
+ 142 1001
+ 33715 11239
= 33716 1
+ 1 33399
+ 127 33718
+ 5 33401
+ 142 33720
= 33721 1
+ 127 33399
+ 1 33723
+ 142 33401
+ 5 33725
= 33726 8
+ 142 25
= 33728 33318
spec 12921 5 12922
spec 33729 709 33730
refl 33724
law 33732
subst 33727 33723 33657 33731 33733
spec 12649 33399 22981
subst 33722 33724 33658 33734 33735
+ 709 13
+ 127 33737
+ 1001 11239
+ 142 33739
= 33740 143
= 33739 1
+ 1 1225
+ 5 22399
= 33744 8
refl 33743
law 33746
subst 33745 1225 33399 33497 33747
spec 12609 5 33687
subst 33742 33743 33718 33748 33749
refl 33738
law 33751
subst 33741 33737 33718 33750 33752
+ 33715 1
+ 142 12607
= 33754 33755
= 29812 12918
all 33757
spec 23 127 3008
spec 33758 709 33759
spec 33756 13 33760
subst 33717 33738 33719 33753 33761
subst 33717 33719 33658 33736 33762
+ 12639 8
+ 33715 18
= 33765 33754
refl 33764
law 33767
subst 33766 8 13 13724 33768
+ 1 18
= 33652 33770
refl 33649
law 33772
subst 33771 2472 12639 33678 33773
subst 33656 33764 33714 33769 33774
subst 33656 33714 33658 33763 33775
subst 33656 33658 33659 33713 33776
subst 33655 128 17 33390 33777
subst 33653 1225 142 33382 33778
mp 33650 33651 33779
intro 33780
mp 33648 3008 33781
intro 33782
gen 33783
mp 131 3008 33784
intro 33785
dne 33786
mp 33643 3008 33787
intro 33788
gen 33789
mp 146 3008 33790
intro 33791
dne 33792
intro 33793
intro 33794
gen 33795
gen 33796
gen 33797
gen 33798
mp 160 33638 33799
intro 33800
= 12647 17
spec 27883 8 3008
+ 709 18
= 33804 1
= 33804 13
= 1 20378
subst 33807 12666 127 3008 20511
subst 2558 127 12666 33808 9489
+ 1 12933
+ 20378 5
= 1 33811
= 33811 1
+ 20686 5
= 33814 1
+ 5 12908
spec 32 142 13590
+ 17 1225
= 33818 25
spec 12597 1 12598
refl 12648
law 33821
subst 33819 143 12908 33820 33822
+ 20686 1
+ 17 12595
= 33824 33825
spec 22503 142 22504
spec 33826 1 33827
subst 33815 12648 33816 33823 33828
subst 33815 33816 33810 33817 33829
= 33811 13
spec 12597 5 12598
refl 12667
law 33833
subst 33831 12666 12933 33832 33834
subst 33813 12950 33810 33830 33835
subst 33812 12667 33810 33836 33834
+ 142 13
+ 709 11239
= 33839 1
+ 5 20378
= 33841 8
refl 33706
law 33843
subst 33842 12666 12933 33832 33844
spec 12610 1 12611
spec 12920 5 33846
subst 33840 33706 33810 33845 33847
= 33804 12595
refl 12647
law 33850
subst 33849 8 13 13724 33851
subst 33805 33838 33810 33848 33852
subst 33805 33810 12667 33837 33853
subst 33806 12666 127 33809 33854
subst 33805 128 17 33390 33855
mp 33802 33803 33856
intro 33857
mp 27885 3008 33858
intro 33859
gen 33860
mp 131 3008 33861
intro 33862
dne 33863
mp 22071 3008 33864
intro 33865
gen 33866
mp 131 3008 33867
intro 33868
dne 33869
intro 33870
intro 33871
gen 33872
gen 33873
gen 33874
mp 141 33801 33875
intro 33876
= 10955 1
spec 121 0 3008
= 10957 1
subst 33880 5 1 3008 10961
mp 33878 33879 33881
intro 33882
intro 33883
gen 33884
gen 33885
mp 126 33877 33886
intro 33887
= 11824 208
spec 115 51 3008
subst 1865 208 298 11843 33152
subst 11828 298 208 33891 11826
mp 33889 33890 33892
intro 33893
gen 33894
mp 118 33888 33895
intro 33896
spec 110 1 3008
mp 3 33898 13422
intro 33899
gen 33900
mp 113 33897 33901
intro 33902
= 11829 1
spec 105 0 3008
mp 33904 33905 11833
intro 33906
gen 33907
mp 108 33903 33908
intro 33909
* 1 0
= 33911 0
spec 100 0 3008
mul0 1
law 33914
mp 33912 33913 33915
intro 33916
gen 33917
mp 103 33910 33918
intro 33919
spec 95 1 3008
mp 56 33921 9425
intro 33922
gen 33923
mp 98 33920 33924
intro 33925
spec 90 51 3008
mp 53 33927 9423
intro 33928
gen 33929
mp 93 33926 33930
intro 33931
* 69 208
* 17 236
= 33933 33934
imp 84 33935
all 33936
* 59 0
* 5 33911
= 33938 33939
ind 84
* 69 0
= 33942 1
= 13383 70
= 1 13382
refl 33911
law 33946
subst 33945 33911 0 33915 33947
subst 33944 0 33911 33948 13388
subst 3524 13382 33939 33949 13389
mul0 59
law 33951
subst 33943 0 33939 33950 33952
mp 33940 33941 33953
* 812 6
= 33955 1
+ 82 69
* 812 5
+ 33958 812
= 33959 1
+ 83 69
+ 25572 812
= 33962 1
+ 59 5
* 17 33964
+ 69 17
* 127 33966
= 33967 330
= 1 32790
mulS 5 1
law 33970
refl 236
law 33972
subst 33969 236 33964 33971 33973
refl 33965
law 33975
subst 33968 33964 236 33974 33976
= 1 33967
* 127 601
+ 25572 330
= 33979 33980
spec 23365 59 23366
spec 33981 5 33982
subst 33978 33965 33961 33983 33976
subst 33963 33965 33934 33977 33984
= 33959 24740
refl 33957
law 33987
subst 33986 82 83 3008 33988
subst 33960 33961 33934 33985 33989
mulS 69 1
law 33991
subst 33956 33957 33934 33990 33992
intro 33993
gen 33994
mp 33937 33954 33995
gen 33996
gen 33997
mp 87 33932 33998
intro 33999
* 2421 5
= 34001 1
* 1 18
* 5 2421
= 34004 1
+ 8852 64
+ 9003 4204
= 34007 1
+ 70 64
+ 163 4204
= 34010 27362
spec 66 1 3008
spec 65 5 34012
refl 34009
law 34014
subst 34011 64 59 34013 34015
= 34007 11899
spec 65 17 34012
refl 34006
law 34019
subst 34017 8852 70 34018 34020
subst 34008 34009 77 34016 34021
* 5 128
+ 9003 59
= 34023 34024
spec 73 17 13627
spec 34025 5 34026
subst 34005 34006 77 34022 34027
* 2421 1
* 1 2421
= 34029 34030
spec 66 18 3008
spec 34031 1 34032
subst 34002 34003 77 34028 34033
gen 34034
gen 34035
gen 34036
mp 81 34000 34037
intro 34038
* 17 16574
+ 69 235
= 34040 34041
imp 72 34042
all 34043
* 5 11829
+ 59 13382
= 34045 34046
ind 72
* 17 10955
= 34049 1
+ 59 0
+ 69 0
= 34052 601
refl 34051
law 34054
subst 34053 0 13382 13389 34055
= 1 34052
add0 59
law 34058
subst 34057 34051 59 34059 34055
subst 30657 34051 34046 34056 34060
= 34049 70
refl 34045
law 34063
subst 34062 11829 1 11833 34064
subst 34050 59 34046 34061 34065
mp 34047 34048 34066
* 127 16575
= 34068 1
* 17 9
* 127 16562
= 34071 1
+ 68 17
* 127 18
+ 34074 127
= 34075 1
+ 71 17
+ 812 163
+ 34078 127
= 34079 1
+ 70 17
+ 69 34081
+ 163 127
+ 812 34083
= 34084 813
mulS 17 1
law 34086
subst 32711 235 34081 34087 32713
refl 34082
law 34089
subst 34085 34081 235 34088 34090
+ 34078 1
+ 812 27362
= 34092 34093
+ 27657 1
+ 864 8
= 34095 34096
all 34097
spec 23 69 3008
spec 34098 70 34099
spec 34094 17 34100
subst 34080 34082 34041 34091 34101
= 34075 10920
refl 34073
law 34104
subst 34103 68 71 3008 34105
subst 34076 34077 34041 34102 34106
mulS 17 8
law 34108
subst 34072 34073 34041 34107 34109
= 34068 330
refl 34040
law 34112
subst 34111 16574 9 32989 34113
subst 34069 34070 34041 34110 34114
intro 34115
gen 34116
mp 34044 34067 34117
gen 34118
gen 34119
mp 75 34039 34120
intro 34121
= 236 11890
imp 65 34123
all 34124
= 33911 48
ind 65
= 13382 1
subst 34128 0 48 11765 33915
mp 34126 34127 34129
= 32790 1
= 33966 1
spec 62 1 3008
spec 61 5 34133
subst 11893 11890 11892 34134 11910
= 33966 42
refl 33964
law 34137
subst 34136 59 64 3008 34138
subst 34132 11892 11890 34135 34139
subst 34131 33964 11890 34140 33971
intro 34141
gen 34142
mp 34125 34130 34143
gen 34144
mp 67 34122 34145
intro 34146
* 6 208
+ 236 208
= 34148 34149
imp 61 34150
all 34151
+ 33911 0
= 30367 34153
ind 61
= 30371 1
+ 13382 0
= 1 34157
add0 33911
law 34159
refl 34153
law 34161
subst 34158 34153 33911 34160 34162
subst 3524 33911 34153 34163 33948
subst 34156 0 34153 34164 30375
mp 34154 34155 34165
* 183 6
= 34167 1
+ 25145 183
= 34169 1
+ 60 6
+ 69 5
+ 34172 183
= 34173 1
+ 60 5
s 34175
+ 34172 17
s 34177
= 34178 1
+ 33964 1
s 34180
+ 33966 5
s 34182
= 34183 1
+ 33964 208
+ 33966 6
= 34186 13754
refl 34185
law 34188
subst 34187 33964 236 33974 34189
= 1 34186
addS 33964 1
law 34192
subst 34191 34185 34181 34193 34189
subst 34184 34185 34149 34190 34194
= 34178 208
+ 34172 1
+ 601 5
= 34197 34198
+ 1195 1
+ 813 5
= 34200 34201
all 34202
spec 29 59 3008
spec 34203 1 34204
spec 34199 5 34205
refl 34176
law 34207
subst 34196 34175 34180 34206 34208
subst 34179 34181 34149 34195 34209
addS 60 5
law 34211
subst 34174 34176 34149 34210 34212
= 34169 33179
subst 34214 58 60 3008 30488
subst 34170 34171 34149 34213 34215
mulS 6 1
law 34217
subst 34168 30486 34149 34216 34218
intro 34219
gen 34220
mp 34152 34166 34221
gen 34222
mp 63 34147 34223
intro 34224
* 51 208
= 34226 208
imp 56 34227
all 34228
= 26796 0
ind 56
mp 34230 34231 26876
* 51 6
= 34233 1
+ 55 51
+ 967 51
= 34236 1
+ 55 0
s 34238
+ 967 0
s 34240
= 34241 1
subst 30586 55 1 3008 30588
= 34241 208
add0 55
law 34245
refl 34239
law 34247
subst 34244 34238 55 34246 34248
subst 34242 30579 208 34243 34249
addS 55 0
law 34251
subst 34237 34239 208 34250 34252
mulS 51 1
law 34254
subst 34234 34235 208 34253 34255
intro 34256
gen 34257
mp 34229 34232 34258
mp 57 34225 34259
intro 34260
= 13618 1
+ 33911 1
+ 13382 5
= 34264 1
= 34264 13
refl 34263
law 34267
subst 34266 33911 0 33915 34268
subst 34265 2 1 13422 34269
mulS 1 0
law 34271
subst 34262 34263 1 34270 34272
gen 34273
mp 54 34261 34274
intro 34275
* 0 208
= 34277 0
imp 49 34278
all 34279
= 344 0
ind 49
mp 34281 34282 32326
* 0 6
= 34284 1
+ 48 0
+ 9685 0
= 34287 1
add0 48
law 34289
subst 34288 48 0 3008 34290
mulS 0 1
law 34292
subst 34285 34286 0 34291 34293
intro 34294
gen 34295
mp 34280 34283 34296
mp 50 34276 34297
intro 34298
= 128 25
imp 34300 17385
= 143 8
imp 34302 27676
all 34303
spec 40 17 3008
spec 34304 5 34305
spec 34301 1 34306
= 150 1
spec 14 5 11825
subst 10905 13 8 34309 3008
subst 34308 42 8 34310 29350
mp 36 34307 34311
intro 34312
gen 34313
gen 34314
gen 34315
mp 47 34299 34316
intro 34317
+ 17 208
= 34319 16574
imp 34320 37
imp 38 34321
all 34322
= 10955 11829
imp 34324 119
ind 38
subst 33880 11829 1 11833 3008
subst 880 10955 1 34327 12288
intro 34328
mp 34325 34326 34329
= 33212 9
inj 25 8
law 34332
+ 127 6
= 34334 1
subst 34335 16574 9 32989 3008
= 1 34334
addS 17 1
law 34338
refl 34319
law 34340
subst 34337 34319 33212 34339 34341
subst 33215 34319 9 34336 34342
mp 34331 34333 34343
mp 36 3008 34344
intro 34345
intro 34346
gen 34347
mp 34323 34330 34348
gen 34349
gen 34350
mp 41 34318 34351
intro 34352
+ 127 18
= 34354 1
+ 2421 5
= 34356 1
+ 29860 1
= 34358 23225
spec 22503 17 22504
spec 34359 1 34360
= 34356 13
spec 10921 5 10922
refl 19
law 34364
subst 34362 18 11239 34363 34365
subst 34357 15716 31 34361 34366
= 1 34356
+ 2421 1
= 34369 23224
spec 12669 5 12670
spec 34370 1 34371
subst 34368 19 20 34372 34365
subst 34355 19 31 34367 34373
gen 34374
gen 34375
gen 34376
mp 35 34353 34377
intro 34378
+ 17 13
+ 150 17
= 1 34381
spec 12669 1 12670
spec 22502 5 34383
refl 26
law 34385
subst 34382 26 34380 34384 34386
= 34354 128
refl 20
law 34389
subst 34388 8 13 13724 34390
subst 34355 34380 26 34387 34391
subst 34357 20 26 34392 34372
gen 34393
gen 34394
gen 34395
mp 30 34379 34396
intro 34397
+ 18 208
+ 17 16574
= 34399 34400
imp 21 34401
all 34402
+ 8 0
+ 5 11829
= 34404 34405
ind 21
+ 18 0
= 34408 1
= 1 10955
refl 11829
law 34411
subst 34410 11829 1 11833 34412
subst 16367 1 11829 34413 13425
add0 8
law 34415
subst 34409 8 34405 34414 34416
mp 34406 34407 34417
+ 2421 6
= 34419 1
s 19
s 34356
= 34422 1
s 20
s 34354
= 34425 1
+ 17 9
+ 127 16562
= 34428 128
refl 34427
law 34430
subst 34429 9 16574 32990 34431
= 1 34428
addS 17 8
law 34434
subst 34433 34427 34424 34435 34431
subst 34426 34427 34400 34432 34436
= 34422 208
refl 34421
law 34439
subst 34438 19 20 3008 34440
subst 34423 34424 34400 34437 34441
addS 18 1
law 34443
subst 34420 34421 34400 34442 34444
intro 34445
gen 34446
mp 34403 34418 34447
gen 34448
gen 34449
mp 24 34398 34450
intro 34451
= 16574 15693
imp 14 34453
all 34454
= 11829 2
ind 14
= 1 29802
refl 2
law 34459
subst 34458 2 1 13422 34460
subst 33878 1 2 34461 11833
mp 34456 34457 34462
spec 11 1 3008
spec 10 5 34464
subst 15695 15693 15637 34465 15701
subst 16584 8 13 3008 16586
subst 16573 15637 15693 34466 34467
subst 16577 9 15693 34468 32989
intro 34469
gen 34470
mp 34455 34463 34471
gen 34472
mp 16 34452 34473
intro 34474
+ 6 208
s 16574
= 34476 34477
imp 10 34478
all 34479
+ 208 0
= 34481 11830
ind 10
+ 6 0
= 34484 1
subst 33130 1 11829 34413 33152
add0 208
law 34487
subst 34485 208 11830 34486 34488
mp 34482 34483 34489
+ 183 6
= 34491 1
s 7
s 24928
= 34494 1
s 9
s 16562
= 34497 208
refl 34496
law 34499
subst 34498 9 16574 32990 34500
= 34494 208
refl 34493
law 34503
subst 34502 7 9 3008 34504
subst 34495 34496 34477 34501 34505
addS 6 1
law 34507
subst 34492 34493 34477 34506 34508
intro 34509
gen 34510
mp 34480 34490 34511
gen 34512
mp 12 34475 34513
intro 34514
+ 0 208
= 34516 208
imp 3 34517
all 34518
= 26893 0
ind 3
mp 34520 34521 26895
+ 0 6
= 34523 1
s 2
s 29802
= 34526 208
refl 34525
law 34528
subst 34527 2 1 3008 34529
addS 0 1
law 34531
subst 34524 34525 208 34530 34532
intro 34533
gen 34534
mp 34519 34522 34535
mp 4 34515 34536"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 11
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 8
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 8
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 3
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 11 result5
    (link Peanis.Theory.pa target part5.rest 7 result6
    (link Peanis.Theory.pa target part6.rest 8 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 8 result18
    (link Peanis.Theory.pa target part18.rest 3 result19
    (link Peanis.Theory.pa target part19.rest 1 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((n2 * n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n2 * n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n2) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n2) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 * n1)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = (n0 * n1)) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = (n0 * n1)) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (n0 * n1)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * n1)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n1) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n1) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 * n4) = ((n5 * n6) * n2)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, ((n2 * n7) = n0)) ∧ ((∃ n7 : Nat, ((n2 * n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n1)) → (∃ n8 : Nat, ((n7 * n8) = n2))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n2)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n2)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 * n1))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = (n0 * n1))) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = (n0 * n1))) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (n0 * n1)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * n1)) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n1)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n1)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n6)))))))) → ((n3 * n4) = ((n5 * n6) * n2)))))))))))))) :=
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
