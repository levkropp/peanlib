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
s 1
v n0
+ 2 3
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 5 3
v n3
= 27 28
imp 29 7
all 30
imp 31 7
imp 32 7
+ 1 3
* 1 11
s 35
= 34 36
imp 37 7
all 38
imp 39 7
v n2
* 3 36
+ 42 0
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
s 41
+ 51 3
v n7
= 52 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 51 28
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 11
= 5 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
v n8
= 12 75
imp 76 7
all 77
imp 78 7
= 12 28
imp 80 7
all 81
imp 82 7
imp 83 18
imp 79 84
all 85
s 58
+ 87 3
s 51
* 89 28
s 90
= 88 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 58
= 5 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 86 104
imp 86 7
= 59 91
imp 107 7
all 108
imp 109 7
+ 96 11
= 5 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 110 116
imp 117 7
imp 106 118
imp 119 7
imp 105 120
imp 121 7
imp 74 122
imp 57 123
all 124
all 125
s 5
+ 127 3
s 13
* 129 11
s 130
= 128 131
imp 132 7
all 133
imp 134 7
* 3 131
+ 136 5
= 41 137
imp 138 7
all 139
imp 140 7
imp 141 7
imp 135 142
imp 143 7
imp 144 7
imp 126 145
imp 146 7
imp 147 7
imp 50 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
s 3
= 157 28
* 75 53
= 52 159
imp 160 7
all 161
imp 162 7
v n9
* 164 75
= 12 165
imp 166 7
all 167
imp 168 7
imp 169 84
all 170
imp 171 104
imp 171 7
imp 173 118
imp 174 7
imp 172 175
imp 176 7
imp 74 177
imp 163 178
all 179
all 180
* 28 5
s 182
+ 183 3
v n6
* 185 13
s 186
* 187 11
s 188
= 184 189
imp 190 7
all 191
imp 192 7
* 3 189
+ 194 182
= 41 195
imp 196 7
all 197
imp 198 7
imp 199 7
imp 193 200
imp 201 7
imp 202 7
imp 181 203
imp 204 7
imp 205 7
imp 50 206
imp 207 7
imp 208 7
all 209
imp 210 7
imp 211 7
all 212
imp 213 7
imp 158 214
imp 156 215
imp 33 216
imp 26 217
all 218
all 219
all 220
all 221"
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
+ 51 1
* 51 5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 0
= 17 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
= 184 0
imp 262 89
all 263
imp 264 89
* 183 127
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 142 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
v n6
= 59 281
imp 282 89
all 283
imp 284 89
= 59 127
imp 286 89
all 287
imp 288 89
= 1 51
imp 289 290
imp 285 291
all 292
s 6
+ 294 1
s 183
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 6
= 142 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 293 311
imp 293 89
= 7 298
imp 314 89
all 315
imp 316 89
+ 303 5
= 142 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 313 325
imp 326 89
imp 312 327
imp 328 89
imp 280 329
imp 265 330
all 331
all 332
imp 261 89
imp 333 334
imp 335 89
imp 336 89
imp 261 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
= 246 6
imp 347 89
all 348
imp 349 89
all 350
= 246 17
imp 352 89
all 353
imp 354 89
= 246 5
imp 356 89
all 357
imp 358 89
= 246 69
imp 360 89
all 361
imp 362 89
imp 359 363
imp 355 364
all 365
all 366
* 127 1
= 368 17
imp 369 89
all 370
imp 371 89
= 368 69
imp 373 89
all 374
imp 375 89
imp 372 376
all 377
all 378
all 379
imp 188 123
all 381
all 382
= 25 69
imp 384 89
all 385
imp 386 89
imp 359 387
all 388
all 389
= 8 127
imp 391 89
all 392
imp 393 89
= 59 17
imp 395 89
all 396
imp 397 89
imp 394 398
imp 359 399
all 400
imp 136 89
imp 401 402
imp 403 89
imp 404 89
imp 359 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
s 127
= 7 413
imp 414 89
all 415
imp 416 89
* 413 1
+ 418 5
= 419 17
imp 420 89
all 421
imp 422 89
imp 423 89
imp 417 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
* 267 1
+ 432 5
= 433 142
imp 434 89
all 435
imp 436 89
imp 437 89
imp 271 438
imp 439 89
imp 440 280
all 441
all 442
all 443
all 444
imp 280 89
all 446
imp 447 89
all 448
all 449
all 450
imp 359 212
all 452
* 5 5
* 5 454
s 455
= 58 456
imp 457 89
all 458
imp 459 89
imp 359 460
all 461
* 127 17
* 463 59
* 163 70
= 464 465
all 466
all 467
all 468
all 469
= 246 142
imp 471 89
all 472
imp 473 89
= 8 142
imp 475 89
all 476
imp 477 89
v n5
= 59 479
imp 480 89
all 481
imp 482 89
imp 478 483
imp 359 484
all 485
= 25 127
imp 487 89
all 488
imp 489 89
= 7 17
imp 491 89
all 492
imp 493 89
* 183 479
s 495
* 496 5
* 413 479
s 498
* 499 1
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 494 508
imp 490 509
imp 486 510
imp 474 511
all 512
all 513
all 514
all 515
s 70
* 5 517
+ 518 1
* 17 519
s 520
s 69
* 522 517
= 521 523
all 524
all 525
all 526
imp 219 289
imp 359 528
all 529
= 7 127
imp 531 89
all 532
imp 533 89
* 6 142
s 535
* 536 1
* 413 142
s 538
* 539 17
s 540
= 537 541
imp 542 89
all 543
imp 544 89
imp 534 545
all 546
imp 547 89
all 548
imp 549 89
imp 530 550
imp 355 551
all 552
all 553
s 418
+ 463 5
* 555 556
+ 17 557
* 1 556
+ 559 17
* 560 413
+ 561 5
= 558 562
all 563
all 564
all 565
all 566
= 184 539
imp 568 89
all 569
imp 570 89
* 1 539
+ 572 17
= 479 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 571 578
imp 579 89
* 539 1
= 581 5
imp 582 89
all 583
imp 584 89
+ 479 5
= 586 573
imp 587 89
all 588
imp 589 89
imp 590 89
imp 571 591
imp 592 89
imp 585 593
imp 580 594
all 595
all 596
all 597
all 598
all 599
= 246 127
imp 601 89
all 602
imp 603 89
= 59 142
imp 605 89
all 606
imp 607 89
imp 394 608
imp 359 609
all 610
= 5 573
imp 612 89
all 613
imp 614 89
imp 615 89
imp 571 616
imp 617 89
= 184 479
imp 619 89
all 620
imp 621 89
* 183 281
s 623
= 7 624
imp 625 89
all 626
imp 627 89
v n7
* 1 624
+ 630 5
= 629 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 628 636
imp 637 89
= 127 631
imp 639 89
all 640
imp 641 89
imp 642 89
imp 628 643
imp 644 89
imp 638 645
imp 622 646
all 647
all 648
imp 649 89
imp 618 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 394 655
imp 611 656
imp 604 657
all 658
all 659
all 660
all 661
imp 280 478
all 663
all 664
all 665
all 666
imp 215 494
all 668
all 669
s 142
+ 671 1
s 479
= 672 673
imp 674 89
all 675
imp 676 89
* 671 5
+ 678 127
= 679 479
* 671 1
+ 681 17
= 682 479
imp 683 219
imp 680 684
imp 677 685
all 686
all 687
all 688
all 689
all 690
all 691
= 184 413
imp 693 89
all 694
imp 695 89
+ 418 17
= 697 142
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
= 419 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 417 709
imp 710 89
imp 711 119
imp 704 712
all 713
all 714
all 715
all 716
imp 280 440
all 718
all 719
all 720
all 721
= 7 539
imp 723 89
all 724
imp 725 89
+ 572 5
= 479 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
imp 734 119
imp 580 735
all 736
all 737
all 738
all 739
all 740
= 143 5
imp 742 89
all 743
imp 744 89
* 183 142
s 746
= 7 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 5
= 127 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 638 760
imp 622 761
all 762
all 763
imp 764 89
all 765
imp 766 89
imp 745 767
imp 401 768
imp 359 769
all 770
all 771
all 772
all 773
+ 413 1
s 678
= 775 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 127
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
= 184 281
imp 790 89
all 791
imp 792 89
* 183 629
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n8
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 280
imp 793 810
all 811
all 812
imp 813 89
imp 789 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
all 822
all 823
all 824
all 825
* 183 800
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n9
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 638
imp 622 843
all 844
all 845
= 184 127
imp 847 89
all 848
imp 849 89
= 479 753
imp 851 89
all 852
imp 853 89
imp 854 89
imp 751 855
imp 856 89
imp 857 638
imp 850 858
imp 846 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
= 59 800
imp 868 89
all 869
imp 870 89
imp 871 291
all 872
imp 873 311
imp 873 89
imp 875 325
imp 876 89
imp 874 877
imp 878 89
imp 280 879
imp 793 880
all 881
all 882
imp 789 89
imp 883 884
imp 885 89
imp 886 89
imp 261 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 608 291
all 896
imp 897 89
s 281
= 184 899
imp 900 89
all 901
imp 902 89
imp 903 880
all 904
all 905
s 671
* 907 5
s 908
= 775 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 127
= 17 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 89
imp 906 923
imp 924 89
imp 925 89
imp 261 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 898 934
imp 895 935
all 936
all 937
all 938
s 413
+ 940 1
= 941 909
imp 942 89
all 943
imp 944 89
+ 914 413
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 906 954
imp 955 89
imp 956 89
imp 261 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 897 965
imp 895 966
all 967
all 968
all 969
imp 895 89
all 971
imp 972 89
all 973
all 974
= 59 629
imp 976 89
all 977
imp 978 89
imp 979 291
all 980
imp 981 311
imp 981 89
imp 983 325
imp 984 89
imp 982 985
imp 986 89
imp 280 987
imp 265 988
all 989
all 990
= 775 248
imp 992 89
all 993
imp 994 89
+ 253 127
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 991 1004
imp 1005 89
imp 1006 89
imp 261 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 206
all 1016
all 1017
= 184 629
imp 1019 89
all 1020
imp 1021 89
= 59 833
imp 1023 89
all 1024
imp 1025 89
imp 1026 291
all 1027
imp 1028 311
imp 1028 89
imp 1030 325
imp 1031 89
imp 1029 1032
imp 1033 89
imp 280 1034
imp 1022 1035
all 1036
all 1037
* 673 5
s 1039
= 775 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1038 1054
imp 1055 89
imp 1056 89
imp 261 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 608 290
imp 483 1066
all 1067
imp 1068 209
imp 1068 89
imp 1070 119
imp 1071 89
imp 1069 1072
imp 1073 89
imp 1074 89
imp 1065 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 934 1080
all 1081
all 1082
all 1083
= 672 1040
imp 1085 89
all 1086
imp 1087 89
+ 1045 142
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1095 89
imp 1096 89
imp 1038 1097
imp 1098 89
imp 1099 89
imp 261 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1065 119
imp 1108 1109
all 1110
all 1111
all 1112
all 1113
s 629
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1035
all 1120
all 1121
s 673
* 1123 5
s 1124
= 775 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 127
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1122 1139
imp 1140 89
imp 1141 89
imp 261 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 6
imp 1068 1151
= 1 5
imp 1070 1153
imp 1154 89
imp 1152 1155
imp 1156 89
imp 1150 1157
imp 1108 1158
all 1159
all 1160
all 1161
all 1162
= 70 5
imp 1164 89
all 1165
imp 1166 89
= 368 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 372 1172
all 1173
all 1174
all 1175
imp 398 290
imp 289 1177
all 1178
imp 608 1177
all 1180
imp 1179 1181
imp 372 1182
all 1183
all 1184
all 1185
imp 398 291
all 1187
imp 1179 1188
all 1189
all 1190
imp 231 89
all 1192
imp 1193 89
imp 1194 206
all 1195
imp 398 398
imp 102 1197
all 1198
imp 1199 89
imp 92 1200
imp 1201 89
imp 1202 89
imp 102 1203
imp 1204 89
all 1205
+ 69 1
= 1207 127
imp 1208 89
imp 534 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 359 1217
all 1218
all 1219
= 17 0
= 1 127
imp 1221 1222
+ 368 5
= 1224 142
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 534 1229
imp 1230 89
imp 604 1231
imp 1232 89
imp 1223 1233
imp 1234 89
imp 1211 1235
all 1236
all 1237
all 1238
all 1239
= 5 0
= 1 17
imp 1241 1242
+ 70 5
= 1244 127
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 494 1249
imp 1250 89
imp 355 1251
imp 1252 89
imp 1243 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
all 1259
imp 289 398
imp 608 1261
all 1262
imp 1263 89
imp 398 1264
imp 1265 89
imp 1266 89
imp 289 1267
imp 1268 89
imp 608 398
imp 289 1270
all 1271
imp 1272 89
imp 289 1273
imp 1274 89
imp 1275 89
imp 398 1276
imp 1277 89
imp 1269 1278
all 1279
all 1280
all 1281
= 368 18
imp 1283 89
all 1284
imp 1285 89
imp 1286 1171
imp 372 1287
all 1288
all 1289
all 1290
imp 1286 372
imp 1171 1292
all 1293
all 1294
all 1295
+ 17 163
+ 0 368
= 1297 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 1167
all 1306
all 1307
* 479 5
+ 142 1309
* 479 1
+ 127 1311
= 1310 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
+ 127 1309
+ 17 1311
= 1320 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 1310 1321
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1328 1335
imp 1319 1336
all 1337
all 1338
all 1339
all 1340
* 142 5
+ 127 1342
* 142 1
+ 17 1344
= 1343 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
+ 17 1342
+ 127 1344
= 1353 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1352 1361
all 1362
all 1363
all 1364
= 1344 127
imp 1366 89
all 1367
imp 1368 89
imp 1352 1328
imp 1369 1370
all 1371
all 1372
all 1373
all 1374
imp 1167 1305
all 1376
all 1377
imp 483 398
imp 608 1379
all 1380
imp 1381 89
imp 608 1382
imp 1383 89
imp 1384 89
imp 289 1385
imp 1386 89
imp 289 1379
all 1388
imp 1389 89
imp 608 1390
imp 1391 89
imp 1392 89
imp 398 1393
imp 1394 89
imp 1387 1395
imp 1319 1396
all 1397
all 1398
all 1399
all 1400
imp 1221 1241
= 7 142
imp 1403 89
all 1404
imp 1405 89
+ 463 1
= 1407 142
imp 1408 89
imp 1406 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 604 1414
imp 1415 89
imp 1402 1416
imp 1417 89
imp 1211 1418
all 1419
all 1420
all 1421
all 1422
imp 1241 206
imp 355 1214
imp 1425 89
imp 1424 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
all 1431
all 1432
= 775 479
imp 1434 89
all 1435
imp 1436 89
* 142 127
+ 1438 17
= 1439 479
imp 1440 89
imp 1437 1441
imp 1442 89
= 7 479
imp 1444 89
all 1445
imp 1446 89
+ 1342 1
= 1448 479
imp 1449 89
imp 1447 1450
imp 1451 89
= 127 5
= 17 1
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1452 1457
imp 1443 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
imp 1235 1211
imp 1418 1466
imp 604 1467
all 1468
all 1469
all 1470
all 1471
imp 1235 1208
imp 1418 1473
all 1474
all 1475
all 1476
all 1477
+ 142 368
= 1297 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1255 1486
all 1487
all 1488
all 1489
= 127 0
= 5 17
imp 1491 1492
= 184 142
imp 1494 89
all 1495
imp 1496 89
+ 1344 17
= 1498 127
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 474 1505
imp 1506 89
imp 1493 1507
imp 1508 89
imp 483 1270
all 1510
imp 1511 89
imp 289 1512
imp 1513 89
imp 1514 89
imp 608 1515
imp 1516 89
imp 1395 1517
imp 1509 1518
all 1519
all 1520
all 1521
all 1522
imp 1269 89
all 1524
imp 1525 89
imp 490 1526
all 1527
all 1528
all 1529
all 1526
all 1531
* 463 1
= 1533 163
imp 1534 89
all 1535
imp 1536 89
imp 1167 1537
all 1538
all 1539
all 1540
imp 1221 89
imp 1537 1167
imp 1542 1543
all 1544
all 1545
all 1546
= 368 479
imp 1548 89
all 1549
imp 1550 89
= 368 142
imp 1552 89
all 1553
imp 1554 89
imp 483 608
imp 285 1556
all 1557
imp 1558 89
imp 1555 1559
imp 1560 89
imp 1561 89
imp 1551 1562
imp 1563 89
* 17 479
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 142
= 59 1570
imp 1571 89
all 1572
imp 1573 89
* 17 127
= 59 1575
imp 1576 89
all 1577
imp 1578 89
imp 1574 1579
imp 1569 1580
imp 1564 1581
all 1582
all 1583
all 1584
all 1585
all 1586
imp 119 1167
all 1588
all 1589
= 55 17
imp 1591 89
all 1592
imp 1593 89
= 59 51
imp 1595 89
all 1596
imp 1597 89
imp 398 1598
imp 289 1599
all 1600
imp 1601 89
imp 97 1602
imp 1603 89
imp 1604 89
imp 1594 1605
imp 1606 89
imp 1179 1607
all 1608
all 1609
= 59 463
imp 1611 89
all 1612
imp 1613 89
imp 1614 289
imp 289 1614
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1188 1619
all 1620
all 1621
all 1622
imp 398 1066
all 1624
imp 1614 398
imp 398 1614
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1625 1630
all 1631
all 1632
all 1633
= 59 1438
imp 1635 89
all 1636
imp 1637 89
imp 1638 1177
all 1639
imp 1179 89
imp 1181 1641
imp 1642 89
imp 1640 1643
imp 1643 1640
imp 1645 89
imp 1644 1646
imp 1647 89
all 1648
all 1649
all 1650
s 51
+ 1652 1
= 1653 127
imp 1654 89
all 1655
imp 1656 89
imp 290 89
imp 1658 1222
imp 608 1659
all 1660
imp 1661 89
imp 1657 1662
imp 1663 89
imp 372 89
* 833 629
= 184 1666
imp 1667 89
all 1668
imp 1669 89
v n10
* 1671 833
= 59 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 291
all 1677
imp 1678 311
imp 1678 89
imp 1680 325
imp 1681 89
imp 1679 1682
imp 1683 89
imp 280 1684
imp 1670 1685
all 1686
all 1687
* 629 479
s 1689
* 1690 5
s 1691
= 672 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 142
= 17 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
imp 1705 89
imp 1688 1706
imp 1707 89
imp 1708 89
imp 261 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1670 1035
all 1718
all 1719
+ 142 127
s 1721
+ 1722 1
= 1723 1692
imp 1724 89
all 1725
imp 1726 89
+ 1697 1721
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1720 1736
imp 1737 89
imp 1738 89
imp 261 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1065 1747
imp 1717 1748
all 1749
all 1750
s 1666
= 184 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 1685
all 1757
all 1758
s 1690
* 1760 5
s 1761
= 672 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 142
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 261 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1756 1035
all 1788
all 1789
= 1723 1762
imp 1791 89
all 1792
imp 1793 89
+ 1767 1721
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1790 1803
imp 1804 89
imp 1805 89
imp 261 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1150 1814
imp 1787 1815
all 1816
all 1817
imp 1751 1818
imp 1665 1819
imp 1664 1820
all 1821
all 1822
all 1823
imp 483 291
all 1825
= 184 800
imp 1827 89
all 1828
imp 1829 89
v n11
* 1831 1671
= 59 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 291
all 1837
imp 1838 311
imp 1838 89
imp 1840 325
imp 1841 89
imp 1839 1842
imp 1843 89
imp 280 1844
imp 1830 1845
all 1846
all 1847
* 899 5
s 1849
= 672 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 142
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1863 89
imp 1848 1864
imp 1865 89
imp 1866 89
imp 261 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 59 1671
imp 1876 89
all 1877
imp 1878 89
imp 1879 291
all 1880
imp 1881 311
imp 1881 89
imp 1883 325
imp 1884 89
imp 1882 1885
imp 1886 89
imp 280 1887
imp 1022 1888
all 1889
all 1890
imp 1891 1054
imp 1892 89
imp 1893 89
imp 261 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1830 1888
all 1903
all 1904
= 1723 1850
imp 1906 89
all 1907
imp 1908 89
+ 1855 1721
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1905 1918
imp 1919 89
imp 1920 89
imp 261 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1902 1929
imp 1875 1930
all 1931
all 1932
s 800
= 184 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 1845
all 1939
all 1940
s 899
* 1942 5
s 1943
= 672 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 142
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1941 1958
imp 1959 89
imp 1960 89
imp 261 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1938 1888
all 1970
all 1971
= 1723 1944
imp 1973 89
all 1974
imp 1975 89
+ 1949 1721
= 17 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1984 89
imp 1972 1985
imp 1986 89
imp 1987 89
imp 261 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1902 1996
imp 1969 1997
all 1998
all 1999
imp 1933 2000
imp 1826 2001
all 2002
all 2003
all 2004
all 2005
imp 207 123
imp 1167 2007
all 2008
all 2009
* 1671 800
+ 2011 1115
= 184 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1845
all 2017
all 2018
* 800 281
+ 2020 673
s 2021
* 2022 5
s 2023
= 672 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 142
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
imp 261 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 775 1944
imp 2050 89
all 2051
imp 2052 89
+ 1949 127
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 1972 2062
imp 2063 89
imp 2064 89
imp 261 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2016 1888
all 2074
all 2075
= 1723 2024
imp 2077 89
all 2078
imp 2079 89
+ 2029 1721
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2080 2086
imp 2087 89
imp 2088 89
imp 2076 2089
imp 2090 89
imp 2091 89
imp 261 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2073 2100
imp 2049 2101
all 2102
all 2103
imp 1406 2104
all 2105
imp 1751 2106
imp 1665 2107
imp 1664 2108
all 2109
all 2110
all 2111
= 1653 17
imp 2113 89
all 2114
imp 2115 89
imp 1658 1242
imp 289 2117
all 2118
imp 2119 89
imp 2116 2120
imp 2121 89
imp 1167 89
all 1751
imp 2123 2124
imp 2122 2125
all 2126
all 2127
imp 1171 1286
imp 372 2129
all 2130
all 2131
all 2132
+ 127 17
= 59 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 290
imp 289 2139
all 2140
imp 2141 1179
imp 1179 2141
imp 2143 89
imp 2142 2144
imp 2145 89
all 2146
all 2147
imp 793 988
all 2149
all 2150
imp 2151 884
imp 2152 89
imp 2153 89
imp 261 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 793 1035
all 2163
all 2164
imp 2165 884
imp 2166 89
imp 2167 89
imp 261 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
+ 800 281
= 184 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 1035
all 2182
all 2183
+ 479 127
s 2185
+ 2186 1
+ 281 142
s 2188
* 2189 5
s 2190
= 2187 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 2185
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
imp 2184 2205
imp 2206 89
imp 2207 89
imp 261 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2176 2216
all 2217
all 2218
imp 2162 2219
all 2220
all 2221
* 479 629
= 184 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 880
all 2228
all 2229
* 127 142
s 2231
+ 2232 1
* 127 479
s 2234
* 2235 5
s 2236
= 2233 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 2231
= 17 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
imp 2250 89
imp 2230 2251
imp 2252 89
imp 2253 89
imp 261 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
all 2262
imp 2162 2263
all 2264
all 2265
= 1653 142
imp 2267 89
all 2268
imp 2269 89
= 1 142
imp 1658 2271
imp 483 2272
all 2273
imp 2274 89
imp 2270 2275
imp 2276 89
imp 1369 89
imp 1022 880
all 2279
all 2280
imp 2281 1097
imp 2282 89
imp 2283 89
imp 261 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
* 800 629
= 184 2293
imp 2294 89
all 2295
imp 2296 89
* 833 800
= 59 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 291
all 2303
imp 2304 311
imp 2304 89
imp 2306 325
imp 2307 89
imp 2305 2308
imp 2309 89
imp 280 2310
imp 2297 2311
all 2312
all 2313
* 281 479
s 2315
* 2316 5
s 2317
= 775 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 127
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
imp 2331 89
imp 2314 2332
imp 2333 89
imp 2334 89
imp 261 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 13 163
imp 2343 2344
imp 2292 2345
imp 2278 2346
imp 2277 2347
all 2348
all 2349
all 2350
all 2351
= 184 2298
imp 2353 89
all 2354
imp 2355 89
imp 2356 1685
all 2357
all 2358
* 629 281
s 2360
* 2361 5
s 2362
= 775 2363
imp 2364 89
all 2365
imp 2366 89
* 1 2363
+ 2368 127
= 17 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2367 2374
imp 2375 89
imp 2376 89
imp 2359 2377
imp 2378 89
imp 2379 89
imp 261 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 793 1845
all 2391
all 2392
imp 2393 884
imp 2394 89
imp 2395 89
imp 261 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
hyp
spec 974 463 2408
spec 2407 463 2409
* 142 479
s 2411
+ 2412 1
= 2413 2363
imp 2414 89
all 2415
imp 2416 89
+ 2368 2411
= 17 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
imp 2425 89
imp 2359 2426
imp 2427 89
imp 2428 89
imp 261 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
= 184 1672
imp 2438 89
all 2439
imp 2440 89
imp 2441 1845
all 2442
all 2443
s 2293
* 2445 5
s 2446
= 775 2447
imp 2448 89
all 2449
imp 2450 89
* 1 2447
+ 2452 127
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2451 2458
imp 2459 89
imp 2460 89
imp 2444 2461
imp 2462 89
imp 2463 89
imp 261 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
* 5 17
+ 2473 17
= 42 2474
+ 1575 1
= 8 2476
= 5 1575
imp 2477 2478
spec 40 1 2408
spec 39 2473 2480
spec 2479 17 2481
+ 5 127
= 2483 1
* 1 127
+ 1575 127
= 2485 2486
= 1 479
= 1 183
refl 6
law 2490
subst 2489 6 142 2408 2491
refl 142
law 2493
subst 2488 142 6 2492 2494
= 266 1
+ 51 5
* 2497 17
+ 51 17
* 2499 127
= 2500 1
+ 17 2473
+ 1 127
= 128 2503
spec 15 17 2408
spec 2504 2473 2505
* 51 17
+ 2507 2473
* 51 127
+ 2509 1575
+ 1 1575
= 2510 2511
spec 56 17 2408
refl 2508
law 2514
subst 2512 2507 17 2513 2515
* 2499 1
+ 55 70
= 2517 2518
* 2497 1
+ 55 59
= 2520 2521
all 2522
spec 80 51 2408
spec 2523 5 2524
spec 2519 17 2525
subst 2501 2508 2502 2516 2526
subst 2501 2502 2474 2506 2527
= 266 2485
= 183 1
+ 5 51
= 25 42
spec 15 5 2408
spec 2532 51 2533
+ 17 51
= 1 2535
= 2535 1
+ 5 0
s 2538
+ 17 0
s 2540
= 2541 208
add0 5
law 2543
refl 2539
law 2545
subst 2542 2538 5 2544 2546
addS 5 0
law 2548
subst 2537 2539 6 2547 2549
refl 2531
law 2551
subst 2536 2531 6 2550 2552
subst 2530 2531 2497 2534 2553
* 6 17
refl 2555
law 2556
subst 2529 6 2497 2554 2557
subst 2496 2498 2474 2528 2558
subst 2487 6 142 2495 2559
imp 1830 1035
all 2561
all 2562
+ 673 1
= 2564 1850
imp 2565 89
all 2566
imp 2567 89
+ 1855 479
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2568 2574
imp 2575 89
imp 2576 89
imp 2563 2577
imp 2578 89
imp 2579 89
imp 261 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
= 1311 142
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
= 1653 479
imp 2594 89
all 2595
imp 2596 89
imp 1658 2488
imp 285 2598
all 2599
imp 2600 89
imp 2597 2601
imp 2602 89
= 1653 281
imp 2604 89
all 2605
imp 2606 89
= 1 281
imp 1658 2608
imp 979 2609
all 2610
imp 2611 89
imp 2607 2612
imp 2613 89
* 281 1
= 2615 479
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
= 184 833
imp 2621 89
all 2622
imp 2623 89
imp 2624 1888
all 2625
all 2626
+ 899 1
* 1115 5
s 2629
= 2628 2630
imp 2631 89
all 2632
imp 2633 89
* 1 2630
+ 2635 281
= 17 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2634 2641
imp 2642 89
imp 2643 89
imp 2627 2644
imp 2645 89
imp 2646 89
imp 261 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
* 479 127
= 2503 2656
imp 2472 2657
imp 2655 2658
imp 2620 2659
imp 2614 2660
= 1653 629
imp 2662 89
all 2663
imp 2664 89
= 1 629
imp 1658 2666
imp 871 2667
all 2668
imp 2669 89
imp 2665 2670
imp 2671 89
* 629 1
= 2673 281
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
= 184 1671
imp 2679 89
all 2680
imp 2681 89
= 59 1831
imp 2683 89
all 2684
imp 2685 89
imp 2686 291
all 2687
imp 2688 311
imp 2688 89
imp 2690 325
imp 2691 89
imp 2689 2692
imp 2693 89
imp 280 2694
imp 2682 2695
all 2696
all 2697
* 1934 5
s 2699
= 672 2700
imp 2701 89
all 2702
imp 2703 89
* 1 2700
+ 2705 142
= 17 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2704 2711
imp 2712 89
imp 2713 89
imp 2698 2714
imp 2715 89
imp 2716 89
imp 261 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
= 184 1832
imp 2726 89
all 2727
imp 2728 89
v n12
* 2730 1831
= 59 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 291
all 2736
imp 2737 311
imp 2737 89
imp 2739 325
imp 2740 89
imp 2738 2741
imp 2742 89
imp 280 2743
imp 2729 2744
all 2745
all 2746
s 2298
* 2748 5
s 2749
= 775 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 127
= 17 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
imp 2763 89
imp 2747 2764
imp 2765 89
imp 2766 89
imp 261 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
* 281 5
= 13 2776
imp 2775 2777
imp 2725 2778
imp 2678 2779
imp 2672 2780
all 2781
= 1653 800
imp 2783 89
all 2784
imp 2785 89
= 1 800
imp 1658 2787
imp 1026 2788
all 2789
imp 2790 89
imp 2786 2791
imp 2792 89
* 800 1
= 2794 127
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
* 2730 629
= 184 2800
imp 2801 89
all 2802
imp 2803 89
v n13
* 2805 800
= 59 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 291
all 2811
imp 2812 311
imp 2812 89
imp 2814 325
imp 2815 89
imp 2813 2816
imp 2817 89
imp 280 2818
imp 2804 2819
all 2820
all 2821
* 1671 479
s 2823
* 2824 5
s 2825
= 775 2826
imp 2827 89
all 2828
imp 2829 89
* 1 2826
+ 2831 127
= 17 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2830 2837
imp 2838 89
imp 2839 89
imp 2822 2840
imp 2841 89
imp 2842 89
imp 261 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
* 629 5
= 13 2852
imp 2851 2853
imp 2292 2854
imp 2799 2855
imp 2793 2856
all 2857
all 2858
spec 2351 142 2408
spec 2859 127 2860
spec 2782 17 2861
spec 2661 1 2862
mp 2603 2863 2408
mp 2593 2864 2408
mp 2588 2865 2408
mp 2388 2866 2408
subst 2484 161 2474 2560 2867
mp 2475 2482 2868
subst 2472 1 2473 2869 2408
mp 2437 2408 2870
intro 2871
gen 2872
mp 2390 2410 2873
intro 2874
dne 2875
intro 2876
intro 2877
intro 2878
intro 2879
gen 2880
gen 2881
gen 2882
gen 2883
intro 2884
imp 2297 880
all 2886
all 2887
* 281 142
s 2889
+ 2890 1
= 2891 2318
imp 2892 89
all 2893
imp 2894 89
+ 2323 2889
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
imp 2903 89
imp 2888 2904
imp 2905 89
imp 2906 89
imp 261 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
+ 127 142
s 2916
+ 2917 1
= 2918 2318
imp 2919 89
all 2920
imp 2921 89
+ 2323 2916
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 2930 89
imp 2888 2931
imp 2932 89
imp 2933 89
imp 261 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2356 1035
all 2943
all 2944
+ 142 479
s 2946
+ 2947 1
= 2948 2363
imp 2949 89
all 2950
imp 2951 89
+ 2368 2946
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 89
imp 2945 2961
imp 2962 89
imp 2963 89
imp 261 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2945 2377
imp 2973 89
imp 2974 89
imp 261 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
+ 5 17
= 2984 1
imp 2983 2985
imp 2972 2986
imp 2441 1888
all 2988
all 2989
= 672 2447
imp 2991 89
all 2992
imp 2993 89
+ 2452 142
= 17 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2994 3000
imp 3001 89
imp 3002 89
imp 2990 3003
imp 3004 89
imp 3005 89
imp 261 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 2990 2461
imp 3015 89
imp 3016 89
imp 261 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 119
imp 3014 3026
all 3027
imp 1022 2695
all 3029
all 3030
imp 3031 1097
imp 3032 89
imp 3033 89
imp 261 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3031 1054
imp 3043 89
imp 3044 89
imp 261 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 119
imp 3042 3054
all 3055
all 3056
spec 1113 17 2408
spec 3057 463 3058
spec 3028 13 3059
spec 2987 163 3060
= 672 2363
imp 3062 89
all 3063
imp 3064 89
+ 2368 142
= 17 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3065 3071
imp 3072 89
imp 3073 89
imp 2359 3074
imp 3075 89
imp 3076 89
imp 261 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
= 775 1850
imp 3086 89
all 3087
imp 3088 89
+ 1855 127
= 17 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3089 3095
imp 3096 89
imp 3097 89
imp 2563 3098
imp 3099 89
imp 3100 89
imp 261 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
= 1723 2363
imp 3110 89
all 3111
imp 3112 89
+ 2368 1721
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3113 3119
imp 3120 89
imp 3121 89
imp 2945 3122
imp 3123 89
imp 3124 89
imp 261 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3109 3133
imp 3085 3134
imp 2444 3003
imp 3136 89
imp 3137 89
imp 261 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
= 775 2630
imp 3147 89
all 3148
imp 3149 89
+ 2635 127
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 89
imp 2627 3159
imp 3160 89
imp 3161 89
imp 261 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
= 1723 2447
imp 3171 89
all 3172
imp 3173 89
+ 2452 1721
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 2990 3183
imp 3184 89
imp 3185 89
imp 261 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3170 3194
imp 3146 3195
all 3196
* 1831 629
= 184 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 2744
all 3203
all 3204
* 833 479
s 3206
* 3207 5
s 3208
= 672 3209
imp 3210 89
all 3211
imp 3212 89
* 1 3209
+ 3214 142
= 17 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3213 3220
imp 3221 89
imp 3222 89
imp 3205 3223
imp 3224 89
imp 3225 89
imp 261 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3202 2695
all 3235
all 3236
= 1723 3209
imp 3238 89
all 3239
imp 3240 89
+ 3214 1721
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3241 3247
imp 3248 89
imp 3249 89
imp 3237 3250
imp 3251 89
imp 3252 89
imp 261 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3053 3261
imp 3234 3262
all 3263
all 3264
= 1311 5
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
* 2805 833
= 59 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 291
all 3276
imp 3277 311
imp 3277 89
imp 3279 325
imp 3280 89
imp 3278 3281
imp 3282 89
imp 280 3283
imp 2804 3284
all 3285
all 3286
= 672 2826
imp 3288 89
all 3289
imp 3290 89
+ 2831 142
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3291 3297
imp 3298 89
imp 3299 89
imp 3287 3300
imp 3301 89
imp 3302 89
imp 261 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 2804 1035
all 3312
all 3313
= 1723 2826
imp 3315 89
all 3316
imp 3317 89
+ 2831 1721
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 89
imp 3314 3327
imp 3328 89
imp 3329 89
imp 261 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 1065 3338
imp 3311 3339
all 3340
all 3341
all 3342
imp 3270 3343
imp 2603 3344
spec 2127 127 2408
spec 3345 17 3346
mp 2277 3347 2408
mp 2278 3348 2408
spec 3265 17 3349
spec 3197 1 3350
spec 3135 5 3351
mp 2343 3352 2408
mp 2292 3353 2408
mp 2942 3061 3354
* 479 800
= 184 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 1035
all 3361
all 3362
+ 2235 1
* 127 281
s 3365
* 3366 5
s 3367
= 3364 3368
imp 3369 89
all 3370
imp 3371 89
* 1 3368
+ 3373 2234
= 17 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3372 3379
imp 3380 89
imp 3381 89
imp 3363 3382
imp 3383 89
imp 3384 89
imp 261 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
* 479 833
= 184 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 1888
all 3399
all 3400
* 127 629
s 3402
* 3403 5
s 3404
= 2233 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 2231
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3401 3419
imp 3420 89
imp 3421 89
imp 261 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
all 3430
imp 3109 3431
spec 2265 17 2408
spec 3432 5 3433
mp 2292 3434 2408
spec 3393 127 3435
mp 2915 3355 3436
intro 3437
intro 3438
intro 3439
intro 3440
gen 3441
gen 3442
gen 3443
gen 3444
mp 2352 2885 3445
intro 3446
* 673 629
= 184 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 880
all 3453
all 3454
+ 539 1
* 499 5
s 3457
= 3456 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 538
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
imp 3471 89
imp 3455 3472
imp 3473 89
imp 3474 89
imp 261 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 2262 3483
all 3484
* 0 281
= 184 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 988
all 3491
all 3492
* 0 127
s 3494
+ 3495 1
* 0 142
s 3497
* 3498 5
s 3499
= 3496 3500
imp 3501 89
all 3502
imp 3503 89
* 1 3500
+ 3505 3494
= 17 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3504 3511
imp 3512 89
imp 3513 89
imp 3493 3514
imp 3515 89
imp 3516 89
imp 261 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
ind 2262
imp 622 880
all 3527
all 3528
+ 3498 1
* 413 5
s 3531
= 3530 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 3497
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
imp 3545 89
imp 3529 3546
imp 3547 89
imp 3548 89
imp 261 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
* 0 5
* 0 17
= 1 3559
spec 49 5 2408
refl 3558
law 3562
subst 3560 3558 0 3561 3563
imp 265 880
all 3565
all 3566
imp 3567 1004
imp 3568 89
imp 3569 89
imp 261 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
= 1 3558
spec 49 1 2408
refl 48
law 3581
subst 3579 48 0 3580 3582
spec 345 5 2408
subst 3578 0 48 3583 3584
subst 3557 0 3558 3564 3585
mp 3525 3526 3586
imp 622 1035
all 3588
all 3589
* 671 479
s 3591
+ 3592 1
= 3593 3532
imp 3594 89
all 3595
imp 3596 89
+ 3537 3591
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 3605 89
imp 3590 3606
imp 3607 89
imp 3608 89
imp 261 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
* 1 17
+ 17 3618
* 208 17
* 5 127
+ 127 3621
= 3622 1
+ 3618 17
* 6 127
= 1 3625
= 3625 1
* 246 17
* 2497 127
= 3629 1
spec 2504 3618 2505
+ 2507 3618
+ 2509 3621
+ 1 3621
= 3633 3634
refl 3632
law 3636
subst 3635 2507 17 2513 3637
spec 2523 1 2524
spec 2522 17 3639
subst 3630 3632 3619 3638 3640
subst 3630 3619 3624 3631 3641
= 3625 2485
= 6 1
+ 1 51
spec 15 1 2408
spec 14 51 3646
= 1 2531
= 2531 1
+ 1 0
s 3650
= 2539 208
add0 1
law 3653
refl 3651
law 3655
subst 3652 3650 1 3654 3656
addS 1 0
law 3658
subst 3649 3651 208 3657 3659
refl 3645
law 3661
subst 3648 3645 208 3660 3662
subst 3644 3645 246 3647 3663
refl 3620
law 3665
subst 3643 208 246 3664 3666
subst 3627 3628 3624 3642 3667
subst 3626 3620 3624 3668 3666
subst 3623 3624 3620 3669 3631
* 281 800
+ 800 3671
= 184 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 1035
all 3677
all 3678
* 142 281
+ 281 3680
s 3681
* 3682 5
s 3683
= 775 3684
imp 3685 89
all 3686
imp 3687 89
* 1 3684
+ 3689 127
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
imp 3697 89
imp 3679 3698
imp 3699 89
imp 3700 89
imp 261 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
+ 5 64
* 208 5
= 2502 1
+ 64 5
= 1 2555
= 2555 1
* 246 5
= 2498 1
spec 2532 64 2533
+ 247 64
+ 1 2473
= 2508 3720
spec 56 5 2408
refl 3719
law 3723
subst 3721 247 5 3722 3724
spec 2522 5 3639
subst 3717 3719 3710 3725 3726
subst 3717 3710 3713 3718 3727
= 2555 3618
refl 3711
law 3730
subst 3729 208 246 3664 3731
subst 3715 3716 3713 3728 3732
subst 3714 3711 3713 3733 3731
subst 3712 3713 3711 3734 3718
= 184 3671
imp 3736 89
all 3737
imp 3738 89
imp 3739 1035
all 3740
all 3741
s 3680
* 3743 5
s 3744
= 775 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 127
= 17 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
imp 3758 89
imp 3742 3759
imp 3760 89
imp 3761 89
imp 261 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
= 2187 3684
imp 3771 89
all 3772
imp 3773 89
+ 3689 2185
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
imp 3782 89
imp 3679 3783
imp 3784 89
imp 3785 89
imp 261 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3770 3794
imp 793 1888
all 3796
all 3797
imp 3798 884
imp 3799 89
imp 3800 89
imp 261 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
+ 833 281
= 184 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 1888
all 3815
all 3816
+ 281 127
s 3818
+ 3819 1
+ 629 142
s 3821
* 3822 5
s 3823
= 3820 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 3818
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 89
imp 3817 3838
imp 3839 89
imp 3840 89
imp 261 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3809 3849
all 3850
imp 793 2695
all 3852
all 3853
imp 3854 884
imp 3855 89
imp 3856 89
imp 261 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
+ 1671 281
= 184 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 2695
all 3871
all 3872
+ 800 142
s 3874
* 3875 5
s 3876
= 2187 3877
imp 3878 89
all 3879
imp 3880 89
* 1 3877
+ 3882 2185
= 17 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3881 3888
imp 3889 89
imp 3890 89
imp 3873 3891
imp 3892 89
imp 3893 89
imp 261 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3865 3902
all 3903
all 3904
imp 3109 3905
spec 2221 17 2408
spec 3906 5 3907
mp 2292 3908 2408
spec 3851 3618 3909
spec 3795 64 3910
mp 2262 3911 2408
subst 3709 3710 3711 3735 3912
subst 3617 3619 3620 3670 3913
intro 3914
gen 3915
mp 3485 3587 3916
intro 3917
gen 3918
gen 3919
mp 2266 3447 3920
intro 3921
imp 903 1035
all 3923
all 3924
imp 3925 923
imp 3926 89
imp 3927 89
imp 261 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
+ 800 899
= 184 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 1035
all 3942
all 3943
+ 281 671
s 3945
* 3946 5
s 3947
= 2187 3948
imp 3949 89
all 3950
imp 3951 89
* 1 3948
+ 3953 2185
= 17 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3952 3959
imp 3960 89
imp 3961 89
imp 3944 3962
imp 3963 89
imp 3964 89
imp 261 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3936 3973
all 3974
imp 2218 3975
all 3976
+ 629 0
= 184 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 880
all 3983
all 3984
+ 479 0
s 3986
* 3987 5
s 3988
= 1723 3989
imp 3990 89
all 3991
imp 3992 89
* 1 3989
+ 3994 1721
= 17 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3993 4000
imp 4001 89
imp 4002 89
imp 3985 4003
imp 4004 89
imp 4005 89
imp 261 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 3578 4014
all 4015
ind 2218
+ 800 0
= 184 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 1035
all 4023
all 4024
+ 281 0
s 4026
* 4027 5
s 4028
= 2187 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 2185
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
imp 4042 89
imp 4025 4043
imp 4044 89
imp 4045 89
imp 261 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 3567 334
imp 4055 89
imp 4056 89
imp 261 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 265 1035
all 4066
all 4067
imp 4068 334
imp 4069 89
imp 4070 89
imp 261 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4068 1004
imp 4080 89
imp 4081 89
imp 261 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
= 0 1
imp 4090 4091
imp 4079 4092
imp 265 1888
all 4094
all 4095
= 672 248
imp 4097 89
all 4098
imp 4099 89
+ 253 142
= 17 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4100 4106
imp 4107 89
imp 4108 89
imp 4096 4109
imp 4110 89
imp 4111 89
imp 261 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4096 1004
imp 4121 89
imp 4122 89
imp 261 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 119
imp 4120 4132
all 4133
spec 3057 0 3058
spec 4134 0 4135
spec 4093 1 4136
spec 345 17 2408
mp 4065 4137 4138
mp 3578 4139 2408
+ 3987 1
= 4141 3532
imp 4142 89
all 4143
imp 4144 89
+ 3537 3986
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4145 4151
imp 4152 89
imp 4153 89
imp 3590 4154
imp 4155 89
imp 4156 89
imp 261 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
+ 127 0
= 1 4166
add0 17
law 4168
refl 2540
law 4170
subst 4167 2540 17 4169 4171
= 1 2540
refl 2538
law 4174
subst 4173 2538 5 2544 4175
subst 3109 5 2538 4176 2408
subst 4165 17 2540 4172 4177
subst 4054 0 1 4140 4178
intro 4179
gen 4180
mp 4016 4017 4181
imp 1902 89
all 4183
imp 3865 89
all 4185
imp 4186 89
spec 974 127 2408
spec 4187 5 4188
+ 833 1115
= 184 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 1888
all 4195
all 4196
+ 2189 1
+ 629 673
s 4199
* 4200 5
s 4201
= 4198 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 2188
= 17 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
imp 4215 89
imp 4197 4216
imp 4217 89
imp 4218 89
imp 261 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
+ 833 629
= 184 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 1888
all 4233
all 4234
+ 629 479
s 4236
* 4237 5
s 4238
= 3820 4239
imp 4240 89
all 4241
imp 4242 89
* 1 4239
+ 4244 3818
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4243 4250
imp 4251 89
imp 4252 89
imp 4235 4253
imp 4254 89
imp 4255 89
imp 261 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 285 1066
all 4265
imp 4266 89
+ 1671 1934
= 184 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 2695
all 4273
all 4274
+ 629 127
s 4276
+ 4277 1
s 3937
* 4279 5
s 4280
= 4278 4281
imp 4282 89
all 4283
imp 4284 89
* 1 4281
+ 4286 4276
= 17 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4285 4292
imp 4293 89
imp 4294 89
imp 4275 4295
imp 4296 89
imp 4297 89
imp 261 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4266 209
imp 4267 119
imp 4308 89
imp 4307 4309
imp 1119 1888
all 4311
all 4312
= 672 1125
imp 4314 89
all 4315
imp 4316 89
+ 1130 142
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 4325 89
imp 4313 4326
imp 4327 89
imp 4328 89
imp 261 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 1830 2695
all 4338
all 4339
imp 4340 1864
imp 4341 89
imp 4342 89
imp 261 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 1938 2695
all 4352
all 4353
imp 4354 2062
imp 4355 89
imp 4356 89
imp 261 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 483 290
imp 979 4366
all 4367
imp 4368 1151
imp 4368 89
imp 4370 1153
imp 4371 89
imp 4369 4372
imp 4373 89
imp 4365 4374
imp 4351 4375
= 59 2730
imp 4377 89
all 4378
imp 4379 89
imp 4380 291
all 4381
imp 4382 311
imp 4382 89
imp 4384 325
imp 4385 89
imp 4383 4386
imp 4387 89
imp 280 4388
imp 2624 4389
all 4390
all 4391
= 672 2630
imp 4393 89
all 4394
imp 4395 89
+ 2635 142
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 4404 89
imp 4392 4405
imp 4406 89
imp 4407 89
imp 261 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
s 833
= 184 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 4389
all 4422
all 4423
s 1115
* 4425 5
s 4426
= 775 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 127
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 89
imp 4424 4441
imp 4442 89
imp 4443 89
imp 261 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 285 290
imp 871 4453
all 4454
imp 4455 1151
imp 4455 89
imp 4457 1153
imp 4458 89
imp 4456 4459
imp 4460 89
imp 4452 4461
imp 4416 4462
all 4463
= 59 2805
imp 4465 89
all 4466
imp 4467 89
imp 4468 291
all 4469
imp 4470 311
imp 4470 89
imp 4472 325
imp 4473 89
imp 4471 4474
imp 4475 89
imp 280 4476
imp 1022 4477
all 4478
all 4479
imp 4480 1097
imp 4481 89
imp 4482 89
imp 261 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 1119 4477
all 4492
all 4493
imp 4494 1139
imp 4495 89
imp 4496 89
imp 261 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 1026 1066
all 4506
imp 4507 1151
imp 4507 89
imp 4509 1153
imp 4510 89
imp 4508 4511
imp 4512 89
imp 4505 4513
imp 4491 4514
all 4515
all 4516
spec 1162 142 2408
spec 4517 17 4518
spec 4464 1 4519
spec 4376 5 4520
mp 1902 4521 2408
mp 4337 4522 2408
mp 4308 2408 2408
intro 4524
intro 4525
mp 4310 4523 4526
intro 4527
dne 4528
mp 4267 4529 2408
refl 5
law 4531
subst 1242 5 1 4530 4532
imp 622 2695
all 4534
all 4535
+ 3822 1
= 4537 3532
imp 4538 89
all 4539
imp 4540 89
+ 3537 3821
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 89
imp 4536 4550
imp 4551 89
imp 4552 89
imp 261 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
s 148
+ 142 183
= 2186 1
+ 17 142
+ 51 4565
+ 479 413
= 1 4567
= 4567 1
+ 142 2499
+ 51 127
+ 479 4571
= 4572 1
+ 51 148
+ 51 2185
= 4575 246
+ 479 1
+ 1 479
= 4577 4578
spec 15 142 2408
spec 4579 17 4580
refl 4574
law 4582
subst 4576 148 4565 4581 4583
+ 479 246
+ 51 4577
= 4585 4586
+ 281 8
+ 281 1
+ 5 4589
= 4588 4590
all 4591
spec 34 142 2408
spec 4592 51 4593
spec 4587 17 4594
subst 4573 4574 4566 4584 4595
= 4567 4577
= 413 1
spec 2504 51 2505
+ 127 51
= 1 4600
= 4600 1
s 4166
= 4603 208
refl 2541
law 4605
subst 4604 2540 17 4169 4606
addS 17 0
law 4608
subst 4602 2541 183 4607 4609
refl 2535
law 4611
subst 4601 2535 183 4610 4612
subst 4598 2535 2499 4599 4613
refl 4563
law 4615
subst 4597 183 2499 4614 4616
subst 4569 4570 4566 4596 4617
subst 4568 4563 4566 4618 4616
+ 4565 51
+ 127 479
+ 4621 51
= 4622 1
+ 51 142
+ 17 4624
+ 127 246
+ 51 128
= 4626 4627
+ 142 8
+ 5 143
= 4629 4630
all 4631
spec 34 17 2408
spec 4632 51 4633
spec 4628 142 4634
+ 142 51
+ 17 4636
+ 479 51
+ 127 4638
= 4639 128
spec 4579 51 4580
refl 4637
law 4642
subst 4640 4636 4624 4641 4643
+ 4621 1
+ 127 4577
= 4645 4646
+ 142 5
+ 4648 1
= 4649 4629
all 4650
spec 23 17 2408
spec 4651 142 4652
spec 4647 51 4653
subst 4623 4637 4625 4644 4654
subst 4623 4625 4566 4635 4655
s 4565
= 1 4622
+ 4565 0
s 4659
+ 4621 0
s 4661
= 4662 208
add0 4565
law 4664
refl 4660
law 4666
subst 4663 4659 4565 4665 4667
addS 4565 0
law 4669
subst 4623 4660 4657 4668 4670
refl 4620
law 4672
subst 4658 4620 4657 4671 4673
= 2186 208
refl 4562
law 4676
subst 4675 148 4565 4581 4677
subst 4564 4657 4620 4674 4678
subst 4564 4620 4566 4656 4679
subst 4564 4566 4563 4619 4680
+ 1671 800
s 4682
= 184 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 2695
all 4688
all 4689
s 2177
s 4691
* 4692 5
s 4693
= 775 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 127
= 17 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
imp 4707 89
imp 4690 4708
imp 4709 89
imp 4710 89
imp 261 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
refl 128
law 4720
= 59 2188
imp 4722 89
all 4723
imp 4724 89
imp 4725 290
imp 285 4726
all 4727
imp 4728 89
= 184 4682
imp 4730 89
all 4731
imp 4732 89
imp 4733 2695
all 4734
all 4735
* 4691 5
s 4737
= 775 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 127
= 17 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
imp 4751 89
imp 4736 4752
imp 4753 89
imp 4754 89
imp 261 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
= 59 4236
imp 4764 89
all 4765
imp 4766 89
imp 4767 290
imp 979 4768
all 4769
imp 4770 89
imp 4771 4719
imp 4763 4772
imp 793 4389
all 4774
all 4775
imp 4776 884
imp 4777 89
imp 4778 89
imp 261 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 903 4389
all 4788
all 4789
imp 4790 923
imp 4791 89
imp 4792 89
imp 261 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 875 4801
imp 4787 4802
all 4803
spec 938 142 2408
spec 4804 148 4805
spec 4773 128 4806
mp 4264 4807 2408
imp 4728 4266
imp 4266 4728
imp 4810 89
imp 4809 4811
+ 629 17
= 59 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 290
imp 979 4818
all 4819
imp 979 1177
all 4821
imp 4820 4822
imp 4822 4820
imp 4824 89
imp 4823 4825
imp 4826 89
spec 2147 142 2408
spec 4827 17 4828
mp 4809 2408 2408
intro 4830
intro 4831
mp 4812 4829 4832
intro 4833
dne 4834
mp 4728 4835 2408
mp 4266 2408 4836
intro 4837
mp 4729 4808 4838
subst 4719 128 128 4721 4839
subst 4561 4562 4563 4681 4840
subst 4306 1 5 4533 4841
mp 4227 2408 4842
intro 4843
mp 4307 2408 2408
intro 4845
intro 4846
mp 4310 4523 4847
intro 4848
dne 4849
mp 4266 4850 2408
subst 1242 5 208 4851 4532
+ 629 671
s 4853
+ 4854 1
= 4855 3532
imp 4856 89
all 4857
imp 4858 89
+ 3537 4853
= 17 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
imp 4867 89
imp 4536 4868
imp 4869 89
imp 4870 89
imp 261 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
s 128
+ 127 208
s 4648
= 4882 1
+ 51 2503
+ 142 6
= 1 4885
= 4885 1
+ 142 2497
= 4888 1
+ 51 4648
= 4890 246
+ 1 142
= 143 4892
spec 15 127 2408
spec 4893 1 4894
refl 4627
law 4896
subst 4891 128 2503 4895 4897
+ 142 246
+ 51 143
= 4899 4900
+ 479 8
+ 5 4577
= 4902 4903
all 4904
spec 34 127 2408
spec 4905 51 4906
spec 4901 1 4907
subst 4889 4627 4884 4898 4908
= 4885 143
refl 4881
law 4911
subst 4910 208 246 3664 4912
subst 4887 4626 4884 4909 4913
subst 4886 4881 4884 4914 4912
+ 2503 51
+ 5 142
+ 4917 51
= 4918 1
+ 1 4571
+ 5 246
+ 51 8
= 4921 4922
spec 34 1 2408
spec 33 51 4924
spec 4923 127 4925
+ 1 4600
+ 5 4636
= 4928 8
spec 4893 51 4894
refl 4927
law 4931
subst 4929 4600 4571 4930 4932
+ 4917 1
= 4934 4630
spec 23 1 2408
spec 22 127 4936
spec 4935 51 4937
subst 4919 4927 4920 4933 4938
subst 4919 4920 4884 4926 4939
s 2503
= 1 4918
+ 2503 0
s 4943
+ 4917 0
s 4945
= 4946 208
add0 2503
law 4948
refl 4944
law 4950
subst 4947 4943 2503 4949 4951
addS 2503 0
law 4953
subst 4919 4944 4941 4952 4954
refl 4916
law 4956
subst 4942 4916 4941 4955 4957
= 4882 208
refl 4880
law 4960
subst 4959 128 2503 4895 4961
subst 4883 4941 4916 4958 4962
subst 4883 4916 4884 4940 4963
subst 4883 4884 4881 4915 4964
= 941 4694
imp 4966 89
all 4967
imp 4968 89
+ 4699 413
= 17 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4969 4975
imp 4976 89
imp 4977 89
imp 4690 4978
imp 4979 89
imp 4980 89
imp 261 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4770 4989
imp 4763 4990
imp 4790 954
imp 4992 89
imp 4993 89
imp 261 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 873 5002
imp 4787 5003
all 5004
spec 969 142 2408
spec 5005 148 5006
spec 4991 128 5007
mp 4264 5008 2408
mp 4810 2408 2408
intro 5010
intro 5011
mp 4812 4829 5012
intro 5013
dne 5014
mp 4266 5015 2408
mp 4728 5009 5016
subst 4719 4880 4881 4965 5017
subst 4879 4562 4563 4681 5018
subst 4306 208 5 4852 5019
mp 4227 2408 5020
intro 5021
mp 4267 4844 5022
intro 5023
dne 5024
intro 5025
imp 4340 3098
imp 5027 89
imp 5028 89
imp 261 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
= 4278 4738
imp 5038 89
all 5039
imp 5040 89
+ 4743 4276
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 4736 5050
imp 5051 89
imp 5052 89
imp 261 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5037 5061
spec 5062 1 2408
mp 1902 5063 2408
mp 4264 5026 5064
mp 4227 2408 5065
intro 5066
gen 5067
mp 4184 4189 5068
intro 5069
dne 5070
intro 5071
gen 5072
intro 5073
gen 5074
mp 3977 4182 5075
intro 5076
gen 5077
gen 5078
mp 2222 3922 5079
intro 5080
= 59 1721
imp 5082 89
all 5083
imp 5084 89
imp 5085 290
imp 608 5086
spec 5087 1 2408
mp 289 5088 2408
= 70 142
imp 5090 89
all 5091
imp 5092 89
= 70 4648
imp 5094 89
all 5095
imp 5096 89
imp 1167 5097
imp 5093 5098
spec 2132 1 2408
spec 2131 17 5100
spec 5099 5 5101
mp 289 5102 2408
mp 398 5103 2408
mp 2138 5089 5104
intro 5105
intro 5106
gen 5107
intro 5108
mp 2142 2408 5109
spec 896 1 2408
mp 289 5111 2408
imp 5097 1167
imp 5093 5113
spec 1290 1 2408
spec 1289 17 5115
spec 5114 5 5116
mp 289 5117 2408
mp 2138 5118 2408
mp 398 5112 5119
intro 5120
intro 5121
gen 5122
intro 5123
mp 2143 5110 5124
intro 5125
gen 5126
gen 5127
mp 2148 5081 5128
intro 5129
= 1344 2134
imp 5131 89
all 5132
imp 5133 89
= 1344 17
imp 5135 89
all 5136
= 1311 1721
imp 5138 89
all 5139
imp 5140 89
* 142 8
= 5142 2134
spec 5139 8 2408
* 479 18
= 5145 1
+ 1342 1344
* 479 17
+ 5148 1309
= 5149 1
= 1310 143
refl 1354
law 5152
subst 5151 1344 17 2408 5153
+ 1 1309
= 5149 5155
refl 5147
law 5157
subst 5156 1342 127 2408 5158
subst 5150 1354 2134 5154 5159
* 479 25
+ 5148 1311
= 5161 5162
* 281 8
+ 2776 2615
= 5164 5165
all 5166
spec 74 142 2408
spec 5167 5 5168
spec 5163 1 5169
subst 5146 5147 2134 5160 5170
mp 5143 5144 5171
intro 5172
mp 5141 2408 5173
intro 5174
gen 5175
mp 5137 2408 5176
intro 5177
dne 5178
mp 5134 2408 5179
intro 5180
gen 5181
mp 371 2408 5182
intro 5183
dne 5184
intro 5185
intro 5186
gen 5187
gen 5188
gen 5189
mp 2133 5130 5190
intro 5191
* 833 1115
= 184 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 1685
all 5198
all 5199
* 629 673
s 5201
* 5202 5
s 5203
= 672 5204
imp 5205 89
all 5206
imp 5207 89
* 1 5204
+ 5209 142
= 17 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5208 5215
imp 5216 89
imp 5217 89
imp 5200 5218
imp 5219 89
imp 5220 89
imp 261 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5197 1035
all 5230
all 5231
= 1723 5204
imp 5233 89
all 5234
imp 5235 89
+ 5209 1721
= 17 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
imp 5244 89
imp 5232 5245
imp 5246 89
imp 5247 89
imp 261 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 1150 5256
imp 5229 5257
all 5258
all 5259
imp 1751 5260
all 5261
* 800 0
= 184 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 2311
all 5268
all 5269
* 281 0
s 5271
* 5272 5
s 5273
= 672 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 142
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
imp 5287 89
imp 5270 5288
imp 5289 89
imp 5290 89
imp 261 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5267 880
all 5300
all 5301
= 1723 5274
imp 5303 89
all 5304
imp 5305 89
+ 5279 1721
= 17 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 5314 89
imp 5302 5315
imp 5316 89
imp 5317 89
imp 261 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 3578 5326
imp 5299 5327
all 5328
all 5329
ind 1751
imp 1022 1685
all 5332
all 5333
imp 5334 1097
imp 5335 89
imp 5336 89
imp 261 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
= 1723 1040
imp 5346 89
all 5347
imp 5348 89
+ 1045 1721
= 17 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5349 5355
imp 5356 89
imp 5357 89
imp 1038 5358
imp 5359 89
imp 5360 89
imp 261 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 4090 5369
imp 5345 5370
all 5371
all 5372
* 5 0
* 17 0
= 1 5375
mul0 5
law 5377
refl 5374
law 5379
subst 5376 5374 0 5378 5380
= 1 18
= 13 5
imp 265 2311
all 5384
all 5385
imp 5386 4109
imp 5387 89
imp 5388 89
imp 261 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 265 1685
all 5398
all 5399
imp 5400 1004
imp 5401 89
imp 5402 89
imp 261 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 206
spec 1017 463 2408
spec 5412 5 5413
mp 5397 5414 2408
subst 1242 5 0 5415 4532
spec 3 1 2408
subst 5383 0 5 5416 5417
refl 8
law 5419
subst 5382 8 1 5418 5420
subst 4090 1 8 5421 2408
intro 5422
intro 5423
gen 5424
gen 5425
subst 5373 0 5374 5381 5426
mp 5330 5331 5427
= 127 208
imp 5429 89
all 5430
spec 213 17 2408
= 0 17
imp 4091 89
imp 359 5434
spec 204 0 2408
spec 5435 17 5436
= 246 1652
imp 5438 89
all 5439
imp 5440 89
= 1653 5
imp 5442 89
all 5443
imp 5444 89
imp 5445 359
imp 5441 5446
imp 123 359
imp 355 5448
all 5449
spec 140 51 2408
spec 5450 1652 5451
spec 5447 17 5452
spec 117 51 2408
mp 5441 5453 5454
mp 1657 2408 2408
intro 5456
intro 5457
mp 1663 2408 5458
intro 5459
dne 5460
mp 1657 5455 5461
mp 604 5437 5462
refl 17
law 5464
subst 1222 17 0 2408 5465
mp 5433 5463 5466
intro 5467
mp 1542 5432 5468
* 1671 1934
= 184 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 1845
all 5475
all 5476
* 800 899
s 5478
* 5479 5
s 5480
= 672 5481
imp 5482 89
all 5483
imp 5484 89
* 1 5481
+ 5486 142
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5485 5492
imp 5493 89
imp 5494 89
imp 5477 5495
imp 5496 89
imp 5497 89
imp 261 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5474 1888
all 5507
all 5508
= 1723 5481
imp 5510 89
all 5511
imp 5512 89
+ 5486 1721
= 17 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
imp 5521 89
imp 5509 5522
imp 5523 89
imp 5524 89
imp 261 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 2073 5533
imp 5506 5534
all 5535
all 5536
imp 1022 2744
all 5538
all 5539
imp 5540 1097
imp 5541 89
imp 5542 89
imp 261 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 4421 2695
all 5552
all 5553
imp 5554 4441
imp 5555 89
imp 5556 89
imp 261 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 3031 5358
imp 5566 89
imp 5567 89
imp 261 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5565 5576
imp 5551 5577
all 5578
all 5579
+ 163 208
* 127 6
+ 3618 6
* 1 183
= 5583 5584
refl 127
law 5586
subst 2271 127 208 2408 5587
+ 2555 6
= 5589 1
+ 1 3713
+ 51 5591
* 208 6
* 6 183
= 1 5594
= 5594 1
* 246 2497
* 2497 2499
= 5598 1
+ 1 64
+ 2497 5600
+ 5 2473
+ 2499 5602
= 5603 1
+ 5 5600
+ 51 5605
+ 17 5602
+ 51 5607
= 5608 246
= 5607 1
+ 1 3710
+ 5 2502
= 5612 8
refl 5611
law 5614
subst 5613 3710 3713 3718 5615
+ 127 8
+ 5 128
= 5617 5618
all 5619
spec 34 5 2408
spec 5620 1 5621
spec 32 64 5622
subst 5610 5611 5591 5616 5623
refl 5606
law 5625
subst 5609 5605 5591 5624 5626
+ 2499 1
+ 51 25
= 5628 5629
+ 2497 1
= 5631 4922
all 5632
spec 23 51 2408
spec 5633 5 5634
spec 5630 5600 5635
subst 5604 5606 5592 5627 5636
* 51 2497
* 1 2497
+ 5638 5639
* 51 2499
* 5 2499
+ 5641 5642
= 5643 1
+ 2497 5639
+ 2499 5642
= 5646 5628
= 5642 1
+ 52 64
* 5 51
+ 5650 2473
= 5651 3720
spec 53 1 2408
refl 5649
law 5654
subst 5652 52 1 5653 5655
* 5 246
+ 5650 59
= 5657 5658
spec 74 1 2408
spec 73 51 5660
spec 5659 5 5661
subst 5648 5649 5600 5656 5662
refl 5645
law 5664
subst 5647 5639 5600 5663 5665
+ 1 5642
= 5643 5667
= 5641 1
* 51 51
+ 5670 247
+ 5670 2507
= 5672 1
+ 51 247
+ 51 2507
= 5675 246
refl 5674
law 5677
subst 5676 247 5 3722 5678
+ 1 2507
= 5672 5680
spec 56 51 2408
refl 5671
law 5683
subst 5681 5670 51 5682 5684
subst 5673 5674 2497 5679 5685
* 51 246
+ 5670 55
= 5687 5688
* 51 8
+ 247 55
= 5690 5691
all 5692
spec 74 51 2408
spec 5693 51 5694
spec 5689 5 5695
subst 5669 5671 2497 5686 5696
refl 5640
law 5698
subst 5668 5638 2497 5697 5699
subst 5644 5645 5601 5666 5700
spec 2522 2497 3639
subst 5599 5640 5601 5701 5702
subst 5599 5601 5592 5637 5703
* 246 6
* 2497 183
= 5706 2520
refl 5705
law 5708
subst 5707 6 2497 2554 5709
= 5594 5584
refl 5593
law 5712
subst 5711 208 246 3664 5713
subst 5596 5705 5597 5710 5714
subst 5596 5597 5592 5704 5715
subst 5595 5593 5592 5716 5713
+ 3713 246
+ 2474 2497
= 5719 1
+ 51 13
+ 64 5721
+ 51 2984
+ 2473 5723
= 5724 1
+ 64 13
+ 51 5726
+ 2473 2984
+ 51 5728
= 5729 246
+ 2473 8
+ 2473 1
+ 5 5732
= 5731 5733
+ 1575 8
+ 5 2476
= 5735 5736
all 5737
spec 34 64 2408
spec 5738 1 5739
spec 5734 5 5740
refl 5727
law 5742
subst 5730 5726 5591 5741 5743
+ 2473 246
+ 51 5732
= 5745 5746
spec 5738 51 5739
spec 5747 13 5748
subst 5725 5727 5592 5744 5749
+ 64 4921
+ 17 2497
+ 2473 5752
= 5753 5732
= 5752 1
+ 51 18
= 5756 246
spec 2532 1 2533
refl 4922
law 5759
subst 5757 8 13 5758 5760
+ 17 246
= 5762 5629
spec 5620 51 5621
spec 5763 1 5764
subst 5755 4922 5721 5761 5765
refl 5751
law 5767
subst 5754 4921 5721 5766 5768
+ 2474 1
+ 2473 25
= 5770 5771
+ 1575 5
+ 5773 1
= 5774 5735
all 5775
spec 23 64 2408
spec 5776 5 5777
spec 5772 246 5778
subst 5720 5751 5722 5769 5779
subst 5720 5722 5592 5750 5780
+ 3713 208
+ 2474 6
= 5783 5770
refl 5782
law 5785
subst 5784 208 246 3664 5786
+ 1 6
= 5589 5788
+ 3711 208
refl 5790
law 5791
subst 5789 3711 3713 3733 5792
subst 5590 5782 5718 5787 5793
subst 5590 5718 5592 5781 5794
subst 5590 5592 5593 5717 5795
subst 5585 208 127 5588 5796
* 1831 833
+ 5798 1115
= 184 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 2744
all 5804
all 5805
+ 1666 673
s 5807
* 5808 5
s 5809
= 672 5810
imp 5811 89
all 5812
imp 5813 89
* 1 5810
+ 5815 142
= 17 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
imp 5823 89
imp 5806 5824
imp 5825 89
imp 5826 89
imp 261 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5803 2695
all 5836
all 5837
= 1723 5810
imp 5839 89
all 5840
imp 5841 89
+ 5815 1721
= 17 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5842 5848
imp 5849 89
imp 5850 89
imp 5838 5851
imp 5852 89
imp 5853 89
imp 261 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5565 5862
imp 5835 5863
all 5864
all 5865
imp 1447 5866
= 184 2011
imp 5868 89
all 5869
imp 5870 89
imp 5871 1845
all 5872
all 5873
s 2020
* 5875 5
s 5876
= 672 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 142
= 17 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
imp 5890 89
imp 5874 5891
imp 5892 89
imp 5893 89
imp 261 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 1905 3098
imp 5903 89
imp 5904 89
imp 261 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5871 1888
all 5914
all 5915
= 1723 5877
imp 5917 89
all 5918
imp 5919 89
+ 5882 1721
= 17 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5920 5926
imp 5927 89
imp 5928 89
imp 5916 5929
imp 5930 89
imp 5931 89
imp 261 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5913 5940
imp 5902 5941
all 5942
all 5943
= 7 281
imp 5945 89
all 5946
imp 5947 89
* 2730 800
+ 5949 1115
= 184 5950
imp 5951 89
all 5952
imp 5953 89
* 2805 2730
= 59 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 291
all 5960
imp 5961 311
imp 5961 89
imp 5963 325
imp 5964 89
imp 5962 5965
imp 5966 89
imp 280 5967
imp 5954 5968
all 5969
all 5970
* 1671 281
+ 5972 673
s 5973
* 5974 5
s 5975
= 672 5976
imp 5977 89
all 5978
imp 5979 89
* 1 5976
+ 5981 142
= 17 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
imp 5989 89
imp 5971 5990
imp 5991 89
imp 5992 89
imp 261 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 1938 4389
all 6002
all 6003
imp 6004 2062
imp 6005 89
imp 6006 89
imp 261 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 5954 4389
all 6016
all 6017
= 1723 5976
imp 6019 89
all 6020
imp 6021 89
+ 5981 1721
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6022 6028
imp 6029 89
imp 6030 89
imp 6018 6031
imp 6032 89
imp 6033 89
imp 261 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6015 6042
imp 6001 6043
all 6044
all 6045
imp 5948 6046
all 6047
imp 3265 6048
imp 2593 6049
imp 2603 6050
= 2615 17
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
= 7 629
imp 6057 89
all 6058
imp 6059 89
+ 2806 1115
= 184 6061
imp 6062 89
all 6063
imp 6064 89
v n14
* 6066 1671
= 59 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 291
all 6072
imp 6073 311
imp 6073 89
imp 6075 325
imp 6076 89
imp 6074 6077
imp 6078 89
imp 280 6079
imp 6065 6080
all 6081
all 6082
* 1831 281
+ 6084 673
s 6085
* 6086 5
s 6087
= 672 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 142
= 17 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
imp 6101 89
imp 6083 6102
imp 6103 89
imp 6104 89
imp 261 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6065 1888
all 6114
all 6115
= 1723 6088
imp 6117 89
all 6118
imp 6119 89
+ 6093 1721
= 17 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
imp 6128 89
imp 6116 6129
imp 6130 89
imp 6131 89
imp 261 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 2073 6140
imp 6113 6141
all 6142
all 6143
imp 6060 6144
all 6145
imp 3342 6146
imp 6056 6147
imp 2614 6148
all 6149
spec 2111 127 2408
spec 6150 17 6151
spec 6051 5 6152
mp 2277 6153 2408
mp 2278 6154 2408
mp 5944 6155 2408
spec 5867 1 6156
= 208 127
imp 3644 201
spec 125 208 2408
spec 6159 127 6160
mp 6158 6161 5588
mp 1406 6157 6162
subst 5580 5581 5582 5797 6163
mp 5537 2408 6164
intro 6165
gen 6166
mp 5431 5469 6167
intro 6168
dne 6169
intro 6170
gen 6171
mp 5262 5428 6172
intro 6173
intro 6174
gen 6175
gen 6176
mp 2128 5192 6177
intro 6178
= 295 142
imp 6180 89
all 6181
imp 6182 89
+ 2011 4425
= 184 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 1845
all 6189
all 6190
+ 2020 1123
s 6192
* 6193 5
s 6194
= 672 6195
imp 6196 89
all 6197
imp 6198 89
* 1 6195
+ 6200 142
= 17 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6199 6206
imp 6207 89
imp 6208 89
imp 6191 6209
imp 6210 89
imp 6211 89
imp 261 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6188 1888
all 6221
all 6222
= 1723 6195
imp 6224 89
all 6225
imp 6226 89
+ 6200 1721
= 17 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6227 6233
imp 6234 89
imp 6235 89
imp 6223 6236
imp 6237 89
imp 6238 89
imp 261 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 2073 6247
imp 6220 6248
all 6249
all 6250
imp 6183 6251
imp 2105 6252
all 6253
+ 1666 51
= 184 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 1685
all 6260
all 6261
+ 1689 51
s 6263
* 6264 5
s 6265
= 672 6266
imp 6267 89
all 6268
imp 6269 89
* 1 6266
+ 6271 142
= 17 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6270 6277
imp 6278 89
imp 6279 89
imp 6262 6280
imp 6281 89
imp 6282 89
imp 261 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6259 1035
all 6292
all 6293
= 1723 6266
imp 6295 89
all 6296
imp 6297 89
+ 6271 1721
= 17 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 89
imp 6294 6307
imp 6308 89
imp 6309 89
imp 261 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 1150 6318
imp 6291 6319
all 6320
all 6321
imp 604 6322
ind 2105
imp 1022 1845
all 6325
all 6326
imp 6327 1097
imp 6328 89
imp 6329 89
imp 261 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 1891 5358
imp 6339 89
imp 6340 89
imp 261 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 2073 6349
imp 6338 6350
all 6351
all 6352
+ 70 51
s 163
= 6355 1
+ 51 3618
+ 163 51
= 1 6358
= 6358 1
+ 3618 51
+ 3621 1
= 6362 3634
spec 15 3618 2408
spec 6363 51 6364
= 6358 3645
= 368 2485
spec 66 17 2408
spec 6367 1 6368
refl 6354
law 6370
subst 6366 70 3618 6369 6371
subst 6360 6361 6357 6365 6372
subst 6359 6354 6357 6373 6371
s 3618
+ 3621 51
= 1 6376
= 6376 1
+ 3618 0
s 6379
+ 3621 0
s 6381
= 6382 208
add0 3618
law 6384
refl 6380
law 6386
subst 6383 6379 3618 6385 6387
addS 3618 0
law 6389
subst 6378 6380 6375 6388 6390
refl 6361
law 6392
subst 6377 6361 6375 6391 6393
= 6355 208
refl 517
law 6396
subst 6395 70 3618 6369 6397
subst 6356 6375 6361 6394 6398
subst 6356 6361 6357 6365 6399
subst 6356 6357 6354 6374 6400
* 1671 629
= 184 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 1845
all 6407
all 6408
* 800 479
s 6410
* 6411 5
s 6412
= 672 6413
imp 6414 89
all 6415
imp 6416 89
* 1 6413
+ 6418 142
= 17 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6417 6424
imp 6425 89
imp 6426 89
imp 6409 6427
imp 6428 89
imp 6429 89
imp 261 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6406 1888
all 6439
all 6440
= 1723 6413
imp 6442 89
all 6443
imp 6444 89
+ 6418 1721
= 17 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6445 6451
imp 6452 89
imp 6453 89
imp 6441 6454
imp 6455 89
imp 6456 89
imp 261 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 1902 6465
imp 6438 6466
all 6467
all 6468
s 6402
= 184 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 1845
all 6475
all 6476
s 6411
* 6478 5
s 6479
= 672 6480
imp 6481 89
all 6482
imp 6483 89
* 1 6480
+ 6485 142
= 17 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6484 6491
imp 6492 89
imp 6493 89
imp 6477 6494
imp 6495 89
imp 6496 89
imp 261 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 4313 1139
imp 6506 89
imp 6507 89
imp 261 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6474 1888
all 6517
all 6518
= 1723 6480
imp 6520 89
all 6521
imp 6522 89
+ 6485 1721
= 17 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
imp 6531 89
imp 6519 6532
imp 6533 89
imp 6534 89
imp 261 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6516 6543
imp 6505 6544
all 6545
all 6546
imp 6469 6547
imp 2278 6548
imp 2277 6549
= 1311 17
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
* 2730 833
= 59 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 291
all 6561
imp 6562 311
imp 6562 89
imp 6564 325
imp 6565 89
imp 6563 6566
imp 6567 89
imp 280 6568
imp 3202 6569
all 6570
all 6571
imp 6572 3223
imp 6573 89
imp 6574 89
imp 261 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 3202 1035
all 6584
all 6585
imp 6586 3250
imp 6587 89
imp 6588 89
imp 261 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 1065 6597
imp 6583 6598
all 6599
all 6600
s 3198
= 184 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 6569
all 6607
all 6608
s 3207
* 6610 5
s 6611
= 672 6612
imp 6613 89
all 6614
imp 6615 89
* 1 6612
+ 6617 142
= 17 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6616 6623
imp 6624 89
imp 6625 89
imp 6609 6626
imp 6627 89
imp 6628 89
imp 261 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6606 1035
all 6638
all 6639
= 1723 6612
imp 6641 89
all 6642
imp 6643 89
+ 6617 1721
= 17 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 89
imp 6640 6653
imp 6654 89
imp 6655 89
imp 261 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 1150 6664
imp 6637 6665
all 6666
all 6667
imp 6601 6668
imp 6555 6669
imp 2603 6670
all 6671
spec 1823 17 2408
spec 6672 5 6673
spec 6550 1 6674
mp 1664 6675 2408
mp 1665 6676 2408
mp 1751 6677 2408
subst 6353 517 6354 6401 6678
intro 6679
mp 6323 6324 6680
s 5581
s 208
+ 163 6683
+ 161 6
s 6685
= 6686 1
+ 51 3634
+ 51 6688
+ 161 294
= 1 6690
= 6690 1
+ 51 246
+ 3621 6693
+ 51 2497
+ 1570 6695
= 6696 1
+ 3621 246
+ 51 6698
+ 1570 2497
+ 51 6700
= 6701 246
= 6700 1
+ 51 6362
+ 1570 5
+ 51 6705
= 6706 246
+ 1570 1
+ 1 1570
= 6708 6709
spec 15 3621 2408
spec 6710 1 6711
refl 6704
law 6713
subst 6707 6362 3634 6712 6714
+ 1570 246
+ 51 6708
= 6716 6717
+ 2234 8
+ 2234 1
+ 5 6720
= 6719 6721
all 6722
spec 34 3621 2408
spec 6723 51 6724
spec 6718 1 6725
subst 6703 6704 6688 6715 6726
refl 6699
law 6728
subst 6702 6698 6688 6727 6729
spec 6718 246 6725
subst 6697 6699 6689 6730 6731
+ 3621 6683
+ 1570 294
= 6734 6708
= 294 1
+ 246 51
+ 2497 51
= 6738 1
+ 51 3645
+ 51 2531
= 6741 246
refl 6740
law 6743
subst 6742 3645 246 3647 6744
spec 5633 1 5634
spec 5632 51 6746
subst 6739 6740 6693 6745 6747
s 246
= 1 6738
+ 246 0
s 6751
+ 2497 0
s 6753
= 6754 208
add0 246
law 6756
refl 6752
law 6758
subst 6755 6751 246 6757 6759
addS 246 0
law 6761
subst 6739 6752 6749 6760 6762
refl 6737
law 6764
subst 6750 6737 6749 6763 6765
= 294 208
refl 6683
law 6768
subst 6767 208 246 3664 6769
subst 6736 6749 6737 6766 6770
subst 6736 6737 6693 6748 6771
refl 6733
law 6773
subst 6735 6683 6693 6772 6774
+ 1 294
= 6690 6776
* 1 142
= 1344 6778
spec 66 127 2408
spec 6779 5 6780
refl 6684
law 6782
subst 6777 163 3621 6781 6783
subst 6692 6733 6694 6775 6784
subst 6692 6694 6689 6732 6785
subst 6691 6684 6689 6786 6783
+ 6688 51
+ 5 1570
+ 51 6789
+ 6790 51
= 6791 1
+ 3634 51
+ 51 6793
+ 6789 51
+ 51 6795
= 6796 246
= 6795 1
+ 51 3621
+ 1 6799
spec 4923 3621 4925
+ 1 6376
+ 1570 51
+ 5 6803
= 6804 8
spec 6710 51 6711
refl 6802
law 6807
subst 6805 6376 6799 6806 6808
+ 6789 1
+ 5 6708
= 6810 6811
spec 22 3621 4936
spec 6812 51 6813
subst 6798 6802 6800 6809 6814
subst 6798 6800 6688 6801 6815
refl 6794
law 6817
subst 6797 6793 6688 6816 6818
+ 6790 1
+ 51 6810
= 6820 6821
spec 5633 3634 5634
spec 6822 51 6823
subst 6792 6794 6689 6819 6824
s 6688
= 1 6791
+ 6688 0
s 6828
+ 6790 0
s 6830
= 6831 208
add0 6688
law 6833
refl 6829
law 6835
subst 6832 6828 6688 6834 6836
addS 6688 0
law 6838
subst 6792 6829 6826 6837 6839
refl 6788
law 6841
subst 6827 6788 6826 6840 6842
= 6686 208
= 6685 1
+ 3621 208
+ 1570 6
= 6847 6708
refl 6846
law 6849
subst 6848 208 246 3664 6850
= 6685 5788
refl 5581
law 6853
subst 6852 163 3621 6781 6854
subst 6845 6846 6698 6851 6855
subst 6845 6698 6688 6727 6856
refl 6682
law 6858
subst 6844 5581 6688 6857 6859
subst 6687 6826 6788 6843 6860
subst 6687 6788 6689 6825 6861
subst 6687 6689 6684 6787 6862
+ 2656 183
= 59 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 290
imp 483 6869
all 6870
+ 2889 413
= 59 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 290
imp 285 6877
all 6878
+ 5798 1934
= 184 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 2744
all 6885
all 6886
+ 1666 899
s 6888
* 6889 5
s 6890
= 672 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 142
= 17 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
imp 6904 89
imp 6887 6905
imp 6906 89
imp 6907 89
imp 261 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6884 2695
all 6917
all 6918
= 1723 6891
imp 6920 89
all 6921
imp 6922 89
+ 6896 1721
= 17 6924
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 6923 6929
imp 6930 89
imp 6931 89
imp 6919 6932
imp 6933 89
imp 6934 89
imp 261 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 3053 6943
imp 6916 6944
all 6945
all 6946
s 6880
= 184 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 2744
all 6953
all 6954
s 6889
* 6956 5
s 6957
= 672 6958
imp 6959 89
all 6960
imp 6961 89
* 1 6958
+ 6963 142
= 17 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6962 6969
imp 6970 89
imp 6971 89
imp 6955 6972
imp 6973 89
imp 6974 89
imp 261 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6952 2695
all 6984
all 6985
= 1723 6958
imp 6987 89
all 6988
imp 6989 89
+ 6963 1721
= 17 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6990 6996
imp 6997 89
imp 6998 89
imp 6986 6999
imp 7000 89
imp 7001 89
imp 261 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 3053 7010
imp 6983 7011
all 7012
all 7013
imp 6947 7014
imp 6879 7015
imp 1830 5968
all 7017
all 7018
imp 7019 1864
imp 7020 89
imp 7021 89
imp 261 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 1022 4389
all 7031
all 7032
imp 7033 1054
imp 7034 89
imp 7035 89
imp 261 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 1830 4389
all 7045
all 7046
imp 7047 1918
imp 7048 89
imp 7049 89
imp 261 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7044 7058
imp 7030 7059
all 7060
all 7061
imp 1938 5968
all 7063
all 7064
imp 7065 1958
imp 7066 89
imp 7067 89
imp 261 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 6004 1985
imp 7077 89
imp 7078 89
imp 261 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7044 7087
imp 7076 7088
all 7089
all 7090
imp 7062 7091
imp 981 7092
all 7093
imp 1830 6080
all 7095
all 7096
imp 7097 1864
imp 7098 89
imp 7099 89
imp 261 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 1930
all 7109
all 7110
imp 1938 6080
all 7112
all 7113
imp 7114 1958
imp 7115 89
imp 7116 89
imp 261 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 1997
all 7126
all 7127
imp 7111 7128
imp 873 7129
all 7130
all 7131
spec 2005 127 2408
spec 7132 17 7133
spec 7094 5581 7134
spec 7016 6 7135
= 1311 6864
imp 7137 89
all 7138
imp 7139 89
+ 296 1
= 7141 183
imp 7142 89
all 7143
imp 7144 89
spec 196 6 2408
= 4577 183
imp 7147 89
all 7148
imp 7149 89
= 7141 479
imp 7151 89
all 7152
imp 7153 89
= 941 281
imp 7155 89
all 7156
imp 7157 89
= 4589 5
imp 7159 89
all 7160
imp 7161 89
= 941 5
imp 7163 89
all 7164
imp 7165 89
imp 7162 7166
imp 7158 7167
+ 907 1
= 7169 17
imp 7170 89
all 7171
imp 7172 89
= 7169 5
imp 7174 89
all 7175
imp 7176 89
imp 123 7177
imp 7173 7178
all 7179
spec 140 294 2408
spec 7180 142 7181
spec 7168 6 7182
mp 7154 7183 2408
= 6 0
imp 7185 89
= 1311 183
imp 7187 89
all 7188
imp 7189 89
= 2615 5
imp 7191 89
all 7192
imp 7193 89
imp 207 7162
imp 7194 7195
spec 2009 142 2408
spec 7196 6 7197
= 1311 2656
imp 7199 89
all 7200
imp 7201 89
= 2615 2889
imp 7203 89
all 7204
imp 7205 89
+ 2889 5
= 2615 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 7194
imp 7206 7212
= 2673 17
imp 7214 89
all 7215
imp 7216 89
= 2673 18
imp 7218 89
all 7219
imp 7220 89
= 2673 5
imp 7222 89
all 7223
imp 7224 89
imp 7221 7225
imp 7217 7226
all 7227
spec 1290 142 2408
spec 7228 161 7229
spec 7213 6 7230
= 161 161
spec 7200 17 2408
refl 161
law 7234
mp 7232 7233 7235
intro 7236
mp 7202 7231 7237
mp 7140 7238 2408
mp 7190 7198 7239
nz 5
law 7241
mp 7186 7240 7242
mp 7150 7184 7243
mp 7145 7146 7244
intro 7245
mp 2600 2408 2408
intro 7247
intro 7248
mp 2602 2408 7249
intro 7250
dne 7251
spec 2599 1 7252
mp 483 7253 2408
mp 1658 7254 2408
subst 6876 1 142 7255 2408
mp 7140 7246 7256
intro 7257
dne 7258
intro 7259
intro 7260
gen 7261
mp 6871 7136 7262
= 7 294
imp 7264 89
all 7265
imp 7266 89
= 184 296
imp 7268 89
all 7269
imp 7270 89
= 7141 5
imp 7272 89
all 7273
imp 7274 89
imp 7275 201
imp 7271 7276
= 775 17
imp 7278 89
all 7279
imp 7280 89
= 775 5
imp 7282 89
all 7283
imp 7284 89
imp 123 7285
imp 7281 7286
all 7287
spec 140 208 2408
spec 7288 6683 7289
spec 7277 127 7290
spec 190 1 2408
spec 189 208 7292
spec 117 1 2408
mp 117 7293 7294
mp 7267 7291 7295
mp 6183 7296 2408
mp 1406 2408 7297
mp 2104 7263 7298
subst 5580 6682 6684 6863 7299
intro 7300
intro 7301
gen 7302
mp 6254 6681 7303
intro 7304
intro 7305
intro 7306
gen 7307
gen 7308
gen 7309
mp 2112 6179 7310
intro 7311
+ 163 1
= 7313 17
imp 7314 89
all 7315
imp 7316 89
= 128 163
imp 7318 89
all 7319
imp 7320 89
= 143 161
imp 7322 89
all 7323
imp 7324 89
= 162 5
imp 7326 89
all 7327
imp 7328 89
imp 7329 745
imp 7325 7330
= 4577 17
imp 7332 89
all 7333
imp 7334 89
= 4577 5
imp 7336 89
all 7337
imp 7338 89
imp 123 7339
imp 7335 7340
all 7341
spec 140 17 2408
spec 7342 70 7343
spec 7331 5 7344
= 143 1342
imp 7346 89
all 7347
imp 7348 89
imp 359 7349
spec 389 17 2408
spec 7350 1 7351
imp 5434 359
imp 112 7353
spec 225 0 2408
spec 7354 1 7355
spec 112 1 2408
mp 112 7356 7357
refl 0
law 7359
subst 206 0 1 2408 7360
mp 206 2408 7361
intro 7362
mp 5434 7358 7363
mp 359 7352 7364
mp 7321 7345 7365
= 163 1
imp 7367 7329
spec 125 70 2408
spec 7368 5 7369
mp 1164 7370 2408
mp 7317 7366 7371
intro 7372
mul0 17
law 7374
= 163 368
refl 70
law 7377
subst 7376 1 0 2408 7378
subst 7367 5375 0 7375 7379
= 1 163
subst 7381 70 5 2408 7378
subst 1454 70 0 7380 7382
mp 1241 2408 7383
intro 7384
mp 207 7373 7385
mp 132 2408 7386
intro 7387
gen 7388
mp 1166 2408 7389
intro 7390
dne 7391
intro 7392
intro 7393
gen 7394
gen 7395
mp 2010 7312 7396
intro 7397
imp 2624 2744
all 7399
all 7400
imp 7401 3159
imp 7402 89
imp 7403 89
imp 261 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 793 5968
all 7415
all 7416
imp 7417 884
imp 7418 89
imp 7419 89
imp 261 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
* 479 142
spec 974 7432 2408
spec 7431 127 7433
+ 479 142
s 7435
+ 7436 1
= 7437 4427
imp 7438 89
all 7439
imp 7440 89
+ 4432 7435
= 17 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7441 7447
imp 7448 89
imp 7449 89
imp 5554 7450
imp 7451 89
imp 7452 89
imp 261 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 2624 2695
all 7462
all 7463
= 2918 2630
imp 7465 89
all 7466
imp 7467 89
+ 2635 2916
= 17 7469
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 7468 7474
imp 7475 89
imp 7476 89
imp 7464 7477
imp 7478 89
imp 7479 89
imp 261 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 979 4453
all 7489
imp 7490 89
s 1671
= 184 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 4389
all 7497
all 7498
s 1934
* 7500 5
s 7501
= 775 7502
imp 7503 89
all 7504
imp 7505 89
* 1 7502
+ 7507 127
= 17 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7506 7513
imp 7514 89
imp 7515 89
imp 7499 7516
imp 7517 89
imp 7518 89
imp 261 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
= 2984 42
= 59 2293
imp 7529 89
all 7530
imp 7531 89
imp 7532 4453
all 7533
imp 7534 89
= 17 208
imp 7534 7536
imp 7535 1454
imp 7538 89
imp 7537 7539
imp 4421 2744
all 7541
all 7542
= 2564 4427
imp 7544 89
all 7545
imp 7546 89
+ 4432 479
= 17 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7547 7553
imp 7554 89
imp 7555 89
imp 7543 7556
imp 7557 89
imp 7558 89
imp 261 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 2682 5968
all 7568
all 7569
imp 7570 2714
imp 7571 89
imp 7572 89
imp 261 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7496 5968
all 7582
all 7583
imp 7584 7516
imp 7585 89
imp 7586 89
imp 261 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 979 290
imp 2302 7596
all 7597
imp 7598 1151
imp 7598 89
imp 7600 1153
imp 7601 89
imp 7599 7602
imp 7603 89
imp 7595 7604
imp 7581 7605
= 184 1831
imp 7607 89
all 7608
imp 7609 89
* 6066 2805
= 59 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 291
all 7616
imp 7617 311
imp 7617 89
imp 7619 325
imp 7620 89
imp 7618 7621
imp 7622 89
imp 280 7623
imp 7610 7624
all 7625
all 7626
* 4417 5
s 7628
= 672 7629
imp 7630 89
all 7631
imp 7632 89
* 1 7629
+ 7634 142
= 17 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7633 7640
imp 7641 89
imp 7642 89
imp 7627 7643
imp 7644 89
imp 7645 89
imp 261 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
s 1831
= 184 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 7624
all 7660
all 7661
s 4417
* 7663 5
s 7664
= 775 7665
imp 7666 89
all 7667
imp 7668 89
* 1 7665
+ 7670 127
= 17 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 7669 7676
imp 7677 89
imp 7678 89
imp 7662 7679
imp 7680 89
imp 7681 89
imp 261 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 871 290
imp 1676 7691
all 7692
imp 7693 1151
imp 7693 89
imp 7695 1153
imp 7696 89
imp 7694 7697
imp 7698 89
imp 7690 7699
imp 7654 7700
all 7701
v n15
* 7703 6066
= 59 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 291
all 7709
imp 7710 311
imp 7710 89
imp 7712 325
imp 7713 89
imp 7711 7714
imp 7715 89
imp 280 7716
imp 1022 7717
all 7718
all 7719
imp 7720 1097
imp 7721 89
imp 7722 89
imp 261 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 1119 7717
all 7732
all 7733
imp 7734 1139
imp 7735 89
imp 7736 89
imp 261 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 1836 1066
all 7746
imp 7747 1151
imp 7747 89
imp 7749 1153
imp 7750 89
imp 7748 7751
imp 7752 89
imp 7745 7753
imp 7731 7754
all 7755
all 7756
spec 1162 2315 2408
spec 7757 142 7758
spec 7702 1 7759
spec 7606 17 7760
mp 7412 7761 2408
mp 7567 7762 2408
mp 7538 2408 2408
intro 7764
intro 7765
mp 7540 7763 7766
intro 7767
dne 7768
= 2615 2360
imp 7770 89
all 7771
imp 7772 89
= 2673 2293
imp 7774 89
all 7775
imp 7776 89
imp 2302 1177
all 7778
imp 871 1177
all 7780
imp 7779 7781
imp 7777 7782
= 2794 17
imp 7784 89
all 7785
imp 7786 89
imp 1026 1177
all 7788
imp 1179 7789
imp 7787 7790
all 7791
spec 1185 479 2408
spec 7792 2315 7793
spec 7783 142 7794
* 479 281
= 7796 2315
spec 7771 281 2408
= 1 2360
* 1 629
= 2673 7800
spec 66 281 2408
spec 7801 479 7802
refl 2315
law 7804
subst 7799 2315 7796 7803 7805
mp 7797 7798 7806
intro 7807
mp 7773 7795 7808
mp 7534 7809 2408
mp 7490 2408 7810
intro 7811
mp 7535 7769 7812
subst 1222 17 1 7813 5465
refl 13
law 7815
subst 7528 1 17 7814 7816
imp 2682 4389
all 7818
all 7819
= 775 2700
imp 7821 89
all 7822
imp 7823 89
+ 2705 127
= 17 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7824 7830
imp 7831 89
imp 7832 89
imp 7820 7833
imp 7834 89
imp 7835 89
imp 261 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 871 7596
all 7845
imp 7846 89
imp 7847 7527
imp 7844 7848
imp 793 4477
all 7850
all 7851
imp 7852 884
imp 7853 89
imp 7854 89
imp 261 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 903 4477
all 7864
all 7865
imp 7866 923
imp 7867 89
imp 7868 89
imp 261 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 1030 7877
imp 7863 7878
all 7879
spec 938 479 2408
spec 7880 142 7881
spec 7849 13 7882
mp 7488 7883 2408
mp 7491 7884 2408
subst 7527 13 18 7817 7885
mp 7461 2408 7886
intro 7887
s 13
s 2984
= 7890 42
mp 7537 2408 2408
intro 7892
intro 7893
mp 7540 7763 7894
intro 7895
dne 7896
imp 4455 7491
imp 7898 89
imp 7534 7899
imp 7899 7534
imp 7901 89
imp 7900 7902
imp 7781 89
imp 7789 7904
imp 7905 89
imp 7779 7906
imp 7906 7779
imp 7908 89
imp 7907 7909
imp 7910 89
* 1671 127
= 59 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 1177
all 7917
imp 1879 1177
all 7919
imp 7920 1641
imp 7921 89
imp 7918 7922
imp 7922 7918
imp 7924 89
imp 7923 7925
imp 7926 89
all 7927
spec 1650 281 2408
spec 7928 479 7929
spec 7911 142 7930
mp 7901 2408 2408
intro 7932
intro 7933
mp 7903 7931 7934
intro 7935
dne 7936
mp 4455 2408 2408
mp 7490 7938 2408
intro 7939
mp 7899 7937 7940
mp 7534 7897 7941
subst 1222 17 208 7942 5465
= 7890 1
+ 208 5
+ 6 17
= 1 7946
= 7946 1
+ 246 5
spec 5632 5 6746
= 7946 42
refl 7945
law 7952
subst 7951 208 246 3664 7953
subst 7948 7949 5721 7950 7954
subst 7947 7945 5721 7955 7953
+ 13 51
+ 2984 51
= 7958 1
+ 1 2497
spec 4923 5 4925
+ 1 2531
+ 5 2535
= 7963 8
refl 7962
law 7965
subst 7964 2531 2497 2534 7966
+ 2984 1
= 7968 31
spec 22 5 4936
spec 7969 51 7970
subst 7959 7962 7960 7967 7971
subst 7959 7960 5721 7961 7972
= 1 7958
+ 13 0
s 7975
+ 2984 0
s 7977
= 7978 208
add0 13
law 7980
refl 7976
law 7982
subst 7979 7975 13 7981 7983
addS 13 0
law 7985
subst 7959 7976 7889 7984 7986
refl 7957
law 7988
subst 7974 7957 7889 7987 7989
subst 7944 7957 5721 7973 7990
subst 7944 5721 7945 7956 7991
subst 7891 208 17 7943 7992
= 941 7502
imp 7994 89
all 7995
imp 7996 89
+ 7507 413
= 17 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 7997 8003
imp 8004 89
imp 8005 89
imp 7499 8006
imp 8007 89
imp 8008 89
imp 261 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 7846 8017
imp 7844 8018
imp 7866 954
imp 8020 89
imp 8021 89
imp 261 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 1028 8030
imp 7863 8031
all 8032
spec 969 479 2408
spec 8033 142 8034
spec 8019 13 8035
mp 7488 8036 2408
mp 7490 8037 2408
subst 7527 7889 18 7993 8038
mp 7461 2408 8039
intro 8040
mp 7491 7888 8041
intro 8042
dne 8043
intro 8044
imp 4392 3159
imp 8046 89
imp 8047 89
imp 261 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
= 1723 2700
imp 8057 89
all 8058
imp 8059 89
+ 2705 1721
= 17 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8060 8066
imp 8067 89
imp 8068 89
imp 7820 8069
imp 8070 89
imp 8071 89
imp 261 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8056 8080
imp 7581 8081
imp 2682 4477
all 8083
all 8084
imp 8085 7833
imp 8086 89
imp 8087 89
imp 261 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 7610 4477
all 8097
all 8098
= 1723 7629
imp 8100 89
all 8101
imp 8102 89
+ 7634 1721
= 17 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8103 8109
imp 8110 89
imp 8111 89
imp 8099 8112
imp 8113 89
imp 8114 89
imp 261 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8096 8123
imp 7654 8124
all 8125
spec 8126 1 2408
spec 8082 5 8127
mp 7412 8128 2408
mp 4351 8129 2408
mp 7488 8045 8130
mp 7461 2408 8131
intro 8132
gen 8133
mp 7414 7434 8134
intro 8135
dne 8136
intro 8137
intro 8138
gen 8139
gen 8140
intro 8141
intro 8142
gen 8143
gen 8144
gen 8145
gen 8146
mp 2006 7398 8147
intro 8148
= 775 5877
imp 8150 89
all 8151
imp 8152 89
+ 5882 127
= 17 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8153 8159
imp 8160 89
imp 8161 89
imp 5874 8162
imp 8163 89
imp 8164 89
imp 261 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 793 2744
all 8176
all 8177
imp 8178 884
imp 8179 89
imp 8180 89
imp 261 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
spec 974 1438 2408
spec 8192 161 8193
s 2011
= 184 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 1888
all 8200
all 8201
s 5875
* 8203 5
s 8204
= 7437 8205
imp 8206 89
all 8207
imp 8208 89
* 1 8205
+ 8210 7435
= 17 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8209 8216
imp 8217 89
imp 8218 89
imp 8202 8219
imp 8220 89
imp 8221 89
imp 261 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 7464 3159
imp 8231 89
imp 8232 89
imp 261 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 4787 89
all 8244
imp 8245 89
spec 974 142 2408
spec 8246 127 8247
s 5798
= 184 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 2695
all 8254
all 8255
+ 281 479
s 8257
+ 8258 1
s 1752
* 8260 5
s 8261
= 8259 8262
imp 8263 89
all 8264
imp 8265 89
* 1 8262
+ 8267 8257
= 17 8268
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 8266 8273
imp 8274 89
imp 8275 89
imp 8256 8276
imp 8277 89
imp 8278 89
imp 261 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
= 184 5798
imp 8288 89
all 8289
imp 8290 89
imp 8291 2695
all 8292
all 8293
* 1752 5
s 8295
= 1723 8296
imp 8297 89
all 8298
imp 8299 89
* 1 8296
+ 8301 1721
= 17 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8300 8307
imp 8308 89
imp 8309 89
imp 8294 8310
imp 8311 89
imp 8312 89
imp 261 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
* 2730 1671
s 8322
= 184 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 4389
all 8328
all 8329
s 8195
* 8331 5
s 8332
= 775 8333
imp 8334 89
all 8335
imp 8336 89
* 1 8333
+ 8338 127
= 17 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8337 8344
imp 8345 89
imp 8346 89
imp 8330 8347
imp 8348 89
imp 8349 89
imp 261 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
= 18 2503
= 59 2020
imp 8360 89
all 8361
imp 8362 89
imp 8363 290
imp 7532 8364
all 8365
imp 8366 89
= 127 6
imp 8366 8368
imp 8367 1453
imp 8370 89
imp 8369 8371
imp 8253 2744
all 8373
all 8374
= 2628 8262
imp 8376 89
all 8377
imp 8378 89
+ 8267 281
= 17 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8379 8385
imp 8386 89
imp 8387 89
imp 8375 8388
imp 8389 89
imp 8390 89
imp 261 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8291 2744
all 8400
all 8401
= 672 8296
imp 8403 89
all 8404
imp 8405 89
+ 8301 142
= 17 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8406 8412
imp 8413 89
imp 8414 89
imp 8402 8415
imp 8416 89
imp 8417 89
imp 261 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
= 184 8322
imp 8427 89
all 8428
imp 8429 89
imp 8430 5968
all 8431
all 8432
* 8195 5
s 8434
= 2564 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 479
= 17 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
imp 8448 89
imp 8433 8449
imp 8450 89
imp 8451 89
imp 261 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8327 5968
all 8461
all 8462
imp 8463 8347
imp 8464 89
imp 8465 89
imp 261 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
= 59 1666
imp 8475 89
all 8476
imp 8477 89
imp 8478 290
imp 2302 8479
all 8480
imp 8481 2489
imp 8481 89
imp 8483 1242
imp 8484 89
imp 8482 8485
imp 8486 89
imp 8474 8487
imp 8460 8488
* 2805 1831
= 184 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 7624
all 8495
all 8496
* 8249 5
s 8498
= 672 8499
imp 8500 89
all 8501
imp 8502 89
* 1 8499
+ 8504 142
= 17 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8503 8510
imp 8511 89
imp 8512 89
imp 8497 8513
imp 8514 89
imp 8515 89
imp 261 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
s 8490
= 184 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 7624
all 8530
all 8531
s 8249
* 8533 5
s 8534
= 775 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 127
= 17 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
imp 8548 89
imp 8532 8549
imp 8550 89
imp 8551 89
imp 261 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
= 59 2011
imp 8561 89
all 8562
imp 8563 89
imp 8564 290
imp 1676 8565
all 8566
imp 8567 1151
imp 8567 89
imp 8569 1153
imp 8570 89
imp 8568 8571
imp 8572 89
imp 8560 8573
imp 8524 8574
all 8575
spec 7757 2889 7758
spec 8576 5 8577
spec 8489 127 8578
mp 8426 8579 2408
mp 8399 8580 2408
mp 8370 2408 2408
intro 8582
intro 8583
mp 8372 8581 8584
intro 8585
dne 8586
= 2673 1689
imp 8588 89
all 8589
imp 8590 89
= 281 51
= 51 281
= 51 1
imp 8594 89
imp 5445 8595
spec 204 51 2408
spec 8596 281 8597
mp 2665 2408 2408
intro 8599
intro 8600
mp 2671 2408 8601
intro 8602
dne 8603
mp 2665 8598 8604
refl 281
law 8606
subst 2666 281 51 2408 8607
mp 8593 8605 8608
intro 8609
= 2673 629
imp 8611 89
all 8612
imp 8613 89
imp 871 8364
= 2673 2360
imp 8616 89
all 8617
imp 8618 89
= 2794 2293
imp 8620 89
all 8621
imp 8622 89
imp 7779 7789
imp 8623 8624
* 833 1
= 8626 17
imp 8627 89
all 8628
imp 8629 89
imp 1179 7920
imp 8630 8631
all 8632
spec 1185 281 2408
spec 8633 2315 8634
spec 8625 2889 8635
= 2315 2315
spec 8617 479 2408
mp 8637 8638 7805
intro 8639
mp 8619 8636 8640
mp 8366 8641 2408
spec 8615 281 8642
spec 92 281 2408
mp 8614 8643 8644
mp 8591 8645 2408
mp 8592 8610 8646
intro 8647
= 2889 2889
spec 8589 142 2408
refl 2889
law 8651
mp 8649 8650 8652
intro 8653
mp 8591 8648 8654
intro 8655
mp 8367 8587 8656
subst 2271 127 5 8657 5587
= 18 25
imp 7490 7536
imp 7491 1454
imp 8661 89
imp 8660 8662
imp 5554 7556
imp 8664 89
imp 8665 89
imp 261 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 7820 2714
imp 8675 89
imp 8676 89
imp 261 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 7846 1151
imp 7847 1153
imp 8687 89
imp 8686 8688
imp 8689 89
imp 7527 8690
imp 8685 8691
imp 8099 7643
imp 8693 89
imp 8694 89
imp 261 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 7659 4477
all 8704
all 8705
imp 8706 7679
imp 8707 89
imp 8708 89
imp 261 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 1026 7691
all 8718
imp 8719 1151
imp 8719 89
imp 8721 1153
imp 8722 89
imp 8720 8723
imp 8724 89
imp 8717 8725
imp 8703 8726
all 8727
= 59 6066
imp 8729 89
all 8730
imp 8731 89
imp 8732 291
all 8733
imp 8734 311
imp 8734 89
imp 8736 325
imp 8737 89
imp 8735 8738
imp 8739 89
imp 280 8740
imp 1022 8741
all 8742
all 8743
imp 8744 1097
imp 8745 89
imp 8746 89
imp 261 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 1119 8741
all 8756
all 8757
imp 8758 1139
imp 8759 89
imp 8760 89
imp 261 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 1879 1066
all 8770
imp 8771 1151
imp 8771 89
imp 8773 1153
imp 8774 89
imp 8772 8775
imp 8776 89
imp 8769 8777
imp 8755 8778
all 8779
all 8780
spec 1162 479 2408
spec 8781 142 8782
spec 8728 1 8783
spec 8692 17 8784
mp 8241 8785 2408
mp 8674 8786 2408
mp 8661 2408 2408
intro 8788
intro 8789
mp 8663 8787 8790
intro 8791
dne 8792
mp 7491 8793 2408
subst 1222 17 1 8794 5465
subst 8659 1 17 8795 5420
subst 8359 5 127 8658 8796
imp 979 8364
all 8798
imp 8799 89
imp 8430 4389
all 8801
all 8802
= 775 8435
imp 8804 89
all 8805
imp 8806 89
+ 8440 127
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8807 8813
imp 8814 89
imp 8815 89
imp 8803 8816
imp 8817 89
imp 8818 89
imp 261 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 871 8479
all 8828
imp 8829 89
imp 8830 8358
imp 8827 8831
spec 7880 2889 7881
spec 8832 8 8833
mp 8321 8834 2408
imp 285 7596
all 8836
imp 398 7596
all 8838
imp 4822 8839
spec 1190 142 2408
spec 8840 479 8841
imp 8363 7596
all 8843
= 1311 1689
imp 8845 89
all 8846
imp 8847 89
= 2615 2020
imp 8849 89
all 8850
imp 8851 89
imp 8478 1177
all 8853
imp 8854 4822
imp 8852 8855
imp 1179 7781
imp 7217 8857
all 8858
spec 1185 142 2408
spec 8859 2889 8860
spec 8856 479 8861
= 3680 2889
spec 8846 281 2408
= 1 1689
spec 7801 142 7802
subst 8865 2889 3680 8866 8652
mp 8863 8864 8867
intro 8868
mp 8848 8862 8869
imp 398 7691
all 8871
imp 7781 8872
spec 1190 479 2408
spec 8873 2889 8874
mp 8799 8875 2408
mp 8844 8870 8876
mp 8837 8842 8877
mp 7490 2408 8878
intro 8879
mp 8800 8835 8880
subst 8358 8 2134 8797 8881
mp 8287 2408 8882
intro 8883
s 18
= 8885 2503
= 8885 25
mp 8660 2408 2408
intro 8888
intro 8889
mp 8663 8787 8890
intro 8891
dne 8892
mp 7490 8893 2408
subst 1222 17 208 8894 5465
= 8885 1
+ 5 208
+ 17 6
= 1 8898
= 8898 1
= 8898 25
refl 8897
law 8902
subst 8901 208 246 3664 8903
subst 8900 4921 5721 5766 8904
subst 8899 8897 5721 8905 8903
= 8885 208
refl 9
law 8908
subst 8907 8 13 5758 8909
subst 8896 7889 7957 7990 8910
subst 8896 7957 5721 7973 8911
subst 8896 5721 8897 8906 8912
subst 8887 208 17 8895 8913
subst 8886 5 127 8658 8914
= 941 8333
imp 8916 89
all 8917
imp 8918 89
+ 8338 413
= 17 8920
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
imp 8919 8925
imp 8926 89
imp 8927 89
imp 8330 8928
imp 8929 89
imp 8930 89
imp 261 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8829 8939
imp 8827 8940
spec 8033 2889 8034
spec 8941 8 8942
mp 8321 8943 2408
imp 398 8479
all 8945
imp 8854 8946
spec 1190 2889 2408
spec 8947 479 8948
imp 8837 89
imp 7846 8950
imp 8951 89
imp 8844 8952
imp 8952 8844
imp 8954 89
imp 8953 8955
imp 4822 89
imp 7789 8957
imp 8958 89
imp 8854 8959
imp 8959 8854
imp 8961 89
imp 8960 8962
imp 8963 89
spec 7928 142 7929
spec 8964 479 8965
mp 8954 2408 2408
intro 8967
intro 8968
mp 8956 8966 8969
intro 8970
dne 8971
= 2794 629
imp 8973 89
all 8974
imp 8975 89
mp 2790 2408 2408
intro 8977
intro 8978
mp 2792 2408 8979
intro 8980
dne 8981
spec 2789 1 8982
mp 871 8983 2408
mp 1658 8984 2408
subst 871 1 629 8985 2408
mp 8976 2408 8986
intro 8987
dne 8988
intro 8989
intro 8990
gen 8991
mp 7846 2408 8992
spec 8873 142 8874
mp 7490 8994 2408
mp 8837 8993 8995
intro 8996
mp 8952 8972 8997
mp 8844 8949 8998
mp 8799 8944 8999
subst 8358 9 2134 8915 9000
mp 8287 2408 9001
intro 9002
mp 7491 8884 9003
intro 9004
dne 9005
intro 9006
= 2187 8435
imp 9008 89
all 9009
imp 9010 89
+ 8440 2185
= 17 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9011 9017
imp 9018 89
imp 9019 89
imp 8803 9020
imp 9021 89
imp 9022 89
imp 261 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 7844 9031
imp 8460 9032
= 775 7629
imp 9034 89
all 9035
imp 9036 89
+ 7634 127
= 17 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9037 9043
imp 9044 89
imp 9045 89
imp 8099 9046
imp 9047 89
imp 9048 89
imp 261 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 8494 4477
all 9058
all 9059
= 1723 8499
imp 9061 89
all 9062
imp 9063 89
+ 8504 1721
= 17 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 9064 9070
imp 9071 89
imp 9072 89
imp 9060 9073
imp 9074 89
imp 9075 89
imp 261 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9057 9084
imp 8524 9085
all 9086
spec 9087 5 2408
spec 9033 1 9088
mp 8426 9089 2408
mp 8241 9090 2408
mp 8321 9007 9091
mp 8287 2408 9092
intro 9093
gen 9094
mp 8243 8248 9095
intro 9096
dne 9097
mp 8230 2408 9098
intro 9099
gen 9100
mp 8175 8194 9101
intro 9102
dne 9103
intro 9104
intro 9105
gen 9106
gen 9107
intro 9108
intro 9109
intro 9110
gen 9111
gen 9112
gen 9113
mp 1824 8149 9114
intro 9115
= 368 463
imp 9117 89
all 9118
imp 9119 89
= 1344 1438
imp 9121 89
all 9122
imp 9123 89
= 59 7432
imp 9125 89
all 9126
imp 9127 89
imp 9128 1177
all 9129
imp 483 1177
all 9131
imp 9130 9132
imp 9124 9133
imp 285 1177
all 9135
imp 1179 9136
imp 6554 9137
all 9138
spec 1185 17 2408
spec 9139 69 9140
spec 9134 1 9141
= 69 69
spec 9118 5 2408
refl 69
law 9145
mp 9143 9144 9146
intro 9147
mp 9120 9142 9148
mp 1640 9149 2408
mp 1181 2408 9150
= 70 463
imp 9152 89
all 9153
imp 9154 89
= 368 1438
imp 9156 89
all 9157
imp 9158 89
imp 9130 1181
imp 9159 9160
imp 5137 89
imp 1179 9132
imp 9162 9163
all 9164
spec 1185 5 2408
spec 9165 69 9166
spec 9161 1 9167
= 2473 69
spec 9153 17 2408
= 1 463
spec 6367 5 6368
subst 9171 69 2473 9172 9146
mp 9169 9170 9173
intro 9174
mp 9155 9168 9175
mp 1640 9176 2408
mp 1179 9151 9177
intro 9178
intro 9179
mp 1644 2408 9180
imp 1638 289
imp 289 1638
imp 9183 89
imp 9182 9184
imp 398 4366
all 9186
imp 398 4453
all 9188
imp 9128 608
imp 608 9128
imp 9191 89
imp 9190 9192
imp 9193 89
imp 9189 9194
* 281 17
= 59 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 398
imp 398 9200
imp 9202 89
imp 9201 9203
imp 9204 89
imp 8839 9205
all 9206
spec 1633 127 2408
spec 9207 17 9208
spec 9195 1 9209
imp 289 4366
all 9211
= 70 127
imp 9213 89
all 9214
imp 9215 89
imp 1181 1179
imp 9216 9217
spec 1185 1 2408
spec 1184 5 9219
spec 9218 127 9220
mp 398 9221 2408
imp 9136 9189
spec 1190 127 2408
spec 9223 5 9224
mp 1826 9225 2408
mp 9212 9222 9226
mp 9187 9210 9227
mp 9182 2408 2408
intro 9229
intro 9230
mp 9185 9228 9231
intro 9232
dne 9233
mp 1638 9234 2408
mp 289 5111 9235
mp 398 9236 2408
intro 9237
intro 9238
gen 9239
intro 9240
mp 1179 2408 2408
intro 9242
intro 9243
mp 1642 2408 9244
intro 9245
dne 9246
mp 1179 9241 9247
intro 9248
mp 1181 2408 2408
intro 9250
intro 9251
mp 1642 2408 9252
intro 9253
dne 9254
mp 1181 9249 9255
intro 9256
mp 1643 9257 2408
intro 9258
mp 1645 9181 9259
intro 9260
gen 9261
gen 9262
gen 9263
mp 1651 9116 9264
intro 9265
imp 1579 398
imp 398 1579
imp 9268 89
imp 9267 9269
= 59 2231
imp 9271 89
all 9272
imp 9273 89
imp 9274 289
imp 289 9274
imp 9276 89
imp 9275 9277
imp 9278 89
imp 9187 9279
= 59 161
imp 9281 89
all 9282
imp 9283 89
imp 9284 608
imp 608 9284
imp 9286 89
imp 9285 9287
imp 9288 89
imp 1188 9289
all 9290
spec 1622 5 2408
spec 9291 17 9292
spec 9280 1 9293
mp 1625 9294 2408
mp 9267 2408 2408
intro 9296
intro 9297
mp 9270 9295 9298
intro 9299
dne 9300
subst 1167 69 2473 9172 2408
mp 1579 9301 9302
intro 9303
mp 1626 2408 9304
= 70 163
imp 9306 89
all 9307
imp 9308 89
imp 9216 9309
spec 379 1 2408
spec 378 5 9311
spec 9310 17 9312
mp 398 9313 2408
subst 1167 2473 69 9173 9314
intro 9315
mp 1627 9305 9316
intro 9317
intro 9318
gen 9319
gen 9320
gen 9321
mp 1634 9266 9322
intro 9323
* 17 51
spec 53 17 2408
= 59 163
imp 9327 89
all 9328
imp 9329 89
imp 289 1598
imp 398 9331
all 9332
imp 9333 89
imp 1594 9334
imp 9335 89
imp 9336 89
imp 97 9337
imp 9338 89
= 55 127
imp 9340 89
all 9341
imp 9342 89
imp 608 1598
imp 289 9344
all 9345
imp 9346 89
imp 9343 9347
imp 9348 89
imp 9349 89
imp 1594 9350
imp 9351 89
* 142 51
= 59 9353
imp 9354 89
all 9355
imp 9356 89
imp 1638 9357
imp 9284 9358
imp 9352 9359
= 55 142
imp 9361 89
all 9362
imp 9363 89
imp 483 1598
imp 608 9365
all 9366
imp 9367 89
imp 9364 9368
imp 9369 89
imp 9370 89
imp 9343 9371
imp 9372 89
= 59 9325
imp 9374 89
all 9375
imp 9376 89
imp 1574 9377
imp 1579 9378
imp 9373 9379
all 9380
imp 285 608
imp 483 9382
all 9383
imp 9384 89
imp 1551 9385
imp 9386 89
imp 9387 89
imp 1555 9388
imp 9389 89
imp 1569 1579
imp 1574 9391
imp 9390 9392
all 9393
all 9394
spec 1586 1 2408
spec 1585 5 9396
spec 9395 51 9397
spec 9381 17 9398
spec 9360 1 9399
spec 1609 1 2408
spec 1608 5 9401
mp 1188 9402 2408
mp 9339 9400 9403
= 3618 70
spec 9328 17 2408
subst 7381 70 3618 6369 7378
mp 9405 9406 9407
intro 9408
mp 9330 9404 9409
mp 1614 9410 2408
subst 1167 9325 17 9326 9411
intro 9412
mp 1615 2408 9413
= 70 1342
imp 9415 89
all 9416
imp 9417 89
imp 5093 9418
spec 378 17 9311
spec 9419 5 9420
mp 289 9421 2408
intro 9422
mp 1616 9414 9423
intro 9424
intro 9425
gen 9426
gen 9427
gen 9428
mp 1623 9324 9429
intro 9430
spec 97 5 2408
mp 1594 2408 9432
spec 97 1 2408
mp 97 2408 9434
spec 1589 1 2408
spec 1588 51 9436
mp 398 5112 2408
mp 290 9437 9438
intro 9439
intro 9440
gen 9441
mp 1601 9435 9442
intro 9443
mp 1604 9433 9444
intro 9445
intro 9446
gen 9447
gen 9448
mp 1610 9431 9449
intro 9450
spec 92 5 2408
subst 1171 5 1 2408 9452
intro 9453
gen 9454
gen 9455
mp 1590 9451 9456
intro 9457
imp 1241 89
= 59 3365
imp 9460 89
all 9461
imp 9462 89
= 59 2234
imp 9464 89
all 9465
imp 9466 89
* 142 629
= 59 9468
imp 9469 89
all 9470
imp 9471 89
= 59 3680
imp 9473 89
all 9474
imp 9475 89
imp 9476 398
imp 9472 9477
all 9478
imp 9479 89
imp 9467 9480
imp 9481 89
imp 9482 89
imp 9463 9483
imp 9484 89
imp 9485 89
all 9486
= 59 3356
imp 9488 89
all 9489
imp 9490 89
imp 9491 1261
all 9492
imp 9493 89
imp 398 9494
imp 9495 89
imp 9496 89
imp 9472 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
* 5 142
spec 1531 9503 2408
spec 9502 3621 9504
= 70 2231
imp 9506 89
all 9507
imp 9508 89
= 368 2234
imp 9510 89
all 9511
imp 9512 89
= 368 3365
imp 9514 89
all 9515
imp 9516 89
mp 9482 2408 2408
intro 9518
intro 9519
mp 9484 2408 9520
intro 9521
dne 9522
mp 9479 2408 2408
intro 9524
intro 9525
mp 9481 9523 9526
intro 9527
dne 9528
spec 9478 17 9529
= 1565 1565
spec 9515 479 2408
refl 1565
law 9533
mp 9531 9532 9534
intro 9535
mp 9517 9530 9536
= 1570 1570
spec 9511 142 2408
refl 1570
law 9540
mp 9538 9539 9541
intro 9542
mp 9513 9537 9543
= 368 2411
imp 9545 89
all 9546
imp 9547 89
= 70 2411
imp 9549 89
all 9550
imp 9551 89
= 1344 5
imp 9553 89
all 9554
imp 9555 89
imp 1171 9556
imp 1369 9557
imp 1167 3269
imp 6554 9559
all 9560
spec 1175 17 2408
spec 9561 5 9562
spec 9558 2231 9563
= 368 3680
imp 9565 89
all 9566
imp 9567 89
= 368 9468
imp 9569 89
all 9570
imp 9571 89
= 59 2223
imp 9573 89
all 9574
imp 9575 89
imp 9576 289
imp 9491 9577
= 70 3680
imp 9579 89
all 9580
imp 9581 89
all 9578
imp 9583 89
imp 9582 9584
= 70 9468
imp 9586 89
all 9587
imp 9588 89
imp 9585 89
imp 9590 89
imp 9589 9591
mp 9590 2408 2408
intro 9593
intro 9594
mp 9592 2408 9595
intro 9596
dne 9597
mp 9583 2408 2408
intro 9599
intro 9600
mp 9585 9598 9601
intro 9602
dne 9603
spec 9578 17 9604
mp 9572 9605 2408
mp 9568 9606 2408
mp 372 9564 9607
= 59 7796
imp 9609 89
all 9610
imp 9611 89
* 5148 1
= 9613 1309
imp 9614 89
all 9615
imp 9616 89
imp 1167 9617
* 9196 1
= 9619 2776
imp 9620 89
all 9621
imp 9622 89
imp 1167 9623
all 9624
spec 1540 127 2408
spec 9625 1 9626
spec 9618 142 9627
imp 979 285
imp 871 9629
= 1311 281
imp 9631 89
all 9632
imp 9633 89
all 9630
imp 9635 89
imp 9634 9636
= 1311 629
imp 9638 89
all 9639
imp 9640 89
imp 9637 89
imp 9642 89
imp 9641 9643
mp 9642 2408 2408
intro 9645
intro 9646
mp 9644 2408 9647
intro 9648
dne 9649
mp 9635 2408 2408
intro 9651
intro 9652
mp 9637 9650 9653
intro 9654
dne 9655
spec 9630 1 9656
* 1342 1
= 9658 9468
imp 9659 89
all 9660
imp 9661 89
imp 1491 89
= 142 0
imp 9664 89
imp 9617 1167
imp 9665 9666
= 479 0
imp 9668 89
imp 9623 1167
imp 9669 9670
all 9671
spec 1546 127 2408
spec 9672 1 9673
spec 9667 281 9674
mp 9663 9675 2408
= 1 1342
refl 368
law 9678
subst 9677 368 5 2408 9679
mp 9589 2408 2408
intro 9681
intro 9682
mp 9592 2408 9683
intro 9684
dne 9685
subst 9491 5 368 9680 9686
mp 9662 9676 9687
mp 979 9657 9688
= 9658 3680
imp 9690 89
all 9691
imp 9692 89
spec 9667 479 9674
mp 9663 9694 2408
mp 9582 2408 2408
intro 9696
intro 9697
mp 9585 9598 9698
intro 9699
dne 9700
subst 9576 5 368 9680 9701
mp 9693 9695 9702
mp 285 9689 9703
mp 483 9628 9704
subst 9612 368 5 2408 9705
mp 9552 9608 9706
mp 9548 2408 9707
intro 9708
gen 9709
mp 1170 9544 9710
intro 9711
dne 9712
mp 9509 2408 9713
intro 9714
gen 9715
mp 9487 9505 9716
intro 9717
dne 9718
mp 1579 2408 9719
intro 9720
= 1 1575
= 2485 0
subst 1242 5 0 2408 4532
spec 49 17 2408
subst 9723 0 5 9724 9725
refl 2473
law 9727
subst 9722 2473 0 9726 9728
spec 102 1 2408
subst 1167 0 2473 9729 9730
mp 1579 2408 9731
intro 9732
mp 9459 9721 9733
intro 9734
dne 9735
intro 9736
intro 9737
intro 9738
gen 9739
gen 9740
gen 9741
gen 9742
gen 9743
mp 1587 9458 9744
intro 9745
spec 370 1 2408
= 142 208
imp 9748 89
all 9749
spec 213 127 2408
mp 9663 9751 2408
= 163 17
* 163 208
= 9754 235
* 161 208
* 127 208
= 9756 9757
= 161 127
imp 9758 9759
* 2656 208
= 9761 236
= 2656 5
imp 9762 9763
all 9764
spec 244 163 2408
spec 9765 17 9766
spec 9760 1 9767
* 161 1
= 9769 368
* 161 479
= 9771 1
* 1438 5
* 7432 17
= 9774 1
* 1 479
= 1311 9776
spec 66 142 2408
spec 9777 17 9778
subst 9775 161 1570 9779 2408
* 5 2231
= 1 9774
* 2231 5
* 2411 17
= 9784 1
* 127 9503
* 142 1565
= 9787 1
* 3621 142
* 1570 1
* 17 1344
= 9790 9791
* 163 1
* 127 59
= 9793 9794
all 9795
spec 86 5 2408
spec 9796 127 9797
spec 9792 142 9798
* 163 142
= 9771 9776
refl 9800
law 9802
subst 9801 163 3621 6781 9803
= 1 9771
* 142 70
= 9769 9806
* 1309 1
* 479 59
= 9808 9809
all 9810
spec 86 127 2408
spec 9811 5 9812
spec 9807 142 9813
subst 9805 9800 9786 9814 9803
subst 9788 9800 9789 9804 9815
subst 9788 9789 9781 9799 9816
* 127 1342
* 142 5148
= 9819 1344
spec 9777 5 9778
refl 9818
law 9822
subst 9820 1342 9503 9821 9823
* 2411 1
* 142 1311
= 9825 9826
spec 9811 142 9812
spec 9827 5 9828
subst 9785 9818 9786 9824 9829
subst 9785 9786 9781 9817 9830
= 9774 3618
spec 9777 127 9778
refl 9773
law 9834
subst 9832 1438 2231 9833 9835
subst 9775 9783 9781 9831 9836
subst 9782 9773 9781 9837 9835
subst 9772 9789 9781 9799 9804
subst 9772 9781 9773 9838 9839
subst 9772 9773 1570 9780 9840
subst 9770 142 208 2408 9841
mp 9755 9768 9842
mp 9753 2408 9843
intro 9844
gen 9845
mp 9750 9752 9846
intro 9847
dne 9848
mp 1164 9747 9849
intro 9850
mp 372 2408 9851
intro 9852
gen 9853
mp 1536 2408 9854
intro 9855
dne 9856
intro 9857
intro 9858
gen 9859
gen 9860
gen 9861
mp 1547 9746 9862
intro 9863
* 1438 1
= 9865 161
imp 9866 89
all 9867
imp 9868 89
spec 9867 1 2408
= 9773 1
* 127 70
* 142 163
= 9873 1344
refl 9872
law 9875
subst 9874 70 5 2408 9876
* 1 1575
= 1 9873
= 9873 1
* 127 3618
* 142 3621
= 9882 1
* 1 463
* 5 1438
= 9885 59
spec 6779 17 6780
refl 9884
law 9888
subst 9886 463 1575 9887 9889
* 2485 17
* 9503 1
* 5 1344
= 9892 9893
spec 86 1 2408
spec 85 127 9895
spec 9894 17 9896
* 368 17
* 1342 127
= 9899 2485
spec 6779 1 6780
refl 9898
law 9902
subst 9900 368 2485 9901 9903
= 1 9899
* 142 59
= 9658 9906
spec 9811 1 9812
spec 9907 17 9908
subst 9905 9898 9881 9909 9903
subst 9883 9898 9891 9904 9910
subst 9883 9891 9884 9897 9911
subst 9883 9884 9878 9890 9912
subst 9874 70 3618 6369 9876
subst 9880 9881 9878 9913 9914
subst 9879 9872 9878 9915 9876
* 1575 1
= 9783 1
* 17 2485
= 9786 1
* 3618 127
* 3621 1
* 5 368
= 9922 9923
spec 85 17 9895
spec 9924 127 9925
* 70 127
= 9800 6778
refl 9927
law 9929
subst 9928 70 3618 6369 9930
= 1 9800
all 9907
spec 86 17 2408
spec 9933 1 9934
spec 9795 127 9935
subst 9932 9927 9919 9936 9930
subst 9920 9927 9921 9931 9937
subst 9920 9921 9878 9926 9938
* 17 368
= 9818 368
refl 9940
law 9942
subst 9941 368 2485 9901 9943
* 2231 1
* 127 1344
= 9945 9946
spec 9933 127 9934
spec 9947 1 9948
subst 9918 9940 9919 9944 9949
subst 9918 9919 9878 9939 9950
= 9773 64
refl 1533
law 9953
subst 9952 463 1575 9887 9954
subst 9871 9917 9878 9951 9955
subst 9871 9878 9872 9916 9956
subst 9871 9872 163 9877 9957
mp 1534 9870 9958
intro 9959
mp 9869 2408 9960
intro 9961
gen 9962
mp 1166 2408 9963
intro 9964
dne 9965
intro 9966
gen 9967
gen 9968
gen 9969
mp 1541 9864 9970
intro 9971
= 25 17
imp 9973 89
all 9974
imp 9975 89
= 128 127
imp 9977 89
all 9978
imp 9979 89
imp 483 1261
all 9981
imp 9982 89
imp 398 9983
imp 9984 89
imp 9985 89
imp 608 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9980 9991
= 25 142
imp 9993 89
all 9994
imp 9995 89
imp 9996 1526
all 9997
spec 1529 5 2408
spec 9998 5 9999
spec 9992 1 10000
spec 107 5 2408
mp 9976 10001 10002
gen 10003
gen 10004
mp 1532 9972 10005
intro 10006
= 25 413
imp 10008 89
all 10009
imp 10010 89
imp 10011 1526
all 10012
all 10013
imp 1529 10014
all 10015
= 25 0
imp 10017 89
all 10018
imp 10019 89
imp 10020 1526
all 10021
all 10022
ind 1529
imp 289 1197
all 10025
imp 10026 89
imp 92 10027
imp 10028 89
imp 10029 89
imp 398 10030
imp 10031 89
spec 1524 1 2408
= 70 17
imp 10034 89
all 10035
imp 10036 89
imp 289 289
imp 398 10038
all 10039
imp 10040 89
imp 10037 10041
imp 10042 89
imp 10043 89
imp 1167 10044
imp 10045 89
spec 1195 5 2408
mp 10020 10047 2408
subst 1242 5 0 10048 4532
spec 1205 1 2408
subst 10046 0 5 10049 10050
mp 10032 10033 10051
intro 10052
intro 10053
gen 10054
gen 10055
mp 10023 10024 10056
imp 1221 1153
= 1224 17
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 534 10063
imp 10064 89
imp 604 10065
imp 10066 89
imp 10058 10067
imp 10068 89
imp 10069 89
all 10070
spec 1259 1 2408
spec 1258 5 10072
imp 1517 89
all 10074
imp 10075 89
imp 1395 89
all 10077
= 25 479
imp 10079 89
all 10080
imp 10081 89
imp 10082 1526
= 25 281
imp 10084 89
all 10085
imp 10086 89
imp 10087 1526
all 10088
spec 10089 1 2408
spec 10083 17 10090
= 7 671
imp 10092 89
all 10093
imp 10094 89
spec 382 1 2408
spec 381 127 10096
= 128 671
imp 10098 89
all 10099
imp 10100 89
imp 745 201
imp 1497 10102
spec 7288 17 7289
spec 10103 413 10104
mp 10066 2408 2408
intro 10106
intro 10107
mp 10068 2408 10108
intro 10109
dne 10110
imp 5433 89
= 2 127
imp 10113 89
all 10114
imp 10115 89
spec 7354 17 7355
spec 112 17 2408
mp 10116 10117 10118
subst 206 0 17 2408 7360
mp 1221 2408 10120
intro 10121
mp 10112 10119 10122
mp 604 10111 10123
mp 534 2408 2408
intro 10125
intro 10126
mp 10064 10124 10127
intro 10128
dne 10129
mp 534 10105 10130
mp 10101 10131 2408
mp 10095 10097 10132
mp 478 10091 10133
imp 285 1379
all 10135
imp 10136 89
imp 608 10137
imp 10138 89
imp 10139 89
imp 483 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
spec 10143 1 2408
= 17 127
imp 9664 10147
= 246 479
imp 10149 89
all 10150
imp 10151 89
+ 1311 127
= 10153 142
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 1437 10158
imp 10159 89
imp 10152 10160
imp 10161 89
imp 10148 10162
imp 10163 89
imp 285 398
imp 608 10165
all 10166
imp 10167 89
imp 483 10168
imp 10169 89
imp 10170 89
imp 289 10171
imp 10172 89
imp 10173 10142
imp 10164 10174
= 5 142
imp 9668 10176
= 246 281
imp 10178 89
all 10179
imp 10180 89
+ 2615 17
= 10182 479
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 793 10187
imp 10188 89
imp 10181 10189
imp 10190 89
imp 10177 10191
imp 10192 89
imp 979 398
imp 289 10194
all 10195
imp 10196 89
imp 285 10197
imp 10198 89
imp 10199 89
imp 398 10200
imp 10201 89
imp 979 10165
all 10203
imp 10204 89
imp 483 10205
imp 10206 89
imp 10207 89
imp 285 10208
imp 10209 89
imp 10202 10210
imp 10193 10211
all 10212
= 281 0
imp 10214 1492
= 246 629
imp 10216 89
all 10217
imp 10218 89
+ 2673 17
= 10220 127
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 1022 10225
imp 10226 89
imp 10219 10227
imp 10228 89
imp 10215 10229
imp 10230 89
imp 871 398
imp 289 10232
all 10233
imp 10234 89
imp 979 10235
imp 10236 89
imp 10237 89
imp 398 10238
imp 10239 89
imp 871 1270
all 10241
imp 10242 89
imp 289 10243
imp 10244 89
imp 10245 89
imp 979 10246
imp 10247 89
imp 10240 10248
imp 10231 10249
all 10250
all 10251
spec 1522 127 2408
spec 10252 17 10253
spec 10213 5 10254
spec 10175 1 10255
mp 1509 10256 2408
mp 1395 10257 2408
mp 1517 10146 10258
intro 10259
mp 10145 2408 10260
intro 10261
gen 10262
mp 10078 10134 10263
intro 10264
dne 10265
mp 10076 2408 10266
intro 10267
gen 10268
mp 10071 10073 10269
intro 10270
dne 10271
mp 1526 2408 10272
intro 10273
subst 10046 0 5 9724 10050
mp 10032 10033 10275
intro 10276
mp 1526 2408 10277
intro 10278
mp 9459 10274 10279
intro 10280
dne 10281
intro 10282
gen 10283
gen 10284
intro 10285
gen 10286
mp 10016 10057 10287
mp 1530 10007 10288
intro 10289
imp 483 10165
all 10291
imp 10292 89
imp 483 10293
imp 10294 89
imp 10295 89
imp 608 10296
imp 10297 89
imp 10298 10142
imp 285 1261
all 10300
imp 10301 89
imp 398 10302
imp 10303 89
imp 10304 89
imp 483 10305
imp 10306 89
imp 289 10165
all 10308
imp 10309 89
imp 483 10310
imp 10311 89
imp 10312 89
imp 398 10313
imp 10314 89
imp 10307 10315
all 10316
spec 1281 17 2408
spec 10317 127 10318
spec 10299 1 10319
+ 142 1311
= 1320 10321
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
+ 142 2776
+ 479 2615
= 10329 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10173 10298
imp 10337 10338
+ 479 2852
+ 127 2673
= 10340 10341
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 483 10194
all 10349
imp 10350 89
imp 285 10351
imp 10352 89
imp 10353 89
imp 608 10354
imp 10355 89
imp 10356 10202
imp 10348 10357
all 10358
* 800 5
+ 142 10360
+ 127 2794
= 10361 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 608 10232
all 10370
imp 10371 89
imp 979 10372
imp 10373 89
imp 10374 89
imp 289 10375
imp 10376 89
imp 10377 10240
imp 10369 10378
all 10379
all 10380
spec 1400 127 2408
spec 10381 5 10382
spec 10359 17 10383
spec 10339 1 10384
imp 9664 1222
+ 1311 5
= 10387 142
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 1447 10392
imp 10393 89
imp 10152 10394
imp 10395 89
imp 10386 10396
imp 10397 89
+ 17 2776
= 10399 10330
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10398 10406
imp 1241 2271
= 1244 479
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 494 10413
imp 10414 89
imp 355 10415
imp 10416 89
imp 10408 10417
imp 10418 89
+ 281 368
= 1297 10420
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10419 10427
all 10428
spec 1489 17 2408
spec 10429 127 10430
spec 10407 5 10431
mp 1509 10432 2408
mp 10328 10385 10433
mp 1395 10434 2408
mp 1387 10320 10435
intro 10436
intro 10437
gen 10438
gen 10439
gen 10440
gen 10441
mp 1523 10290 10442
intro 10443
imp 1221 206
= 7313 142
imp 10446 89
imp 1406 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 604 10452
imp 10453 89
imp 10445 10454
imp 10455 89
imp 10456 89
all 10457
= 1207 479
imp 10459 89
imp 534 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 355 10465
imp 10466 89
imp 1424 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
spec 1432 17 2408
spec 10472 5 10473
+ 479 1344
= 1343 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
spec 10480 1 2408
+ 5 70
+ 127 5375
= 10484 10485
spec 1481 0 2408
= 1297 1
+ 163 17
= 10489 1
* 127 0
+ 142 10491
= 1 10492
= 10492 1
add0 127
law 10495
= 10492 143
refl 10485
law 10498
subst 10497 5375 0 7375 10499
subst 10494 4166 127 10496 10500
subst 10493 10485 127 10501 10499
= 5 127
imp 1221 10503
+ 368 17
= 10505 142
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
imp 850 10510
imp 10511 89
imp 604 10512
imp 10513 89
imp 10504 10514
imp 10515 89
imp 1491 1241
= 162 479
imp 10518 89
imp 1447 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 474 10524
imp 10525 89
imp 10517 10526
imp 10527 89
imp 1491 2271
+ 1344 5
= 10530 479
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 1406 10535
imp 10536 89
imp 474 10537
imp 10538 89
imp 10529 10539
imp 10540 89
imp 10541 10446
imp 10528 10542
imp 9664 1241
+ 5148 1
= 10545 281
imp 10546 89
imp 5948 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10152 10552
imp 10553 89
imp 10544 10554
imp 10555 89
imp 9664 2488
= 10387 281
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 1447 10562
imp 10563 89
imp 10152 10564
imp 10565 89
imp 10557 10566
imp 10567 89
imp 10568 1449
imp 10556 10569
all 10570
= 1407 629
imp 10572 89
imp 1406 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 604 10578
imp 10579 89
imp 1402 10580
imp 10581 89
imp 1221 2608
= 1224 629
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 534 10588
imp 10589 89
imp 604 10590
imp 10591 89
imp 10583 10592
imp 10593 89
= 1207 281
imp 10594 10595
imp 10582 10596
all 10597
all 10598
spec 1477 127 2408
spec 10599 17 10600
spec 10571 1 10601
spec 10543 5 10602
mp 10456 10603 2408
mp 10516 10604 2408
subst 10490 127 10485 10502 10605
+ 3618 5
= 1 10489
= 10489 42
refl 1244
law 10610
subst 10609 70 3618 6369 10611
subst 10608 1244 10607 10612 10611
+ 5 3618
spec 2532 3618 2533
= 1297 25
refl 10484
law 10617
subst 10616 70 3618 6369 10618
subst 10488 10614 10607 10615 10619
subst 10488 10607 1244 10613 10620
subst 10488 1244 10485 10606 10621
mp 10486 10487 10622
intro 10623
mp 1483 10483 10624
intro 10625
mp 10482 2408 10626
intro 10627
gen 10628
mp 10458 10474 10629
intro 10630
dne 10631
intro 10632
gen 10633
gen 10634
gen 10635
mp 1490 10444 10636
intro 10637
imp 1491 1221
+ 1438 1
= 10640 479
imp 10641 89
imp 1447 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 474 10647
imp 10648 89
imp 10639 10649
imp 10650 89
imp 10541 1411
imp 10651 10652
imp 474 10653
imp 10568 1452
imp 10556 10655
imp 10152 10656
all 10657
imp 10595 89
imp 534 10659
imp 10660 89
imp 10594 10661
imp 10582 10662
imp 604 10663
all 10664
all 10665
spec 1471 127 2408
spec 10666 17 10667
spec 10658 5 10668
spec 10654 1 10669
mp 604 10670 10123
mp 1418 10671 2408
mp 1235 10672 2408
mp 1208 2408 2408
intro 10674
intro 10675
mp 1210 10673 10676
intro 10677
dne 10678
mp 1208 2408 10679
intro 10680
= 556 1
mp 1223 2408 2408
intro 10683
intro 10684
mp 1234 2408 10685
intro 10686
dne 10687
mp 1221 10688 2408
= 556 13
= 463 1
= 463 3618
subst 10692 17 0 2408 9146
subst 10691 3558 0 3561 10693
refl 1207
law 10695
subst 10690 69 0 10694 10696
subst 10682 2 1 5417 10697
subst 10682 1 127 10689 10698
mp 1208 2408 10699
intro 10700
mp 1542 10681 10701
intro 10702
dne 10703
intro 10704
intro 10705
gen 10706
gen 10707
gen 10708
gen 10709
mp 1478 10638 10710
intro 10711
mp 1415 2408 2408
intro 10713
intro 10714
mp 1417 2408 10715
intro 10716
dne 10717
mp 604 10718 2408
= 556 142
imp 10720 89
imp 1497 10721
imp 10722 89
= 1498 479
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 1497 10728
imp 10729 89
imp 1437 10725
imp 10731 89
+ 7432 1
= 10733 281
imp 10734 89
imp 5948 10735
imp 10736 89
= 127 1
imp 1492 89
imp 10738 10739
+ 1438 5
= 10741 479
imp 10742 89
imp 622 10743
imp 10744 89
= 775 281
imp 10746 89
all 10747
imp 10748 89
+ 7432 17
= 10750 281
imp 10751 89
imp 10749 10752
imp 10753 89
+ 1309 1
= 10755 281
imp 10756 89
imp 5948 10757
imp 10758 89
= 142 5
imp 10760 1455
imp 10761 89
imp 10759 10762
imp 10754 10763
= 672 629
imp 10765 89
all 10766
imp 10767 89
+ 2315 127
= 10769 629
imp 10770 89
imp 10768 10771
imp 10772 89
+ 2776 1
= 10774 629
imp 10775 89
imp 6060 10776
imp 10777 89
= 479 5
imp 10738 89
imp 10779 10780
imp 10781 89
imp 10778 10782
imp 10773 10783
all 10784
= 775 800
imp 10786 89
all 10787
imp 10788 89
+ 2360 17
= 10790 800
imp 10791 89
imp 10789 10792
imp 10793 89
= 7 800
imp 10795 89
all 10796
imp 10797 89
+ 2852 1
= 10799 800
imp 10800 89
imp 10798 10801
imp 10802 89
= 281 5
imp 10804 1455
imp 10805 89
imp 10803 10806
imp 10794 10807
all 10808
all 10809
= 775 833
imp 10811 89
all 10812
imp 10813 89
* 800 127
+ 10815 17
= 10816 833
imp 10817 89
imp 10814 10818
imp 10819 89
= 7 833
imp 10821 89
all 10822
imp 10823 89
+ 10360 1
= 10825 833
imp 10826 89
imp 10824 10827
imp 10828 89
imp 10829 1457
imp 10820 10830
all 10831
all 10832
all 10833
= 1439 1671
imp 10835 89
imp 1437 10836
imp 10837 89
= 1448 1671
imp 10839 89
imp 1447 10840
imp 10841 89
imp 10842 1457
imp 10838 10843
all 10844
all 10845
all 10846
all 10847
spec 1464 479 2408
spec 10848 142 10849
spec 10834 127 10850
spec 10810 5 10851
spec 10785 1 10852
spec 10764 17 10853
mp 10745 10854 2408
mp 10732 10855 2408
mp 1492 2408 2408
intro 10857
intro 10858
mp 10740 10856 10859
intro 10860
dne 10861
subst 10737 5 17 10862 2408
intro 10863
mp 1437 2408 2408
mp 10724 10865 2408
intro 10866
mp 10732 10864 10867
mp 1443 2408 10868
intro 10869
gen 10870
mp 10726 2408 10871
intro 10872
dne 10873
intro 10874
mp 10727 2408 2408
intro 10876
intro 10877
mp 10729 2408 10878
intro 10879
dne 10880
mp 10727 10875 10881
intro 10882
mp 1497 2408 2408
intro 10884
intro 10885
mp 10729 2408 10886
intro 10887
dne 10888
mp 1497 10883 10889
intro 10890
imp 1491 10176
imp 474 10730
imp 10893 89
imp 10892 10894
mp 10893 2408 2408
intro 10896
intro 10897
mp 10895 2408 10898
intro 10899
dne 10900
mp 474 10901 2408
mp 10730 10891 10902
intro 10903
mp 1408 2408 2408
intro 10905
intro 10906
mp 1410 2408 10907
intro 10908
dne 10909
mp 1408 10904 10910
intro 10911
mp 1406 2408 2408
intro 10913
intro 10914
mp 1410 2408 10915
intro 10916
dne 10917
mp 1406 10912 10918
intro 10919
mp 1411 10920 2408
mp 10723 2408 10921
intro 10922
gen 10923
mp 1413 10719 10924
intro 10925
dne 10926
intro 10927
intro 10928
intro 10929
gen 10930
gen 10931
gen 10932
gen 10933
mp 1472 10712 10934
intro 10935
= 479 208
imp 10937 89
all 10938
spec 452 142 2408
= 246 413
imp 10941 89
all 10942
imp 10943 89
= 246 671
imp 10945 89
all 10946
imp 10947 89
= 672 5
imp 10949 89
all 10950
imp 10951 89
imp 10952 359
imp 10948 10953
spec 5450 183 5451
spec 10954 142 10955
imp 112 350
spec 190 0 2408
spec 10957 17 10958
mp 10116 10959 10118
mp 10944 10956 10960
intro 10865
intro 10962
mp 1442 2408 10963
intro 10964
dne 10965
mp 1437 10961 10966
mp 10152 10940 10967
= 142 17
imp 1453 89
imp 10969 10970
imp 10971 89
= 672 6
imp 10973 89
all 10974
imp 10975 89
* 208 142
+ 10977 127
= 10978 281
imp 10979 89
imp 10976 10980
imp 10981 89
+ 3620 5
= 10983 281
imp 10984 89
imp 188 10985
imp 10986 89
= 128 479
imp 10988 89
all 10989
imp 10990 89
= 4577 127
imp 10992 89
all 10993
imp 10994 89
= 8 281
imp 10996 89
all 10997
imp 10998 89
= 479 1
imp 10999 11000
imp 7162 11001
spec 229 142 2408
spec 11002 17 11003
= 775 183
imp 11005 89
all 11006
imp 11007 89
+ 3625 17
= 11009 629
+ 58 142
= 11011 629
imp 11012 478
imp 11010 11013
imp 11008 11014
= 672 413
imp 11016 89
all 11017
imp 11018 89
* 183 5
+ 11020 127
= 11021 800
* 183 1
+ 11023 479
= 11024 800
imp 11025 219
imp 11022 11026
imp 11019 11027
all 11028
= 2564 671
imp 11030 89
all 11031
imp 11032 89
+ 3531 142
= 11034 833
= 697 833
imp 11036 219
imp 11035 11037
imp 11033 11038
all 11039
all 11040
= 679 1671
= 682 1671
imp 11043 219
imp 11042 11044
imp 677 11045
all 11046
all 11047
all 11048
= 679 1831
= 682 1831
imp 11051 219
imp 11050 11052
imp 677 11053
all 11054
all 11055
all 11056
all 11057
spec 691 281 2408
spec 11058 1 11059
spec 11049 5 11060
spec 11041 127 11061
spec 11029 17 11062
spec 11015 142 11063
mp 188 11064 2408
mp 10984 11065 2408
mp 10979 11066 2408
mp 10995 11004 11067
= 2564 183
imp 11069 89
all 11070
imp 11071 89
* 6 479
+ 11073 142
= 11074 629
+ 58 17
= 11076 629
imp 11077 10999
imp 11075 11078
imp 11072 11079
= 2628 413
imp 11081 89
all 11082
imp 11083 89
+ 11020 479
= 11085 800
+ 11023 127
= 11087 800
imp 11088 219
imp 11086 11089
imp 11084 11090
all 11091
+ 1115 1
= 11093 671
imp 11094 89
all 11095
imp 11096 89
+ 3531 281
= 11098 833
imp 11099 11037
imp 11097 11100
all 11101
all 11102
spec 11049 127 11060
spec 11103 5 11104
spec 11092 142 11105
spec 11080 17 11106
mp 10976 11107 2408
mp 10979 11108 2408
mp 10984 11109 2408
mp 10991 11068 11110
mp 10969 2408 11111
+ 10977 5
= 10978 11113
= 4892 42
imp 11115 10969
= 4578 13
imp 11117 10779
all 11118
spec 46 127 2408
spec 11119 5 11120
spec 11116 10977 11121
= 11074 1
= 629 1
= 11009 11076
subst 2488 142 17 11111 2494
refl 10983
law 11127
subst 11125 17 142 11126 11128
= 1 11009
subst 11130 10983 281 2408 11128
subst 11124 10983 11113 11129 11131
subst 11123 281 11113 11132 2408
mp 11114 11122 11133
mp 1453 11112 11134
intro 11135
intro 11136
mp 10984 2408 2408
intro 11138
intro 11139
mp 10986 2408 11140
intro 11141
dne 11142
mp 10984 11137 11143
intro 11144
mp 188 2408 2408
intro 11146
intro 11147
mp 10986 2408 11148
intro 11149
dne 11150
mp 188 11145 11151
intro 11152
+ 2485 17
= 11154 629
imp 11155 89
imp 7285 11156
imp 11157 89
subst 11158 479 208 2408 2408
mp 10987 11153 11159
intro 11160
mp 10979 2408 2408
intro 11162
intro 11163
mp 10981 2408 11164
intro 11165
dne 11166
mp 10979 11161 11167
intro 11168
mp 10976 2408 2408
intro 11170
intro 11171
mp 10981 2408 11172
intro 11173
dne 11174
mp 10976 11169 11175
intro 11176
= 2564 5
imp 11178 89
all 11179
imp 11180 89
+ 9776 142
= 11182 629
imp 11183 89
imp 11181 11184
imp 11185 89
subst 11186 479 208 2408 2408
mp 10982 11177 11187
mp 10972 2408 11188
intro 11189
gen 11190
mp 10939 10968 11191
intro 11192
dne 11193
intro 11194
intro 11195
gen 11196
gen 11197
gen 11198
gen 11199
gen 11200
gen 11201
mp 1465 10936 11202
intro 11203
= 1207 142
imp 11205 89
imp 534 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 359 11214
spec 1219 5 2408
spec 11215 1 11216
mp 359 11217 7364
imp 10458 89
imp 1491 206
imp 1452 89
all 11221
imp 11222 89
imp 474 11223
imp 11224 89
imp 11220 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
spec 11228 5 2408
imp 1411 10651
imp 1452 10556
all 11233
imp 10661 10582
all 11235
all 11236
spec 1422 127 2408
spec 11237 17 11238
spec 11234 5 11239
spec 11232 1 11240
mp 1211 11241 2408
mp 1418 11231 11242
intro 11243
mp 11230 2408 11244
intro 11245
gen 11246
mp 1213 2408 11247
intro 11248
dne 11249
mp 11219 2408 11250
intro 11251
gen 11252
mp 1216 11218 11253
intro 11254
dne 11255
mp 1431 2408 11256
intro 11257
= 0 0
imp 206 11259
+ 5374 1
= 11261 17
imp 11262 89
imp 494 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 359 11268
imp 11269 89
imp 11260 11270
imp 11271 89
spec 1429 0 2408
intro 7360
mp 11260 2408 11274
spec 5435 1 5436
mp 359 11276 2408
refl 1
law 11278
subst 1153 1 0 2408 11279
mp 4091 11277 11280
intro 11281
dne 11282
intro 11283
mp 11269 11275 11284
intro 11285
mp 11272 11273 11286
intro 11287
mp 1431 2408 11288
intro 11289
mp 207 11258 11290
intro 11291
dne 11292
gen 11293
gen 11294
mp 1433 11204 11295
intro 11296
= 246 183
imp 11298 89
all 11299
imp 11300 89
imp 201 359
imp 11301 11302
spec 5450 208 5451
spec 11303 17 11304
spec 10957 1 10958
mp 112 11306 7357
mp 350 11305 11307
mp 1210 2408 10127
intro 11309
dne 11310
mp 534 11308 11311
mp 604 5437 11312
mp 5433 11313 5466
intro 11314
dne 11315
intro 11316
mp 1402 2408 11317
spec 1412 1 2408
mp 1211 11319 2408
intro 11320
intro 11321
mp 1415 11318 11322
intro 11323
intro 11324
gen 11325
gen 11326
gen 11327
gen 11328
mp 1423 11297 11329
intro 11330
+ 127 69
+ 0 70
= 11332 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
spec 1307 1 2408
spec 1306 5 11341
+ 142 69
= 11343 11333
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
+ 142 70
= 11332 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
+ 142 163
+ 479 368
= 11359 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
+ 479 163
+ 17 368
= 11368 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
= 11359 11369
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11376 11383
imp 11367 11384
+ 479 1342
= 11386 1354
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
= 11386 1345
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 1352 11400
imp 11393 11401
all 11402
spec 1340 1 2408
spec 1339 5 11404
spec 11403 17 11405
spec 11385 0 11406
+ 127 70
= 11343 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
= 1297 11360
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11376 11422
spec 1364 1 2408
spec 1363 17 11424
spec 11423 5 11425
= 70 479
imp 11427 89
all 11428
imp 11429 89
+ 479 2776
+ 17 2615
= 11431 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 11376
imp 11430 11440
= 368 281
imp 11442 89
all 11443
imp 11444 89
+ 127 2852
+ 17 2673
= 11446 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 1352
imp 11445 11455
all 11456
spec 1374 1 2408
spec 1373 127 11458
spec 11457 17 11459
spec 11441 5 11460
mp 1384 2408 2408
intro 11462
intro 11463
mp 1386 2408 11464
intro 11465
dne 11466
mp 608 2408 2408
intro 11468
intro 11469
mp 1383 11467 11470
intro 11471
dne 11472
mp 608 11461 11473
mp 1319 11474 2408
mp 11415 11426 11475
mp 11358 11407 11476
spec 1377 1 2408
spec 1376 17 11478
mp 289 2408 2408
intro 11480
intro 11481
mp 1386 2408 11482
intro 11483
dne 11484
mp 289 11479 11485
mp 11350 11477 11486
mp 11340 11342 11487
mp 398 2408 11488
mp 608 2408 11473
imp 285 289
imp 483 11491
all 11492
imp 11493 89
imp 11430 11494
imp 11495 89
imp 11496 89
imp 5093 11497
mp 11496 2408 2408
intro 11499
intro 11500
mp 11498 2408 11501
intro 11502
dne 11503
mp 11493 2408 2408
intro 11505
intro 11506
mp 11495 11504 11507
intro 11508
dne 11509
spec 11492 1 11510
+ 479 69
= 11512 11333
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
spec 1306 127 11341
= 11512 11351
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
+ 281 163
= 11528 11360
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
= 11528 11369
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11376 11542
imp 11535 11543
+ 629 1342
= 11545 1354
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
= 11545 1345
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 1352 11559
imp 11552 11560
all 11561
spec 1339 127 11404
spec 11562 17 11563
spec 11544 0 11564
+ 479 70
= 11343 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
spec 11423 127 11425
= 70 281
imp 11575 89
all 11576
imp 11577 89
= 10340 11447
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 11376
imp 11578 11586
= 368 629
imp 11588 89
all 11589
imp 11590 89
+ 127 10360
+ 17 2794
= 11592 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 1352
imp 11591 11601
all 11602
spec 1373 142 11458
spec 11603 17 11604
spec 11587 127 11605
mp 483 11606 2408
+ 142 2615
= 11431 11608
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
+ 281 2852
= 11616 11447
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
+ 17 2852
+ 281 2673
= 11624 11625
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11623 11632
+ 17 10360
= 11634 10362
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11600 11641
all 11642
spec 1364 142 2408
spec 11643 127 11644
spec 11633 17 11645
mp 11615 11646 2408
mp 10337 11607 11647
mp 11573 11574 11648
mp 11527 11565 11649
mp 289 11479 2408
mp 11350 11650 11651
mp 11519 11520 11652
mp 608 11511 11653
mp 483 11654 2408
intro 11655
intro 11656
gen 11657
mp 1389 11490 11658
intro 11659
mp 1392 11489 11660
intro 11661
intro 11662
intro 11663
gen 11664
gen 11665
gen 11666
gen 11667
mp 1401 11331 11668
intro 11669
+ 0 1344
= 1343 11671
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
+ 17 10491
= 11679 1298
imp 11680 89
all 11681
imp 11682 89
spec 11676 0 2408
+ 5 5375
= 11685 11333
spec 11681 1 2408
= 11679 1
+ 0 163
= 1 11689
= 11689 1
+ 0 3618
spec 3 3618 2408
= 11689 2
refl 11333
law 11695
subst 11694 70 3618 6369 11696
subst 11691 11692 3618 11693 11697
subst 11690 11333 3618 11698 11696
subst 7367 3618 11333 11699 6369
subst 1454 70 11333 11700 7382
= 11679 25
refl 11685
law 11703
subst 11702 5375 0 7375 11704
subst 11688 2538 5 2544 11705
subst 11688 5 11333 11701 11706
mp 11686 11687 11707
intro 11708
mp 11683 11684 11709
intro 11710
mp 11678 2408 11711
intro 11712
gen 11713
mp 1166 2408 11714
intro 11715
dne 11716
intro 11717
gen 11718
gen 11719
mp 1378 11670 11720
intro 11721
+ 127 2615
= 10329 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
+ 142 2673
= 10340 11731
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
+ 281 10360
+ 479 2794
= 11739 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
* 629 463
+ 479 11748
= 11749 11731
imp 11750 89
all 11751
imp 11752 89
spec 11745 69 2408
* 281 69
+ 142 11755
* 281 70
+ 127 11757
= 11756 11758
spec 11751 70 2408
= 11749 1
* 9196 5
+ 142 11762
* 629 127
* 11764 17
+ 479 11765
= 11766 1
+ 479 9196
= 11768 1
= 10329 1
+ 127 9619
* 11764 5
+ 142 11772
= 11773 1
* 17 281
* 1 11775
+ 11776 127
* 629 163
+ 142 11778
= 1 11779
= 11779 1
+ 127 11776
spec 4893 11776 4894
= 11779 143
= 11778 1
* 281 3618
* 629 3621
= 11787 1
* 1 9196
* 5 11764
= 11790 59
spec 7801 17 7802
refl 11789
law 11793
subst 11791 9196 11775 11792 11794
* 1 281
* 11796 17
* 5 629
* 11798 1
* 5 2673
= 11799 11800
spec 85 281 9895
spec 11801 17 11802
* 2615 17
* 2852 127
= 11805 2485
spec 7801 1 7802
refl 11804
law 11808
subst 11806 2615 11796 11807 11809
= 1 11805
* 2852 1
* 629 59
= 11812 11813
* 10360 1
* 800 59
= 11815 11816
all 11817
spec 86 281 2408
spec 11818 1 11819
spec 11814 17 11820
subst 11811 11804 11786 11821 11809
subst 11788 11804 11797 11810 11822
subst 11788 11797 11789 11803 11823
subst 11788 11789 11776 11795 11824
= 11778 2673
refl 11757
law 11827
subst 11826 70 3618 6369 11828
subst 11785 11786 11776 11825 11829
refl 11758
law 11831
subst 11784 11757 11776 11830 11832
subst 11781 11782 11777 11783 11833
subst 11780 11758 11777 11834 11832
= 11773 143
= 11772 1
* 11775 1
* 3402 5
= 11839 1
* 17 11796
* 127 11798
= 11842 1
* 3618 281
spec 9924 281 9925
* 70 281
* 163 629
= 11847 7800
refl 11846
law 11849
subst 11848 70 3618 6369 11850
= 1 11847
spec 9795 281 9935
subst 11852 11846 11841 11853 11850
subst 11843 11846 11844 11851 11854
subst 11843 11844 11776 11845 11855
* 17 2615
* 127 2852
= 11858 368
refl 11857
law 11860
subst 11859 2615 11796 11807 11861
* 3402 1
* 127 2673
= 11863 11864
spec 9933 281 9934
spec 11865 1 11866
subst 11840 11857 11841 11862 11867
subst 11840 11841 11776 11856 11868
= 11772 64
refl 9619
law 11871
subst 11870 9196 11775 11792 11872
subst 11837 11838 11776 11869 11873
refl 11771
law 11875
subst 11836 9619 11776 11874 11876
subst 11774 11782 11777 11783 11877
subst 11774 11777 11758 11835 11878
+ 142 64
= 10329 11880
= 1 11764
refl 9196
law 11883
subst 11882 9196 479 2408 11884
refl 1312
law 11886
subst 11881 479 9196 11885 11887
subst 11770 11771 11758 11879 11888
subst 11769 1312 11758 11889 2408
+ 479 3618
= 11766 11891
refl 11763
law 11893
subst 11892 9196 479 2408 11894
subst 11767 1310 11758 11890 11895
* 5 11775
+ 11897 142
= 1 11766
+ 142 11897
spec 4579 11897 4580
= 11766 4577
= 11765 1
* 11775 5
* 3402 17
= 11905 1
* 5 281
* 17 11907
* 17 629
* 127 11909
= 11910 1
* 2473 281
= 9917 9940
spec 9796 17 9797
spec 11913 281 11914
* 69 281
* 463 629
= 11917 7800
refl 11916
law 11919
subst 11918 69 2473 9172 11920
= 1 11917
= 1533 9872
spec 9933 5 9934
spec 11923 281 11924
subst 11922 11916 11908 11925 11920
subst 11911 11916 11912 11921 11926
subst 11911 11912 11897 11915 11927
* 17 2776
* 629 17
* 127 11930
= 11931 368
spec 7801 5 7802
refl 11929
law 11934
subst 11932 2776 11907 11933 11935
spec 11865 5 11866
subst 11906 11929 11908 11936 11937
subst 11906 11908 11897 11928 11938
= 11765 3618
refl 11762
law 11941
subst 11940 9196 11775 11792 11942
subst 11903 11904 11897 11939 11943
subst 11902 11762 11897 11944 11894
subst 11767 11900 11898 11901 11945
subst 11899 11763 11898 11946 11894
= 11749 4577
= 11748 1
* 281 2473
* 629 1575
= 11951 1
* 5 9196
* 17 11764
= 11954 70
refl 11953
law 11956
subst 11955 9196 11775 11792 11957
* 11907 17
* 11909 1
* 17 2673
= 11960 11961
spec 9796 281 9797
spec 11962 17 11963
* 2776 17
* 11930 127
= 11966 2485
refl 11965
law 11968
subst 11967 2776 11907 11933 11969
= 1 11966
* 11930 1
* 629 70
= 11972 11973
spec 11818 5 11819
spec 11974 17 11975
subst 11971 11965 11950 11976 11969
subst 11952 11965 11959 11970 11977
subst 11952 11959 11953 11964 11978
subst 11952 11953 11897 11958 11979
= 11748 2673
refl 11755
law 11982
subst 11981 69 2473 9172 11983
subst 11949 11950 11897 11980 11984
refl 11756
law 11986
subst 11948 11755 11897 11985 11987
subst 11761 11900 11898 11901 11988
subst 11761 11898 11763 11947 11989
subst 11761 11763 11758 11896 11990
mp 11759 11760 11991
intro 11992
mp 11753 11754 11993
intro 11994
mp 11747 2408 11995
intro 11996
gen 11997
mp 1315 2408 11998
intro 11999
dne 12000
mp 11738 2408 12001
intro 12002
gen 12003
mp 1318 2408 12004
intro 12005
dne 12006
mp 11730 2408 12007
intro 12008
gen 12009
mp 1368 2408 12010
intro 12011
dne 12012
intro 12013
intro 12014
gen 12015
gen 12016
gen 12017
gen 12018
mp 1375 11722 12019
intro 12020
spec 10335 1 2408
= 1345 1343
spec 10323 5 2408
+ 142 5148
= 1 12025
refl 1343
law 12027
subst 12026 1343 1345 2408 12028
mp 12023 12024 12029
intro 12030
mp 10325 12022 12031
intro 12032
mp 10337 2408 12033
intro 12034
gen 12035
mp 1348 2408 12036
intro 12037
dne 12038
mp 10328 2408 12039
intro 12040
gen 12041
mp 1351 2408 12042
intro 12043
dne 12044
intro 12045
gen 12046
gen 12047
gen 12048
mp 1365 12021 12049
intro 12050
= 11431 11723
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
= 11616 11731
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
+ 629 10360
= 12066 11740
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
* 833 5
+ 800 12074
+ 281 8626
= 12075 12076
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
* 800 148
+ 629 12084
= 12085 11740
imp 12086 89
all 12087
imp 12088 89
spec 12081 150 2408
* 629 150
+ 281 12091
* 629 25
+ 142 12093
= 12092 12094
spec 12087 25 2408
= 12085 1
+ 281 11764
+ 12098 2852
* 800 142
+ 629 12100
* 800 17
+ 12101 12102
= 12103 1
+ 479 11930
+ 12105 2852
+ 281 10815
+ 12107 12102
= 12108 1
+ 10340 11930
+ 281 12102
+ 12111 10815
= 12112 1
+ 11731 11930
+ 479 10360
+ 12115 10815
= 12116 1
+ 11909 142
+ 7800 12118
* 800 150
+ 479 12120
= 1 12121
= 12121 1
+ 7800 11909
+ 142 12124
* 5 800
* 127 800
+ 12126 12127
+ 479 12128
= 12129 1
+ 142 11909
+ 7800 12131
+ 479 12127
+ 12126 12133
+ 12126 1
= 12134 12135
spec 4579 11909 4580
refl 12132
law 12138
subst 12136 12131 12118 12137 12139
+ 479 12135
+ 12126 4577
= 12141 12142
spec 4592 7800 4593
spec 12143 11909 12144
subst 12130 12132 12119 12140 12145
= 12121 4577
= 12120 1
* 629 42
* 800 2483
= 12150 1
+ 2673 11930
+ 10360 10815
= 12153 1
+ 7800 11930
+ 12126 10815
= 12156 12135
* 1 800
= 2794 12158
spec 66 629 2408
spec 12159 17 12160
refl 12155
law 12162
subst 12157 11930 11909 12161 12163
+ 1 10815
= 12153 12165
spec 12159 1 12160
refl 12152
law 12168
subst 12166 2673 7800 12167 12169
subst 12154 12155 12124 12164 12170
* 800 8
+ 10360 2794
= 12172 12173
* 833 8
+ 12074 8626
= 12175 12176
all 12177
spec 74 629 2408
spec 12178 1 12179
spec 12174 17 12180
subst 12151 12152 12124 12171 12181
= 12120 2794
spec 2504 1 2505
refl 12093
law 12185
subst 12183 25 42 12184 12186
subst 12148 12149 12124 12182 12187
refl 12094
law 12189
subst 12147 12093 12124 12188 12190
subst 12123 12125 12119 12146 12191
subst 12122 12094 12119 12192 12190
+ 7800 142
+ 12194 11909
+ 12126 479
+ 12196 12127
= 12197 1
+ 12196 1
= 12199 12142
* 17 833
+ 12201 5
+ 12202 1
+ 12201 8
= 12203 12204
all 12205
spec 23 7800 2408
spec 12206 142 12207
spec 12200 11909 12208
subst 12198 12132 12119 12140 12209
+ 12194 11930
+ 12196 10815
= 12212 12199
refl 12211
law 12214
subst 12213 11930 11909 12161 12215
= 12116 12165
= 12115 1
+ 142 7800
spec 4579 7800 4580
= 12115 4577
refl 11731
law 12222
subst 12221 2673 7800 12167 12223
subst 12218 12219 12194 12220 12224
refl 12114
law 12226
subst 12217 11731 12194 12225 12227
subst 12117 12211 12195 12216 12228
subst 12117 12195 12119 12210 12229
subst 12117 12119 12094 12193 12230
= 12112 12165
refl 12110
law 12233
subst 12232 10340 11731 2408 12234
subst 12113 12114 12094 12231 12235
+ 11909 479
+ 11798 12237
= 1 12112
+ 11798 479
+ 12240 11909
* 17 800
+ 12242 281
+ 12243 12127
= 12244 1
+ 479 11909
+ 11798 12246
+ 281 12127
+ 12242 12248
+ 12242 1
= 12249 12250
+ 1 281
= 4589 12252
spec 15 479 2408
spec 12253 11909 12254
refl 12247
law 12256
subst 12251 12246 12237 12255 12257
+ 12243 1
+ 12242 4589
= 12259 12260
* 127 833
+ 12262 5
+ 12263 1
+ 12262 8
= 12264 12265
all 12266
spec 23 11798 2408
spec 12267 479 12268
spec 12261 11909 12269
subst 12245 12247 12238 12258 12270
+ 12240 11930
+ 12243 10815
= 12273 12259
refl 12272
law 12275
subst 12274 11930 11909 12161 12276
= 12111 1
+ 479 11798
spec 12253 11798 12254
= 12111 4589
spec 12159 5 12160
refl 10340
law 12283
subst 12281 2852 11798 12282 12284
subst 12278 12279 12240 12280 12285
subst 12232 10340 12240 12286 12234
subst 12113 12272 12241 12277 12287
subst 12113 12241 12238 12271 12288
subst 12239 12110 12238 12289 12234
+ 12237 11798
+ 12127 281
+ 12292 12242
= 12293 1
+ 11909 12240
+ 12127 12250
+ 12127 1
+ 12242 12297
= 12296 12298
* 142 833
+ 12300 8
+ 12300 1
+ 5 12302
= 12301 12303
all 12304
spec 34 11909 2408
spec 12305 11798 12306
spec 12299 479 12307
+ 11909 12279
+ 281 12242
+ 12127 12310
= 12311 12297
refl 12309
law 12313
subst 12312 12279 12240 12280 12314
+ 12292 1
+ 12127 4589
= 12316 12317
+ 12300 5
+ 12319 1
= 12320 12301
all 12321
spec 23 11909 2408
spec 12322 479 12323
spec 12318 11798 12324
subst 12294 12309 12295 12315 12325
subst 12294 12295 12238 12308 12326
+ 12237 2852
+ 12292 12102
= 12329 12316
refl 12328
law 12331
subst 12330 2852 11798 12282 12332
+ 1 12102
= 12108 12334
= 12107 1
= 12107 4589
refl 12105
law 12338
subst 12337 11930 11909 12161 12339
subst 12336 12246 12237 12255 12340
refl 12106
law 12342
subst 12335 12105 12237 12341 12343
subst 12109 12328 12291 12333 12344
subst 12109 12291 12238 12327 12345
subst 12109 12238 12110 12290 12346
subst 12109 12110 12094 12236 12347
= 12103 12334
refl 12099
law 12350
subst 12349 12098 12105 2408 12351
subst 12104 12106 12094 12348 12352
+ 3402 281
+ 11798 12354
= 1 12103
+ 12354 11798
* 142 800
+ 12358 629
+ 12359 12242
= 12360 1
+ 11798 281
+ 3402 12362
+ 12358 12250
+ 12358 1
+ 12242 12365
= 12364 12366
+ 3394 8
+ 3394 1
+ 5 12369
= 12368 12370
all 12371
spec 34 3402 2408
spec 12372 11798 12373
spec 12367 281 12374
+ 281 11798
+ 3402 12376
+ 629 12242
+ 12358 12378
= 12379 12365
+ 629 1
+ 1 629
= 12381 12382
spec 15 281 2408
spec 12383 11798 12384
refl 12377
law 12386
subst 12380 12376 12362 12385 12387
+ 12359 1
+ 12358 12381
= 12389 12390
+ 3394 5
+ 12392 1
= 12393 12368
all 12394
spec 23 3402 2408
spec 12395 281 12396
spec 12391 11798 12397
subst 12361 12377 12363 12388 12398
subst 12361 12363 12355 12375 12399
+ 12354 2852
+ 12359 12102
= 12402 12389
refl 12401
law 12404
subst 12403 2852 11798 12282 12405
= 12101 1
+ 281 3402
spec 12383 3402 12384
= 12101 12381
spec 12159 127 12160
refl 12098
law 12412
subst 12410 11764 3402 12411 12413
subst 12407 12408 12354 12409 12414
subst 12349 12098 12354 12415 12351
subst 12104 12401 12357 12406 12416
subst 12104 12357 12355 12400 12417
subst 12356 12099 12355 12418 12351
+ 11798 3402
+ 281 12420
+ 12242 12358
+ 629 12422
= 12423 1
+ 11798 12408
+ 629 12358
+ 12242 12426
= 12427 12250
refl 12425
law 12429
subst 12428 12408 12354 12409 12430
+ 629 12250
+ 12242 12381
= 12432 12433
+ 800 8
+ 800 1
+ 5 12436
= 12435 12437
all 12438
spec 34 281 2408
spec 12439 11798 12440
spec 12434 3402 12441
subst 12424 12425 12355 12431 12442
= 12085 12381
= 12084 1
* 629 2483
* 800 4565
= 12447 1
+ 2852 11764
+ 12102 12100
= 12450 1
+ 11798 11764
+ 12242 12100
= 12453 12250
refl 12452
law 12455
subst 12454 11764 3402 12411 12456
+ 1 12100
= 12450 12458
refl 12449
law 12460
subst 12459 2852 11798 12282 12461
subst 12451 12452 12420 12457 12462
* 800 25
+ 12102 2794
= 12464 12465
spec 12178 5 12179
spec 12466 127 12467
subst 12448 12449 12420 12463 12468
= 12084 2794
spec 4893 5 4894
refl 12091
law 12472
subst 12470 150 2483 12471 12473
subst 12445 12446 12420 12469 12474
refl 12092
law 12476
subst 12444 12091 12420 12475 12477
subst 12097 12421 12355 12443 12478
subst 12097 12355 12099 12419 12479
subst 12097 12099 12094 12353 12480
mp 12095 12096 12481
intro 12482
mp 12089 12090 12483
intro 12484
mp 12083 2408 12485
intro 12486
gen 12487
mp 11734 2408 12488
intro 12489
dne 12490
mp 12073 2408 12491
intro 12492
gen 12493
mp 11737 2408 12494
intro 12495
dne 12496
mp 12065 2408 12497
intro 12498
gen 12499
mp 1315 2408 12500
intro 12501
dne 12502
mp 12058 2408 12503
intro 12504
gen 12505
mp 1318 2408 12506
intro 12507
dne 12508
intro 12509
intro 12510
gen 12511
gen 12512
gen 12513
gen 12514
mp 1341 12051 12515
intro 12516
+ 127 161
= 1344 12518
imp 12519 89
all 12520
imp 12521 89
= 1344 161
imp 12523 89
all 12524
imp 12525 89
= 1311 4648
imp 12527 89
all 12528
imp 12529 89
imp 12530 2592
imp 3269 12531
= 2615 18
imp 12533 89
all 12534
imp 12535 89
imp 12536 6055
imp 7194 12537
all 12538
spec 1295 127 2408
spec 12539 17 12540
spec 12532 163 12541
= 163 163
spec 12524 5 2408
refl 163
law 12545
mp 12543 12544 12546
intro 12547
mp 12526 12542 12548
= 368 1297
spec 12520 1 2408
= 1342 1
= 1 12518
refl 1297
law 12554
subst 12553 1297 1298 2408 12555
+ 0 1342
= 1 12557
= 12557 1
+ 0 2485
spec 3 2485 2408
= 12557 2
refl 1298
law 12563
subst 12562 368 2485 9901 12564
subst 12559 12560 2485 12561 12565
subst 12558 1298 2485 12566 12564
subst 12552 2485 1298 12567 9901
subst 12552 1298 1297 12556 12568
mp 12550 12551 12569
intro 12570
mp 12522 12549 12571
mp 1369 2408 12572
intro 12573
gen 12574
mp 1301 2408 12575
intro 12576
dne 12577
mp 372 2408 12578
intro 12579
gen 12580
mp 1304 2408 12581
intro 12582
dne 12583
intro 12584
gen 12585
gen 12586
mp 1308 12517 12587
intro 12588
= 368 2984
imp 12590 89
all 12591
imp 12592 89
= 1344 18
imp 12594 89
all 12595
imp 12596 89
imp 12597 9556
imp 9162 12598
= 1311 18
imp 12600 89
all 12601
imp 12602 89
imp 12603 3269
imp 6554 12604
all 12605
spec 1290 17 2408
spec 12606 1 12607
spec 12599 5 12608
mp 1171 12609 2408
subst 9556 8 13 5758 2408
mp 12593 12610 12611
intro 12612
intro 12613
gen 12614
gen 12615
gen 12616
mp 1296 12589 12617
intro 12618
= 1311 127
imp 12620 89
all 12621
imp 12622 89
+ 1721 1
= 12624 142
imp 12625 89
all 12626
imp 12627 89
spec 102 142 2408
subst 7194 0 17 5466 12629
intro 12630
= 128 0
imp 12632 89
all 12633
imp 12634 89
spec 1195 17 2408
+ 2916 1
+ 0 142
= 12637 12638
imp 12639 89
all 12640
imp 12641 89
+ 0 5
= 4649 12643
imp 12644 89
all 12645
imp 12646 89
= 143 0
imp 12648 89
all 12649
imp 12650 89
imp 12647 12651
+ 586 1
= 12653 18
imp 12654 89
all 12655
imp 12656 89
imp 12657 7335
all 12658
spec 181 17 2408
spec 12659 0 12660
spec 12652 127 12661
= 12624 12638
imp 12663 89
all 12664
imp 12665 89
= 12637 1721
imp 12667 89
all 12668
imp 12669 89
+ 2946 1
= 12671 7435
imp 12672 89
all 12673
imp 12674 89
+ 7435 1
= 12676 5
imp 12677 89
all 12678
imp 12679 89
= 12671 5
imp 12681 89
all 12682
imp 12683 89
imp 12680 12684
imp 12675 12685
+ 0 127
+ 479 281
+ 12688 1
= 12689 17
imp 12690 89
all 12691
imp 12692 89
= 12689 5
imp 12694 89
all 12695
imp 12696 89
imp 123 12697
imp 12693 12698
all 12699
+ 17 127
spec 140 12701 2408
spec 12700 2134 12702
spec 12686 12687 12703
= 12701 2134
= 2916 1
imp 12706 12684
spec 125 12701 2408
spec 12707 2134 12708
= 1 1721
spec 4893 17 4894
refl 2134
law 12712
subst 12710 2134 12701 12711 12713
mp 12705 12709 12714
mp 12670 12704 12715
= 143 12638
imp 12717 89
all 12718
imp 12719 89
= 12676 479
imp 12721 89
all 12722
imp 12723 89
imp 7339 12680
imp 12724 12725
+ 8257 1
= 12727 17
imp 12728 89
all 12729
imp 12730 89
= 12727 5
imp 12732 89
all 12733
imp 12734 89
imp 123 12735
imp 12731 12736
all 12737
spec 140 2134 2408
spec 12738 127 12739
spec 12726 12687 12740
mp 12628 12741 2408
= 127 12687
= 142 1
imp 12744 7339
spec 125 127 2408
spec 12745 12687 12746
= 1 12638
spec 3 127 2408
refl 12687
law 12750
subst 12748 12687 127 12749 12751
mp 12743 12747 12752
mp 12720 12742 12753
mp 12666 12716 12754
mp 12642 12662 12755
mp 12635 12636 12756
mp 1221 12631 12757
intro 12758
= 10755 142
imp 12760 89
all 12761
imp 12762 89
= 12624 1309
imp 12764 89
all 12765
imp 12766 89
= 12676 9196
imp 12768 89
all 12769
imp 12770 89
+ 9196 1
= 12772 5
imp 12773 89
all 12774
imp 12775 89
imp 12776 12680
imp 12771 12777
spec 12738 1344 12739
spec 12778 127 12779
= 2134 1344
= 1721 1
imp 12782 12680
spec 125 2134 2408
spec 12783 1344 12784
= 1 1309
refl 1344
law 12787
subst 12786 1344 2134 2408 12788
mp 12781 12785 12789
mp 12767 12780 12790
= 10545 142
imp 12792 89
all 12793
imp 12794 89
= 10755 5148
imp 12796 89
all 12797
imp 12798 89
* 281 127
= 12772 12800
imp 12801 89
all 12802
imp 12803 89
+ 12800 1
= 12805 5
imp 12806 89
all 12807
imp 12808 89
imp 12809 12776
imp 12804 12810
+ 11764 1
= 12812 17
imp 12813 89
all 12814
imp 12815 89
= 12812 5
imp 12817 89
all 12818
imp 12819 89
imp 123 12820
imp 12816 12821
all 12822
spec 140 1344 2408
spec 12823 1342 12824
spec 12811 127 12825
= 4577 479
imp 12827 89
all 12828
imp 12829 89
= 4589 281
imp 12831 89
all 12832
imp 12833 89
= 12772 2776
imp 12835 89
all 12836
imp 12837 89
imp 123 12838
imp 12834 12839
= 12381 629
imp 12841 89
all 12842
imp 12843 89
+ 11930 1
= 12845 2852
imp 12846 89
all 12847
imp 12848 89
imp 123 12849
imp 12844 12850
all 12851
= 12436 127
imp 12853 89
all 12854
imp 12855 89
+ 12102 1
= 12857 163
imp 12858 89
all 12859
imp 12860 89
imp 123 12861
imp 12856 12862
all 12863
all 12864
spec 172 142 2408
spec 12865 142 12866
spec 12852 1 12867
spec 12840 5 12868
spec 107 142 2408
mp 12830 12869 12870
imp 402 394
spec 221 5 2408
spec 12872 1 12873
mp 215 12874 2408
mp 219 12871 12875
mp 12799 12826 12876
= 1342 127
= 5148 1
imp 12879 12809
spec 125 1342 2408
spec 12880 127 12881
mp 12878 12882 2408
mp 12795 12877 12883
mp 12763 12791 12884
mp 12628 12759 12885
mp 12623 2408 12886
intro 12887
= 2615 142
imp 12889 89
all 12890
imp 12891 89
spec 12890 1 2408
= 10321 1721
+ 1 2776
= 12895 4892
= 2776 142
imp 12896 12897
+ 1 11930
= 12899 13
= 11930 5
imp 12900 12901
all 12902
spec 46 1311 2408
spec 12903 127 12904
spec 12898 142 12905
= 11431 1
+ 12800 2776
= 12908 1
* 281 150
= 12910 1
= 12910 2615
refl 5161
law 12913
subst 12912 25 5 2408 12914
subst 12911 1309 1721 2408 12915
= 1 12910
* 281 128
+ 12800 2615
= 12918 12919
* 629 8
+ 2852 2673
= 12921 12922
all 12923
spec 74 479 2408
spec 12924 17 12925
spec 12920 1 12926
subst 12917 5161 5162 12927 12914
subst 12909 5161 1721 12916 12928
= 11431 12895
= 1 12800
refl 5148
law 12932
subst 12931 5148 142 2408 12933
refl 10321
law 12935
subst 12930 142 5148 12934 12936
subst 12907 5162 1721 12929 12937
mp 12894 12906 12938
mp 12620 12893 12939
intro 12940
mp 12892 2408 12941
intro 12942
gen 12943
mp 122 2408 12944
intro 12945
dne 12946
mp 12623 2408 12947
intro 12948
mp 215 12888 12949
intro 12950
dne 12951
mp 12623 2408 12952
intro 12953
gen 12954
mp 5133 2408 12955
intro 12956
dne 12957
mp 9162 2408 12958
intro 12959
gen 12960
mp 371 2408 12961
intro 12962
dne 12963
intro 12964
intro 12965
gen 12966
gen 12967
gen 12968
mp 1291 12619 12969
intro 12970
mp 1266 2408 2408
intro 12972
intro 12973
mp 1268 2408 12974
intro 12975
dne 12976
mp 398 2408 2408
intro 12978
intro 12979
mp 1265 12977 12980
intro 12981
dne 12982
mp 398 2408 12983
mp 1268 2408 11482
intro 12985
dne 12986
mp 289 2408 12987
imp 608 289
imp 483 12989
all 12990
imp 12991 89
imp 9216 12992
imp 12993 89
imp 12994 89
imp 5093 12995
mp 12994 2408 2408
intro 12997
intro 12998
mp 12996 2408 12999
intro 13000
dne 13001
mp 12991 2408 2408
intro 13003
intro 13004
mp 12993 13002 13005
intro 13006
dne 13007
spec 12990 1 13008
mp 608 13009 2408
mp 289 13010 2408
intro 13011
intro 13012
gen 13013
mp 1272 12988 13014
intro 13015
mp 1275 12984 13016
intro 13017
intro 13018
gen 13019
gen 13020
gen 13021
mp 1282 12971 13022
intro 13023
imp 1235 89
all 13025
imp 13026 89
imp 10541 89
all 13028
imp 13029 89
spec 13028 1 2408
imp 1411 10541
imp 1452 10568
all 13033
imp 10661 10594
all 13035
all 13036
spec 1239 127 2408
spec 13037 17 13038
spec 13034 5 13039
spec 13032 1 13040
mp 1211 13041 2408
mp 1235 13031 13042
intro 13043
mp 13030 2408 13044
intro 13045
gen 13046
mp 1213 2408 13047
intro 13048
dne 13049
mp 13027 2408 13050
intro 13051
gen 13052
mp 1216 11218 13053
intro 13054
dne 13055
mp 1258 2408 13056
intro 13057
= 5 5
imp 206 13059
+ 59 17
= 13061 17
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
imp 201 13066
imp 13067 89
imp 359 13068
imp 13069 89
imp 13060 13070
imp 13071 89
spec 1256 5 2408
intro 4532
mp 13060 2408 13074
mp 13069 13075 11284
intro 13076
mp 13072 13073 13077
intro 13078
mp 1258 2408 13079
intro 13080
mp 207 13058 13081
intro 13082
dne 13083
gen 13084
gen 13085
mp 1260 13024 13086
intro 13087
mp 1223 2408 11317
mp 534 2408 11311
spec 1226 5 2408
mp 1210 2408 10676
intro 13092
dne 13093
mp 1208 13091 13094
intro 13095
mp 1228 13090 13096
intro 13097
intro 13098
mp 1232 13089 13099
intro 13100
intro 13101
gen 13102
gen 13103
gen 13104
gen 13105
mp 1240 13088 13106
intro 13107
spec 452 1 2408
mp 359 13109 2408
imp 10452 89
all 13111
imp 13112 89
imp 10465 89
all 13114
imp 13115 89
subst 1242 5 208 2408 4532
= 7 183
imp 13118 89
all 13119
imp 13120 89
+ 11023 5
= 13122 142
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 13121 13127
imp 13128 89
imp 13129 89
all 13130
spec 430 1 2408
spec 429 17 13132
+ 3531 1
= 13134 479
imp 13135 89
imp 10095 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
= 7 673
imp 13145 89
all 13146
imp 13147 89
+ 678 1
= 13149 281
imp 13150 89
imp 13148 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
spec 13157 1 2408
imp 696 13124
imp 13161 89
spec 13139 5 2408
mp 696 2408 2408
mp 13123 13164 2408
intro 13165
mp 13162 13163 13166
intro 13167
mp 13141 13160 13168
intro 13169
mp 13159 2408 13170
intro 13171
gen 13172
mp 13125 2408 13173
intro 13174
dne 13175
intro 13176
mp 13126 2408 2408
intro 13178
intro 13179
mp 13128 2408 13180
intro 13181
dne 13182
mp 13126 13177 13183
intro 13184
mp 13121 2408 2408
intro 13186
intro 13187
mp 13128 2408 13188
intro 13189
dne 13190
mp 13121 13185 13191
intro 13192
mp 13129 13193 2408
mp 13144 2408 13194
intro 13195
gen 13196
mp 13131 13133 13197
intro 13198
dne 13199
subst 13116 208 5 13117 13200
mp 13113 2408 13201
intro 13202
gen 13203
mp 211 13110 13204
intro 13205
dne 13206
intro 13207
gen 13208
gen 13209
mp 1220 13108 13210
intro 13211
mp 102 2408 9730
spec 92 1 2408
mp 92 2408 13214
intro 2408
intro 13216
gen 13217
mp 1199 13215 13218
intro 13219
mp 1202 13213 13220
intro 13221
gen 13222
mp 1206 13212 13223
intro 13224
spec 229 1 2408
spec 228 0 13226
mp 1194 13227 2408
mp 112 13228 7357
intro 13229
gen 13230
mp 1196 13225 13231
intro 13232
intro 9438
intro 13234
gen 13235
intro 13236
gen 13237
gen 13238
mp 1191 13233 13239
intro 13240
imp 3269 1167
imp 11430 13242
spec 1175 1 2408
spec 1174 127 13244
spec 13243 17 13245
mp 608 13246 2408
mp 1369 13247 2408
mp 289 5111 13248
mp 398 13249 2408
intro 13250
intro 13251
gen 13252
intro 13253
intro 13254
gen 13255
gen 13256
gen 13257
mp 1186 13241 13258
intro 13259
= 9906 17
spec 12621 59 2408
* 479 69
= 13263 1
* 5148 5
= 13265 1
= 13265 64
refl 9658
law 13268
subst 13267 1342 127 2408 13269
subst 13266 368 17 2408 13270
= 1 13265
* 479 70
= 9613 13273
* 2776 1
* 281 59
= 13275 13276
all 13277
spec 86 142 2408
spec 13278 5 13279
spec 13274 1 13280
subst 13272 9658 9906 13281 13269
subst 13264 9658 17 13271 13282
mp 13261 13262 13283
intro 13284
mp 12623 2408 13285
intro 13286
gen 13287
mp 371 2408 13288
intro 13289
dne 13290
mp 9162 2408 13291
intro 13292
gen 13293
mp 371 2408 13294
intro 13295
dne 13296
intro 13297
intro 13298
gen 13299
gen 13300
gen 13301
mp 1176 13260 13302
intro 13303
= 7169 1125
imp 13305 89
all 13306
imp 13307 89
+ 1130 671
= 17 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 13308 13314
imp 13315 89
imp 13316 89
imp 1122 13317
imp 13318 89
imp 13319 89
imp 261 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 1972 1958
imp 13329 89
imp 13330 89
imp 261 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 2073 119
imp 13339 13340
= 672 4427
imp 13342 89
all 13343
imp 13344 89
+ 4432 142
= 17 13346
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 13345 13351
imp 13352 89
imp 13353 89
imp 5554 13354
imp 13355 89
imp 13356 89
imp 261 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 5565 119
imp 13365 13366
all 13367
imp 7033 1097
imp 13369 89
imp 13370 89
imp 261 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 7044 119
imp 13379 13380
all 13381
all 13382
spec 1113 127 2408
spec 13383 183 13384
spec 13368 1 13385
spec 13341 6 13386
mp 1150 13387 2408
imp 285 4366
all 13389
= 941 1944
imp 13391 89
all 13392
imp 13393 89
+ 1949 413
= 17 13395
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 13394 13400
imp 13401 89
imp 13402 89
imp 1972 13403
imp 13404 89
imp 13405 89
imp 261 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13390 13414
imp 5913 13415
imp 903 2695
all 13417
all 13418
imp 13419 954
imp 13420 89
imp 13421 89
imp 261 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 981 13430
imp 3865 13431
all 13432
spec 969 127 2408
spec 13433 17 13434
spec 13416 5 13435
mp 1108 13436 2408
mp 1068 13437 2408
mp 13328 13388 13438
intro 13439
mp 1152 2408 13440
imp 1122 4326
imp 13442 89
imp 13443 89
imp 261 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
spec 13341 5 13386
mp 1150 13453 2408
imp 13390 89
imp 13455 2073
imp 5913 13456
imp 13419 923
imp 13458 89
imp 13459 89
imp 261 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 983 13468
imp 3865 13469
all 13470
spec 938 127 2408
spec 13471 17 13472
spec 13457 5 13473
mp 1108 13474 2408
mp 1070 13475 2408
mp 13452 13454 13476
intro 13477
mp 1154 13441 13478
intro 13479
intro 13480
intro 13481
gen 13482
gen 13483
gen 13484
gen 13485
mp 1163 13304 13486
intro 13487
imp 1150 119
imp 13452 13489
all 13490
all 13491
imp 1112 13492
all 13493
imp 3567 4109
imp 13495 89
imp 13496 89
imp 261 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 3578 119
imp 13505 13506
all 13507
all 13508
ind 1112
imp 4090 206
spec 1017 17 2408
spec 13511 1 13512
mp 3578 13513 2408
subst 1153 1 0 13514 11279
spec 13511 5 13512
mp 13505 13516 2408
subst 1454 0 1 13515 13517
intro 13518
intro 13519
gen 13520
gen 13521
mp 13509 13510 13522
imp 13390 7536
imp 13455 1454
imp 13525 89
imp 13524 13526
imp 13527 89
imp 13528 89
imp 5913 13529
imp 13530 89
imp 13531 89
all 13532
imp 7490 209
imp 7491 119
imp 13535 89
imp 13534 13536
imp 13537 89
imp 13538 89
imp 8241 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 2073 13544
imp 871 1066
all 13546
imp 13547 209
imp 13547 89
imp 13549 119
imp 13550 89
imp 13548 13551
imp 13552 89
imp 13553 89
imp 7044 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13468 13559
all 13560
spec 1083 127 2408
spec 13561 17 13562
spec 13545 5 13563
mp 13452 13564 2408
imp 8663 89
imp 13566 89
imp 8241 13567
imp 13568 89
imp 13569 89
all 13570
imp 7846 209
imp 7847 119
imp 13573 89
imp 13572 13574
imp 13575 89
imp 13576 89
imp 7844 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 5565 13582
imp 4480 1054
imp 13584 89
imp 13585 89
imp 261 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 4507 209
imp 4509 119
imp 13596 89
imp 13595 13597
imp 13598 89
imp 13599 89
imp 13594 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 4801 13605
all 13606
spec 1083 142 2408
spec 13607 127 13608
spec 13583 5 13609
mp 13339 13610 2408
= 127 17
mp 8663 2408 8790
intro 13613
dne 13614
mp 7491 13615 2408
subst 1222 17 1 13616 5465
imp 7464 4405
imp 13618 89
imp 13619 89
imp 261 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
= 2564 2700
imp 13629 89
all 13630
imp 13631 89
+ 2705 479
= 17 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13632 13638
imp 13639 89
imp 13640 89
imp 7820 13641
imp 13642 89
imp 13643 89
imp 261 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 7844 1454
imp 13652 13653
imp 9057 119
imp 8703 13655
all 13656
spec 13657 5 2408
spec 13654 1 13658
mp 13628 13659 2408
mp 8241 13660 2408
subst 1454 1 17 13617 13661
imp 7490 8368
imp 7491 1453
imp 13664 89
imp 13663 13665
mp 13664 2408 2408
intro 13667
intro 13668
mp 13666 2408 13669
intro 13670
dne 13671
mp 7491 13672 2408
subst 12744 5 17 13662 13673
mp 13612 2408 13674
intro 13675
mp 8663 2408 8890
intro 13677
dne 13678
mp 7490 13679 2408
subst 1222 17 208 13680 5465
= 183 208
subst 13682 5 1 13661 2491
subst 2530 208 17 13681 13683
mp 13663 2408 2408
intro 13685
intro 13686
mp 13666 2408 13687
intro 13688
dne 13689
mp 7490 13690 2408
subst 12744 6 17 13684 13691
mp 13612 2408 13692
intro 13693
mp 7491 13676 13694
intro 13695
dne 13696
intro 13697
mp 13566 2408 2408
intro 13699
intro 13700
mp 13568 2408 13701
intro 13702
dne 13703
mp 13566 13698 13704
intro 13705
mp 8241 2408 2408
intro 13707
intro 13708
mp 13568 2408 13709
intro 13710
dne 13711
mp 8241 13706 13712
intro 13713
mp 13569 13714 2408
mp 13612 2408 13715
intro 13716
gen 13717
mp 13571 13611 13718
intro 13719
dne 13720
intro 13721
mp 13528 2408 2408
intro 13723
intro 13724
mp 13530 2408 13725
intro 13726
dne 13727
mp 13528 13722 13728
intro 13729
mp 5913 2408 2408
intro 13731
intro 13732
mp 13530 2408 13733
intro 13734
dne 13735
mp 5913 13730 13736
intro 13737
mp 13531 13738 2408
mp 37 2408 13739
intro 13740
gen 13741
mp 13533 13565 13742
intro 13743
dne 13744
intro 13745
intro 13746
gen 13747
gen 13748
intro 13749
gen 13750
mp 13494 13523 13751
gen 13752
mp 1114 13488 13753
intro 13754
imp 13533 89
imp 7490 5429
imp 7491 10738
imp 13758 89
imp 13757 13759
imp 13760 89
imp 13761 89
imp 8241 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
* 673 17
s 13768
= 7 13769
imp 13770 89
all 13771
imp 13772 89
* 1 13769
+ 13774 5
= 127 13775
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 13773 13780
imp 13781 89
imp 13782 89
all 13783
= 479 273
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 271 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
all 13794
spec 450 5 2408
spec 13795 1 13796
spec 448 127 13797
imp 7846 9748
imp 7847 12744
imp 13800 89
imp 13799 13801
imp 13802 89
imp 13803 89
imp 7844 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
spec 13807 1 2408
= 142 254
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 252 13815
imp 13816 89
= 281 273
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 271 13822
imp 13823 89
= 281 304
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 302 13829
imp 13830 89
imp 1881 13831
= 281 318
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 317 13837
imp 13838 89
imp 1883 13839
imp 13840 89
imp 13832 13841
imp 13842 89
imp 13824 13843
imp 1830 13844
all 13845
all 13846
= 184 1850
imp 13848 89
all 13849
imp 13850 89
+ 1855 17
= 142 13852
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
imp 13851 13857
imp 13858 89
imp 13859 89
imp 13847 13860
imp 13861 89
imp 13862 89
imp 13817 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
spec 8239 17 2408
s 2507
= 246 13870
imp 13871 89
all 13872
imp 13873 89
* 1 13870
+ 13875 0
= 127 13876
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13874 13881
imp 13882 89
* 296 142
s 13884
= 295 13885
imp 13886 89
all 13887
imp 13888 89
* 1 13885
+ 13890 6
= 479 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13889 13896
imp 13897 89
imp 1028 13898
= 7 13885
imp 13900 89
all 13901
imp 13902 89
+ 13890 5
= 479 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13903 13909
imp 13910 89
imp 1030 13911
imp 13912 89
imp 13899 13913
imp 13914 89
imp 857 13915
imp 1022 13916
all 13917
all 13918
imp 13919 13783
imp 13920 89
imp 13921 89
imp 13883 13922
imp 13923 89
spec 13866 5 2408
mp 13883 2408 2408
= 775 1934
imp 13927 89
all 13928
imp 13929 89
= 7 499
imp 13931 89
all 13932
imp 13933 89
* 1 499
+ 13935 5
= 281 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13934 13941
imp 13942 89
* 940 479
s 13944
= 295 13945
imp 13946 89
all 13947
imp 13948 89
* 1 13945
+ 13950 6
= 281 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13949 13956
imp 13957 89
imp 8771 13958
= 7 13945
imp 13960 89
all 13961
imp 13962 89
+ 13950 5
= 281 13964
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 13963 13969
imp 13970 89
imp 8773 13971
imp 13972 89
imp 13959 13973
imp 13974 89
imp 13943 13975
imp 13930 13976
* 296 281
s 13978
= 295 13979
imp 13980 89
all 13981
imp 13982 89
* 1 13979
+ 13984 6
= 629 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13983 13990
imp 13991 89
imp 2688 13992
= 7 13979
imp 13994 89
all 13995
imp 13996 89
+ 13984 5
= 629 13998
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 13997 14003
imp 14004 89
imp 2690 14005
imp 14006 89
imp 13993 14007
imp 14008 89
imp 638 14009
imp 4421 14010
all 14011
spec 14012 5 2408
spec 13977 1 14013
= 12381 1115
imp 14015 89
all 14016
imp 14017 89
= 12436 5
imp 14019 89
all 14020
imp 14021 89
imp 14022 7285
imp 10789 14023
= 672 17
imp 14025 89
all 14026
imp 14027 89
imp 123 10952
imp 14028 14029
all 14030
spec 140 6 2408
spec 14031 281 14032
spec 14024 899 14033
mp 1022 14034 2408
spec 117 281 2408
mp 14018 14035 14036
mp 1119 14014 14037
mp 857 14038 2408
intro 14039
intro 14040
gen 14041
gen 14042
mp 13919 2408 14043
mp 13782 14044 2408
intro 14045
mp 13921 13926 14046
intro 14047
mp 13924 13925 14048
intro 14049
mp 13868 13869 14050
intro 14051
mp 8241 2408 14052
* 1123 17
s 14054
= 295 14055
imp 14056 89
all 14057
imp 14058 89
* 1 14055
+ 14060 6
= 127 14061
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 14059 14066
imp 14067 89
= 672 14055
imp 14069 89
all 14070
imp 14071 89
+ 14060 142
= 127 14073
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 14072 14078
imp 14079 89
* 1942 127
s 14081
= 2564 14082
imp 14083 89
all 14084
imp 14085 89
* 1 14082
+ 14087 479
= 142 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14086 14093
imp 14094 89
= 7 14082
imp 14096 89
all 14097
imp 14098 89
+ 14087 5
= 142 14100
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 14099 14105
imp 14106 89
imp 14107 12744
imp 14095 14108
* 4425 142
s 14110
= 184 14111
imp 14112 89
all 14113
imp 14114 89
* 1 14111
+ 14116 17
= 479 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14115 14122
imp 14123 89
= 7 14111
imp 14125 89
all 14126
imp 14127 89
+ 14116 5
= 479 14129
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 14128 14134
imp 14135 89
imp 14136 119
imp 14124 14137
all 14138
= 184 499
imp 14140 89
all 14141
imp 14142 89
+ 13935 17
= 281 14144
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
imp 14143 14149
imp 14150 89
imp 13943 119
imp 14151 14152
all 14153
all 14154
= 629 573
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 571 14160
imp 14161 89
= 629 727
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
imp 726 14167
imp 14168 89
imp 14169 119
imp 14162 14170
all 14171
all 14172
all 14173
spec 740 17 2408
spec 14174 5 14175
spec 14155 671 14176
spec 14139 127 14177
spec 14109 208 14178
mp 14080 14179 2408
imp 7490 14068
= 7 14055
imp 14182 89
all 14183
imp 14184 89
+ 14060 5
= 127 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 14185 14191
imp 14192 89
imp 7491 14193
imp 14194 89
imp 14181 14195
= 2564 673
imp 14197 89
all 14198
imp 14199 89
= 2628 899
imp 14201 89
all 14202
imp 14203 89
* 899 127
s 14205
= 7 14206
imp 14207 89
all 14208
imp 14209 89
* 1 14206
+ 14211 5
= 142 14212
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 14210 14217
imp 14218 89
= 295 14082
imp 14220 89
all 14221
imp 14222 89
+ 14087 6
= 142 14224
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 14223 14229
imp 14230 89
imp 7846 14231
imp 7847 14107
imp 14233 89
imp 14232 14234
imp 14235 89
imp 14219 14236
imp 14204 14237
imp 1119 13916
all 14239
spec 14240 142 2408
spec 14238 1 14241
spec 107 671 2408
mp 14200 14242 14243
mp 13782 14244 2408
mp 14181 2408 2408
intro 14246
intro 14247
mp 14196 14245 14248
intro 14249
dne 14250
mp 7490 14251 2408
mp 14068 14180 14252
intro 14253
mp 13757 2408 14254
spec 14109 1 14178
mp 14080 14256 2408
mp 14194 2408 2408
intro 14258
intro 14259
mp 14196 14245 14260
intro 14261
dne 14262
mp 7491 14263 2408
mp 14193 14257 14264
intro 14265
mp 13758 14255 14266
intro 14267
mp 13761 14053 14268
intro 14269
mp 13764 13810 14270
intro 14271
mp 13809 2408 14272
intro 14273
gen 14274
mp 13784 13798 14275
intro 14276
dne 14277
intro 14278
mp 922 2408 2408
intro 14280
intro 14281
mp 924 2408 14282
intro 14283
dne 14284
mp 922 14279 14285
intro 14286
mp 906 2408 2408
intro 14288
intro 14289
mp 924 2408 14290
intro 14291
dne 14292
mp 906 14287 14293
intro 14294
mp 925 2408 2408
intro 14296
intro 14297
mp 927 2408 14298
intro 14299
dne 14300
mp 925 14295 14301
intro 14302
mp 261 2408 2408
intro 14304
intro 14305
mp 927 2408 14306
intro 14307
dne 14308
mp 261 14303 14309
intro 14310
mp 928 14311 2408
mp 13767 2408 14312
intro 14313
gen 14314
mp 930 2408 14315
intro 14316
dne 14317
mp 13756 2408 14318
intro 14319
gen 14320
mp 933 2408 14321
intro 14322
dne 14323
intro 14324
gen 14325
gen 14326
gen 14327
mp 1084 13755 14328
intro 14329
= 672 13870
imp 14331 89
all 14332
imp 14333 89
+ 13875 142
= 127 14335
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14334 14340
imp 14341 89
= 7 13870
imp 14343 89
all 14344
imp 14345 89
+ 13875 5
= 127 14347
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 14346 14352
imp 14353 89
imp 14354 10738
imp 14342 14355
s 2509
= 184 14357
imp 14358 89
all 14359
imp 14360 89
* 1 14357
+ 14362 17
= 142 14363
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
imp 14361 14368
imp 14369 89
= 7 14357
imp 14371 89
all 14372
imp 14373 89
+ 14362 5
= 142 14375
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 14374 14380
imp 14381 89
imp 14382 119
imp 14370 14383
all 14384
= 281 573
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
imp 571 14390
imp 14391 89
= 281 727
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 726 14397
imp 14398 89
imp 14399 119
imp 14392 14400
all 14401
all 14402
all 14403
spec 740 5 2408
spec 14404 1 14405
spec 738 0 14406
spec 14385 17 14407
spec 14356 0 14408
mp 1003 14409 2408
mp 261 14410 2408
intro 14411
mp 1003 2408 2408
intro 14413
intro 14414
mp 1005 2408 14415
intro 14416
dne 14417
mp 1003 14412 14418
intro 14419
mp 991 2408 2408
intro 14421
intro 14422
mp 1005 2408 14423
intro 14424
dne 14425
mp 991 14420 14426
intro 14427
mp 1006 2408 2408
intro 14429
intro 14430
mp 1008 2408 14431
intro 14432
dne 14433
mp 1006 14428 14434
intro 14435
mp 1008 2408 14306
intro 14437
dne 14438
mp 261 14436 14439
intro 14440
mp 1009 14441 2408
mp 1221 2408 14442
intro 14443
gen 14444
mp 1011 2408 14445
intro 14446
dne 14447
mp 1241 2408 14448
intro 14449
gen 14450
mp 1014 2408 14451
intro 14452
dne 14453
intro 14454
gen 14455
gen 14456
mp 1018 14330 14457
intro 14458
imp 934 89
all 14460
imp 14461 89
imp 973 14462
all 14463
imp 1015 89
all 14465
imp 14466 89
ind 973
spec 14465 0 2408
spec 345 1 2408
mp 345 14469 14470
intro 14471
mp 14467 14468 14472
imp 1150 89
all 14474
imp 14475 89
spec 14474 1 2408
imp 1070 1150
imp 1065 14478
imp 903 1888
all 14480
all 14481
imp 14482 923
imp 14483 89
imp 14484 89
imp 261 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
imp 313 14493
imp 3809 14494
all 14495
spec 938 17 2408
spec 14496 5 14497
spec 14479 1 14498
mp 895 14499 2408
mp 898 14500 2408
mp 934 14477 14501
intro 14502
mp 14476 2408 14503
intro 14504
spec 14474 208 2408
= 941 1125
imp 14507 89
all 14508
imp 14509 89
+ 1130 413
= 17 14511
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 14510 14516
imp 14517 89
imp 14518 89
imp 1122 14519
imp 14520 89
imp 14521 89
imp 261 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 1068 14530
imp 1065 14531
imp 14482 954
imp 14533 89
imp 14534 89
imp 261 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 293 14543
imp 3809 14544
all 14545
spec 969 17 2408
spec 14546 5 14547
spec 14532 1 14548
mp 895 14549 2408
mp 897 14550 2408
mp 965 14506 14551
intro 14552
mp 14476 2408 14553
intro 14554
mp 898 14505 14555
intro 14556
dne 14557
mp 14476 2408 14558
intro 14559
gen 14560
mp 972 2408 14561
intro 14562
dne 14563
intro 14564
gen 14565
mp 14464 14473 14566
gen 14567
mp 975 14459 14568
intro 14569
+ 1123 1
= 14571 1944
imp 14572 89
all 14573
imp 14574 89
+ 1949 673
= 17 14576
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 14575 14581
imp 14582 89
imp 14583 89
imp 1972 14584
imp 14585 89
imp 14586 89
imp 261 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
= 7 496
imp 14596 89
all 14597
imp 14598 89
* 1 496
+ 14600 5
= 281 14601
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14599 14606
imp 14607 89
imp 14608 280
imp 1938 14609
all 14610
all 14611
imp 14612 89
imp 14583 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 638 280
imp 4421 14621
all 14622
all 14623
imp 14624 89
imp 4440 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
= 833 802
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 799 14638
imp 14639 89
imp 14640 280
imp 793 14641
all 14642
all 14643
imp 14644 89
imp 789 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
all 14653
all 14654
spec 825 5 2408
spec 14655 1 14656
spec 823 413 14657
spec 14633 183 14658
+ 1942 1
= 14660 4427
imp 14661 89
all 14662
imp 14663 89
+ 4432 899
= 17 14665
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 14664 14670
imp 14671 89
imp 14672 89
imp 5554 14673
imp 14674 89
imp 14675 89
imp 261 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
+ 4425 1
= 14685 7502
imp 14686 89
all 14687
imp 14688 89
+ 7507 1115
= 17 14690
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 14689 14695
imp 14696 89
imp 14697 89
imp 7499 14698
imp 14699 89
imp 14700 89
imp 261 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 7846 14583
= 2564 1944
imp 14711 89
all 14712
imp 14713 89
+ 1949 479
= 17 14715
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 14714 14720
imp 14721 89
imp 7847 14722
imp 14723 89
imp 14710 14724
imp 14725 89
= 127 254
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
imp 252 14731
imp 14732 89
= 479 304
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 302 14738
imp 14739 89
imp 2688 14740
= 479 318
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 317 14746
imp 14747 89
imp 2690 14748
imp 14749 89
imp 14741 14750
imp 14751 89
imp 13791 14752
imp 4421 14753
all 14754
all 14755
= 127 14665
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14664 14761
imp 14762 89
imp 14763 89
imp 14756 14764
imp 14765 89
imp 14766 89
imp 14733 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
spec 14707 5 2408
spec 14770 1 2408
= 246 14357
imp 14775 89
all 14776
imp 14777 89
+ 14362 0
= 142 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 14778 14784
imp 14785 89
= 246 899
imp 14787 89
all 14788
imp 14789 89
= 246 1115
imp 14791 89
all 14792
imp 14793 89
* 51 142
s 14795
= 7 14796
imp 14797 89
all 14798
imp 14799 89
* 1 14796
+ 14801 5
= 479 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14800 14807
imp 14808 89
imp 14809 14354
imp 14794 14810
spec 14611 0 2408
spec 14811 0 14812
spec 350 479 2408
mp 14790 14813 14814
mp 14786 14815 2408
mp 261 2408 14816
= 5 629
imp 14818 89
* 296 479
s 14820
= 295 14821
imp 14822 89
all 14823
imp 14824 89
* 1 14821
+ 14826 6
= 281 14827
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 14825 14832
imp 14833 89
= 7141 1934
imp 14835 89
all 14836
imp 14837 89
= 941 4417
imp 14839 89
all 14840
imp 14841 89
* 940 281
s 14843
= 7 14844
imp 14845 89
all 14846
imp 14847 89
* 1 14844
+ 14849 5
= 629 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14848 14855
imp 14856 89
* 940 142
s 14858
= 7 14859
imp 14860 89
all 14861
imp 14862 89
* 1 14859
+ 14864 5
= 479 14865
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 14863 14870
imp 14871 89
imp 14857 14872
imp 14842 14873
imp 809 14608
imp 7496 14875
all 14876
spec 14877 6 2408
spec 14874 208 14878
= 941 6
imp 14880 89
all 14881
imp 14882 89
imp 7285 14883
spec 190 6 2408
spec 14884 629 14885
mp 1830 14886 2408
mp 14838 14879 14887
imp 1881 14834
= 7 14821
imp 14890 89
all 14891
imp 14892 89
+ 14826 5
= 281 14894
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 14893 14899
imp 14900 89
imp 1883 14901
imp 14902 89
imp 14889 14903
* 413 281
s 14905
= 7 14906
imp 14907 89
all 14908
imp 14909 89
* 1 14906
+ 14911 5
= 629 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 14910 14917
imp 14918 89
imp 2686 1066
all 14920
= 295 14844
imp 14922 89
all 14923
imp 14924 89
+ 14849 6
= 629 14926
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 14925 14931
imp 14932 89
imp 14921 14933
imp 14921 89
imp 14935 14857
imp 14936 89
imp 14934 14937
imp 14938 89
imp 14919 14939
imp 10814 14940
* 296 629
s 14942
= 295 14943
imp 14944 89
all 14945
imp 14946 89
* 1 14943
+ 14948 6
= 800 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 14947 14954
imp 14955 89
imp 4382 14956
= 7 14943
imp 14958 89
all 14959
imp 14960 89
+ 14948 5
= 800 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14961 14967
imp 14968 89
imp 4384 14969
imp 14970 89
imp 14957 14971
imp 14972 89
imp 809 14973
imp 2682 14974
all 14975
spec 14976 5 2408
spec 14941 1 14977
mp 1830 14978 2408
all 14877
imp 7659 843
all 14981
all 14982
= 775 4417
imp 14984 89
all 14985
imp 14986 89
imp 734 14919
imp 14987 14988
imp 14983 14989
s 2730
= 184 14991
imp 14992 89
all 14993
imp 14994 89
* 183 833
s 14996
= 7 14997
imp 14998 89
all 14999
imp 15000 89
* 1 14997
+ 15002 5
= 1671 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 15001 15008
imp 15009 89
imp 15010 809
imp 14995 15011
all 15012
all 15013
imp 14608 809
imp 7496 15015
imp 15014 15016
all 15017
* 183 1671
s 15019
= 7 15020
imp 15021 89
all 15022
imp 15023 89
* 1 15020
+ 15025 5
= 1831 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15024 15031
imp 15032 89
imp 15033 842
imp 622 15034
all 15035
all 15036
imp 638 842
imp 850 15038
imp 15037 15039
all 15040
all 15041
* 183 1831
s 15043
= 7 15044
imp 15045 89
all 15046
imp 15047 89
* 1 15044
+ 15049 5
= 2730 15050
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
imp 15048 15055
imp 15056 89
= 1671 631
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 628 15062
imp 15063 89
imp 15057 15064
imp 622 15065
all 15066
all 15067
= 800 753
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 751 15073
imp 15074 89
imp 15075 15010
imp 850 15076
imp 15068 15077
all 15078
all 15079
all 15080
* 183 2730
s 15082
= 7 15083
imp 15084 89
all 15085
imp 15086 89
* 1 15083
+ 15088 5
= 2805 15089
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 15087 15094
imp 15095 89
imp 15096 638
imp 622 15097
all 15098
all 15099
imp 857 15033
imp 850 15101
imp 15100 15102
all 15103
all 15104
all 15105
all 15106
= 6066 835
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 832 15112
imp 15113 89
imp 15114 638
imp 622 15115
all 15116
all 15117
= 2730 631
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 628 15123
imp 15124 89
imp 857 15125
imp 850 15126
imp 15118 15127
all 15128
all 15129
all 15130
all 15131
all 15132
spec 866 479 2408
spec 15133 142 15134
spec 15107 127 15135
spec 15081 17 15136
spec 15042 1115 15137
spec 15018 5 15138
spec 14990 1 15139
mp 14980 15140 2408
mp 1938 15141 2408
mp 280 15142 2408
mp 14608 14979 15143
mp 14889 2408 2408
intro 15145
intro 15146
mp 14904 15144 15147
intro 15148
dne 15149
mp 1881 15150 2408
mp 14834 14888 15151
intro 15152
mp 1882 2408 15153
spec 14874 1 14878
mp 14838 15155 14887
mp 14902 2408 2408
intro 15157
intro 15158
mp 14904 15144 15159
intro 15160
dne 15161
mp 1883 15162 2408
mp 14901 15156 15163
intro 15164
mp 1884 15154 15165
intro 15166
intro 15167
= 25 800
imp 15169 89
all 15170
imp 15171 89
imp 1455 7285
imp 136 15173
spec 225 5 2408
spec 15174 629 15175
= 775 6
imp 15177 89
all 15178
imp 15179 89
imp 15180 136
spec 382 5 2408
spec 15181 629 15182
mp 1938 15183 2408
mp 15172 15176 15184
mp 14819 15185 2408
mp 1830 15168 15186
mp 1887 2408 15187
intro 15188
imp 2686 1177
all 15190
* 294 142
s 15192
= 7141 15193
imp 15194 89
all 15195
imp 15196 89
* 1 15193
+ 15198 183
= 479 15199
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 15197 15204
imp 15205 89
imp 15191 15206
imp 15191 89
= 184 15193
imp 15209 89
all 15210
imp 15211 89
+ 15198 17
= 479 15213
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 15212 15218
imp 15219 89
imp 15208 15220
imp 15221 89
imp 15207 15222
imp 15223 89
subst 1242 5 629 2408 4532
imp 1879 290
imp 2686 15226
all 15227
* 7663 142
s 15229
= 295 15230
imp 15231 89
all 15232
imp 15233 89
* 1 15230
+ 15235 6
= 479 15236
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 15234 15241
imp 15242 89
imp 15228 15243
imp 15228 89
= 7 15230
imp 15246 89
all 15247
imp 15248 89
+ 15235 5
= 479 15250
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
imp 15249 15255
imp 15256 89
imp 15245 15257
imp 15258 89
imp 15244 15259
imp 15260 89
* 1934 127
s 15262
= 7 15263
imp 15264 89
all 15265
imp 15266 89
* 1 15263
+ 15268 5
= 142 15269
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 15267 15274
imp 15275 89
= 11093 15263
imp 15277 89
all 15278
imp 15279 89
+ 15268 629
= 142 15281
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 15280 15286
imp 15287 89
+ 1934 1
* 4417 142
s 15290
= 15289 15291
imp 15292 89
all 15293
imp 15294 89
* 1 15291
+ 15296 800
= 479 15297
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 15295 15302
imp 15303 89
= 7 15291
imp 15305 89
all 15306
imp 15307 89
+ 15296 5
= 479 15309
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
imp 15308 15314
imp 15315 89
imp 15316 11124
imp 15304 15317
* 7492 479
s 15319
= 184 15320
imp 15321 89
all 15322
imp 15323 89
* 1 15320
+ 15325 17
= 281 15326
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 15324 15331
imp 15332 89
= 7 15320
imp 15334 89
all 15335
imp 15336 89
+ 15325 5
= 281 15338
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
imp 15337 15343
imp 15344 89
imp 15345 119
imp 15333 15346
all 15347
= 184 14906
imp 15349 89
all 15350
imp 15351 89
+ 14911 17
= 629 15353
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 15352 15358
imp 15359 89
imp 14919 119
imp 15360 15361
all 15362
all 15363
= 800 573
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
imp 571 15369
imp 15370 89
= 800 727
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
imp 726 15376
imp 15377 89
imp 15378 119
imp 15371 15379
all 15380
all 15381
all 15382
spec 740 127 2408
spec 15383 17 15384
spec 15364 629 15385
spec 15348 281 15386
spec 15318 1 15387
* 1934 479
s 15389
= 11093 15390
imp 15391 89
all 15392
imp 15393 89
* 1 15390
+ 15395 629
= 281 15396
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
imp 15394 15401
imp 15402 89
= 15289 1934
imp 15404 89
all 15405
imp 15406 89
+ 4417 1
= 15408 4417
imp 15409 89
all 15410
imp 15411 89
* 4417 281
s 15413
= 7 15414
imp 15415 89
all 15416
imp 15417 89
* 1 15414
+ 15419 5
= 629 15420
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
imp 15418 15425
imp 15426 89
imp 15427 15316
imp 15412 15428
spec 14877 629 2408
spec 15429 281 15430
spec 107 1115 2408
mp 15407 15431 15432
mp 15403 15433 2408
mp 15288 15388 15434
= 184 536
imp 15436 89
all 15437
imp 15438 89
* 1 536
+ 15440 17
= 479 15441
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
imp 15439 15446
imp 15447 89
subst 15448 5 629 2408 2408
mp 15276 15435 15449
subst 15261 281 1 15450 2408
subst 15224 629 5 15225 15451
mp 1887 2408 15452
intro 15453
mp 14819 15189 15454
intro 15455
dne 15456
intro 15457
intro 15458
gen 15459
gen 15460
mp 1972 2408 15461
mp 14583 15462 2408
intro 15463
mp 14586 14817 15464
intro 15465
mp 14589 14774 15466
intro 15467
mp 14772 14773 15468
intro 15469
intro 15470
mp 14710 2408 13216
mp 7846 2408 2408
intro 15473
dne 15474
intro 15475
mp 14723 15472 15476
intro 15477
mp 14726 15471 15478
intro 15479
mp 14612 2408 2408
intro 15481
intro 15482
mp 14614 2408 15483
intro 15484
dne 15485
mp 14612 15480 15486
intro 15487
mp 14583 2408 2408
intro 15489
intro 15490
mp 14614 2408 15491
intro 15492
dne 15493
mp 14583 15488 15494
intro 15495
mp 14615 15496 2408
mp 14709 2408 15497
intro 15498
gen 15499
mp 14617 2408 15500
intro 15501
dne 15502
mp 14684 2408 15503
intro 15504
gen 15505
mp 14620 14659 15506
intro 15507
dne 15508
intro 15509
mp 789 2408 2408
intro 15511
intro 15512
mp 885 2408 15513
intro 15514
dne 15515
mp 789 15510 15516
intro 15517
mp 883 2408 2408
intro 15519
intro 15520
mp 885 2408 15521
intro 15522
dne 15523
mp 883 15518 15524
intro 15525
mp 886 2408 2408
intro 15527
intro 15528
mp 888 2408 15529
intro 15530
dne 15531
mp 886 15526 15532
intro 15533
mp 888 2408 14306
intro 15535
dne 15536
mp 261 15534 15537
intro 15538
mp 889 15539 2408
mp 14595 2408 15540
intro 15541
gen 15542
mp 891 2408 15543
intro 15544
dne 15545
mp 13328 2408 15546
intro 15547
gen 15548
mp 894 2408 15549
intro 15550
dne 15551
intro 15552
intro 15553
gen 15554
gen 15555
gen 15556
mp 970 14570 15557
intro 15558
imp 14722 89
imp 1972 15560
imp 15561 89
imp 15562 89
imp 261 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 14722 14613
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
spec 14633 17 14658
= 2628 4427
imp 15580 89
all 15581
imp 15582 89
+ 4432 281
= 17 15584
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
imp 15583 15589
imp 15590 89
imp 15591 89
imp 5554 15592
imp 15593 89
imp 15594 89
imp 261 15595
imp 15596 89
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
= 11093 7502
imp 15604 89
all 15605
imp 15606 89
+ 7507 629
= 17 15608
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 15607 15613
imp 15614 89
imp 15615 89
imp 7499 15616
imp 15617 89
imp 15618 89
imp 261 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
= 127 15584
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 15583 15632
imp 15633 89
imp 15634 89
imp 14756 15635
imp 15636 89
imp 15637 89
imp 14733 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
spec 15625 5 2408
spec 15641 1 2408
mp 14722 15462 2408
intro 15646
mp 15562 14817 15647
intro 15648
mp 15565 15645 15649
intro 15650
mp 15643 15644 15651
intro 15652
intro 15653
mp 14710 2408 15476
mp 14723 15655 13216
intro 15656
mp 14726 15654 15657
intro 15658
mp 15572 2408 15483
intro 15660
dne 15661
mp 14612 15659 15662
intro 15663
mp 14722 2408 2408
intro 15665
intro 15666
mp 15572 2408 15667
intro 15668
dne 15669
mp 14722 15664 15670
intro 15671
mp 15573 15672 2408
mp 15627 2408 15673
intro 15674
gen 15675
mp 15575 2408 15676
intro 15677
dne 15678
mp 15603 2408 15679
intro 15680
gen 15681
mp 15578 15579 15682
intro 15683
dne 15684
intro 15685
mp 789 15686 15516
intro 15687
mp 883 15688 15524
intro 15689
mp 886 15690 15532
intro 15691
mp 261 15692 15537
intro 15693
mp 889 15694 2408
mp 15571 2408 15695
intro 15696
gen 15697
mp 891 2408 15698
intro 15699
dne 15700
mp 13452 2408 15701
intro 15702
gen 15703
mp 894 2408 15704
intro 15705
dne 15706
intro 15707
intro 15708
gen 15709
gen 15710
gen 15711
mp 939 15559 15712
intro 15713
* 413 629
s 15715
= 7 15716
imp 15717 89
all 15718
imp 15719 89
* 1 15716
+ 15721 5
= 800 15722
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
imp 15720 15727
imp 15728 89
imp 15729 89
all 15730
imp 842 89
all 15732
imp 15733 89
= 1671 273
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 271 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
all 15744
spec 450 281 2408
spec 15745 479 15746
spec 15734 5 15747
= 184 15716
imp 15749 89
all 15750
imp 15751 89
+ 15721 17
= 800 15753
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 15752 15758
imp 15759 89
* 671 800
s 15761
= 7 15762
imp 15763 89
all 15764
imp 15765 89
* 1 15762
+ 15767 5
= 833 15768
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
imp 15766 15773
imp 15774 89
* 671 281
s 15776
= 184 15777
imp 15778 89
all 15779
imp 15780 89
* 1 15777
+ 15782 17
= 629 15783
imp 15784 89
all 15785
imp 15786 89
imp 15787 89
imp 15781 15788
imp 15789 89
= 7 15777
imp 15791 89
all 15792
imp 15793 89
+ 15782 5
= 629 15795
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
imp 15794 15800
imp 15801 89
imp 15802 119
imp 15790 15803
s 3448
= 184 15805
imp 15806 89
all 15807
imp 15808 89
* 1 15805
+ 15810 17
= 800 15811
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 15809 15816
imp 15817 89
= 7 15805
imp 15819 89
all 15820
imp 15821 89
+ 15810 5
= 800 15823
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 15822 15828
imp 15829 89
imp 15830 119
imp 15818 15831
all 15832
* 413 800
s 15834
= 184 15835
imp 15836 89
all 15837
imp 15838 89
* 1 15835
+ 15840 17
= 833 15841
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 15839 15846
imp 15847 89
= 7 15835
imp 15849 89
all 15850
imp 15851 89
+ 15840 5
= 833 15853
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
imp 15852 15858
imp 15859 89
imp 15860 119
imp 15848 15861
all 15862
all 15863
= 1671 573
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 571 15869
imp 15870 89
= 1671 727
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
imp 726 15876
imp 15877 89
imp 15878 119
imp 15871 15879
all 15880
all 15881
all 15882
spec 740 479 2408
spec 15883 142 15884
spec 15864 17 15885
spec 15833 1 15886
spec 15804 5 15887
= 775 142
imp 15889 89
all 15890
imp 15891 89
= 672 479
imp 15893 89
all 15894
imp 15895 89
imp 15775 15802
imp 15896 15897
imp 793 15011
all 15899
spec 15900 17 2408
spec 15898 1 15901
mp 15892 15902 2408
mp 15729 15903 2408
mp 13943 15888 15904
mp 14151 15905 2408
subst 15775 1 5 15906 2408
mp 15760 2408 15907
intro 15908
gen 15909
mp 15731 15748 15910
intro 15911
dne 15912
intro 15913
intro 15914
intro 15915
gen 15916
gen 15917
gen 15918
gen 15919
gen 15920
gen 15921
gen 15922
mp 867 15714 15923
intro 15924
imp 478 398
imp 359 15926
all 15927
+ 479 17
+ 15929 1
= 15930 5
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 15928 15935
imp 15936 89
imp 15937 89
imp 359 15938
imp 15939 89
imp 15940 89
all 15941
+ 3818 1
= 15943 5
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
imp 401 15948
imp 15949 89
imp 15950 89
imp 359 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
spec 411 128 2408
spec 15956 5 15957
imp 842 280
imp 1022 15959
all 15960
all 15961
imp 15962 89
imp 1096 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 809 760
imp 793 15972
all 15973
all 15974
imp 15975 89
all 15976
= 8 479
imp 15978 89
all 15979
imp 15980 89
imp 15981 398
imp 359 15982
all 15983
imp 842 760
imp 1022 15985
all 15986
all 15987
imp 15988 89
all 15989
imp 15990 89
imp 7162 15991
imp 15984 15992
imp 359 15993
= 12381 5
imp 15995 89
all 15996
imp 15997 89
imp 15010 760
imp 622 15999
all 16000
all 16001
imp 16002 89
all 16003
imp 16004 89
imp 15998 16005
imp 401 16006
imp 359 16007
all 16008
= 1831 631
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 628 16014
imp 16015 89
imp 16016 760
imp 622 16017
all 16018
all 16019
imp 16020 89
all 16021
imp 16022 89
imp 14022 16023
imp 401 16024
imp 359 16025
all 16026
all 16027
spec 773 142 2408
spec 16028 127 16029
spec 16009 17 16030
spec 15994 1 16031
mp 359 16032 2408
mp 15928 16033 2408
= 4577 15929
imp 16035 89
all 16036
imp 16037 89
= 4589 3818
imp 16039 89
all 16040
imp 16041 89
imp 15947 7162
imp 16042 16043
= 12381 17
imp 16045 89
all 16046
imp 16047 89
imp 123 15998
imp 16048 16049
all 16050
spec 140 142 2408
spec 16051 4648 16052
spec 16044 1 16053
= 4648 4648
spec 16036 5 2408
refl 4648
law 16057
mp 16055 16056 16058
intro 16059
mp 16038 16054 16060
mp 15934 16061 2408
mp 7339 16034 16062
imp 15010 280
imp 1830 16064
all 16065
all 16066
imp 16067 89
imp 2576 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
* 673 127
s 16077
= 672 16078
imp 16079 89
all 16080
imp 16081 89
* 1 16078
+ 16083 142
= 5 16084
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 16082 16089
imp 16090 89
= 142 14601
imp 16092 89
all 16093
imp 16094 89
imp 16095 89
imp 14599 16096
imp 16097 89
= 127 14601
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 14599 16103
imp 16104 89
imp 16098 16105
imp 1022 16106
all 16107
all 16108
imp 16109 89
imp 16091 16110
imp 16111 89
imp 16112 89
all 16113
imp 15981 289
imp 359 16115
all 16116
imp 10999 608
imp 359 16118
all 16119
* 899 142
s 16121
= 184 16122
imp 16123 89
all 16124
imp 16125 89
* 1 16122
+ 16127 17
= 5 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16126 16133
imp 16134 89
= 479 631
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 628 16140
imp 16141 89
imp 16142 645
imp 1830 16143
all 16144
all 16145
imp 16146 89
imp 16135 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 394 16152
imp 16120 16153
imp 604 16154
imp 394 483
imp 359 16156
all 16157
= 5 14144
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 14143 16163
imp 16164 89
= 281 802
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
imp 799 16170
imp 16171 89
= 127 802
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
imp 799 16177
imp 16178 89
imp 16172 16179
imp 622 16180
all 16181
all 16182
imp 16183 89
imp 16165 16184
imp 16185 89
imp 16186 89
all 16187
imp 16188 89
imp 478 16189
imp 16158 16190
imp 474 16191
all 16192
spec 661 1 2408
spec 660 5 16194
spec 16193 127 16195
spec 16155 17 16196
mp 355 16197 2408
mp 16117 16198 2408
= 15943 17
imp 16200 89
all 16201
imp 16202 89
= 128 3818
imp 16204 89
all 16205
imp 16206 89
= 143 3821
imp 16208 89
all 16209
imp 16210 89
+ 3821 1
= 16212 5
imp 16213 89
all 16214
imp 16215 89
imp 16216 745
imp 16211 16217
spec 7342 15929 7343
spec 16218 5 16219
+ 17 479
= 16221 15929
spec 16205 479 2408
spec 2504 479 2505
mp 16222 16223 16224
intro 16225
mp 16207 16220 16226
mp 16203 16227 2408
mp 132 16199 16228
imp 15033 280
imp 2624 16230
all 16231
all 16232
imp 16233 89
imp 2643 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
spec 16240 1 2408
imp 842 16105
imp 1022 16244
all 16245
all 16246
imp 16247 89
imp 16091 16248
imp 16249 89
spec 16071 17 2408
mp 16091 2408 2408
= 479 14912
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
imp 14910 16257
imp 16258 89
= 142 14912
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 14910 16264
imp 16265 89
imp 16259 16266
imp 10789 16267
= 479 802
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
imp 799 16273
imp 16274 89
imp 16172 16275
imp 2624 16276
all 16277
spec 16278 5 2408
spec 16268 1 16279
mp 1022 16280 2408
* 413 833
s 16282
= 7 16283
imp 16284 89
all 16285
imp 16286 89
* 1 16283
+ 16288 5
= 1671 16289
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
imp 16287 16294
imp 16295 89
imp 16296 16259
imp 10789 16297
imp 15033 16172
imp 2624 16299
all 16300
spec 16301 5 2408
spec 16298 1 16302
mp 1022 16303 2408
mp 842 16304 2408
mp 16098 16281 16305
intro 16306
intro 16307
gen 16308
gen 16309
mp 16247 16252 16310
intro 16311
mp 16250 16251 16312
intro 16313
mp 16073 16243 16314
intro 16315
intro 16316
mp 16109 2408 2408
intro 16318
intro 16319
mp 16111 2408 16320
intro 16321
dne 16322
mp 16109 16317 16323
intro 16324
intro 16252
intro 16326
mp 16111 2408 16327
intro 16328
dne 16329
mp 16091 16325 16330
intro 16331
mp 16112 16332 2408
mp 16242 2408 16333
intro 16334
gen 16335
mp 16114 16229 16336
intro 16337
dne 16338
mp 16076 2408 16339
intro 16340
gen 16341
mp 15977 16063 16342
intro 16343
dne 16344
intro 16345
mp 15934 2408 2408
intro 16347
intro 16348
mp 15936 2408 16349
intro 16350
dne 16351
mp 15934 16346 16352
intro 16353
mp 15928 2408 2408
intro 16355
intro 16356
mp 15936 2408 16357
intro 16358
dne 16359
mp 15928 16354 16360
intro 16361
mp 15937 2408 2408
intro 16363
intro 16364
mp 15939 2408 16365
intro 16366
dne 16367
mp 15937 16362 16368
intro 16369
mp 359 2408 2408
intro 16371
intro 16372
mp 15939 2408 16373
intro 16374
dne 16375
mp 359 16370 16376
intro 16377
mp 15940 16378 2408
mp 15971 2408 16379
intro 16380
gen 16381
mp 15942 15958 16382
intro 16383
dne 16384
gen 16385
gen 16386
gen 16387
gen 16388
mp 826 15925 16389
intro 16390
imp 809 16105
imp 1497 16392
all 16393
all 16394
imp 16395 89
all 16396
imp 16397 89
imp 394 16398
all 16399
spec 16399 5 2408
mp 9976 16401 10002
intro 16402
= 184 671
imp 16404 89
all 16405
imp 16406 89
imp 16407 16392
all 16408
all 16409
imp 16410 89
all 16411
imp 16412 89
imp 534 16413
imp 16399 16414
all 16415
= 2 17
imp 16417 89
all 16418
imp 16419 89
imp 265 761
all 16421
all 16422
imp 16423 89
all 16424
imp 16425 89
imp 16420 16426
ind 16399
= 0 273
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 271 16433
imp 16434 89
imp 14608 16435
imp 265 16436
all 16437
all 16438
spec 16424 0 2408
= 184 17
imp 16441 89
all 16442
imp 16443 89
spec 196 5 2408
= 775 0
imp 16446 89
all 16447
imp 16448 89
imp 112 7285
imp 16449 16450
spec 14031 0 14032
spec 16451 5 16452
mp 265 16453 2408
spec 112 5 2408
mp 16420 16454 16455
mp 16444 16445 16456
intro 16457
dne 16458
intro 16459
intro 16460
gen 16461
gen 16462
mp 16439 16440 16463
intro 16464
intro 16465
mp 16427 16428 16466
mp 394 2408 2408
= 184 673
imp 16469 89
all 16470
imp 16471 89
imp 842 645
imp 16472 16473
all 16474
all 16475
imp 16476 89
all 16477
imp 16478 89
imp 14919 89
all 16480
imp 809 89
all 16482
imp 16483 89
= 833 273
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
imp 271 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
all 16494
spec 450 479 2408
spec 16495 142 16496
spec 16484 5 16497
imp 15010 16179
imp 903 16499
all 16500
all 16501
imp 16502 89
all 16503
imp 16504 89
= 184 3592
imp 16506 89
all 16507
imp 16508 89
* 1 3592
+ 16510 17
= 5 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 16509 16516
imp 16517 89
imp 16275 16179
imp 793 16519
all 16520
all 16521
imp 16522 89
imp 16518 16523
imp 16524 89
imp 16525 89
all 16526
imp 15981 285
imp 359 16528
all 16529
* 673 281
s 16531
= 184 16532
imp 16533 89
all 16534
imp 16535 89
* 1 16532
+ 16537 17
= 5 16538
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 16536 16543
imp 16544 89
= 281 835
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 832 16550
imp 16551 89
= 127 835
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 832 16557
imp 16558 89
imp 16552 16559
imp 1022 16560
all 16561
all 16562
imp 16563 89
imp 16545 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 15981 16569
imp 16530 16570
imp 10152 16571
imp 394 979
imp 359 16573
all 16574
= 5 15753
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
imp 15752 16580
imp 16581 89
= 629 15003
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 15001 16587
imp 16588 89
= 127 15003
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 15001 16594
imp 16595 89
imp 16589 16596
imp 622 16597
all 16598
all 16599
imp 16600 89
imp 16582 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 10999 16606
imp 16575 16607
imp 10181 16608
all 16609
= 800 631
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 628 16615
imp 16616 89
imp 16617 645
imp 622 16618
all 16619
all 16620
imp 16621 89
imp 618 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 394 16627
imp 611 16628
imp 604 16629
all 16630
all 16631
spec 661 5 2408
spec 16632 127 16633
spec 16610 17 16634
spec 16572 1 16635
mp 474 16636 2408
= 8 629
imp 16638 89
all 16639
imp 16640 89
imp 16641 285
imp 359 16642
spec 16643 1 2408
mp 359 16644 2408
= 143 281
imp 16646 89
all 16647
imp 16648 89
imp 7339 123
imp 10082 16650
spec 140 1 2408
spec 139 127 16652
spec 16651 479 16653
mp 478 16654 2408
mp 16649 16655 2408
mp 10999 16645 16656
intro 16657
intro 16658
gen 16659
mp 486 16637 16660
= 12381 142
imp 16662 89
all 16663
imp 16664 89
imp 14022 123
imp 15172 16666
spec 139 281 16652
spec 16667 127 16668
* 671 629
s 16670
= 7 16671
imp 16672 89
all 16673
imp 16674 89
* 1 16671
+ 16676 5
= 800 16677
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 16675 16682
imp 16683 89
= 8 800
imp 16685 89
all 16686
imp 16687 89
imp 16684 16688
= 8 833
imp 16690 89
all 16691
imp 16692 89
imp 842 16693
all 16694
= 8 1671
imp 16696 89
all 16697
imp 16698 89
imp 15741 16699
all 16700
all 16701
spec 666 281 2408
spec 16702 479 16703
spec 16695 17 16704
spec 16689 1 16705
mp 14919 16706 2408
mp 16641 16669 16707
mp 16665 16708 2408
mp 478 16661 16709
imp 15033 16559
imp 1119 16711
all 16712
all 16713
imp 16714 89
all 16715
imp 16716 89
spec 16715 1 2408
= 5 479
imp 16719 89
= 775 629
imp 16721 89
all 16722
imp 16723 89
= 281 15853
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
imp 15852 16729
imp 16730 89
= 142 15853
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 15852 16736
imp 16737 89
imp 16731 16738
imp 16724 16739
= 479 15003
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
imp 15001 16745
imp 16746 89
imp 16589 16747
imp 1830 16748
all 16749
spec 16750 5 2408
spec 16740 1 16751
mp 793 16752 2408
* 413 1671
s 16754
= 7 16755
imp 16756 89
all 16757
imp 16758 89
* 1 16755
+ 16760 5
= 1831 16761
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
imp 16759 16766
imp 16767 89
imp 16768 16731
imp 16724 16769
imp 15057 16589
imp 1830 16771
all 16772
spec 16773 5 2408
spec 16770 1 16774
mp 793 16775 2408
mp 15010 16776 2408
mp 16275 16753 16777
intro 16778
spec 15174 479 15175
spec 15181 479 15182
mp 903 16781 2408
mp 10087 16780 16782
mp 16720 16783 2408
mp 793 16779 16784
mp 16179 2408 16785
intro 16786
* 6 800
s 16788
= 184 16789
imp 16790 89
all 16791
imp 16792 89
* 1 16789
+ 16794 17
= 142 16795
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
imp 16793 16800
imp 16801 89
subst 1242 5 479 2408 4532
* 899 833
s 16804
= 7 16805
imp 16806 89
all 16807
imp 16808 89
* 1 16805
+ 16810 5
= 1671 16811
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
imp 16809 16816
imp 16817 89
* 1115 800
s 16819
= 7 16820
imp 16821 89
all 16822
imp 16823 89
* 1 16820
+ 16825 5
= 142 16826
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 16824 16831
imp 16832 89
= 672 16805
imp 16834 89
all 16835
imp 16836 89
+ 16810 142
= 1671 16838
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 16837 16843
imp 16844 89
* 1115 1671
s 16846
= 2564 16847
imp 16848 89
all 16849
imp 16850 89
* 1 16847
+ 16852 479
= 1831 16853
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 16851 16858
imp 16859 89
= 7 16847
imp 16861 89
all 16862
imp 16863 89
+ 16852 5
= 1831 16865
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
imp 16864 16870
imp 16871 89
imp 16872 12744
imp 16860 16873
* 1934 1831
s 16875
= 184 16876
imp 16877 89
all 16878
imp 16879 89
* 1 16876
+ 16881 17
= 2730 16882
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
imp 16880 16887
imp 16888 89
= 7 16876
imp 16890 89
all 16891
imp 16892 89
+ 16881 5
= 2730 16894
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 16893 16899
imp 16900 89
imp 16901 119
imp 16889 16902
all 16903
* 413 2730
s 16905
= 184 16906
imp 16907 89
all 16908
imp 16909 89
* 1 16906
+ 16911 17
= 2805 16912
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 16910 16917
imp 16918 89
= 7 16906
imp 16920 89
all 16921
imp 16922 89
+ 16911 5
= 2805 16924
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
imp 16923 16929
imp 16930 89
imp 16931 119
imp 16919 16932
all 16933
all 16934
= 6066 573
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
imp 571 16940
imp 16941 89
= 6066 727
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
imp 726 16947
imp 16948 89
imp 16949 119
imp 16942 16950
all 16951
all 16952
all 16953
spec 740 833 2408
spec 16954 800 16955
spec 16935 479 16956
spec 16904 127 16957
spec 16874 1 16958
mp 16845 16959 2408
mp 16818 16960 2408
subst 16833 127 1 16961 2408
intro 16962
* 6 1671
s 16964
= 184 16965
imp 16966 89
all 16967
imp 16968 89
* 1 16965
+ 16970 17
= 1831 16971
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
imp 16969 16976
imp 16977 89
refl 479
law 16979
subst 2608 479 5 16803 16980
subst 16978 5 479 16981 2408
mp 16818 16963 16982
subst 16802 479 5 16803 16983
mp 16179 2408 16984
intro 16985
mp 16720 16787 16986
intro 16987
dne 16988
intro 16989
intro 16990
gen 16991
gen 16992
mp 16502 16718 16993
intro 16994
intro 16995
mp 16522 2408 2408
intro 16997
intro 16998
mp 16524 2408 16999
intro 17000
dne 17001
mp 16522 16996 17002
intro 17003
mp 16518 2408 2408
intro 17005
intro 17006
mp 16524 2408 17007
intro 17008
dne 17009
mp 16518 17004 17010
intro 17011
mp 16525 17012 2408
mp 16717 2408 17013
intro 17014
gen 17015
mp 16527 16710 17016
intro 17017
dne 17018
mp 16505 2408 17019
intro 17020
gen 17021
mp 16481 16498 17022
intro 17023
dne 17024
mp 16479 2408 17025
intro 17026
gen 17027
mp 16397 16468 17028
intro 17029
dne 17030
intro 17031
= 25 183
imp 17033 89
all 17034
imp 17035 89
imp 201 123
imp 17036 17037
spec 139 208 16652
spec 17038 17 17039
mp 117 17040 7294
mp 534 17041 2408
mp 394 17032 17042
intro 17043
intro 17044
gen 17045
mp 16416 16467 17046
mp 16400 16403 17047
intro 17048
intro 17049
intro 17050
gen 17051
gen 17052
gen 17053
gen 17054
mp 774 16391 17055
intro 17056
+ 581 5
= 17058 479
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
imp 726 17063
imp 17064 89
+ 581 17
= 17066 479
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 571 17071
imp 17072 89
= 775 3592
imp 17074 89
all 17075
imp 17076 89
* 3592 1
+ 17078 127
= 17079 281
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 17077 17084
imp 17085 89
= 7 3592
imp 17087 89
all 17088
imp 17089 89
+ 17078 5
= 17091 281
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 17090 17096
imp 17097 89
imp 17098 1454
imp 17086 17099
* 16532 1
+ 17101 17
= 17102 629
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
imp 16536 17107
imp 17108 89
= 7 16532
imp 17110 89
all 17111
imp 17112 89
+ 17101 5
= 17114 629
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
imp 17113 17119
imp 17120 89
imp 17121 119
imp 17109 17122
all 17123
= 697 800
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
imp 696 17129
imp 17130 89
= 419 800
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 417 17136
imp 17137 89
imp 17138 119
imp 17131 17139
all 17140
all 17141
spec 716 142 2408
spec 17142 266 17143
spec 17124 5 17144
spec 17100 1 17145
+ 16510 5
= 281 17147
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
imp 17090 17152
imp 17153 89
imp 17154 17098
* 624 1
+ 17156 5
= 17157 629
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
imp 628 17162
imp 17163 89
imp 638 17164
all 17165
= 800 273
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 271 17171
imp 17172 89
= 433 800
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
imp 271 17178
imp 17179 89
imp 17173 17180
all 17181
all 17182
spec 721 142 2408
spec 17183 127 17184
spec 17166 17 17185
spec 17155 5 17186
mp 580 17187 2408
mp 17073 17146 17188
spec 17155 1 17186
mp 734 17190 2408
mp 17065 17189 17191
intro 17192
intro 17193
gen 17194
gen 17195
gen 17196
gen 17197
gen 17198
mp 741 17057 17199
intro 17200
mp 271 2408 2408
intro 17202
intro 17203
mp 279 2408 17204
intro 17205
dne 17206
mp 271 2408 17207
mp 277 2408 2408
intro 17209
intro 17210
mp 279 2408 17211
intro 17212
dne 17213
spec 17068 1 2408
* 539 5
+ 17216 17
= 17217 1
subst 2488 142 273 2408 2494
= 17217 42
= 581 572
spec 66 267 2408
spec 17221 1 17222
refl 433
law 17224
subst 17220 432 272 17223 17225
subst 17218 273 142 17219 17226
mp 434 17215 17227
intro 17228
mp 17070 2408 17229
intro 17230
gen 17231
mp 276 17214 17232
intro 17233
dne 17234
mp 437 17208 17235
intro 17236
intro 17237
gen 17238
gen 17239
gen 17240
gen 17241
mp 722 17201 17242
intro 17243
imp 683 89
all 17245
+ 678 17
= 679 17247
= 4892 2503
= 142 127
imp 17249 17250
spec 11119 17 11120
spec 17251 678 17252
+ 13768 142
= 17254 1
= 281 1
* 673 1
+ 17257 127
+ 13768 127
= 17258 17259
imp 394 1454
imp 136 17261
spec 229 5 2408
spec 17262 1 17263
= 775 673
imp 17265 89
all 17266
imp 17267 89
= 672 899
imp 17269 89
all 17270
imp 17271 89
+ 1039 127
= 17273 281
+ 17257 142
= 17275 281
imp 17276 219
imp 17274 17277
imp 17272 17278
= 2564 1115
imp 17280 89
all 17281
imp 17282 89
+ 1849 142
= 17284 629
* 899 1
+ 17286 479
= 17287 629
imp 17288 219
imp 17285 17289
imp 17283 17290
all 17291
= 2628 1934
imp 17293 89
all 17294
imp 17295 89
+ 2629 479
= 17297 800
* 1115 1
+ 17299 17
= 17300 800
imp 17301 219
imp 17298 17302
imp 17296 17303
all 17304
all 17305
= 672 4417
imp 17307 89
all 17308
imp 17309 89
+ 2699 127
= 17311 833
* 1934 1
+ 17313 17
= 17314 833
imp 17315 219
imp 17312 17316
imp 17310 17317
all 17318
all 17319
all 17320
all 11049
spec 691 479 2408
spec 17322 142 17323
spec 17321 17 17324
spec 17306 127 17325
spec 17292 1 17326
spec 17279 5 17327
mp 17268 17328 2408
mp 683 17329 2408
mp 680 17330 2408
mp 123 17264 17331
= 2564 899
imp 17333 89
all 17334
imp 17335 89
= 17254 281
= 17258 281
imp 17338 394
imp 17337 17339
imp 17336 17340
= 2628 1115
imp 17342 89
all 17343
imp 17344 89
+ 1849 479
= 17346 629
+ 17286 142
= 17348 629
imp 17349 219
imp 17347 17350
imp 17345 17351
all 17352
= 11093 1934
imp 17354 89
all 17355
imp 17356 89
+ 2629 281
= 17358 800
imp 17359 17302
imp 17357 17360
all 17361
all 17362
spec 17321 127 17324
spec 17363 17 17364
spec 17353 5 17365
spec 17341 1 17366
mp 677 17367 2408
mp 680 17368 2408
mp 683 17369 2408
mp 219 17332 17370
subst 1242 5 1 17371 4532
subst 1153 1 5 17372 11279
refl 17247
law 17374
subst 17260 5 1 17373 17375
= 1 17273
refl 682
law 17378
subst 17377 682 479 2408 17379
subst 17256 682 17247 17376 17380
subst 17255 479 17247 17381 2408
mp 17248 17253 17382
mp 13612 2408 17383
intro 17384
gen 17385
mp 17246 2408 17386
intro 17387
dne 17388
mp 37 2408 17389
intro 17390
gen 17391
mp 700 2408 17392
intro 17393
dne 17394
intro 17395
mp 708 2408 2408
intro 17397
intro 17398
mp 710 2408 17399
intro 17400
dne 17401
mp 708 17396 17402
intro 17403
mp 417 2408 2408
intro 17405
intro 17406
mp 710 2408 17407
intro 17408
dne 17409
mp 417 17404 17410
intro 17411
mp 711 17412 2408
intro 17413
mp 701 2408 2408
intro 17415
intro 17416
mp 703 2408 17417
intro 17418
dne 17419
mp 701 17414 17420
intro 17421
intro 13164
intro 17423
mp 703 2408 17424
intro 17425
dne 17426
mp 696 17422 17427
intro 17428
mp 704 17429 2408
intro 17430
intro 17431
gen 17432
gen 17433
gen 17434
gen 17435
mp 717 17244 17436
intro 17437
s 17254
+ 17439 1
= 17440 17254
imp 17441 89
all 17442
imp 17443 89
spec 196 679 2408
+ 17273 1
= 17446 17254
imp 17447 89
all 17448
imp 17449 89
= 17440 17273
imp 17451 89
all 17452
imp 17453 89
+ 14205 479
s 17455
+ 17456 1
* 899 17
+ 17458 142
= 17457 17459
imp 17460 89
all 17461
imp 17462 89
+ 17459 1
= 17464 5
imp 17465 89
all 17466
imp 17467 89
= 17457 5
imp 17469 89
all 17470
imp 17471 89
imp 17468 17472
imp 17463 17473
* 1115 142
+ 17475 281
s 17476
+ 17477 1
= 17478 17
imp 17479 89
all 17480
imp 17481 89
= 17478 5
imp 17483 89
all 17484
imp 17485 89
imp 123 17486
imp 17482 17487
all 17488
s 679
spec 140 17490 2408
spec 17489 682 17491
spec 17474 679 17492
+ 13768 673
+ 17494 1
= 17495 17273
imp 17496 89
all 17497
imp 17498 89
= 17440 17494
imp 17500 89
all 17501
imp 17502 89
+ 14205 899
= 17457 17504
imp 17505 89
all 17506
imp 17507 89
+ 17504 1
= 17509 5
imp 17510 89
all 17511
imp 17512 89
imp 17513 17472
imp 17508 17514
+ 678 671
spec 17489 17516 17491
spec 17515 682 17517
+ 13768 671
+ 17519 1
= 17520 17494
imp 17521 89
all 17522
imp 17523 89
= 17440 17519
imp 17525 89
all 17526
imp 17527 89
+ 14205 673
= 17457 17529
imp 17530 89
all 17531
imp 17532 89
+ 17529 1
= 17534 5
imp 17535 89
all 17536
imp 17537 89
imp 17538 17472
imp 17533 17539
+ 678 413
spec 17489 17541 17491
spec 17540 17516 17542
= 17490 17541
= 17439 1
imp 17545 17472
spec 125 17490 2408
spec 17546 17541 17547
= 1 17519
addS 678 127
law 17550
refl 17541
law 17552
subst 17549 17541 17490 17551 17553
mp 17544 17548 17554
mp 17528 17543 17555
+ 13768 1
= 17557 13768
imp 17558 89
all 17559
imp 17560 89
+ 14205 1
= 17562 14205
imp 17563 89
all 17564
imp 17565 89
+ 14205 5
= 17534 17567
imp 17568 89
all 17569
imp 17570 89
imp 11181 17571
imp 17566 17572
+ 17475 1
= 17574 17475
imp 17575 89
all 17576
imp 17577 89
+ 17475 17
+ 17579 1
+ 17475 5
= 17580 17581
imp 17582 89
all 17583
imp 17584 89
imp 123 17585
imp 17578 17586
all 17587
+ 15389 1
= 17589 127
imp 17590 89
all 17591
imp 17592 89
+ 15389 17
+ 17594 1
= 17595 150
imp 17596 89
all 17597
imp 17598 89
imp 123 17599
imp 17593 17600
all 17601
all 17602
spec 159 678 2408
spec 17603 678 17604
spec 17588 413 17605
spec 17573 671 17606
spec 107 678 2408
mp 17561 17607 17608
mp 677 17609 2408
mp 17524 17556 17610
mp 17503 17518 17611
+ 1039 1
= 17613 17273
imp 17614 89
all 17615
imp 17616 89
= 17495 1039
imp 17618 89
all 17619
imp 17620 89
= 17509 17458
imp 17622 89
all 17623
imp 17624 89
+ 17458 1
= 17626 5
imp 17627 89
all 17628
imp 17629 89
imp 17630 17513
imp 17625 17631
+ 17475 1115
+ 17633 1
= 17634 17
imp 17635 89
all 17636
imp 17637 89
= 17634 5
imp 17639 89
all 17640
imp 17641 89
imp 123 17642
imp 17638 17643
all 17644
spec 140 17516 2408
spec 17645 681 17646
spec 17632 682 17647
* 673 183
+ 17649 1
= 17650 1039
imp 17651 89
all 17652
imp 17653 89
= 17495 17649
imp 17655 89
all 17656
imp 17657 89
* 899 413
= 17509 17659
imp 17660 89
all 17661
imp 17662 89
+ 17659 1
= 17664 5
imp 17665 89
all 17666
imp 17667 89
imp 17668 17513
imp 17663 17669
* 671 6
spec 17645 17671 17646
spec 17670 681 17672
= 17516 17671
= 17494 1
imp 17675 17513
spec 125 17516 2408
spec 17676 17671 17677
= 1 17649
mulS 671 5
law 17680
refl 17671
law 17682
subst 17679 17671 17516 17681 17683
mp 17674 17678 17684
mp 17658 17673 17685
= 17664 1849
imp 17687 89
all 17688
imp 17689 89
imp 7285 17690
imp 14204 17691
= 11093 1115
imp 17693 89
all 17694
imp 17695 89
* 1115 17
+ 17697 1
= 17698 2629
imp 17699 89
all 17700
imp 17701 89
imp 123 17702
imp 17696 17703
all 17704
= 15289 127
imp 17706 89
all 17707
imp 17708 89
* 1934 17
+ 17710 1
= 17711 163
imp 17712 89
all 17713
imp 17714 89
imp 123 17715
imp 17709 17716
all 17717
all 17718
spec 172 671 2408
spec 17719 671 17720
spec 17705 6 17721
spec 17692 1 17722
mp 14200 17723 14243
mp 201 17724 2408
mp 17654 17686 17725
mp 17621 17648 17726
= 682 682
spec 17615 17 2408
mp 17728 17729 17379
intro 17730
mp 17617 17727 17731
mp 17499 17612 17732
mp 17454 17493 17733
= 682 679
= 17273 1
imp 17736 17468
spec 125 682 2408
spec 17737 679 17738
= 1 17254
refl 679
law 17741
subst 17740 679 479 2408 17742
subst 17736 479 679 17743 2408
mp 17735 17739 17744
mp 17450 17734 17745
mp 17444 17445 17746
intro 17747
imp 219 89
spec 669 1 2408
spec 668 5 17750
mp 17749 17751 2408
mp 201 17748 17752
intro 17753
dne 17754
intro 17755
intro 17756
intro 17757
gen 17758
gen 17759
gen 17760
gen 17761
gen 17762
gen 17763
mp 692 17438 17764
intro 17765
imp 1153 89
spec 225 1 2408
spec 224 5 17768
mp 219 17769 12875
imp 1454 136
spec 125 5 2408
spec 17771 1 17772
subst 1153 1 5 2408 11279
mp 119 17773 17774
mp 123 2408 17775
intro 17776
mp 17767 17770 17777
intro 17778
gen 17779
gen 17780
mp 670 17766 17781
intro 17782
+ 5 272
= 17784 142
spec 10080 272 2408
* 5 539
+ 17 17787
= 17788 1
spec 2532 272 2533
subst 17789 273 142 17219 17790
mp 17785 17786 17791
intro 17792
mp 10082 2408 17793
intro 17794
gen 17795
mp 276 17214 17796
intro 17797
dne 17798
intro 17799
gen 17800
gen 17801
gen 17802
gen 17803
mp 667 17783 17804
intro 17805
s 11073
* 17807 1
* 3592 17
s 17809
= 17808 17810
imp 17811 89
all 17812
imp 17813 89
imp 1406 17814
all 17815
imp 17816 89
all 17817
imp 219 483
imp 359 17819
all 17820
* 6 281
s 17822
* 17823 1
* 14906 17
s 17825
= 17824 17826
imp 17827 89
all 17828
imp 17829 89
imp 534 17830
all 17831
imp 17832 89
all 17833
imp 17834 89
imp 17821 17835
imp 474 17836
spec 553 17 2408
spec 17837 5 17838
mp 604 17839 2408
mp 611 17840 2408
+ 16510 127
= 5 17842
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
imp 17077 17847
imp 17848 89
imp 809 16179
imp 793 17850
all 17851
all 17852
imp 17853 89
imp 17849 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
s 17216
* 538 479
+ 17861 17
* 17860 17862
+ 479 17863
= 17864 573
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
imp 571 17869
imp 17870 89
* 16532 127
s 17872
* 16531 629
+ 17874 142
* 17873 17875
+ 629 17876
= 17877 631
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
imp 628 17882
imp 17883 89
imp 638 17884
imp 622 17885
all 17886
all 17887
imp 17888 89
imp 17871 17889
imp 17890 89
s 432
* 266 142
+ 17893 5
* 17892 17894
+ 142 17895
spec 17857 17896 2408
= 25 538
imp 17898 89
all 17899
imp 17900 89
imp 136 15180
spec 190 5 2408
spec 17902 266 17903
= 143 538
imp 17905 89
all 17906
imp 17907 89
imp 7339 136
imp 10991 17909
= 143 17
imp 17911 89
all 17912
imp 17913 89
imp 123 745
imp 17914 17915
all 17916
spec 140 5 2408
spec 17917 127 17918
spec 17910 266 17919
mp 9996 17920 2408
+ 14795 1
= 17922 538
imp 17923 89
all 17924
imp 17925 89
= 143 14795
imp 17927 89
all 17928
imp 17929 89
* 51 479
= 4577 17931
imp 17932 89
all 17933
imp 17934 89
+ 17931 1
= 17936 5
imp 17937 89
all 17938
imp 17939 89
imp 17940 7339
imp 17935 17941
= 4589 17
imp 17943 89
all 17944
imp 17945 89
imp 123 7162
imp 17946 17947
all 17948
spec 140 127 2408
spec 17949 2509 17950
spec 17942 266 17951
= 127 2509
spec 12745 2509 12746
= 1 14795
spec 56 127 2408
refl 2509
law 17957
subst 17955 2509 127 17956 17958
mp 17953 17954 17959
mp 17930 17952 17960
= 143 142
imp 17962 89
all 17963
imp 17964 89
= 17936 678
imp 17966 89
all 17967
imp 17968 89
imp 7339 17969
imp 10948 17970
= 246 673
imp 17972 89
all 17973
imp 17974 89
+ 2507 1
= 17976 1039
imp 17977 89
all 17978
imp 17979 89
imp 123 17980
imp 17975 17981
all 17982
= 17976 163
imp 17984 89
all 17985
imp 17986 89
imp 123 17987
imp 604 17988
all 17989
all 17990
spec 172 51 2408
spec 17991 183 17992
spec 17983 127 17993
spec 17971 127 17994
spec 350 17 2408
mp 10944 17995 17996
spec 107 127 2408
mp 17965 17997 17998
mp 17926 17961 17999
mp 17908 17921 18000
mp 17901 17904 18001
mp 571 2408 18002
* 1 17894
+ 18004 142
* 18005 267
+ 18006 5
= 17896 18007
spec 17866 18005 2408
s 581
* 18010 17862
+ 479 18011
* 1 17862
+ 18013 479
* 18014 539
+ 18015 17
= 18012 18016
s 17078
* 3591 281
+ 18019 5
* 18018 18020
+ 281 18021
* 1 18020
+ 18023 281
* 18024 3592
+ 18025 5
= 18022 18026
all 18027
s 17101
* 16531 17
+ 18030 5
* 18029 18031
+ 17 18032
* 1 18031
+ 18034 17
* 18035 16532
+ 18036 5
= 18033 18037
all 18038
all 18039
spec 566 266 2408
spec 18040 142 18041
spec 18028 5 18042
spec 18017 1 18043
mp 18008 18009 18044
intro 18045
mp 17868 18003 18046
intro 18047
mp 17871 2408 18048
= 17156 17876
imp 18050 89
all 18051
imp 18052 89
* 15716 1
= 18054 5
imp 18055 89
all 18056
imp 18057 89
+ 800 5
= 18059 15753
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 15752 18064
imp 18065 89
imp 18058 18066
imp 15760 18067
+ 18019 127
* 17810 18069
= 184 15762
imp 18071 89
all 18072
imp 18073 89
+ 15767 17
= 833 18075
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
imp 18074 18080
imp 18081 89
* 15762 1
= 18083 5
imp 18084 89
all 18085
imp 18086 89
+ 833 5
= 18088 18075
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
imp 18074 18093
imp 18094 89
imp 18087 18095
imp 18082 18096
all 18097
= 184 16283
imp 18099 89
all 18100
imp 18101 89
+ 16288 17
= 1671 18103
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
imp 18102 18108
imp 18109 89
* 16283 1
= 18111 5
imp 18112 89
all 18113
imp 18114 89
+ 1671 5
= 18116 18103
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18102 18121
imp 18122 89
imp 18115 18123
imp 18110 18124
all 18125
all 18126
= 1831 573
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
imp 571 18132
imp 18133 89
+ 1831 5
= 18135 573
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
imp 571 18140
imp 18141 89
imp 585 18142
imp 18134 18143
all 18144
all 18145
all 18146
spec 599 281 2408
spec 18147 479 18148
spec 18127 5 18149
spec 18098 1 18150
spec 18068 18070 18151
mp 638 18152 2408
= 17156 17873
imp 18154 89
all 18155
imp 18156 89
* 899 629
s 18158
* 18159 142
s 18160
= 18054 18161
imp 18162 89
all 18163
imp 18164 89
* 18161 5
= 18054 18166
imp 18167 89
all 18168
imp 18169 89
imp 18165 18170
= 18083 17
imp 18172 89
all 18173
imp 18174 89
= 18083 69
imp 18176 89
all 18177
imp 18178 89
imp 18175 18179
all 18180
spec 379 17807 2408
spec 18181 17810 18182
spec 18171 18069 18183
* 6 629
s 18185
* 18186 1
= 18187 18161
imp 18188 89
all 18189
imp 18190 89
imp 5948 18191
spec 18192 5 2408
mp 622 18193 2408
mp 18157 18184 18194
mp 18053 18153 18195
intro 18196
intro 18197
gen 18198
gen 18199
mp 17888 18049 18200
intro 18201
mp 17891 17897 18202
intro 18203
mp 17859 2408 18204
intro 18205
gen 18206
mp 17818 17841 18207
intro 18208
dne 18209
intro 18210
intro 18211
intro 18212
gen 18213
gen 18214
gen 18215
gen 18216
mp 662 17806 18217
intro 18218
mp 571 2408 2408
intro 18220
intro 18221
mp 579 2408 18222
intro 18223
dne 18224
mp 571 2408 18225
mp 577 2408 2408
intro 18227
intro 18228
mp 579 2408 18229
intro 18230
dne 18231
+ 281 17
= 18233 17842
imp 18234 89
all 18235
imp 18236 89
= 17078 17
imp 18238 89
all 18239
+ 16537 142
= 4276 18241
imp 18242 89
all 18243
imp 18244 89
* 8 3592
+ 18246 127
= 18233 18247
spec 18243 8 2408
* 18 16532
+ 18250 142
= 2503 18251
* 5 3592
+ 18253 127
subst 2666 281 18254 2408 8607
* 17 16532
+ 18256 142
+ 18257 1
= 18258 18251
* 16532 5
= 1 18260
refl 17078
law 18262
subst 18261 17078 17 2408 18263
subst 1222 17 17078 18264 5465
+ 18257 18260
= 18266 1
* 1 2411
* 5 2411
* 5 479
+ 18270 127
+ 18269 18271
+ 5 18272
+ 9776 18273
+ 18268 18274
+ 1 18275
= 1 18251
= 18251 1
+ 18269 18270
+ 5 18279
+ 9776 18280
+ 18268 18281
+ 1 18282
+ 18283 127
* 5 7796
* 17 7796
+ 18286 11775
+ 17 18287
+ 11907 18288
+ 18285 18289
+ 5 18290
+ 18291 142
= 18292 1
+ 18282 127
+ 1 18294
+ 18290 142
+ 5 18296
= 18297 8
= 18296 1
+ 18281 127
+ 18268 18300
+ 18289 142
+ 18285 18302
+ 18285 1
= 18303 18304
= 18302 1
+ 18280 127
+ 9776 18307
+ 18288 142
+ 11907 18309
+ 11907 1
= 18310 18311
= 18309 1
+ 18279 127
+ 5 18314
+ 18287 142
+ 17 18316
= 18317 25
+ 18287 1
+ 11775 1
+ 18286 18320
= 18319 18321
* 281 629
* 127 18323
+ 18324 5
+ 18325 1
+ 18324 8
= 18326 18327
all 18328
spec 23 18269 2408
spec 18329 18270 18330
spec 18322 127 18331
refl 18315
law 18333
subst 18318 18314 18272 18332 18334
+ 18288 1
+ 17 18319
= 18336 18337
= 174 5617
all 18339
spec 23 5 2408
spec 18340 18279 18341
spec 18338 127 18342
subst 18313 18315 18273 18335 18343
refl 18308
law 18345
subst 18312 18307 18273 18344 18346
+ 18289 1
+ 11907 18336
= 18348 18349
+ 11909 5
+ 18351 1
+ 11909 8
= 18352 18353
all 18354
spec 23 9776 2408
spec 18355 18280 18356
spec 18350 127 18357
subst 18306 18308 18274 18347 18358
refl 18301
law 18360
subst 18305 18300 18274 18359 18361
+ 18290 1
+ 18285 18348
= 18363 18364
* 17 18323
+ 18366 5
+ 18367 1
+ 18366 8
= 18368 18369
all 18370
spec 23 18268 2408
spec 18371 18281 18372
spec 18365 127 18373
subst 18299 18301 18275 18362 18374
refl 18295
law 18376
subst 18298 18294 18275 18375 18377
+ 18291 1
+ 5 18363
= 18379 18380
spec 22 18282 4936
spec 18381 127 18382
subst 18293 18295 18276 18378 18383
= 18251 4892
= 18250 1
+ 2411 479
+ 51 18387
* 13 18388
+ 7796 281
+ 51 18390
* 2984 18391
= 18392 1
+ 18268 9776
+ 1 18394
+ 18395 18280
+ 18285 11907
+ 5 18397
+ 18398 18288
= 18399 1
+ 18394 18280
+ 1 18401
+ 18397 18288
+ 5 18403
= 18404 8
+ 18397 1
+ 18285 18311
= 18406 18407
spec 18371 9776 18372
spec 18408 18280 18409
refl 18402
law 18411
subst 18405 18401 18282 18410 18412
+ 18398 1
+ 5 18406
= 18414 18415
spec 22 18394 4936
spec 18416 18280 18417
subst 18400 18402 18283 18413 18418
* 1 18388
* 5 18388
+ 18420 18421
* 5 18391
* 17 18391
+ 18423 18424
= 18425 1
+ 18395 18421
+ 18398 18424
= 18428 18414
= 18424 1
* 5 18387
+ 5650 18431
* 17 18390
+ 9325 18433
= 18434 1
+ 5 18431
+ 17 18433
= 18437 25
+ 7796 1
* 17 18439
+ 18286 70
= 18440 18441
* 127 8
+ 163 368
= 18443 18444
all 18445
spec 74 5 2408
spec 18446 2411 18447
spec 18442 479 18448
refl 18436
law 18450
subst 18438 18431 18279 18449 18451
+ 1 18433
= 18434 18453
spec 53 5 2408
refl 18432
law 18456
subst 18454 5650 5 18455 18457
subst 18435 18436 18280 18452 18458
* 17 246
+ 9325 70
= 18460 18461
spec 18446 51 18447
spec 18462 18387 18463
subst 18430 18432 18280 18459 18464
refl 18427
law 18466
subst 18429 18421 18280 18465 18467
+ 1 18424
= 18425 18469
= 18423 1
* 1 18387
+ 52 18472
* 5 18390
+ 5650 18474
= 18475 1
+ 1 18472
+ 5 18474
= 18478 8
* 5 18439
+ 18285 59
= 18480 18481
spec 73 2411 5660
spec 18482 479 18483
refl 18477
law 18485
subst 18479 18472 18394 18484 18486
+ 1 18474
= 18475 18488
refl 18473
law 18490
subst 18489 52 1 5653 18491
subst 18476 18477 18395 18487 18492
spec 5659 18387 5661
subst 18471 18473 18395 18493 18494
refl 18422
law 18496
subst 18470 18420 18395 18495 18497
subst 18426 18427 18396 18468 18498
* 2984 1
+ 59 70
= 18500 18501
spec 80 1 2408
spec 79 5 18503
spec 18502 18388 18504
subst 18393 18422 18396 18499 18505
subst 18393 18396 18283 18419 18506
* 13 3592
* 2984 16532
= 18509 18500
= 16532 1
+ 18387 51
+ 18390 51
= 18513 1
+ 51 479
+ 2411 18515
+ 7796 246
+ 51 18439
= 18517 18518
+ 18323 8
+ 18323 1
+ 5 18521
= 18520 18522
all 18523
spec 34 2411 2408
spec 18524 51 18525
spec 18519 479 18526
+ 2411 4638
+ 281 51
+ 7796 18529
= 18530 18439
spec 12253 51 12254
refl 18528
law 18533
subst 18531 4638 18515 18532 18534
+ 18390 1
+ 7796 4589
= 18536 18537
+ 18323 5
+ 18539 1
= 18540 18520
all 18541
spec 23 2411 2408
spec 18542 479 18543
spec 18538 51 18544
subst 18514 18528 18516 18535 18545
subst 18514 18516 18388 18527 18546
s 18387
= 1 18513
+ 18387 0
s 18550
+ 18390 0
s 18552
= 18553 208
add0 18387
law 18555
refl 18551
law 18557
subst 18554 18550 18387 18556 18558
addS 18387 0
law 18560
subst 18514 18551 18548 18559 18561
refl 18512
law 18563
subst 18549 18512 18548 18562 18564
= 16532 208
= 16531 1
* 4624 479
* 18515 281
= 18569 1
+ 479 2411
spec 12253 2411 12254
+ 17931 2411
* 51 281
+ 18574 7796
+ 1 7796
= 18575 18576
spec 56 479 2408
refl 18573
law 18579
subst 18577 17931 479 18578 18580
* 18515 1
+ 55 1311
= 18582 18583
spec 2523 142 2524
spec 18584 479 18585
subst 18570 18573 18571 18581 18586
subst 18570 18571 18387 18572 18587
= 16531 11796
= 673 1
= 1 4638
= 4638 1
+ 142 0
s 18593
= 3987 208
add0 142
law 18596
refl 18594
law 18598
subst 18595 18593 142 18597 18599
addS 142 0
law 18601
subst 18592 18594 671 18600 18602
refl 4636
law 18604
subst 18591 4636 671 18603 18605
subst 18590 4636 4624 4641 18606
refl 3591
law 18608
subst 18589 671 4624 18607 18609
subst 18567 18568 18387 18588 18610
refl 3592
law 18612
subst 18566 3591 18387 18611 18613
subst 18511 18548 18512 18565 18614
subst 18511 18512 18388 18547 18615
refl 18508
law 18617
subst 18510 3592 18388 18616 18618
= 18250 16537
refl 18246
law 18621
subst 18620 8 13 5758 18622
subst 18386 18508 18389 18619 18623
subst 18386 18389 18283 18507 18624
refl 18247
law 18626
subst 18385 18246 18283 18625 18627
subst 18278 18284 18276 18384 18628
subst 18277 18247 18276 18629 18627
+ 18273 18395
+ 11775 142
+ 18286 18632
+ 17 18633
+ 18634 18398
= 18635 1
+ 9776 18272
+ 18268 18637
+ 1 18638
+ 5 18639
+ 11907 18633
+ 18285 18641
+ 5 18642
+ 17 18643
= 18644 1
+ 5 18638
+ 1 18646
+ 17 18642
+ 5 18648
= 18649 8
= 18648 1
+ 5 18637
+ 18268 18652
+ 17 18641
+ 18285 18654
= 18655 18304
+ 17 18311
+ 11907 25
= 18657 18658
spec 5620 9776 5621
spec 18659 18272 18660
refl 18653
law 18662
subst 18656 18652 18274 18661 18663
+ 17 18304
+ 18285 25
= 18665 18666
spec 5620 18268 5621
spec 18667 18637 18668
subst 18651 18653 18275 18664 18669
refl 18647
law 18671
subst 18650 18646 18275 18670 18672
spec 32 18638 5622
subst 18645 18647 18276 18673 18674
+ 18272 18395
+ 5 18676
+ 18633 18398
+ 17 18678
= 18679 25
= 18678 1
+ 9776 18271
+ 18268 18682
+ 1 18683
+ 18269 18684
+ 11907 18632
+ 18285 18686
+ 5 18687
+ 18286 18688
= 18689 1
+ 18269 18683
+ 1 18691
+ 18286 18687
+ 5 18693
= 18694 8
= 18693 1
+ 18269 18682
+ 18268 18697
+ 18286 18686
+ 18285 18699
= 18700 18304
+ 18286 18311
+ 18286 1
+ 11907 18703
= 18702 18704
+ 18324 1
+ 5 18706
= 18327 18707
all 18708
spec 34 18269 2408
spec 18709 9776 18710
spec 18705 18271 18711
refl 18698
law 18713
subst 18701 18697 18637 18712 18714
+ 18286 18304
+ 18285 18703
= 18716 18717
spec 18709 18268 18710
spec 18718 18682 18719
subst 18696 18698 18638 18715 18720
refl 18692
law 18722
subst 18695 18691 18638 18721 18723
+ 18286 8
+ 5 18703
= 18725 18726
spec 18709 1 18710
spec 18727 18683 18728
subst 18690 18692 18639 18724 18729
+ 18271 18395
+ 18269 18731
+ 18632 18398
+ 18286 18733
= 18734 18703
= 18733 1
+ 9776 127
+ 18268 18737
+ 1 18738
+ 18270 18739
+ 11907 142
+ 18285 18741
+ 5 18742
+ 11775 18743
= 18744 1
+ 18270 18738
+ 1 18746
+ 11775 18742
+ 5 18748
= 18749 8
= 18748 1
+ 18270 18737
+ 18268 18752
+ 11775 18741
+ 18285 18754
= 18755 18304
+ 11775 18311
+ 11907 18320
= 18757 18758
+ 3402 8
+ 3402 1
+ 5 18761
= 18760 18762
all 18763
spec 34 18270 2408
spec 18764 9776 18765
spec 18759 127 18766
refl 18753
law 18768
subst 18756 18752 18682 18767 18769
+ 11775 18304
+ 18285 18320
= 18771 18772
spec 18764 18268 18765
spec 18773 18737 18774
subst 18751 18753 18683 18770 18775
refl 18747
law 18777
subst 18750 18746 18683 18776 18778
+ 11775 8
+ 5 18320
= 18780 18781
spec 18764 1 18765
spec 18782 18738 18783
subst 18745 18747 18684 18779 18784
+ 127 18395
+ 18270 18786
+ 142 18398
+ 11775 18788
= 18789 18320
= 18788 1
+ 127 18394
+ 1 18792
+ 142 18397
+ 5 18794
= 18795 8
= 18794 1
+ 127 9776
+ 18268 18798
+ 142 11907
+ 18285 18800
= 18801 18304
spec 4893 9776 4894
refl 18799
law 18804
subst 18802 18798 18737 18803 18805
+ 142 18304
+ 18285 143
= 18807 18808
spec 4905 18268 4906
spec 18809 9776 18810
subst 18797 18799 18738 18806 18811
refl 18793
law 18813
subst 18796 18792 18738 18812 18814
spec 4905 1 4906
spec 4631 18394 18816
subst 18791 18793 18739 18815 18817
refl 18787
law 18819
subst 18790 18786 18739 18818 18820
+ 18632 1
+ 11775 143
= 18822 18823
+ 3402 5
+ 18825 1
= 18826 18760
all 18827
spec 23 18270 2408
spec 18828 127 18829
spec 18824 18395 18830
subst 18736 18787 18740 18821 18831
subst 18736 18740 18684 18785 18832
refl 18732
law 18834
subst 18735 18731 18684 18833 18835
+ 18633 1
+ 18286 18822
= 18837 18838
spec 18329 18271 18330
spec 18839 18395 18840
subst 18681 18732 18685 18836 18841
subst 18681 18685 18639 18730 18842
refl 18677
law 18844
subst 18680 18676 18639 18843 18845
+ 18634 1
+ 17 18837
= 18847 18848
spec 18340 18272 18341
spec 18849 18395 18850
subst 18636 18677 18640 18846 18851
subst 18636 18640 18276 18675 18852
+ 18273 17078
+ 18634 18260
= 18855 18847
= 18260 1
* 18388 1
* 18391 5
= 18859 1
* 18387 1
+ 55 18861
* 18390 5
+ 247 18863
= 18864 1
+ 1 18861
+ 5 18863
= 18867 8
= 18863 1
+ 9825 1311
* 7796 5
+ 18871 2776
= 18872 1
+ 18268 1311
+ 18285 2776
= 18875 18304
= 2615 11796
spec 66 479 2408
spec 18877 1 18878
refl 18874
law 18880
subst 18876 1311 9776 18879 18881
= 18872 12895
= 18871 1
* 142 9776
* 479 11907
= 18886 1
* 6778 479
* 18270 1
* 5 1311
= 18889 18890
spec 85 142 9895
spec 18891 479 18892
* 1344 479
* 1309 281
= 18895 11796
spec 9777 1 9778
refl 18894
law 18898
subst 18896 1344 6778 18897 18899
= 1 18895
spec 13278 1 13279
spec 9810 479 18902
subst 18901 18894 18885 18903 18899
subst 18887 18894 18888 18900 18904
subst 18887 18888 18268 18893 18905
* 479 2776
= 18907 1311
refl 9826
law 18909
subst 18908 1311 9776 18879 18910
* 7796 1
* 479 2615
= 18912 18913
spec 13278 479 13279
spec 18914 1 18915
subst 18884 9826 18885 18911 18916
subst 18884 18885 18268 18906 18917
refl 18870
law 18919
subst 18883 9825 18268 18918 18920
subst 18873 18874 18394 18882 18921
* 18390 1
+ 18912 2615
= 18923 18924
* 18539 1
* 18323 1
+ 18927 59
= 18926 18928
all 18929
spec 80 2411 2408
spec 18930 479 18931
spec 18925 1 18932
subst 18869 18870 18394 18922 18933
refl 18866
law 18935
subst 18868 18861 18394 18934 18936
+ 1 18863
= 18864 18938
spec 56 1 2408
refl 18862
law 18941
subst 18939 55 1 18940 18942
subst 18865 18866 18395 18937 18943
* 18391 1
+ 55 18923
= 18945 18946
spec 2523 18387 2524
spec 18947 1 18948
subst 18860 18862 18395 18944 18949
= 18260 64
subst 18951 3592 18388 18616 18263
subst 18857 18858 18395 18950 18952
refl 18854
law 18954
subst 18856 17078 18395 18953 18955
+ 1 18260
= 18266 18957
= 18257 1
= 18257 4892
= 18256 1
= 18256 70
refl 18253
law 18963
subst 18962 3592 18388 18616 18964
subst 18961 18421 18280 18465 18965
refl 18254
law 18967
subst 18960 18253 18280 18966 18968
subst 18959 18307 18273 18344 18969
+ 18254 17078
refl 18971
law 18972
subst 18958 18254 18273 18970 18973
subst 18267 18854 18631 18956 18974
subst 18267 18631 18276 18853 18975
subst 18267 18276 18247 18630 18976
subst 18259 17078 17 18265 18977
subst 18252 18254 281 18255 18978
mp 18248 18249 18979
intro 18980
mp 18245 2408 18981
intro 18982
gen 18983
mp 18240 2408 18984
intro 18985
dne 18986
mp 18237 2408 18987
intro 18988
gen 18989
mp 576 18232 18990
intro 18991
dne 18992
mp 590 18226 18993
intro 18994
intro 18995
intro 18996
gen 18997
gen 18998
gen 18999
gen 19000
gen 19001
mp 600 18219 19002
intro 19003
* 776 1439
+ 127 19005
= 19006 1
* 1 3621
* 127 127
* 17 19009
* 1 19010
+ 17 1575
+ 5 19012
+ 19011 19013
+ 9878 19014
+ 19008 19015
+ 64 19016
* 5 1439
+ 19018 127
* 19019 671
+ 19020 17
= 1 19021
= 19021 1
+ 19011 19012
+ 9878 19024
+ 19008 19025
+ 64 19026
+ 19027 5
* 5 1570
* 142 142
* 127 19030
* 5 19031
+ 127 2231
+ 19032 19033
+ 9781 19034
+ 19029 19035
+ 2473 19036
+ 19037 17
= 19038 1
+ 19026 5
+ 64 19040
+ 19036 17
+ 2473 19042
= 19043 5732
= 19042 1
+ 19025 5
+ 19008 19046
+ 19035 17
+ 19029 19048
+ 19029 1
= 19049 19050
= 19048 1
+ 19024 5
+ 9878 19053
+ 19034 17
+ 9781 19055
+ 9781 1
= 19056 19057
= 19055 1
+ 19012 5
+ 19011 19060
+ 19033 17
+ 19032 19062
+ 19032 1
= 19063 19064
= 19062 1
+ 5 1575
+ 17 19067
+ 127 25
+ 17 128
= 19069 19070
spec 4632 5 4633
spec 19071 1575 19072
+ 17 5773
+ 2231 17
+ 127 19075
= 19076 128
+ 2231 1
+ 1 2231
= 19078 19079
spec 15 1575 2408
spec 19080 5 19081
refl 19074
law 19083
subst 19077 5773 19067 19082 19084
+ 19033 1
+ 127 19078
= 19086 19087
spec 4651 1575 4652
spec 19088 5 19089
subst 19066 19074 19068 19085 19090
subst 19066 19068 19013 19073 19091
refl 19061
law 19093
subst 19065 19060 19013 19092 19094
+ 19034 1
+ 19032 19086
= 19096 19097
* 479 479
* 142 19099
* 17 19100
+ 19101 5
+ 19102 1
+ 19101 8
= 19103 19104
all 19105
spec 23 19011 2408
spec 19106 19012 19107
spec 19098 5 19108
subst 19059 19061 19014 19095 19109
refl 19054
law 19111
subst 19058 19053 19014 19110 19112
+ 19035 1
+ 9781 19096
= 19114 19115
* 17 2411
+ 19117 5
+ 19118 1
+ 19117 8
= 19119 19120
all 19121
spec 23 9878 2408
spec 19122 19024 19123
spec 19116 5 19124
subst 19052 19054 19015 19113 19125
refl 19047
law 19127
subst 19051 19046 19015 19126 19128
+ 19036 1
+ 19029 19114
= 19130 19131
* 17 2234
+ 19133 5
+ 19134 1
+ 19133 8
= 19135 19136
all 19137
spec 23 19008 2408
spec 19138 19025 19139
spec 19132 5 19140
subst 19045 19047 19016 19129 19141
refl 19041
law 19143
subst 19044 19040 19016 19142 19144
+ 19037 1
+ 2473 19130
= 19146 19147
spec 5776 19026 5777
spec 19148 5 19149
subst 19039 19041 19017 19145 19150
= 19021 42
= 19020 1
+ 9878 17
+ 64 19154
* 19155 4571
+ 9781 127
+ 2473 19157
* 19158 4624
= 19159 1
+ 64 19008
+ 19161 19025
+ 2473 19029
+ 19163 1
+ 2473 19050
= 19164 19165
spec 5776 19008 5777
spec 19166 19025 19167
* 64 4571
* 19154 4571
+ 19169 19170
* 2473 4624
* 19157 4624
+ 19172 19173
= 19174 1
+ 19161 19170
+ 19163 19173
= 19177 19164
= 19173 1
+ 9878 19011
+ 19180 19012
+ 9781 19032
+ 19182 1
+ 9781 19064
= 19183 19184
spec 19122 19011 19123
spec 19185 19012 19186
* 9878 4571
* 17 4571
+ 19188 19189
* 9781 4624
* 127 4624
+ 19191 19192
= 19193 1
+ 19180 19189
+ 19182 19192
= 19196 19183
= 19192 1
+ 9325 1575
* 127 51
+ 19200 2231
= 19201 19079
refl 19199
law 19203
subst 19202 9325 17 9326 19204
* 127 246
+ 19200 368
= 19206 19207
= 5142 5147
all 19209
spec 74 17 2408
spec 19210 51 19211
spec 19208 127 19212
subst 19198 19199 19012 19205 19213
refl 19195
law 19215
subst 19197 19189 19012 19214 19216
+ 1 19192
= 19193 19218
= 19191 1
* 9878 51
* 9878 127
+ 19221 19222
* 9781 51
* 9781 142
+ 19224 19225
= 19226 1
+ 9878 19222
+ 9781 19225
= 19229 19057
= 19225 1
* 1575 127
* 1 19232
* 2231 142
* 5 19234
= 19235 59
spec 9947 127 9948
refl 19233
law 19238
subst 19236 19232 19010 19237 19239
* 9781 1
* 5 9945
= 19241 19242
spec 85 1575 9895
spec 19243 127 19244
subst 19231 19233 19011 19240 19245
refl 19228
law 19247
subst 19230 19222 19011 19246 19248
+ 1 19225
= 19226 19250
spec 53 9878 2408
refl 19223
law 19253
subst 19251 19221 9878 19252 19254
subst 19227 19228 19180 19249 19255
* 9781 246
+ 19224 19241
= 19257 19258
* 19117 8
* 19117 5
* 19117 1
+ 19261 19262
= 19260 19263
all 19264
spec 74 9878 2408
spec 19265 51 19266
spec 19259 127 19267
subst 19220 19223 19180 19256 19268
refl 19190
law 19270
subst 19219 19188 19180 19269 19271
subst 19194 19195 19181 19217 19272
* 19157 1
+ 19241 368
= 19274 19275
* 19118 1
+ 19262 59
= 19277 19278
all 19279
spec 80 9878 2408
spec 19280 17 19281
spec 19276 4571 19282
subst 19179 19190 19181 19273 19283
subst 19179 19181 19025 19187 19284
refl 19176
law 19286
subst 19178 19170 19025 19285 19287
+ 1 19173
= 19174 19289
= 19172 1
* 64 51
* 64 127
+ 19292 19293
* 2473 51
* 2473 142
+ 19295 19296
= 19297 1
+ 64 19293
+ 2473 19296
= 19300 5732
* 2473 1
* 5 70
= 19302 19303
spec 85 5 9895
spec 19304 127 19305
refl 19299
law 19307
subst 19301 19293 19008 19306 19308
+ 1 19296
= 19297 19310
spec 53 64 2408
refl 19294
law 19313
subst 19311 19292 64 19312 19314
subst 19298 19299 19161 19309 19315
* 2473 246
+ 19295 19302
= 19317 19318
* 1575 8
* 1575 5
+ 19321 9917
= 19320 19322
all 19323
spec 74 64 2408
spec 19324 51 19325
spec 19319 127 19326
subst 19291 19294 19161 19316 19327
refl 19171
law 19329
subst 19290 19169 19161 19328 19330
subst 19175 19176 19162 19288 19331
* 19158 1
+ 19302 19274
= 19333 19334
* 5773 1
+ 9917 59
= 19336 19337
all 19338
spec 80 64 2408
spec 19339 19154 19340
spec 19335 4571 19341
subst 19160 19171 19162 19332 19342
subst 19160 19162 19027 19168 19343
* 19155 413
* 19158 671
= 19346 19333
= 671 1
= 1 4636
= 4636 1
= 18594 208
refl 4603
law 19352
subst 19351 4166 127 10496 19353
addS 127 0
law 19355
subst 19350 4603 413 19354 19356
refl 4600
law 19358
subst 19349 4600 413 19357 19359
subst 19348 4600 4571 4930 19360
refl 19345
law 19362
subst 19347 413 4571 19361 19363
* 1 671
= 19020 19365
= 19019 1
+ 64 9878
+ 19368 17
+ 2473 9781
+ 19370 1
+ 2473 19057
= 19371 19372
spec 5776 9878 5777
spec 19373 17 19374
= 19019 2503
= 19018 1
* 1 19067
* 5 25
+ 2473 59
= 19379 19380
spec 73 5 5660
spec 19381 1575 19382
= 19018 59
= 1439 1
= 1439 42
refl 556
law 19387
subst 19386 463 1575 9887 19388
subst 19385 5773 19067 19082 19389
refl 559
law 19391
subst 19384 556 19067 19390 19392
subst 19377 19378 19368 19383 19393
refl 560
law 19395
subst 19376 559 19368 19394 19396
subst 19367 19369 19155 19375 19397
refl 561
law 19399
subst 19366 560 19155 19398 19400
subst 19153 19345 19156 19364 19401
subst 19153 19156 19027 19344 19402
refl 562
law 19404
subst 19152 561 19027 19403 19405
subst 19023 19028 19017 19151 19406
subst 19022 562 19017 19407 19405
+ 19011 19067
+ 9878 19409
+ 19008 19410
+ 64 19411
+ 17 19412
+ 17 2231
+ 19032 19414
+ 9781 19415
+ 19029 19416
+ 2473 19417
+ 127 19418
= 19419 1
+ 17 19411
+ 64 19421
+ 127 19417
+ 2473 19423
= 19424 5732
= 19423 1
+ 17 19410
+ 19008 19427
+ 127 19416
+ 19029 19429
= 19430 19050
= 19429 1
+ 17 19409
+ 9878 19433
+ 127 19415
+ 9781 19435
= 19436 19057
= 19435 1
+ 19011 19068
+ 127 19414
+ 19032 19440
= 19441 19064
refl 19439
law 19443
subst 19442 19068 19013 19073 19444
+ 127 19064
+ 19032 128
= 19446 19447
spec 4632 19011 4633
spec 19448 19067 19449
subst 19438 19439 19014 19445 19450
refl 19434
law 19452
subst 19437 19433 19014 19451 19453
+ 127 19057
+ 9781 128
= 19455 19456
spec 4632 9878 4633
spec 19457 19409 19458
subst 19432 19434 19015 19454 19459
refl 19428
law 19461
subst 19431 19427 19015 19460 19462
+ 127 19050
+ 19029 128
= 19464 19465
spec 4632 19008 4633
spec 19466 19410 19467
subst 19426 19428 19016 19463 19468
refl 19422
law 19470
subst 19425 19421 19016 19469 19471
+ 127 5732
+ 2473 128
= 19473 19474
spec 4632 64 4633
spec 19475 19411 19476
subst 19420 19422 19017 19472 19477
= 19006 128
= 19005 1
+ 1 2485
+ 51 19481
* 19482 19067
+ 5 9503
+ 51 19484
* 19485 19414
= 19486 1
+ 19008 19180
+ 64 19488
+ 19067 19489
+ 19029 19182
+ 2473 19491
+ 19414 19492
= 19493 1
+ 19011 1575
+ 9878 19495
+ 19008 19496
+ 64 19497
+ 5 19498
+ 19032 2231
+ 9781 19500
+ 19029 19501
+ 2473 19502
+ 17 19503
= 19504 1
+ 5 19497
+ 64 19506
+ 17 19502
+ 2473 19508
= 19509 5732
= 19508 1
+ 5 19496
+ 19008 19512
+ 17 19501
+ 19029 19514
= 19515 19050
= 19514 1
+ 5 19495
+ 9878 19518
+ 17 19500
+ 9781 19520
= 19521 19057
+ 17 19064
+ 19032 25
= 19523 19524
spec 5620 19011 5621
spec 19525 1575 19526
refl 19519
law 19528
subst 19522 19518 19409 19527 19529
+ 17 19057
+ 9781 25
= 19531 19532
spec 5620 9878 5621
spec 19533 19495 19534
subst 19517 19519 19410 19530 19535
refl 19513
law 19537
subst 19516 19512 19410 19536 19538
+ 17 19050
+ 19029 25
= 19540 19541
spec 5620 19008 5621
spec 19542 19496 19543
subst 19511 19513 19411 19539 19544
refl 19507
law 19546
subst 19510 19506 19411 19545 19547
+ 17 5732
= 19549 5771
spec 5620 64 5621
spec 19550 19497 19551
subst 19505 19507 19412 19548 19552
+ 1575 19489
+ 5 19554
+ 2231 19492
+ 17 19556
= 19557 25
= 19556 1
+ 1575 19488
+ 64 19560
+ 2231 19491
+ 2473 19562
= 19563 5732
= 19562 1
+ 1575 19180
+ 19008 19566
+ 2231 19182
+ 19029 19568
= 19569 19050
= 19568 1
+ 1575 19011
+ 9878 19572
+ 2231 19032
+ 9781 19574
= 19575 19057
spec 19080 19011 19081
refl 19573
law 19578
subst 19576 19572 19495 19577 19579
+ 2231 19057
+ 9781 19078
= 19581 19582
+ 2411 8
+ 2411 1
+ 5 19585
= 19584 19586
all 19587
spec 34 1575 2408
spec 19588 9878 19589
spec 19583 19011 19590
subst 19571 19573 19496 19580 19591
refl 19567
law 19593
subst 19570 19566 19496 19592 19594
+ 2231 19050
+ 19029 19078
= 19596 19597
spec 19588 19008 19589
spec 19598 19180 19599
subst 19565 19567 19497 19595 19600
refl 19561
law 19602
subst 19564 19560 19497 19601 19603
+ 2231 5732
+ 2473 19078
= 19605 19606
spec 19588 64 19589
spec 19607 19488 19608
subst 19559 19561 19498 19604 19609
refl 19555
law 19611
subst 19558 19554 19498 19610 19612
+ 19414 1
+ 17 19078
= 19614 19615
spec 18340 1575 18341
spec 19616 19489 19617
subst 19494 19555 19499 19613 19618
subst 19494 19499 19412 19553 19619
* 51 19067
* 19481 19067
+ 19621 19622
* 51 19414
* 19484 19414
+ 19624 19625
= 19626 1
+ 19067 19622
+ 19414 19625
= 19629 19614
= 19625 1
+ 19008 19011
+ 19368 19632
+ 19029 19032
+ 19370 19634
= 19635 1
+ 9878 19632
+ 64 19637
+ 9781 19634
+ 2473 19639
= 19640 5732
+ 9781 19050
+ 19029 19057
= 19642 19643
+ 19117 1
+ 5 19645
= 19120 19646
all 19647
spec 34 9878 2408
spec 19648 19008 19649
spec 19644 19011 19650
refl 19638
law 19652
subst 19641 19637 19488 19651 19653
spec 19373 19632 19374
subst 19636 19638 19489 19654 19655
* 2485 19067
+ 19378 19657
* 5 19414
* 9503 19414
+ 19659 19660
= 19661 1
+ 19368 19657
+ 19370 19660
= 19664 19371
= 19660 1
* 2485 5
* 2485 1575
+ 19667 19668
* 9503 17
* 9503 2231
+ 19670 19671
= 19672 1
+ 19008 19668
+ 19029 19671
= 19675 19050
= 19671 1
* 127 1575
* 1 19678
* 142 2231
* 5 19680
= 19681 59
= 19680 1
* 463 127
* 1438 142
= 19685 6778
refl 19684
law 19687
subst 19686 463 1575 9887 19688
= 1 19685
* 142 368
= 9865 19691
spec 9811 17 9812
spec 19692 127 19693
subst 19690 19684 19678 19694 19688
subst 19683 19684 19232 19689 19695
subst 19683 19232 19010 19237 19696
refl 19679
law 19698
subst 19682 19678 19010 19697 19699
spec 9894 1575 9896
subst 19677 19679 19011 19700 19701
refl 19674
law 19703
subst 19676 19668 19011 19702 19704
+ 1 19671
= 19672 19706
= 19670 1
* 1 163
* 5 161
= 19710 59
refl 19709
law 19712
subst 19711 163 3621 6781 19713
spec 9894 5 9896
subst 19708 19709 19008 19714 19715
refl 19669
law 19717
subst 19707 19667 19008 19716 19718
subst 19673 19674 19632 19705 19719
* 9503 25
+ 19670 9892
= 19721 19722
* 1565 8
* 1565 5
* 1565 1
+ 19725 19726
= 19724 19727
all 19728
spec 74 2485 2408
spec 19729 5 19730
spec 19723 1575 19731
subst 19666 19669 19632 19720 19732
refl 19663
law 19734
subst 19665 19657 19632 19733 19735
+ 1 19660
= 19661 19737
refl 19658
law 19739
subst 19738 19378 19368 19383 19740
subst 19662 19663 19633 19736 19741
* 19484 1
+ 59 9892
= 19743 19744
spec 79 2485 18503
spec 19745 19067 19746
subst 19631 19658 19633 19742 19747
subst 19631 19633 19489 19656 19748
refl 19628
law 19750
subst 19630 19622 19489 19749 19751
+ 1 19625
= 19626 19753
= 19624 1
* 51 1575
+ 247 19756
* 51 2231
+ 2507 19758
= 19759 1
+ 5 19756
+ 17 19758
= 19762 25
spec 56 1575 2408
refl 19761
law 19765
subst 19763 19756 1575 19764 19766
+ 1 19758
= 19759 19768
refl 19757
law 19770
subst 19769 247 5 3722 19771
subst 19760 19761 19067 19767 19772
* 51 25
+ 2507 55
= 19774 19775
spec 5693 5 5694
spec 19776 1575 19777
subst 19755 19757 19067 19773 19778
refl 19623
law 19780
subst 19754 19621 19067 19779 19781
subst 19627 19628 19490 19752 19782
* 19485 1
+ 55 19743
= 19784 19785
spec 2523 19481 2524
spec 19786 19067 19787
subst 19487 19623 19490 19783 19788
subst 19487 19490 19412 19620 19789
* 19482 556
* 19485 1439
= 19792 19784
refl 19791
law 19794
subst 19793 556 19067 19390 19795
* 1 1439
= 19005 19797
= 776 1
+ 19481 51
+ 19484 51
= 19801 1
+ 51 2485
+ 1 19803
spec 4923 2485 4925
+ 2485 51
+ 1 19806
+ 9503 51
+ 5 19808
= 19809 8
+ 9503 1
+ 1 9503
= 19811 19812
spec 15 2485 2408
spec 19813 51 19814
refl 19807
law 19816
subst 19810 19806 19803 19815 19817
+ 19484 1
+ 5 19811
= 19819 19820
spec 22 2485 4936
spec 19821 51 19822
subst 19802 19807 19804 19818 19823
subst 19802 19804 19482 19805 19824
s 19481
= 1 19801
+ 19481 0
s 19828
+ 19484 0
s 19830
= 19831 208
add0 19481
law 19833
refl 19829
law 19835
subst 19832 19828 19481 19834 19836
addS 19481 0
law 19838
subst 19802 19829 19826 19837 19839
refl 19800
law 19841
subst 19827 19800 19826 19840 19842
= 776 208
= 678 1
* 4571 1
* 4624 5
= 19847 1
+ 55 368
+ 247 1342
= 19850 1
+ 1 368
+ 5 1342
= 19853 8
refl 19852
law 19855
subst 19854 368 2485 9901 19856
+ 1 1342
= 19850 19858
refl 19849
law 19860
subst 19859 55 1 18940 19861
subst 19851 19852 19481 19857 19862
* 4624 1
+ 55 1344
= 19864 19865
spec 2523 127 2524
spec 19866 1 19867
subst 19848 19849 19481 19863 19868
= 678 64
refl 418
law 19871
subst 19870 413 4571 19361 19872
subst 19845 19846 19481 19869 19873
refl 555
law 19875
subst 19844 418 19481 19874 19876
subst 19799 19826 19800 19843 19877
subst 19799 19800 19482 19825 19878
refl 557
law 19880
subst 19798 555 19482 19879 19881
subst 19480 19791 19483 19796 19882
subst 19480 19483 19412 19790 19883
refl 558
law 19885
subst 19479 557 19412 19884 19886
subst 19007 19413 19017 19478 19887
subst 19007 19017 562 19408 19888
gen 19889
gen 19890
gen 19891
gen 19892
mp 567 19004 19893
intro 19894
imp 534 17814
all 19896
imp 19897 89
all 19898
imp 19899 89
imp 219 19900
all 19901
spec 19901 1 2408
spec 107 1 2408
mp 107 19903 19904
intro 19905
imp 417 17814
all 19907
imp 19908 89
all 19909
imp 19910 89
imp 494 19911
imp 19901 19912
all 19913
= 7 0
imp 19915 89
all 19916
imp 19917 89
imp 19918 545
all 19919
imp 19920 89
all 19921
imp 19922 89
imp 112 19923
ind 19901
s 3625
* 19926 1
* 267 0
s 19928
= 19927 19929
imp 19930 89
all 19931
imp 19932 89
imp 19918 19933
all 19934
spec 19921 0 2408
spec 196 1 2408
imp 112 201
imp 265 19938
spec 7288 0 7289
spec 19939 1 19940
mp 19918 19941 2408
mp 112 19942 7357
mp 195 19937 19943
intro 19944
dne 19945
intro 19946
gen 19947
mp 19935 19936 19948
intro 19949
intro 19950
mp 19924 19925 19951
spec 17038 5 17039
mp 117 19953 7294
mp 494 19954 2408
mp 219 2408 19955
* 16532 17
s 19957
= 17824 19958
imp 19959 89
all 19960
imp 19961 89
imp 10095 19962
all 19963
imp 19964 89
all 19965
imp 19966 89
= 3457 18018
imp 19968 89
all 19969
imp 19970 89
imp 19971 89
all 19972
* 624 5
= 19974 18029
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 1406 19981
imp 17965 19982
imp 16530 19983
imp 10152 19984
imp 10999 979
imp 359 19986
all 19987
* 795 5
s 18054
= 19989 19990
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 494 19997
imp 10082 19998
imp 19988 19999
imp 10181 20000
all 20001
imp 478 871
imp 359 20003
all 20004
* 828 5
* 15835 1
s 20007
= 20006 20008
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 494 20015
imp 490 20016
imp 20005 20017
imp 10219 20018
all 20019
all 20020
spec 515 127 2408
spec 20021 17 20022
spec 20002 17 20023
spec 19985 5 20024
mp 474 20025 2408
mp 486 20026 2408
spec 107 17 2408
mp 9980 20027 20028
mp 850 20029 2408
* 18159 17
s 20031
= 18187 20032
imp 20033 89
all 20034
imp 20035 89
imp 13148 20036
all 20037
imp 20038 89
all 20039
imp 20040 89
= 7 899
imp 20042 89
all 20043
imp 20044 89
* 16789 1
* 16820 17
s 20047
= 20046 20048
imp 20049 89
all 20050
imp 20051 89
imp 20045 20052
all 20053
imp 20054 89
all 20055
imp 20056 89
* 142 20032
+ 20058 17
* 18159 20059
s 20060
= 18187 20061
imp 20062 89
all 20063
imp 20064 89
imp 13148 20065
all 20066
* 17 18018
+ 20068 1
spec 20055 20069 2408
* 828 1
= 20071 5
imp 20072 89
all 20073
imp 20074 89
s 18260
* 17873 20076
* 127 20076
+ 20078 5
* 16532 20079
s 20080
= 1 20061
* 18159 1
s 20083
* 142 20084
+ 20085 1
* 18159 20086
s 20087
* 18161 20084
= 20088 20089
* 16820 1
s 20091
* 5 20092
+ 20093 1
* 16820 20094
s 20095
* 16820 5
s 20097
* 20098 20092
= 20096 20099
all 20100
spec 526 16532 2408
spec 20101 127 20102
spec 20090 5 20103
refl 20081
law 20105
subst 20082 20081 20077 20104 20106
imp 2271 89
* 18161 20032
= 18187 20109
imp 20110 89
all 20111
imp 20112 89
* 16820 479
s 20114
= 20071 20115
imp 20116 89
all 20117
imp 20118 89
* 20115 5
= 20071 20120
imp 20121 89
all 20122
imp 20123 89
imp 20119 20124
= 18111 17
imp 20126 89
all 20127
imp 20128 89
= 18111 69
imp 20130 89
all 20131
imp 20132 89
imp 20129 20133
all 20134
* 208 281
s 20136
spec 379 20137 2408
spec 20135 17873 20138
spec 20125 20076 20139
= 20046 20115
imp 20141 89
all 20142
imp 20143 89
imp 5948 20144
spec 20145 1 2408
spec 224 142 17768
spec 381 142 10096
mp 13148 20148 2408
mp 15981 20147 20149
mp 20108 20150 2408
mp 1447 20146 20151
mp 18191 20140 20152
mp 20113 2408 20153
intro 20154
* 16820 127
s 20156
* 20115 20157
= 20046 20158
imp 20159 89
all 20160
imp 20161 89
subst 1153 1 142 2408 11279
* 899 800
s 20164
* 20165 1
= 20166 5
imp 20167 89
all 20168
imp 20169 89
* 20076 17873
= 1 20109
* 18161 1
* 1 18161
= 20173 20174
spec 66 17873 2408
spec 20175 20076 20176
refl 20077
law 20178
subst 20172 20077 20171 20177 20179
* 15805 1
= 20181 20032
imp 20182 89
all 20183
imp 20184 89
= 20166 20157
imp 20186 89
all 20187
imp 20188 89
* 20157 5
= 20166 20190
imp 20191 89
all 20192
imp 20193 89
imp 20189 20194
* 1115 833
s 20196
* 20197 1
= 20198 17
imp 20199 89
all 20200
imp 20201 89
= 20198 69
imp 20203 89
all 20204
imp 20205 89
imp 20202 20206
all 20207
spec 379 15777 2408
spec 20208 20076 20209
spec 20195 17873 20210
* 15777 17
= 20212 20076
spec 20183 17 2408
mp 20213 20214 2408
intro 20215
mp 20185 20211 20216
subst 20170 20171 20077 20180 20217
subst 20162 142 1 20163 20218
mp 20113 2408 20219
intro 20220
mp 20108 20155 20221
intro 20222
dne 20223
subst 20075 20077 20081 20107 20224
intro 20225
gen 20226
mp 20067 20070 20227
intro 20228
mp 20057 2408 20229
intro 20230
gen 20231
mp 19970 2408 20232
intro 20233
dne 20234
mp 20041 2408 20235
intro 20236
gen 20237
mp 19973 20030 20238
intro 20239
dne 20240
mp 19967 2408 20241
intro 20242
gen 20243
mp 19899 19956 20244
intro 20245
dne 20246
intro 20247
intro 20248
gen 20249
mp 19914 19952 20250
mp 19902 19906 20251
intro 20252
intro 20253
gen 20254
gen 20255
mp 554 19895 20256
intro 20257
* 17 6355
+ 20259 5
* 127 20260
s 20261
= 20262 1
* 17 17
* 5 20264
* 1 20265
+ 3618 2473
+ 20266 20267
+ 51 20268
s 463
* 20270 6355
= 1 20271
= 20271 1
+ 51 2473
* 20274 6357
+ 51 1575
* 20276 6799
= 20277 1
+ 20266 2473
+ 6357 20279
* 5 19010
+ 20281 1575
+ 6799 20282
= 20283 1
+ 3618 20279
+ 51 20285
+ 3621 20282
+ 51 20287
= 20288 246
+ 20281 1
+ 3621 20290
+ 20281 6362
= 20291 20292
+ 1570 8
= 20294 6811
all 20295
spec 34 3618 2408
spec 20296 20266 20297
spec 20293 2473 20298
refl 20286
law 20300
subst 20289 20285 20268 20299 20301
+ 6799 1
= 20303 6704
spec 5633 3618 5634
spec 20304 20279 20305
subst 20284 20286 20269 20302 20306
* 51 6357
* 2473 6357
+ 20308 20309
* 51 6799
* 1575 6799
+ 20311 20312
= 20313 1
+ 6357 20309
+ 6799 20312
= 20316 20303
= 20312 1
+ 2473 20266
= 2476 2511
spec 15 2473 2408
spec 20320 20266 20321
* 2473 3618
+ 19295 20323
* 1575 51
* 1575 3621
+ 20325 20326
= 20327 1
+ 2473 20323
+ 1575 20326
= 20330 2476
= 20326 1
* 1 20264
* 5 20333
* 5 19009
* 17 20335
= 20336 1
* 64 20264
spec 19304 20264 19305
* 59 20264
* 69 19009
* 1 19009
= 20341 20342
= 70 3618
spec 66 5 2408
spec 20344 1 20345
refl 20340
law 20347
subst 20343 59 64 20346 20348
= 1 20341
spec 9796 1 9797
spec 84 20264 20351
subst 20350 20340 20334 20352 20348
subst 20337 20340 20338 20349 20353
subst 20337 20338 20266 20339 20354
* 17 3618
* 5 20356
* 127 3621
* 17 20358
= 20359 70
= 20358 1
* 3618 17
spec 9924 17 9925
* 70 17
* 163 127
= 20365 2485
refl 20364
law 20367
subst 20366 70 3618 6369 20368
= 1 20365
spec 9795 17 9935
subst 20370 20364 20356 20371 20368
subst 20361 20364 20362 20369 20372
subst 20361 20362 20333 20363 20373
refl 20357
law 20375
subst 20360 20356 20333 20374 20376
spec 11913 3618 11914
subst 20332 20357 20334 20377 20378
subst 20332 20334 20266 20355 20379
refl 20329
law 20381
subst 20331 20323 20266 20380 20382
+ 1 20326
= 20327 20384
spec 53 2473 2408
refl 20324
law 20387
subst 20385 19295 2473 20386 20388
subst 20328 20329 20319 20383 20389
* 1575 246
+ 20325 9917
= 20391 20392
* 2231 8
+ 9783 9945
= 20394 20395
all 20396
spec 74 2473 2408
spec 20397 51 20398
spec 20393 3618 20399
subst 20318 20324 20319 20390 20400
subst 20318 20319 20279 20322 20401
refl 20315
law 20403
subst 20317 20309 20279 20402 20404
+ 1 20312
= 20313 20406
= 20311 1
* 51 3618
+ 5670 20409
* 51 3621
+ 5670 20411
= 20412 1
+ 51 20409
+ 51 20411
= 20415 246
spec 56 3618 2408
refl 20414
law 20418
subst 20416 20409 3618 20417 20419
+ 1 20411
= 20412 20421
refl 20410
law 20423
subst 20422 5670 51 5682 20424
subst 20413 20414 6357 20420 20425
spec 5689 3618 5695
subst 20408 20410 6357 20426 20427
refl 20310
law 20429
subst 20407 20308 6357 20428 20430
subst 20314 20315 20280 20405 20431
* 20276 1
+ 55 9917
= 20433 20434
spec 2523 2473 2524
spec 20435 6357 20436
subst 20278 20310 20280 20432 20437
subst 20278 20280 20269 20307 20438
* 20274 517
* 20276 6355
= 20441 20433
refl 20440
law 20443
subst 20442 517 6357 6400 20444
* 1 6355
= 20271 20446
= 20270 1
+ 2473 51
spec 20320 51 20321
s 2473
+ 1575 51
= 1 20452
= 20452 1
+ 2473 0
s 20455
+ 1575 0
s 20457
= 20458 208
add0 2473
law 20460
refl 20456
law 20462
subst 20459 20455 2473 20461 20463
addS 2473 0
law 20465
subst 20454 20456 20451 20464 20466
refl 20449
law 20468
subst 20453 20449 20451 20467 20469
= 20270 208
refl 522
law 20472
subst 20471 69 2473 9172 20473
subst 20448 20451 20449 20470 20474
subst 20448 20449 20274 20450 20475
refl 523
law 20477
subst 20447 522 20274 20476 20478
subst 20273 20440 20275 20445 20479
subst 20273 20275 20269 20439 20480
subst 20272 523 20269 20481 20478
+ 20268 51
+ 3621 1575
+ 20281 20484
+ 20485 51
= 20486 1
+ 51 20267
+ 20266 20488
+ 20281 246
+ 51 20290
= 20490 20491
* 17 19031
+ 20493 8
+ 20493 1
+ 5 20495
= 20494 20496
all 20497
spec 34 20266 2408
spec 20498 51 20499
spec 20492 20267 20500
+ 20267 51
+ 20266 20502
+ 20484 51
+ 20281 20504
= 20505 20290
= 20504 1
+ 3618 20274
= 6698 6704
spec 20296 51 20297
spec 20509 2473 20510
+ 3618 20449
+ 3621 20452
= 20513 6362
refl 20512
law 20515
subst 20514 20449 20274 20450 20516
+ 20484 1
+ 3621 2476
= 20518 20519
+ 6705 1
= 20521 20294
all 20522
spec 23 3618 2408
spec 20523 2473 20524
spec 20520 51 20525
subst 20507 20512 20508 20517 20526
subst 20507 20508 20488 20511 20527
refl 20503
law 20529
subst 20506 20502 20488 20528 20530
+ 20485 1
+ 20281 20518
= 20532 20533
+ 20493 5
+ 20535 1
= 20536 20494
all 20537
spec 23 20266 2408
spec 20538 20267 20539
spec 20534 51 20540
subst 20487 20503 20489 20531 20541
subst 20487 20489 20269 20501 20542
s 20268
= 1 20486
+ 20268 0
s 20546
+ 20485 0
s 20548
= 20549 208
add0 20268
law 20551
refl 20547
law 20553
subst 20550 20546 20268 20552 20554
addS 20268 0
law 20556
subst 20487 20547 20544 20555 20557
refl 20483
law 20559
subst 20545 20483 20544 20558 20560
= 20262 208
= 20261 1
* 1 2473
+ 20564 5
+ 1 20565
* 17 20566
* 5 1575
+ 20568 17
+ 5 20569
* 127 20570
= 20571 1
* 17 20565
+ 70 20573
* 127 20569
+ 163 20575
= 20576 1
+ 3618 20573
+ 3621 20575
= 20579 6362
= 20575 1
* 17 20564
+ 20582 69
* 127 20568
+ 20584 463
= 20585 1
+ 20266 69
+ 20281 463
= 20588 20290
refl 20587
law 20590
subst 20589 69 2473 9172 20591
+ 1 463
= 20585 20593
= 20584 1
* 17 2473
* 1 20596
* 5 19678
= 20598 59
= 19678 1
* 2473 17
spec 11913 17 11914
* 69 17
= 19684 2485
refl 20603
law 20605
subst 20604 69 2473 9172 20606
= 1 19684
spec 11923 17 11924
subst 20608 20603 20596 20609 20606
subst 20600 20603 20601 20607 20610
subst 20600 20601 20265 20602 20611
refl 20597
law 20613
subst 20599 20596 20265 20612 20614
* 3618 2473
spec 9924 2473 9925
* 70 2473
* 163 1575
= 20619 9878
refl 20618
law 20621
subst 20620 70 3618 6369 20622
= 1 20619
spec 9795 2473 9935
subst 20624 20618 20582 20625 20622
subst 20595 20618 20616 20623 20626
subst 20595 20616 20597 20617 20627
subst 20595 20597 20266 20615 20628
refl 20583
law 20630
subst 20594 20582 20266 20629 20631
subst 20586 20587 20279 20592 20632
+ 20568 1
* 127 20634
+ 20584 368
= 20635 20636
spec 19210 20564 19211
spec 20637 5 20638
subst 20581 20583 20279 20633 20639
refl 20578
law 20641
subst 20580 20573 20279 20640 20642
+ 1 20575
= 20576 20644
refl 20574
law 20646
subst 20645 70 3618 6369 20647
subst 20577 20578 20285 20643 20648
spec 19210 1 19211
spec 18445 20565 20650
subst 20572 20574 20285 20649 20651
subst 20572 20285 20268 20299 20652
= 20261 368
= 20260 1
+ 20565 1
+ 20569 5
= 20657 1
+ 20564 13
+ 20568 8
+ 5 20634
= 20660 20661
* 17 2231
+ 20663 8
+ 20663 1
+ 5 20665
= 20664 20666
all 20667
spec 34 20564 2408
spec 20668 1 20669
spec 20662 5 20670
+ 20564 8
+ 20568 18
= 20673 20634
refl 20672
law 20675
subst 20674 8 13 5758 20676
+ 20569 1
+ 20568 25
= 20678 20679
+ 20663 5
+ 20681 1
= 20682 20664
all 20683
spec 23 20564 2408
spec 20684 5 20685
spec 20680 1 20686
subst 20658 20672 20659 20677 20687
subst 20658 20659 20566 20671 20688
= 20260 13
= 20259 1
* 5 6357
* 17 6799
= 20693 1
+ 5 20564
spec 2532 20564 2533
* 5 3618
+ 5650 20697
* 17 3621
+ 9325 20699
= 20700 1
+ 5 20697
+ 17 20699
= 20703 25
= 20699 1
* 64 17
spec 19304 17 19305
* 59 17
* 69 127
= 20709 2485
refl 20708
law 20711
subst 20710 59 64 20346 20712
= 1 20709
spec 84 17 20351
subst 20714 20708 20697 20715 20712
subst 20705 20708 20706 20713 20716
subst 20705 20706 20564 20707 20717
refl 20702
law 20719
subst 20704 20697 20564 20718 20720
+ 1 20699
= 20700 20722
refl 20698
law 20724
subst 20723 5650 5 18455 20725
subst 20701 20702 20695 20721 20726
spec 18462 3618 18463
subst 20694 20698 20695 20727 20728
subst 20694 20695 20565 20696 20729
= 20259 70
refl 518
law 20732
subst 20731 517 6357 6400 20733
subst 20691 20692 20565 20730 20734
refl 519
law 20736
subst 20690 518 20565 20735 20737
subst 20655 20656 20566 20689 20738
refl 520
law 20740
subst 20654 519 20566 20739 20741
subst 20563 20567 20268 20653 20742
refl 521
law 20744
subst 20562 520 20268 20743 20745
subst 20263 20544 20483 20561 20746
subst 20263 20483 20269 20543 20747
subst 20263 20269 523 20482 20748
gen 20749
gen 20750
gen 20751
mp 527 20258 20752
intro 20753
* 14906 5
* 15777 1
s 20756
= 20755 20757
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
all 20762
imp 20763 89
= 58 479
imp 20765 89
all 20766
spec 16529 208 2408
spec 350 1 2408
mp 350 20768 20769
= 128 142
imp 20771 89
all 20772
imp 20773 89
spec 10103 127 10104
= 7945 17
spec 532 5 2408
+ 183 5
= 1 20778
= 20778 1
+ 2499 5
= 20781 1
spec 5630 1 5635
subst 20782 4922 5721 5761 20783
= 20778 13
refl 7
law 20786
subst 20785 6 2497 2554 20787
subst 20780 5631 5721 20784 20788
subst 20779 7 5721 20789 20787
subst 7948 5721 7 20790 7955
subst 7948 7 17 2408 20791
mp 20776 20777 20792
intro 20793
mp 534 20775 20794
mp 20774 20795 2408
mp 1406 20770 20796
* 16671 5
s 20181
= 20798 20799
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
* 14906 1
* 14905 14905
* 14905 20808
s 20809
= 20807 20810
imp 20811 89
all 20812
= 246 14905
imp 20814 89
all 20815
imp 20816 89
spec 461 495 2408
= 246 678
imp 20819 89
all 20820
imp 20821 89
imp 359 20822
imp 10948 20823
spec 366 183 2408
spec 20824 479 20825
mp 10944 20826 17996
mp 10181 20827 2408
mp 20817 20818 20828
* 673 800
s 20830
* 20831 5
s 20166
= 20832 20833
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
* 671 17
* 671 16670
* 20841 20842
+ 20843 5
* 16671 20844
= 20845 20799
imp 20846 89
all 20847
imp 20848 89
* 413 14905
* 3531 20850
+ 20851 1
spec 20838 20852 2408
* 14906 20852
* 15777 20851
s 20855
= 20854 20856
spec 20847 20851 2408
= 20845 1
* 14906 20851
+ 20860 20807
* 16671 20843
+ 20862 20798
= 20863 1
+ 20860 20810
* 16670 16670
* 16670 20866
s 20867
+ 20862 20868
= 20869 1
* 623 20851
s 20871
+ 20860 20872
* 15715 20843
s 20874
+ 20862 20875
= 20876 1
+ 14906 623
* 20878 20851
s 20879
+ 16671 15715
* 20881 20843
s 20882
* 1 20843
s 20884
= 20883 20885
= 1 15805
= 15805 1
+ 413 183
* 20889 281
s 20890
+ 671 413
* 20892 629
s 20893
= 20894 1
+ 14905 623
s 20896
= 1 20881
+ 16671 1
+ 16670 1
s 20900
= 20899 20901
spec 11 14905 2408
spec 20902 623 20903
refl 20878
law 20905
subst 20898 20878 20897 20904 20906
= 20894 208
* 20892 1
+ 681 418
= 20909 20910
+ 673 5
* 20912 1
+ 17257 59
= 20913 20914
all 20915
spec 80 413 2408
spec 20916 183 20917
spec 20911 281 20918
refl 20891
law 20920
subst 20908 20890 20896 20919 20921
subst 20895 20897 20878 20907 20922
s 7800
= 15805 20924
+ 413 17
s 20926
= 1 20892
addS 413 17
law 20929
refl 20889
law 20931
subst 20928 20889 20927 20930 20932
= 673 208
+ 671 127
= 1 20935
refl 20926
law 20937
subst 20936 20926 142 2408 20938
refl 671
law 20940
subst 20934 142 20926 20939 20941
subst 18590 20927 20889 20933 20942
refl 15777
law 20944
subst 20925 671 20889 20943 20945
subst 20888 20891 20878 20923 20946
subst 20887 15777 20878 20947 20945
refl 20880
law 20949
subst 20886 20878 15777 20948 20950
+ 20860 20871
s 20952
+ 20862 20874
s 20954
= 20955 208
= 1 20882
* 20881 1
* 16671 1
* 15715 1
+ 20959 20960
= 20958 20961
+ 20831 5
* 20963 1
* 20831 1
+ 20965 59
= 20964 20966
all 20967
spec 80 14906 2408
spec 20968 623 20969
spec 20962 20851 20970
refl 20879
law 20972
subst 20957 20879 20952 20971 20973
refl 20953
law 20975
subst 20956 20952 20879 20974 20976
addS 20860 20871
law 20978
subst 20877 20953 20880 20977 20979
subst 20877 20880 20856 20951 20980
+ 20862 208
= 20869 20982
= 1 20874
= 20874 1
* 183 3531
* 281 20850
* 20986 20987
* 629 20842
* 1 20989
= 20990 20867
* 413 20841
= 1 20992
= 20992 1
* 413 11020
* 413 17
* 671 20996
= 20997 681
refl 20995
law 20999
subst 20998 11020 281 2408 21000
+ 20568 3621
+ 2473 21002
+ 5 21003
= 1 20997
= 20997 1
* 4571 5602
* 4624 19012
= 21008 1
+ 5602 21002
+ 19012 1
+ 17 2476
= 21011 21012
spec 18340 2473 18341
spec 21013 21002 21014
* 51 5602
* 127 5602
+ 21016 21017
* 51 19012
* 142 19012
+ 21019 21020
= 21021 1
+ 5602 21017
+ 19012 21020
= 21024 21011
= 21020 1
+ 3621 20568
spec 6710 20568 6711
* 127 2473
+ 163 21029
* 142 1575
+ 161 21031
= 21032 1
+ 3621 21029
+ 1570 21031
= 21035 6708
= 21031 1
* 5 463
* 17 1438
= 21039 70
refl 21038
law 21041
subst 21040 463 1575 9887 21042
* 3621 17
spec 9792 17 9798
* 163 17
* 161 127
= 21047 2485
refl 21046
law 21049
subst 21048 163 3621 6781 21050
= 1 21047
spec 9807 17 9813
subst 21052 21046 21029 21053 21050
subst 21037 21046 21044 21051 21054
subst 21037 21044 21038 21045 21055
subst 21037 21038 20568 21043 21056
refl 21034
law 21058
subst 21036 21029 20568 21057 21059
+ 1 21031
= 21032 21061
refl 21030
law 21063
subst 21062 163 3621 6781 21064
subst 21033 21034 21027 21060 21065
* 142 25
+ 161 1344
= 21067 21068
* 479 8
+ 1309 1311
= 21070 21071
all 21072
spec 74 127 2408
spec 21073 5 21074
spec 21069 2473 21075
subst 21026 21030 21027 21066 21076
subst 21026 21027 21002 21028 21077
refl 21023
law 21079
subst 21025 21017 21002 21078 21080
+ 1 21020
= 21021 21082
= 21019 1
* 51 2473
+ 247 21085
+ 2507 19756
= 21087 1
+ 5 21085
+ 17 19756
= 21090 25
spec 56 2473 2408
refl 21089
law 21093
subst 21091 21085 2473 21092 21094
+ 1 19756
= 21087 21096
refl 21086
law 21098
subst 21097 247 5 3722 21099
subst 21088 21089 5602 21095 21100
spec 19776 2473 19777
subst 21084 21086 5602 21101 21102
refl 21018
law 21104
subst 21083 21016 5602 21103 21105
subst 21022 21023 21010 21081 21106
spec 19866 5602 19867
subst 21009 21018 21010 21107 21108
subst 21009 21010 21004 21015 21109
* 4571 11020
* 4624 20996
= 21112 19864
= 20996 1
* 2499 5
* 4571 17
= 21116 1
+ 247 69
+ 2507 463
= 21119 1
+ 5 69
+ 17 463
= 21122 25
refl 21121
law 21124
subst 21123 69 2473 9172 21125
= 21119 20593
refl 21118
law 21128
subst 21127 247 5 3722 21129
subst 21120 21121 5602 21126 21130
= 19846 19849
spec 2523 17 2524
spec 21132 5 21133
subst 21117 21118 5602 21131 21134
= 20996 3618
refl 11020
law 21137
subst 21136 183 2499 4614 21138
subst 21114 21115 5602 21135 21139
refl 21111
law 21141
subst 21113 11020 5602 21140 21142
* 1 20996
= 20997 21144
subst 21145 413 4571 19361 21000
subst 21006 21111 21007 21143 21146
subst 21006 21007 21004 21110 21147
subst 21005 20995 21004 21148 21000
+ 5 3621
* 2499 21150
+ 17 1570
* 4571 21152
= 21153 1
+ 2473 20568
+ 21150 21155
+ 1575 20663
+ 21152 21157
= 21158 1
+ 3621 21155
+ 5 21160
+ 1570 21157
+ 17 21162
= 21163 25
= 21162 1
+ 2473 21027
+ 1570 20663
+ 1575 21167
= 21168 2476
refl 21166
law 21170
subst 21169 21027 21002 21028 21171
+ 1570 2476
+ 1575 6708
= 21173 21174
spec 6723 2473 6724
spec 21175 20568 21176
subst 21165 21166 21003 21172 21177
refl 21161
law 21179
subst 21164 21160 21003 21178 21180
+ 21152 1
+ 17 6708
= 21182 21183
spec 18340 3621 18341
spec 21184 21155 21185
subst 21159 21161 21004 21181 21186
* 51 21150
* 17 21150
+ 21188 21189
* 51 21152
* 127 21152
+ 21191 21192
= 21193 1
+ 21150 21189
+ 21152 21192
= 21196 21182
= 21192 1
+ 69 20699
* 127 1570
+ 463 21200
= 21201 1
+ 2473 20699
+ 1575 21200
= 21204 2476
= 21200 1
* 2473 127
spec 11913 127 11914
* 463 142
= 21209 6778
refl 20709
law 21211
subst 21210 69 2473 9172 21212
= 1 21209
spec 11923 127 11924
subst 21214 20709 20699 21215 21212
subst 21206 20709 21207 21213 21216
subst 21206 21207 20568 21208 21217
refl 21203
law 21219
subst 21205 20699 20568 21218 21220
+ 1 21200
= 21201 21222
refl 21199
law 21224
subst 21223 69 2473 9172 21225
subst 21202 21203 21155 21221 21226
* 127 25
+ 463 368
= 21228 21229
spec 19210 5 19211
spec 21230 3621 21231
subst 21198 21199 21155 21227 21232
refl 21195
law 21234
subst 21197 21189 21155 21233 21235
+ 1 21192
= 21193 21237
= 21191 1
+ 247 20411
* 51 1570
+ 2507 21241
= 21242 1
+ 5 20411
+ 17 21241
= 21245 25
spec 56 3621 2408
refl 21244
law 21248
subst 21246 20411 3621 21247 21249
+ 1 21241
= 21242 21251
refl 21240
law 21253
subst 21252 247 5 3722 21254
subst 21243 21244 21150 21250 21255
spec 19776 3621 19777
subst 21239 21240 21150 21256 21257
refl 21190
law 21259
subst 21238 21188 21150 21258 21260
subst 21194 21195 21156 21236 21261
spec 21132 21150 21133
subst 21154 21190 21156 21262 21263
subst 21154 21156 21004 21187 21264
* 2499 3531
* 4571 20841
= 21267 19846
= 20841 1
* 4571 5
* 4624 17
= 21271 1
+ 247 163
+ 2507 161
= 21274 1
+ 5 163
+ 17 161
= 21277 25
refl 21276
law 21279
subst 21278 163 3621 6781 21280
+ 1 161
= 21274 21282
refl 21273
law 21284
subst 21283 247 5 3722 21285
subst 21275 21276 21150 21281 21286
spec 19866 5 19867
subst 21272 21273 21150 21287 21288
= 20841 3618
refl 3531
law 21291
subst 21290 413 4571 19361 21292
subst 21269 21270 21150 21289 21293
refl 21266
law 21295
subst 21268 3531 21150 21294 21296
* 1 20841
= 20992 21298
refl 20986
law 21300
subst 21299 183 2499 4614 21301
subst 20994 21266 21151 21297 21302
subst 20994 21151 21004 21265 21303
subst 20994 21004 20995 21149 21304
subst 20994 20995 14905 21001 21305
subst 20993 20986 14905 21306 21301
* 16670 1
= 21308 20867
= 1 20989
= 20989 1
* 281 413
* 21312 14905
* 629 671
* 21314 16670
* 1 16670
= 21315 21316
spec 7801 413 7802
refl 21313
law 21319
subst 21317 21312 14905 21318 21320
= 1 21315
* 21314 1
* 629 681
= 21323 21324
spec 11818 413 11819
spec 21325 14905 21326
subst 21322 21313 20987 21327 21320
subst 21311 21313 20808 21321 21328
refl 20987
law 21330
subst 21310 20987 20808 21329 21331
refl 20809
law 21333
subst 21309 20808 20987 21332 21334
subst 20991 14905 20986 21307 21335
* 20841 1
* 15715 21337
* 20992 2673
= 21338 21339
* 15761 59
* 678 2794
= 21341 21342
all 21343
* 13768 59
* 1039 70
= 21345 21346
all 21347
all 21348
spec 469 183 2408
spec 21349 281 21350
spec 21344 3531 21351
spec 21340 20850 21352
subst 20985 20988 20809 21336 21353
refl 20871
law 21355
subst 20984 20871 20809 21354 21356
refl 20865
law 21358
subst 20983 20809 20871 21357 21359
subst 20870 20873 20856 20981 21360
+ 20862 1
= 20863 21362
refl 20861
law 21364
subst 21363 20807 20810 2408 21365
subst 20864 20865 20856 21361 21366
+ 20843 1
* 16671 21368
+ 20862 20959
= 21369 21370
* 20831 8
+ 20832 20965
= 21372 21373
all 21374
spec 74 14906 2408
spec 21375 20851 21376
spec 21371 1 21377
subst 20859 20861 20856 21367 21378
mp 20857 20858 21379
intro 21380
mp 20849 20853 21381
intro 21382
mp 20840 2408 21383
intro 21384
gen 21385
mp 20813 20829 21386
intro 21387
dne 21388
mp 20806 2408 21389
intro 21390
gen 21391
mp 20767 20797 21392
intro 21393
dne 21394
mp 20764 2408 21395
intro 21396
gen 21397
mp 493 2408 21398
intro 21399
dne 21400
intro 21401
intro 21402
intro 21403
intro 21404
gen 21405
gen 21406
gen 21407
gen 21408
mp 516 20754 21409
intro 21410
* 1438 69
= 21412 1
* 127 83
* 127 69
* 142 21415
= 21416 1
* 127 19303
* 161 163
= 1 21419
spec 9807 70 9813
refl 465
law 21422
subst 21420 465 21418 21421 21423
= 21416 1344
= 21415 1
* 17 163
= 1 21427
= 21427 1
= 21427 70
refl 19303
law 21431
subst 21430 70 3618 6369 21432
subst 21429 20697 20564 20718 21433
subst 21428 19303 20564 21434 21432
* 17 64
= 21029 1
* 1 69
= 21038 59
refl 21438
law 21440
subst 21439 69 2473 9172 21441
* 3618 5
spec 9924 5 9925
* 70 5
= 21046 3618
refl 21445
law 21447
subst 21446 70 3618 6369 21448
= 1 21046
spec 9795 5 9935
subst 21450 21445 21436 21451 21448
subst 21437 21445 21443 21449 21452
subst 21437 21443 21438 21444 21453
subst 21437 21438 20564 21442 21454
= 21415 368
refl 83
law 21457
subst 21456 59 64 20346 21458
subst 21426 21436 20564 21455 21459
subst 21426 20564 19303 21435 21460
refl 21414
law 21462
subst 21425 83 19303 21461 21463
subst 21417 21418 465 21424 21464
spec 19692 59 19693
subst 21413 21414 465 21465 21466
gen 21467
gen 21468
gen 21469
gen 21470
mp 470 21411 21471
intro 21472
* 17 20264
s 21474
= 11023 21475
imp 21476 89
all 21477
imp 21478 89
s 59
* 6 21480
= 21481 456
spec 21477 21480 2408
s 64
* 208 21484
* 1 1
* 1 21486
s 21487
= 21485 21488
* 6 5
s 21490
* 294 21491
= 21492 1
+ 21486 21487
+ 21486 21494
+ 21486 21495
+ 1 21496
+ 1 21497
+ 1 21498
+ 51 21499
+ 51 21500
* 208 208
* 208 21502
s 21503
* 6 6
* 6 21505
s 21506
= 1 21507
= 21507 1
+ 21500 51
+ 454 455
+ 454 21511
+ 454 21512
+ 5 21513
+ 5 21514
+ 5 21515
+ 51 21516
+ 21517 51
= 21518 1
+ 21499 51
+ 51 21520
+ 21516 51
+ 51 21522
= 21523 246
= 21522 1
+ 51 21498
+ 1 21526
spec 4923 21498 4925
+ 21498 51
+ 1 21529
+ 21515 51
+ 5 21531
= 21532 8
= 21531 1
+ 51 21497
+ 1 21535
spec 4923 21497 4925
+ 21497 51
+ 1 21538
+ 21514 51
+ 5 21540
= 21541 8
= 21540 1
+ 51 21496
+ 1 21544
spec 4923 21496 4925
+ 21496 51
+ 1 21547
+ 21513 51
+ 5 21549
= 21550 8
= 21549 1
+ 51 21495
+ 21486 21553
+ 454 246
+ 454 1
+ 51 21556
= 21555 21557
+ 20264 8
+ 20264 1
+ 5 21560
= 21559 21561
all 21562
spec 34 21486 2408
spec 21563 51 21564
spec 21558 21495 21565
+ 21495 51
+ 21486 21567
+ 21512 51
+ 454 21569
= 21570 21556
= 21569 1
+ 51 21494
+ 21486 21573
spec 21558 21494 21565
+ 21494 51
+ 21486 21576
+ 21511 51
+ 454 21578
= 21579 21556
= 21578 1
+ 51 21487
+ 21486 21582
spec 21558 21487 21565
+ 21487 51
+ 21486 21585
+ 455 51
+ 454 21587
= 21588 21556
+ 455 1
+ 1 455
= 21590 21591
spec 15 21487 2408
spec 21592 51 21593
refl 21586
law 21595
subst 21589 21585 21582 21594 21596
+ 21511 1
+ 454 21590
= 21598 21599
+ 20264 5
+ 21601 1
= 21602 21559
all 21603
spec 23 21486 2408
spec 21604 21487 21605
spec 21600 51 21606
subst 21581 21586 21583 21597 21607
subst 21581 21583 21573 21584 21608
refl 21577
law 21610
subst 21580 21576 21573 21609 21611
+ 21512 1
+ 454 21598
= 21613 21614
spec 21604 21494 21605
spec 21615 51 21616
subst 21572 21577 21574 21612 21617
subst 21572 21574 21553 21575 21618
refl 21568
law 21620
subst 21571 21567 21553 21619 21621
+ 21513 1
+ 454 21613
= 21623 21624
spec 21604 21495 21605
spec 21625 51 21626
subst 21552 21568 21554 21622 21627
subst 21552 21554 21544 21566 21628
refl 21548
law 21630
subst 21551 21547 21544 21629 21631
+ 21514 1
+ 5 21623
= 21633 21634
spec 22 21496 4936
spec 21635 51 21636
subst 21543 21548 21545 21632 21637
subst 21543 21545 21535 21546 21638
refl 21539
law 21640
subst 21542 21538 21535 21639 21641
+ 21515 1
+ 5 21633
= 21643 21644
spec 22 21497 4936
spec 21645 51 21646
subst 21534 21539 21536 21642 21647
subst 21534 21536 21526 21537 21648
refl 21530
law 21650
subst 21533 21529 21526 21649 21651
+ 21516 1
+ 5 21643
= 21653 21654
spec 22 21498 4936
spec 21655 51 21656
subst 21525 21530 21527 21652 21657
subst 21525 21527 21500 21528 21658
refl 21521
law 21660
subst 21524 21520 21500 21659 21661
+ 21517 1
+ 51 21653
= 21663 21664
spec 5633 21499 5634
spec 21665 51 21666
subst 21519 21521 21501 21662 21667
s 21500
= 1 21518
+ 21500 0
s 21671
+ 21517 0
s 21673
= 21674 208
add0 21500
law 21676
refl 21672
law 21678
subst 21675 21671 21500 21677 21679
addS 21500 0
law 21681
subst 21519 21672 21669 21680 21682
refl 21510
law 21684
subst 21670 21510 21669 21683 21685
= 21507 208
= 21506 1
+ 1 21486
+ 1 21689
+ 51 21690
* 246 21691
+ 5 454
+ 5 21693
+ 51 21694
* 2497 21695
= 21696 1
+ 1 21495
+ 21691 21698
+ 5 21512
+ 21695 21700
= 21701 1
+ 21690 21698
+ 51 21703
+ 21694 21700
+ 51 21705
= 21706 246
= 21705 1
+ 21689 21698
+ 1 21709
+ 21693 21700
+ 5 21711
= 21712 8
= 21711 1
+ 21486 21698
+ 1 21715
+ 454 21700
+ 5 21717
= 21718 8
+ 454 8
+ 5 21556
= 21720 21721
spec 21563 1 21564
spec 21722 21495 21723
refl 21716
law 21725
subst 21719 21715 21497 21724 21726
+ 21693 1
= 21728 21721
spec 22 21486 4936
spec 21729 21698 21730
subst 21714 21716 21498 21727 21731
refl 21710
law 21733
subst 21713 21709 21498 21732 21734
+ 21694 1
+ 5 21728
= 21736 21737
spec 22 21689 4936
spec 21738 21698 21739
subst 21708 21710 21499 21735 21740
refl 21704
law 21742
subst 21707 21703 21499 21741 21743
+ 21695 1
+ 51 21736
= 21745 21746
spec 5633 21690 5634
spec 21747 21698 21748
subst 21702 21704 21500 21744 21749
* 51 21691
* 1 21691
+ 21751 21752
* 51 21695
* 5 21695
+ 21754 21755
= 21756 1
+ 21691 21752
+ 21695 21755
= 21759 21745
= 21755 1
* 1 21690
+ 52 21762
* 5 21694
+ 5650 21764
= 21765 1
+ 1 21762
+ 5 21764
= 21768 8
= 21764 1
* 1 21689
+ 21486 21771
* 5 21693
+ 454 21773
= 21774 21556
* 5 8
+ 454 59
= 21776 21777
spec 73 1 5660
spec 21778 21486 21779
refl 21772
law 21781
subst 21775 21771 21494 21780 21782
spec 21778 21689 21779
subst 21770 21772 21495 21783 21784
refl 21767
law 21786
subst 21769 21762 21495 21785 21787
+ 1 21764
= 21765 21789
refl 21763
law 21791
subst 21790 52 1 5653 21792
subst 21766 21767 21698 21788 21793
spec 5659 21690 5661
subst 21761 21763 21698 21794 21795
refl 21758
law 21797
subst 21760 21752 21698 21796 21798
+ 1 21755
= 21756 21800
= 21754 1
* 51 21690
+ 5670 21803
* 51 21694
+ 5670 21805
= 21806 1
+ 51 21803
+ 51 21805
= 21809 246
= 21805 1
* 51 21689
+ 55 21812
* 51 21693
+ 247 21814
= 21815 1
+ 1 21812
+ 5 21814
= 21818 8
= 21814 1
* 51 21486
+ 55 21821
* 51 454
+ 247 21823
= 21824 1
+ 1 21821
+ 5 21823
= 21827 8
spec 56 21486 2408
refl 21826
law 21830
subst 21828 21821 21486 21829 21831
+ 1 21823
= 21824 21833
refl 21822
law 21835
subst 21834 55 1 18940 21836
subst 21825 21826 21689 21832 21837
spec 5693 1 5694
spec 5692 21486 21839
subst 21820 21822 21689 21838 21840
refl 21817
law 21842
subst 21819 21812 21689 21841 21843
+ 1 21814
= 21815 21845
refl 21813
law 21847
subst 21846 55 1 18940 21848
subst 21816 21817 21690 21844 21849
spec 5692 21689 21839
subst 21811 21813 21690 21850 21851
refl 21808
law 21853
subst 21810 21803 21690 21852 21854
+ 1 21805
= 21806 21856
refl 21804
law 21858
subst 21857 5670 51 5682 21859
subst 21807 21808 21691 21855 21860
spec 5689 21690 5695
subst 21802 21804 21691 21861 21862
refl 21753
law 21864
subst 21801 21751 21691 21863 21865
subst 21757 21758 21699 21799 21866
spec 2522 21691 3639
subst 21697 21753 21699 21867 21868
subst 21697 21699 21500 21750 21869
* 246 21502
* 2497 21505
= 21872 2520
= 21505 1
* 246 246
* 2497 2497
= 21876 1
+ 246 21689
spec 5632 21689 6746
* 1 246
+ 5687 21880
* 5 2497
+ 5638 21882
= 21883 1
+ 246 21880
+ 2497 21882
= 21886 5631
= 21882 1
+ 52 21486
+ 5650 454
+ 1 454
= 21890 21891
refl 21889
law 21893
subst 21892 52 1 5653 21894
spec 5659 1 5661
subst 21888 21889 21689 21895 21896
refl 21885
law 21898
subst 21887 21880 21689 21897 21899
+ 1 21882
= 21883 21901
= 5638 1
= 5671 1
+ 51 55
= 5674 246
refl 21905
law 21907
subst 21906 55 1 18940 21908
+ 1 247
= 5671 21910
refl 5688
law 21912
subst 21911 5670 51 5682 21913
subst 21904 21905 246 21909 21914
spec 5689 1 5695
subst 21903 5688 246 21915 21916
refl 21881
law 21918
subst 21902 5687 246 21917 21919
subst 21884 21885 21878 21900 21920
spec 2522 246 3639
subst 21877 21881 21878 21921 21922
subst 21877 21878 21691 21879 21923
* 246 208
* 2497 6
= 21926 2520
refl 21925
law 21928
subst 21927 208 246 3664 21929
* 1 6
= 21505 21931
refl 21502
law 21933
subst 21932 208 246 3664 21934
subst 21874 21925 21875 21930 21935
subst 21874 21875 21691 21924 21936
refl 21871
law 21938
subst 21873 21502 21691 21937 21939
* 1 21505
= 21506 21941
refl 21503
law 21943
subst 21942 208 246 3664 21944
subst 21688 21871 21692 21940 21945
subst 21688 21692 21500 21870 21946
refl 21504
law 21948
subst 21687 21503 21500 21947 21949
subst 21509 21669 21510 21686 21950
subst 21509 21510 21501 21668 21951
subst 21508 21504 21501 21952 21949
+ 51 21689
* 6693 21954
+ 51 21693
* 6695 21956
= 21957 1
+ 1 21698
+ 51 21959
+ 21954 21960
+ 5 21700
+ 51 21962
+ 21956 21963
= 21964 1
+ 21689 21960
+ 51 21966
+ 21693 21963
+ 51 21968
= 21969 246
= 21968 1
+ 21486 21960
+ 1 21972
+ 454 21963
+ 5 21974
= 21975 8
= 21974 1
+ 21486 21959
+ 51 21978
+ 454 21962
+ 51 21980
= 21981 246
= 21980 1
spec 21722 21698 21723
subst 21983 21716 21498 21727 21984
refl 21979
law 21986
subst 21982 21978 21498 21985 21987
spec 21558 21959 21565
subst 21977 21979 21526 21988 21989
refl 21973
law 21991
subst 21976 21972 21526 21990 21992
spec 21729 21960 21730
subst 21971 21973 21527 21993 21994
subst 21971 21527 21500 21528 21995
refl 21967
law 21997
subst 21970 21966 21500 21996 21998
+ 21956 1
+ 51 21728
= 22000 22001
spec 5633 21689 5634
spec 22002 21960 22003
subst 21965 21967 21501 21999 22004
* 51 21954
* 246 21954
+ 22006 22007
* 51 21956
* 2497 21956
+ 22009 22010
= 22011 1
+ 21954 22007
+ 21956 22010
= 22014 22000
= 22010 1
+ 1 21494
+ 21954 22017
+ 5 21511
+ 21956 22019
= 22020 1
+ 21689 22017
+ 51 22022
+ 21693 22019
+ 51 22024
= 22025 246
= 22024 1
+ 21486 22017
+ 1 22028
+ 454 22019
+ 5 22030
= 22031 8
spec 21722 21494 21723
refl 22029
law 22034
subst 22032 22028 21698 22033 22035
spec 21729 22017 21730
subst 22027 22029 21959 22036 22037
refl 22023
law 22039
subst 22026 22022 21959 22038 22040
spec 22002 22017 22003
subst 22021 22023 21960 22041 22042
* 1 21954
+ 22006 22044
* 5 21956
+ 22009 22046
= 22047 1
+ 21954 22044
+ 21956 22046
= 22050 22000
= 22046 1
+ 52 21771
+ 5650 21773
= 22054 1
+ 1 21771
+ 5 21773
= 22057 8
refl 22056
law 22059
subst 22058 21771 21494 21780 22060
+ 1 21773
= 22054 22062
refl 22053
law 22064
subst 22063 52 1 5653 22065
subst 22055 22056 22017 22061 22066
spec 5659 21689 5661
subst 22052 22053 22017 22067 22068
refl 22049
law 22070
subst 22051 22044 22017 22069 22071
+ 1 22046
= 22047 22073
= 22009 1
+ 5670 21812
+ 5670 21814
= 22077 1
+ 51 21812
+ 51 21814
= 22080 246
refl 22079
law 22082
subst 22081 21812 21689 21841 22083
= 22077 21845
refl 22076
law 22086
subst 22085 5670 51 5682 22087
subst 22078 22079 21954 22084 22088
spec 5689 21689 5695
subst 22075 22076 21954 22089 22090
refl 22045
law 22092
subst 22074 22006 21954 22091 22093
subst 22048 22049 22018 22072 22094
spec 2522 21954 3639
subst 22016 22045 22018 22095 22096
subst 22016 22018 21960 22043 22097
refl 22013
law 22099
subst 22015 22007 21960 22098 22100
+ 1 22010
= 22011 22102
refl 22008
law 22104
subst 22103 22006 21954 22091 22105
subst 22012 22013 21961 22101 22106
* 6695 1
+ 55 2520
= 22108 22109
spec 2523 246 2524
spec 22110 21954 22111
subst 21958 22008 21961 22107 22112
subst 21958 21961 21501 22005 22113
* 208 1
s 22115
* 6693 22116
* 6695 21491
= 22118 22108
= 21491 1
+ 21689 51
+ 21693 51
= 22122 1
+ 51 21486
+ 1 22124
spec 4923 21486 4925
+ 21486 51
+ 1 22127
+ 454 51
+ 5 22129
= 22130 8
= 21556 21891
spec 15 21486 2408
spec 22132 51 22133
refl 22128
law 22135
subst 22131 22127 22124 22134 22136
spec 21729 51 21730
subst 22123 22128 22125 22137 22138
subst 22123 22125 21954 22126 22139
s 21689
= 1 22122
+ 21689 0
s 22143
+ 21693 0
s 22145
= 22146 208
add0 21689
law 22148
refl 22144
law 22150
subst 22147 22143 21689 22149 22151
addS 21689 0
law 22153
subst 22123 22144 22141 22152 22154
refl 22121
law 22156
subst 22142 22121 22141 22155 22157
= 21491 208
= 21490 1
* 246 1
* 2497 5
= 22162 1
+ 55 21486
+ 247 454
= 22165 21891
refl 22164
law 22167
subst 22166 55 1 18940 22168
spec 2522 1 3639
subst 22163 22164 21689 22169 22170
= 21490 64
refl 22115
law 22173
subst 22172 208 246 3664 22174
subst 22160 22161 21689 22171 22175
refl 22116
law 22177
subst 22159 22115 21689 22176 22178
subst 22120 22141 22121 22158 22179
subst 22120 22121 21954 22140 22180
refl 22117
law 22182
subst 22119 22116 21954 22181 22183
* 1 21491
= 21492 22185
* 6683 22116
refl 22187
law 22188
subst 22186 6683 6693 6772 22189
subst 21493 22117 21955 22184 22190
subst 21493 21955 21501 22114 22191
subst 21493 21501 21504 21953 22192
subst 21489 208 5 13117 22193
mp 21482 21483 22194
intro 22195
mp 21479 2408 22196
intro 22197
gen 22198
mp 211 13110 22199
intro 22200
dne 22201
intro 22202
gen 22203
mp 462 21473 22204
intro 22205
spec 213 1 2408
mp 207 22207 11282
intro 22208
gen 22209
mp 453 22206 22210
intro 22211
imp 440 89
all 22213
= 17058 17
imp 22215 89
all 22216
imp 22217 89
imp 22218 89
imp 726 22219
imp 22220 89
imp 22221 89
all 22222
imp 22223 89
spec 430 3711 2408
spec 22224 17 22225
imp 734 89
all 22227
imp 22228 89
spec 22227 1 2408
imp 17065 734
* 496 1
+ 22232 5
= 22233 281
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
imp 14599 22238
imp 22239 89
imp 22240 14608
all 22241
= 433 629
imp 22243 89
all 22244
imp 22245 89
imp 22246 89
imp 271 22247
imp 22248 89
= 629 273
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
imp 271 22254
imp 22255 89
imp 22249 22256
all 22257
all 22258
spec 444 127 2408
spec 22259 17 22260
spec 22242 5 22261
spec 22231 1 22262
mp 440 22263 2408
mp 280 22230 22264
intro 22265
mp 22229 2408 22266
intro 22267
gen 22268
mp 22214 22226 22269
intro 22270
dne 22271
gen 22272
gen 22273
gen 22274
mp 451 22212 22275
intro 22276
mp 439 2408 17204
intro 22278
dne 22279
mp 271 2408 22280
mp 437 2408 2408
intro 22282
intro 22283
mp 439 2408 22284
intro 22285
dne 22286
spec 575 1 2408
= 1 17217
subst 22289 433 142 2408 17225
subst 11000 433 273 17226 22290
mp 274 22288 22291
intro 22292
mp 577 2408 22293
intro 22294
gen 22295
mp 436 22287 22296
intro 22297
dne 22298
mp 277 22281 22299
intro 22300
intro 22301
gen 22302
gen 22303
gen 22304
gen 22305
mp 445 22277 22306
intro 22307
= 419 183
imp 22309 89
all 22310
imp 22311 89
imp 22312 89
imp 417 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 429 22318
all 22319
= 13122 0
imp 22321 89
all 22322
imp 22323 89
imp 22324 89
imp 13121 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
ind 429
+ 58 0
= 22332 0
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
imp 350 22337
imp 22338 89
spec 22328 0 2408
mp 350 2408 20769
* 208 0
+ 22342 0
= 22343 0
spec 22334 0 2408
* 6 0
+ 22346 0
= 22347 1
mul0 208
law 22349
add0 22342
law 22351
subst 22348 22342 0 22350 22352
mp 22344 22345 22353
intro 22354
mp 22336 22341 22355
intro 22356
mp 22339 22340 22357
intro 22358
mp 22330 22331 22359
+ 681 5
= 22361 413
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 10095 22366
imp 22367 89
imp 22368 89
all 22369
imp 22370 89
mp 423 2408 2408
intro 22372
intro 22373
mp 425 2408 22374
intro 22375
dne 22376
+ 17257 5
= 22378 671
imp 22379 89
all 22380
imp 22381 89
imp 22382 89
imp 13148 22383
imp 22384 89
imp 22385 89
all 22386
imp 22387 89
= 6 413
imp 22389 89
= 7141 671
imp 22391 89
all 22392
imp 22393 89
+ 681 183
= 22395 413
imp 22396 89
all 22397
imp 22398 89
imp 22399 89
imp 22394 22400
imp 22401 89
spec 22386 6 2408
imp 2530 89
imp 22404 7166
imp 7285 22405
spec 225 6 2408
spec 22406 413 22407
mp 16407 22408 2408
mp 22390 22409 2408
mp 22394 2408 22410
+ 418 6
= 22412 183
spec 22397 1 2408
+ 678 183
= 22415 1
s 419
s 17247
= 22418 208
refl 22417
law 22420
subst 22419 419 17 2408 22421
addS 418 5
law 22423
subst 22416 22417 183 22422 22424
mp 22413 22414 22425
intro 22426
mp 22399 22411 22427
intro 22428
mp 22402 22403 22429
intro 22430
mp 22388 2408 22431
intro 22432
+ 681 0
= 22434 413
imp 22435 89
all 22436
imp 22437 89
imp 22438 89
imp 10948 22439
imp 22440 89
spec 22386 0 2408
spec 350 127 2408
mp 10948 2408 22443
* 413 208
+ 22445 0
= 22446 183
spec 22436 208 2408
+ 17671 0
= 22449 1
+ 418 413
= 17516 1
+ 64 1
+ 64 183
= 22453 22454
= 1 671
subst 2489 6 413 2408 2491
refl 413
law 22458
subst 22456 413 6 22457 22459
+ 58 6
refl 22461
law 22462
subst 22455 6 413 22460 22463
subst 22452 22412 183 22425 22464
mulS 413 1
law 22466
add0 22445
law 22468
subst 22450 22445 22451 22467 22469
subst 22450 22451 183 22465 22470
mp 22447 22448 22471
intro 22472
mp 22438 22444 22473
intro 22474
mp 22441 22442 22475
intro 22476
mp 22388 2408 22477
intro 22478
mp 22390 22433 22479
intro 22480
dne 22481
mp 22388 2408 22482
intro 22483
gen 22484
mp 422 22377 22485
intro 22486
dne 22487
intro 22488
mp 425 2408 17407
intro 22490
dne 22491
mp 417 22489 22492
mp 22371 2408 22493
intro 22494
gen 22495
mp 428 2408 22496
intro 22497
dne 22498
intro 22499
gen 22500
mp 22320 22360 22501
gen 22502
mp 431 22308 22503
intro 22504
= 8 413
imp 22506 89
all 22507
imp 22508 89
imp 22509 398
imp 359 22510
all 22511
imp 22512 402
imp 22513 89
imp 22514 89
imp 359 22515
imp 22516 89
imp 22517 89
all 22518
imp 22519 89
imp 410 22520
all 22521
imp 1194 398
imp 359 22523
all 22524
imp 22525 215
imp 22526 89
imp 22527 89
imp 359 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
ind 410
= 59 183
imp 22535 89
all 22536
imp 22537 89
imp 1194 22538
imp 359 22539
all 22540
imp 117 89
imp 22541 22542
imp 22543 89
imp 22544 89
imp 350 22545
imp 22546 89
spec 22531 208 2408
= 246 0
imp 22549 89
all 22550
imp 22551 89
spec 196 0 2408
spec 5450 1 5451
spec 5449 0 22554
mp 359 22555 2408
mp 1194 22556 2408
mp 22552 22553 22557
intro 22558
dne 22559
intro 22560
intro 22561
gen 22562
mp 22541 2408 22563
mp 117 22564 7294
intro 22565
mp 22544 22341 22566
intro 22567
mp 22547 22548 22568
intro 22569
mp 22533 22534 22570
= 8 671
imp 22572 89
all 22573
imp 22574 89
imp 22575 398
imp 359 22576
all 22577
imp 745 89
imp 22578 22579
imp 22580 89
imp 22581 89
imp 359 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
* 5 183
= 246 22588
imp 22589 89
all 22590
imp 22591 89
* 17 413
= 59 22593
imp 22594 89
all 22595
imp 22596 89
imp 22509 22597
imp 359 22598
all 22599
= 128 22588
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
imp 22600 22605
imp 22606 89
imp 22607 89
imp 22592 22608
imp 22609 89
spec 22585 21931 2408
spec 366 1 2408
spec 365 6 22612
mp 359 22613 2408
spec 350 5 2408
mp 11301 22614 22615
mp 22592 2408 22616
imp 2489 89
spec 9310 183 9312
imp 478 289
imp 359 22620
spec 22621 1 2408
mp 359 22622 2408
spec 381 17 10096
spec 224 183 17768
mp 22509 22625 2408
mp 22618 22626 2408
mp 417 22624 22627
mp 394 22623 22628
mp 398 22619 22629
mp 22597 2408 22630
intro 22631
= 64 22588
spec 22595 5 2408
= 3618 22593
subst 1153 1 183 2408 11279
* 1 413
= 418 22637
spec 66 183 2408
spec 22638 5 22639
subst 22635 183 1 22636 22640
mp 22633 22634 22641
intro 22642
mp 22597 2408 22643
intro 22644
mp 22618 22632 22645
intro 22646
dne 22647
intro 22648
intro 22649
gen 22650
mp 22600 2408 22651
= 8 22588
imp 22653 89
all 22654
imp 22655 89
spec 7342 1 7343
spec 17916 21931 22657
mp 136 22658 2408
spec 389 1 2408
spec 388 6 22660
mp 11301 22661 22615
mp 22656 22659 22662
mp 22604 22652 22663
intro 22664
mp 22607 22617 22665
intro 22666
mp 22610 22611 22667
intro 22668
intro 22669
mp 136 2408 2408
intro 22671
intro 22672
mp 403 2408 22673
intro 22674
dne 22675
mp 136 22670 22676
intro 22677
mp 401 2408 2408
intro 22679
intro 22680
mp 403 2408 22681
intro 22682
dne 22683
mp 401 22678 22684
intro 22685
mp 404 2408 2408
intro 22687
intro 22688
mp 406 2408 22689
intro 22690
dne 22691
mp 404 22686 22692
intro 22693
mp 406 2408 16373
intro 22695
dne 22696
mp 359 22694 22697
intro 22698
mp 407 22699 2408
mp 22587 2408 22700
intro 22701
gen 22702
mp 409 2408 22703
intro 22704
dne 22705
intro 22706
gen 22707
mp 22522 22571 22708
gen 22709
mp 412 22505 22710
intro 22711
+ 9325 1
= 22713 69
imp 22714 89
all 22715
imp 22716 89
= 25 9325
imp 22718 89
all 22719
imp 22720 89
= 128 19200
imp 22722 89
all 22723
imp 22724 89
+ 19200 1
= 22726 5
imp 22727 89
all 22728
imp 22729 89
imp 22730 136
imp 22725 22731
spec 17917 5650 17918
spec 22732 59 22733
= 5 5650
spec 17771 5650 17772
= 1 9325
refl 5650
law 22738
subst 22737 5650 5 18455 22739
mp 22735 22736 22740
mp 22721 22734 22741
= 22726 163
imp 22743 89
all 22744
imp 22745 89
imp 359 22746
imp 9980 22747
= 162 1342
imp 22749 89
all 22750
imp 22751 89
imp 123 22752
imp 17965 22753
all 22754
= 10545 163
imp 22756 89
all 22757
imp 22758 89
imp 123 22759
imp 10995 22760
all 22761
all 22762
spec 172 5 2408
spec 22763 5 22764
spec 22755 51 22765
spec 22748 1 22766
mp 9976 22767 10002
mp 359 22768 2408
mp 22717 22742 22769
intro 22770
gen 22771
gen 22772
mp 390 22712 22773
intro 22774
+ 2535 1
= 22776 2531
imp 22777 89
all 22778
imp 22779 89
= 4649 18
imp 22781 89
all 22782
imp 22783 89
imp 22784 17914
all 22785
spec 181 5 2408
spec 22786 1 22787
spec 179 51 22788
= 184 2531
imp 22790 89
all 22791
imp 22792 89
= 22776 183
imp 22794 89
all 22795
imp 22796 89
+ 4600 1
= 22798 413
imp 22799 89
all 22800
imp 22801 89
= 22798 5
imp 22803 89
all 22804
imp 22805 89
imp 7285 22806
imp 22802 22807
+ 4636 1
= 22809 17
imp 22810 89
all 22811
imp 22812 89
= 22809 5
imp 22814 89
all 22815
imp 22816 89
imp 123 22817
imp 22813 22818
all 22819
spec 140 2531 2408
spec 22820 6 22821
spec 22808 3645 22822
= 2531 6
imp 2537 22806
spec 125 2531 2408
spec 22825 6 22826
subst 2489 6 2497 2554 2491
subst 2537 2497 6 22828 2534
mp 22824 22827 22829
mp 22797 22823 22830
= 7 2531
imp 22832 89
all 22833
imp 22834 89
imp 201 7285
imp 11008 22836
spec 14031 208 14032
spec 22837 3645 22838
mp 188 22839 2408
= 208 3645
spec 6159 3645 6160
subst 3648 3645 246 3647 3662
subst 3644 246 3645 22843 3664
mp 22841 22842 22844
mp 22835 22840 22845
mp 22793 22831 22846
mp 22780 22789 22847
intro 22848
gen 22849
gen 22850
mp 383 22775 22851
intro 22852
= 1344 463
imp 22854 89
all 22855
imp 22856 89
* 127 64
= 22858 69
spec 22855 64 2408
* 142 2473
= 22861 1
* 368 5
* 1342 17
= 22864 3618
refl 22863
law 22866
subst 22865 368 17 2408 22867
= 1 22864
spec 9907 5 9908
subst 22869 22863 22858 22870 22867
subst 22862 22863 69 22868 22871
mp 22859 22860 22872
intro 22873
mp 22857 2408 22874
intro 22875
gen 22876
mp 371 2408 22877
intro 22878
dne 22879
intro 22880
gen 22881
gen 22882
gen 22883
mp 380 22853 22884
intro 22885
+ 5670 1
= 22887 69
imp 22888 89
all 22889
imp 22890 89
= 246 5670
imp 22892 89
all 22893
imp 22894 89
= 22887 5
imp 22896 89
all 22897
imp 22898 89
imp 22899 359
imp 22895 22900
spec 5450 5670 5451
spec 22901 59 22902
= 51 5670
imp 8594 359
spec 125 51 2408
spec 22905 5670 22906
= 1 5670
refl 5670
law 22909
subst 22908 5670 51 5682 22910
mp 22904 22907 22911
mp 22895 22903 22912
= 22887 163
imp 22914 89
all 22915
imp 22916 89
imp 359 22917
imp 604 22918
= 17976 1342
imp 22920 89
all 22921
imp 22922 89
imp 123 22923
imp 474 22924
all 22925
spec 17991 5 17992
spec 22926 51 22927
spec 22919 1 22928
mp 355 22929 2408
mp 359 22930 2408
mp 22891 22913 22931
intro 22932
intro 22933
gen 22934
gen 22935
mp 367 22886 22936
intro 22937
gen 11307
mp 351 22938 22939
intro 22940
= 0 254
imp 22942 89
all 22943
imp 22944 89
imp 22945 89
imp 252 22946
imp 22947 89
= 0 304
imp 22949 89
all 22950
imp 22951 89
imp 22952 89
imp 302 22953
imp 22954 89
imp 1826 22955
imp 1826 89
= 0 318
imp 22958 89
all 22959
imp 22960 89
imp 22961 89
imp 317 22962
imp 22963 89
imp 22957 22964
imp 22965 89
imp 22956 22966
imp 22967 89
imp 16435 22968
imp 265 22969
all 22970
all 22971
imp 22948 89
imp 22972 22973
imp 22974 89
imp 22975 89
imp 22948 22976
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
spec 343 0 2408
* 51 0
s 22983
= 246 22984
imp 22985 89
all 22986
imp 22987 89
* 1 22984
+ 22989 0
= 0 22990
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
imp 22988 22995
imp 22996 89
* 183 0
s 22998
= 7 22999
imp 23000 89
all 23001
imp 23002 89
* 1 22999
+ 23004 5
= 0 23005
imp 23006 89
all 23007
imp 23008 89
imp 23009 89
imp 23003 23010
imp 23011 89
* 296 0
s 23013
= 295 23014
imp 23015 89
all 23016
imp 23017 89
* 1 23014
+ 23019 6
= 0 23020
imp 23021 89
all 23022
imp 23023 89
imp 23024 89
imp 23018 23025
imp 23026 89
imp 897 23027
= 7 23014
imp 23029 89
all 23030
imp 23031 89
+ 23019 5
= 0 23033
imp 23034 89
all 23035
imp 23036 89
imp 23037 89
imp 23032 23038
imp 23039 89
imp 898 23040
imp 23041 89
imp 23028 23042
imp 23043 89
imp 23012 23044
imp 265 23045
all 23046
all 23047
imp 22997 89
imp 23048 23049
imp 23050 89
imp 23051 89
imp 22997 23052
imp 23053 89
spec 22979 0 2408
+ 51 0
= 23056 22984
spec 22986 0 2408
= 23056 1
= 1 22984
= 22984 208
mul0 51
law 23062
refl 22984
law 23064
subst 23061 22983 0 23063 23065
subst 23060 22984 51 23066 23065
add0 51
law 23068
subst 23059 51 22984 23067 23069
mp 23057 23058 23070
intro 23071
mp 22988 2408 23072
* 0 22984
+ 23074 0
= 0 23075
spec 22992 0 2408
= 1 23075
= 23075 1
+ 0 0
add0 0
law 23081
= 23075 3650
= 23074 1
* 0 51
spec 49 51 2408
= 23074 48
refl 23074
law 23088
subst 23087 22984 51 23066 23089
subst 23084 23085 0 23086 23090
refl 23075
law 23092
subst 23083 23074 0 23091 23093
subst 23079 23080 0 23082 23094
subst 23078 23075 0 23095 23093
mp 23076 23077 23096
intro 23097
mp 22994 23073 23098
intro 23099
mp 22997 2408 23100
mp 23048 2408 16463
mp 22997 23102 23100
intro 23103
mp 23051 23101 23104
intro 23105
mp 23054 23055 23106
intro 23107
mp 22981 22982 23108
intro 23109
gen 23110
mp 346 22941 23111
intro 23112
imp 132 89
= 236 235
= 235 9757
imp 23116 10147
imp 20774 23117
= 9757 236
imp 23119 1453
imp 17914 23120
all 23121
spec 241 5 2408
spec 23122 17 23123
spec 23118 1 23124
imp 22579 478
spec 221 17 2408
spec 23126 5 23127
mp 23114 23128 2408
mp 490 23125 23129
= 1 5582
refl 235
law 23132
subst 23131 235 236 2408 23133
mp 23115 23130 23134
subst 1242 5 17 23135 4532
mp 37 2408 23136
intro 23137
= 9757 235
imp 23139 13612
imp 147 23140
* 142 208
= 23142 236
imp 23143 10760
imp 7335 23144
all 23145
spec 241 17 2408
spec 23146 5 23147
spec 23141 1 23148
mp 132 23149 2408
mp 237 23150 2408
mp 37 2408 23151
intro 23152
mp 23114 23138 23153
intro 23154
dne 23155
intro 23156
gen 23157
gen 23158
gen 23159
mp 245 23113 23160
intro 23161
= 21931 0
= 142 143
= 1 18593
refl 4166
law 23166
subst 23165 4166 127 10496 23167
subst 23164 0 1 11280 23168
subst 12744 128 17 2408 23169
intro 23170
= 22453 0
= 5732 0
imp 23173 206
spec 233 64 2408
spec 23174 1 23175
+ 2473 5
= 23177 1
= 1 22588
mulS 1 5
law 23180
refl 21931
law 23182
subst 23179 21931 22453 23181 23183
subst 23178 21931 0 2408 23184
mp 23172 23176 23185
mp 206 23171 23186
intro 23187
+ 5582 21931
+ 5582 0
= 23189 23190
+ 1 22588
= 23192 3650
= 22588 0
imp 23193 23194
+ 1 22593
= 23196 13
= 22593 5
imp 23197 23198
all 23199
spec 46 21931 2408
spec 23200 0 23201
spec 23195 5582 23202
* 142 183
+ 23204 22588
= 23205 1
* 128 6
* 4648 183
= 23208 1
* 17 6
* 127 183
= 23211 1
+ 23204 0
= 1 23213
add0 5582
law 23215
refl 23190
law 23217
subst 23214 23190 5582 23216 23218
= 1 23204
refl 5582
law 23221
subst 23220 5582 23210 2408 23222
subst 23212 5582 23190 23219 23223
= 23208 5584
refl 23207
law 23226
subst 23225 128 17 2408 23227
subst 23209 23210 23190 23224 23228
+ 3621 127
+ 64 23230
+ 1 23231
= 1 23208
* 2503 2497
* 4917 2499
= 23235 1
+ 5600 23230
+ 5602 1
= 23238 5733
spec 22 64 4936
spec 23239 23230 23240
* 127 2497
+ 5639 23242
* 142 2499
+ 5642 23244
= 23245 1
+ 5600 23242
+ 5602 23244
= 23248 23238
= 23244 1
spec 4893 3621 4894
+ 19200 163
+ 9353 161
= 23253 1
+ 127 163
+ 142 161
= 23256 143
refl 23255
law 23258
subst 23257 163 3621 6781 23259
= 23253 21282
spec 53 127 2408
refl 23252
law 23263
subst 23261 19200 127 23262 23264
subst 23254 23255 3622 23260 23265
* 142 246
+ 9353 1344
= 23267 23268
spec 21073 51 21074
spec 23269 5 23270
subst 23250 23252 3622 23266 23271
subst 23250 3622 23230 23251 23272
refl 23247
law 23274
subst 23249 23242 23230 23273 23275
+ 1 23244
= 23245 23277
refl 23243
law 23279
subst 23278 5639 5600 5663 23280
subst 23246 23247 23237 23276 23281
* 4917 1
+ 59 1344
= 23283 23284
spec 79 127 18503
spec 23285 2497 23286
subst 23236 23243 23237 23282 23287
subst 23236 23237 23232 23241 23288
* 2503 6
* 4917 183
= 23291 23283
refl 23290
law 23293
subst 23292 6 2497 2554 23294
subst 23225 128 2503 4895 23227
subst 23209 23290 23234 23295 23296
subst 23209 23234 23232 23289 23297
subst 23233 23207 23232 23298 23227
+ 23230 5600
+ 1570 142
+ 23301 5602
= 23302 1
+ 64 127
+ 1 23304
+ 3621 23305
+ 2473 142
+ 5 23307
+ 1570 23308
= 23309 1
+ 3621 23304
+ 1 23311
+ 1570 23307
+ 5 23313
= 23314 8
+ 1570 5732
+ 2473 6708
= 23316 23317
spec 6723 64 6724
spec 23318 127 23319
refl 23312
law 23321
subst 23315 23311 23231 23320 23322
spec 6723 1 6724
spec 20295 23304 23324
subst 23310 23312 23232 23323 23325
+ 127 5600
+ 3621 23327
+ 142 5602
+ 1570 23329
= 23330 6708
= 23329 1
+ 127 64
+ 1 23333
+ 142 2473
+ 5 23335
= 23336 8
spec 4893 64 4894
refl 23334
law 23339
subst 23337 23333 23304 23338 23340
spec 4631 64 18816
subst 23332 23334 23305 23341 23342
refl 23328
law 23344
subst 23331 23327 23305 23343 23345
+ 23301 1
+ 1570 143
= 23347 23348
+ 2234 5
+ 23350 1
= 23351 6719
all 23352
spec 23 3621 2408
spec 23353 127 23354
spec 23349 5600 23355
subst 23303 23328 23306 23346 23356
subst 23303 23306 23232 23326 23357
+ 23230 21931
+ 23301 22588
= 23360 23347
= 22588 1
= 22588 59
subst 23363 6 2497 2554 23183
subst 23362 5639 5600 5663 23364
refl 23359
law 23366
subst 23361 21931 5600 23365 23367
= 23205 23192
= 23204 1
= 23204 1344
subst 23371 6 2497 2554 23222
subst 23370 23242 23230 23273 23372
refl 23189
law 23374
subst 23369 5582 23230 23373 23375
subst 23206 23359 23300 23368 23376
subst 23206 23300 23232 23358 23377
subst 23206 23232 23207 23299 23378
subst 23206 23207 23190 23229 23379
mp 23191 23203 23380
mp 23163 23188 23381
mp 13612 2408 23382
intro 23383
gen 23384
mp 131 2408 23385
intro 23386
dne 23387
intro 23388
intro 23389
gen 23390
gen 23391
gen 23392
mp 242 23162 23393
intro 23394
= 8897 0
= 208 0
imp 23396 23397
imp 232 23398
all 23399
= 3650 0
imp 23401 11259
ind 232
mp 23402 23403 11274
= 9 0
nz 8
law 23406
addS 5 1
law 23408
subst 8899 8897 9 23409 8903
subst 8896 8897 0 2408 23410
mp 23405 23407 23411
intro 23412
dne 23413
intro 23414
intro 23415
gen 23416
mp 23400 23404 23417
gen 23418
mp 234 23395 23419
intro 23420
spec 14031 1 14032
spec 7287 5 23422
spec 15174 1 15175
mp 123 23424 2408
mp 202 23425 2408
mp 201 23423 23426
mp 219 23427 2408
mp 16444 16445 23428
intro 23429
dne 23430
intro 23431
intro 23432
gen 23433
gen 23434
mp 230 23421 23435
intro 23436
mp 207 22207 2408
= 672 127
imp 23439 89
all 23440
imp 23441 89
spec 23440 1 2408
+ 671 5
= 23444 1
= 1 148
refl 150
law 23447
subst 23446 150 17 2408 23448
subst 1222 17 150 23449 5465
= 23444 143
+ 4571 1
+ 4624 5
= 23453 1
+ 4624 1
= 23455 4900
spec 5633 127 5634
spec 23456 1 23457
subst 23454 4627 4884 4898 23458
= 23444 13
refl 775
law 23461
subst 23460 413 4571 19361 23462
subst 23445 23452 4884 23459 23463
subst 23445 4884 4881 4915 23464
subst 23451 208 5 13117 23465
subst 23445 150 17 23450 23466
mp 7278 23443 23467
intro 23468
mp 23442 2408 23469
intro 23470
gen 23471
mp 211 23438 23472
intro 23473
dne 23474
mp 7281 2408 23475
intro 23476
= 127 128
subst 23478 0 1 11280 4172
subst 10738 25 5 2408 23479
mp 37 2408 23480
intro 23481
dne 23482
mp 7281 2408 23483
intro 23484
mp 207 23477 23485
intro 23486
dne 23487
mp 7281 2408 23488
intro 23489
gen 23490
mp 122 2408 23491
intro 23492
dne 23493
intro 23494
intro 23495
gen 23496
gen 23497
mp 226 23437 23498
intro 23499
imp 201 89
= 8 183
imp 23502 89
all 23503
imp 23504 89
imp 23501 23505
all 23506
imp 221 23507
all 23508
imp 112 89
imp 23510 1194
all 23511
ind 221
mp 112 2408 7357
intro 23514
dne 23515
intro 23516
gen 23517
mp 23512 23513 23518
spec 189 17 7292
spec 23126 1 2408
imp 745 10976
spec 190 17 2408
spec 23522 1 23523
mp 136 23524 2408
subst 10952 208 5 13117 23525
mp 7281 2408 23526
intro 23527
mp 402 23521 23528
mp 394 23520 23529
subst 22575 208 5 13117 23530
mp 10011 2408 23531
intro 23532
gen 23533
mp 211 23438 23534
intro 23535
dne 23536
mp 23505 2408 23537
intro 23538
spec 112 6 2408
subst 22509 0 1 11280 23540
mp 23505 2408 23541
intro 23542
mp 207 23539 23543
intro 23544
dne 23545
intro 23546
gen 23547
intro 23548
gen 23549
mp 23509 23519 23550
mp 222 23500 23551
intro 23552
imp 23397 89
= 6 208
imp 23555 89
all 23556
imp 23557 89
imp 23554 23558
imp 213 23559
all 23560
imp 11259 89
= 0 208
imp 23563 89
all 23564
imp 23565 89
imp 23562 23566
ind 213
mp 11259 2408 7360
intro 23569
dne 23570
intro 23571
mp 23567 23568 23572
= 208 208
spec 23556 1 2408
refl 208
law 23576
mp 23574 23575 23577
intro 23578
intro 23579
intro 23580
gen 23581
mp 23561 23573 23582
mp 214 23553 23583
intro 23584
mp 201 23423 2408
spec 125 1 2408
spec 124 5 23587
subst 1242 5 1 2408 4532
mp 1153 23588 23589
mp 219 23586 23590
mp 16444 16445 23591
intro 23592
intro 23593
gen 23594
gen 23595
mp 205 23585 23596
intro 23597
nz 1
law 23599
= 8897 2538
= 5788 3650
imp 23602 7185
+ 1 183
= 23604 13
= 183 5
imp 23605 23606
all 23607
spec 46 208 2408
spec 23608 0 23609
spec 23603 5 23610
subst 20780 5 2538 4176 2408
subst 8900 5721 7 20790 8905
subst 8900 7 2538 23612 23613
mp 23601 23611 23614
mp 23397 23600 23615
mp 89 2408 23616
intro 23617
gen 23618
mp 194 2408 23619
intro 23620
dne 23621
intro 23622
gen 23623
mp 197 23598 23624
intro 23625
spec 11006 1 2408
+ 413 5
= 23628 208
= 1 150
refl 25
law 23631
subst 23630 25 5 2408 23632
subst 1242 5 25 23633 4532
= 23628 1
+ 51 42
s 25
s 150
= 1 23638
= 23638 1
+ 42 51
+ 2483 51
= 23642 1
+ 1 2499
spec 4923 17 4925
+ 1 2535
+ 5 4600
= 23647 8
refl 23646
law 23649
subst 23648 2535 2499 4599 23650
+ 2483 1
= 23652 5618
spec 22 17 4936
spec 23653 51 23654
subst 23643 23646 23644 23651 23655
subst 23643 23644 23636 23645 23656
s 42
= 1 23642
+ 42 0
s 23660
+ 2483 0
s 23662
= 23663 208
add0 42
law 23665
refl 23661
law 23667
subst 23664 23660 42 23666 23668
addS 42 0
law 23670
subst 23643 23661 23658 23669 23671
refl 23641
law 23673
subst 23659 23641 23658 23672 23674
= 23638 208
refl 23637
law 23677
subst 23676 25 42 12184 23678
subst 23640 23658 23641 23675 23679
subst 23640 23641 23636 23657 23680
subst 23639 23637 23636 23681 23678
+ 4571 5
= 23683 1
+ 51 150
= 23685 246
refl 5629
law 23687
subst 23686 25 42 12184 23688
= 23452 4627
spec 5633 17 5634
spec 23690 1 23691
subst 23684 5629 23636 23689 23692
= 23628 13
refl 184
law 23695
subst 23694 183 2499 4614 23696
subst 23635 5628 23636 23693 23697
subst 23635 23636 23637 23682 23698
subst 23629 25 5 23634 23699
mp 185 23627 23700
intro 23701
mp 11008 2408 23702
intro 23703
gen 23704
mp 122 2408 23705
intro 23706
dne 23707
intro 23708
gen 23709
gen 23710
mp 191 23626 23711
intro 23712
spec 145 1 2408
+ 128 5
= 23715 18
= 4649 128
= 4648 127
imp 23717 23718
= 15930 8
= 15929 5
imp 23720 23721
all 23722
spec 40 128 2408
spec 23723 17 23724
spec 23719 5 23725
+ 4648 17
= 23727 1
+ 1 2483
+ 148 5
= 1 23730
= 23730 1
+ 4565 5
= 23733 1
+ 5 2503
spec 32 127 5622
+ 17 4648
= 23737 25
refl 5618
law 23739
subst 23738 128 2503 4895 23740
+ 4565 1
+ 17 143
= 23742 23743
spec 18340 127 18341
spec 23744 1 23745
subst 23734 5618 23735 23741 23746
subst 23734 23735 23729 23736 23747
= 23730 13
refl 174
law 23750
subst 23749 150 2483 12471 23751
subst 23732 23652 23729 23748 23752
subst 23731 174 23729 23753 23751
+ 2503 5
+ 4917 17
= 23756 1
+ 1 150
+ 5 148
= 23759 8
refl 23758
law 23761
subst 23760 150 2483 12471 23762
spec 4935 5 4937
subst 23757 23758 23729 23763 23764
= 23727 42
refl 23715
law 23767
subst 23766 128 2503 4895 23768
subst 23728 23755 23729 23765 23769
subst 23728 23729 174 23754 23770
subst 23728 174 18 2408 23771
mp 23716 23726 23772
mp 129 23714 23773
intro 23774
mp 147 2408 23775
intro 23776
gen 23777
mp 177 2408 23778
intro 23779
dne 23780
intro 23781
gen 23782
gen 23783
gen 23784
mp 182 23713 23785
intro 23786
+ 2656 1
= 23788 161
imp 23789 89
all 23790
imp 23791 89
+ 2889 1
= 23793 2656
imp 23794 89
all 23795
imp 23796 89
+ 3621 1344
+ 2656 23798
= 23799 161
spec 23795 23798 2408
+ 1570 64
+ 2889 23802
= 23803 2485
= 1 18233
refl 586
law 23806
subst 23805 586 142 2408 23807
subst 2488 142 586 23808 2494
* 18233 5
+ 1570 23810
+ 2889 23811
* 18233 1
= 23812 23813
= 1 4648
subst 23815 128 17 2408 4721
subst 1222 17 128 23816 5465
= 23812 1
+ 3621 2234
+ 9776 23819
+ 64 23820
* 586 128
* 18233 4648
= 1 23823
= 23823 1
+ 5 479
* 23826 2503
+ 17 281
* 23828 4917
= 23829 1
+ 64 3621
+ 9776 2234
+ 23831 23832
+ 2473 1570
+ 11907 3680
+ 23834 23835
= 23836 1
+ 3621 23832
+ 64 23838
+ 1570 23835
+ 2473 23840
= 23841 5732
+ 1570 18311
+ 11907 6708
= 23843 23844
spec 6723 9776 6724
spec 23845 2234 23846
refl 23839
law 23848
subst 23842 23838 23820 23847 23849
+ 23834 1
= 23851 23317
spec 5776 3621 5777
spec 23852 23832 23853
subst 23837 23839 23821 23850 23854
* 5 2503
* 479 2503
+ 23856 23857
* 17 4917
* 281 4917
+ 23859 23860
= 23861 1
+ 23831 23857
+ 23834 23860
= 23864 23851
= 23860 1
+ 1311 2656
+ 2776 2889
= 23868 1
+ 9776 2656
+ 11907 2889
= 23871 18311
spec 18877 127 18878
refl 23870
law 23874
subst 23872 2656 2234 23873 23875
+ 1 2889
= 23868 23877
refl 23867
law 23879
subst 23878 1311 9776 18879 23880
subst 23869 23870 23832 23876 23881
spec 12924 1 12925
spec 5166 127 23883
subst 23866 23867 23832 23882 23884
refl 23863
law 23886
subst 23865 23857 23832 23885 23887
+ 1 23860
= 23861 23889
= 23859 1
+ 59 3621
+ 69 1570
= 23893 6709
refl 23892
law 23895
subst 23894 59 64 20346 23896
spec 18446 1 18447
spec 72 127 23898
subst 23891 23892 23831 23897 23899
refl 23858
law 23901
subst 23890 23856 23831 23900 23902
subst 23862 23863 23833 23888 23903
* 23828 1
+ 70 2615
= 23905 23906
* 150 1
+ 368 59
= 23908 23909
all 23910
spec 80 5 2408
spec 23911 479 23912
spec 23907 2503 23913
subst 23830 23858 23833 23904 23914
subst 23830 23833 23821 23855 23915
* 23826 128
* 23828 4648
= 23918 23905
refl 23917
law 23920
subst 23919 128 2503 4895 23921
* 1 4648
= 23823 23923
spec 12253 5 12254
refl 23822
law 23926
subst 23924 586 23826 23925 23927
subst 23825 23917 23827 23922 23928
subst 23825 23827 23821 23916 23929
subst 23824 23822 23821 23930 23927
+ 9776 3621
+ 64 23932
+ 2234 23933
+ 11907 1570
+ 2473 23935
+ 3680 23936
= 23937 1
+ 2234 23932
+ 64 23939
+ 3680 23935
+ 2473 23941
= 23942 5732
= 23941 1
+ 2234 3621
+ 9776 23945
+ 3680 1570
+ 11907 23947
= 23948 18311
+ 3680 1
+ 1 3680
= 23950 23951
spec 15 2234 2408
spec 23952 3621 23953
refl 23946
law 23955
subst 23949 23945 23819 23954 23956
+ 3680 18311
+ 11907 23950
= 23958 23959
+ 2223 8
+ 2223 1
+ 5 23962
= 23961 23963
all 23964
spec 34 2234 2408
spec 23965 9776 23966
spec 23960 3621 23967
subst 23944 23946 23820 23957 23968
refl 23940
law 23970
subst 23943 23939 23820 23969 23971
+ 3680 5732
+ 2473 23950
= 23973 23974
spec 23965 64 23966
spec 23975 23932 23976
subst 23938 23940 23821 23972 23977
* 586 1
+ 3621 23979
+ 2234 23980
+ 3680 23811
= 23982 23950
= 23811 1
+ 64 9776
+ 3621 23985
+ 2473 11907
+ 1570 23987
= 23988 1
+ 3621 9776
+ 64 23990
+ 1570 11907
+ 2473 23992
= 23993 5732
spec 6710 9776 6711
refl 23991
law 23996
subst 23994 23990 23932 23995 23997
spec 23318 9776 23319
subst 23989 23991 23933 23998 23999
= 23811 6708
= 23810 1
* 23826 1
* 23828 5
= 24004 1
+ 59 1311
+ 69 2776
= 24007 1
+ 64 1311
+ 2473 2776
= 24010 5732
refl 24009
law 24012
subst 24011 1311 9776 18879 24013
= 24007 12895
refl 24006
law 24016
subst 24015 59 64 20346 24017
subst 24008 24009 23985 24014 24018
spec 23907 1 23913
subst 24005 24006 23985 24019 24020
= 23810 64
refl 23979
law 24023
subst 24022 586 23826 23925 24024
subst 24002 24003 23985 24021 24025
refl 23980
law 24027
subst 24001 23979 23985 24026 24028
subst 23984 23986 23933 24000 24029
refl 23981
law 24031
subst 23983 23980 23933 24030 24032
+ 1 23811
= 23812 24034
+ 2656 23980
refl 24036
law 24037
subst 24035 2656 2234 23873 24038
subst 23818 23981 23934 24033 24039
subst 23818 23934 23821 23978 24040
subst 23818 23821 23822 23931 24041
subst 23814 128 17 23817 24042
subst 23804 586 142 23809 24043
mp 23800 23801 24044
intro 24045
mp 23797 2408 24046
intro 24047
gen 24048
mp 131 2408 24049
intro 24050
dne 24051
mp 23792 2408 24052
intro 24053
gen 24054
mp 146 2408 24055
intro 24056
dne 24057
intro 24058
intro 24059
gen 24060
gen 24061
gen 24062
gen 24063
mp 173 23787 24064
intro 24065
+ 2185 1
= 24067 148
imp 24068 89
all 24069
imp 24070 89
+ 2188 1
= 24072 2185
imp 24073 89
all 24074
imp 24075 89
+ 2185 8
= 24077 148
spec 24074 8 2408
+ 2188 18
= 24080 2503
+ 18233 1
= 24080 24082
= 24080 1
+ 5 4621
+ 1 24085
+ 586 128
+ 18233 4648
= 1 24088
= 24088 1
+ 23826 2503
+ 23828 4917
= 24092 1
+ 1 4621
+ 5 24094
spec 32 4621 5622
+ 479 2503
+ 5 24097
+ 281 4917
+ 17 24099
= 24100 25
= 24099 1
+ 1 2185
+ 5 2188
= 24104 8
spec 12253 127 12254
refl 24103
law 24107
subst 24105 2185 4621 24106 24108
+ 629 8
+ 5 12381
= 24110 24111
all 24112
spec 34 479 2408
spec 24113 1 24114
spec 4591 127 24115
subst 24102 24103 24094 24109 24116
refl 24098
law 24118
subst 24101 24097 24094 24117 24119
+ 23828 1
+ 17 4589
= 24121 24122
spec 18340 479 18341
spec 24123 2503 24124
subst 24093 24098 24095 24120 24125
subst 24093 24095 24086 24096 24126
+ 23826 128
+ 23828 4648
= 24129 24121
refl 24128
law 24131
subst 24130 128 2503 4895 24132
+ 1 4648
= 24088 24134
refl 24087
law 24136
subst 24135 586 23826 23925 24137
subst 24090 24128 24091 24133 24138
subst 24090 24091 24086 24127 24139
subst 24089 24087 24086 24140 24137
+ 4621 13
+ 142 281
+ 24143 2984
= 24144 1
+ 1 23826
+ 127 24146
+ 5 23828
+ 142 24148
= 24149 1
+ 127 23826
+ 1 24151
+ 142 23828
+ 5 24153
= 24154 8
+ 142 25
= 24156 23743
spec 4905 5 4906
spec 24157 479 24158
refl 24152
law 24160
subst 24155 24151 24085 24159 24161
spec 4631 23826 18816
subst 24150 24152 24086 24162 24163
+ 479 13
+ 127 24165
+ 281 2984
+ 142 24167
= 24168 143
= 24167 1
+ 1 586
+ 5 18233
= 24172 8
refl 24171
law 24174
subst 24173 586 23826 23925 24175
spec 4591 5 24115
subst 24170 24171 24146 24176 24177
refl 24166
law 24179
subst 24169 24165 24146 24178 24180
+ 24143 1
+ 142 4589
= 24182 24183
= 12653 4902
all 24185
spec 23 127 2408
spec 24186 479 24187
spec 24184 13 24188
subst 24145 24166 24147 24181 24189
subst 24145 24147 24086 24164 24190
+ 4621 8
+ 24143 18
= 24193 24182
refl 24192
law 24195
subst 24194 8 13 5758 24196
+ 1 18
= 24080 24198
refl 24077
law 24200
subst 24199 2185 4621 24106 24201
subst 24084 24192 24142 24197 24202
subst 24084 24142 24086 24191 24203
subst 24084 24086 24087 24141 24204
subst 24083 128 17 23817 24205
subst 24081 586 142 23809 24206
mp 24078 24079 24207
intro 24208
mp 24076 2408 24209
intro 24210
gen 24211
mp 131 2408 24212
intro 24213
dne 24214
mp 24071 2408 24215
intro 24216
gen 24217
mp 146 2408 24218
intro 24219
dne 24220
intro 24221
intro 24222
gen 24223
gen 24224
gen 24225
gen 24226
mp 160 24066 24227
intro 24228
= 4629 17
spec 10993 8 2408
+ 479 18
= 24232 1
= 24232 13
= 1 15929
subst 24235 4648 127 2408 16058
subst 2271 127 4648 24236 5587
+ 1 4917
+ 15929 5
= 1 24239
= 24239 1
+ 16221 5
= 24242 1
+ 5 4892
spec 32 142 5622
+ 17 586
= 24246 25
spec 4579 1 4580
refl 4630
law 24249
subst 24247 143 4892 24248 24250
+ 16221 1
+ 17 4577
= 24252 24253
spec 18340 142 18341
spec 24254 1 24255
subst 24243 4630 24244 24251 24256
subst 24243 24244 24238 24245 24257
= 24239 13
spec 4579 5 4580
refl 4649
law 24261
subst 24259 4648 4917 24260 24262
subst 24241 4934 24238 24258 24263
subst 24240 4649 24238 24264 24262
+ 142 13
+ 479 2984
= 24267 1
+ 5 15929
= 24269 8
refl 24134
law 24271
subst 24270 4648 4917 24260 24272
spec 4592 1 4593
spec 4904 5 24274
subst 24268 24134 24238 24273 24275
= 24232 4577
refl 4629
law 24278
subst 24277 8 13 5758 24279
subst 24233 24266 24238 24276 24280
subst 24233 24238 4649 24265 24281
subst 24234 4648 127 24237 24282
subst 24233 128 17 23817 24283
mp 24230 24231 24284
intro 24285
mp 10995 2408 24286
intro 24287
gen 24288
mp 131 2408 24289
intro 24290
dne 24291
mp 17914 2408 24292
intro 24293
gen 24294
mp 131 2408 24295
intro 24296
dne 24297
intro 24298
intro 24299
gen 24300
gen 24301
gen 24302
mp 141 24229 24303
intro 24304
= 2538 1
spec 121 0 2408
= 2540 1
subst 24308 5 1 2408 2544
mp 24306 24307 24309
intro 24310
intro 24311
gen 24312
gen 24313
mp 126 24305 24314
intro 24315
= 3645 208
spec 115 51 2408
subst 1151 208 246 3664 23577
subst 3649 246 208 24319 3647
mp 24317 24318 24320
intro 24321
gen 24322
mp 118 24316 24323
intro 24324
spec 110 1 2408
mp 3 24326 5417
intro 24327
gen 24328
mp 113 24325 24329
intro 24330
= 3650 1
spec 105 0 2408
mp 24332 24333 3654
intro 24334
gen 24335
mp 108 24331 24336
intro 24337
* 1 0
= 24339 0
spec 100 0 2408
mul0 1
law 24342
mp 24340 24341 24343
intro 24344
gen 24345
mp 103 24338 24346
intro 24347
spec 95 1 2408
mp 56 24349 18940
intro 24350
gen 24351
mp 98 24348 24352
intro 24353
spec 90 51 2408
mp 53 24355 5653
intro 24356
gen 24357
mp 93 24354 24358
intro 24359
* 69 208
* 17 236
= 24361 24362
imp 84 24363
all 24364
* 59 0
* 5 24339
= 24366 24367
ind 84
* 69 0
= 24370 1
= 5375 70
= 1 5374
refl 24339
law 24374
subst 24373 24339 0 24343 24375
subst 24372 0 24339 24376 5380
subst 4091 5374 24367 24377 5381
mul0 59
law 24379
subst 24371 0 24367 24378 24380
mp 24368 24369 24381
* 463 6
= 24383 1
+ 82 69
* 463 5
+ 24386 463
= 24387 1
+ 83 69
+ 21415 463
= 24390 1
+ 59 5
* 17 24392
+ 69 17
* 127 24394
= 24395 368
= 1 23210
mulS 5 1
law 24398
refl 236
law 24400
subst 24397 236 24392 24399 24401
refl 24393
law 24403
subst 24396 24392 236 24402 24404
= 1 24395
* 127 1207
+ 21415 368
= 24407 24408
spec 19210 59 19211
spec 24409 5 24410
subst 24406 24393 24389 24411 24404
subst 24391 24393 24362 24405 24412
= 24387 20593
refl 24385
law 24415
subst 24414 82 83 2408 24416
subst 24388 24389 24362 24413 24417
mulS 69 1
law 24419
subst 24384 24385 24362 24418 24420
intro 24421
gen 24422
mp 24365 24382 24423
gen 24424
gen 24425
mp 87 24360 24426
intro 24427
* 2134 5
= 24429 1
* 1 18
* 5 2134
= 24432 1
+ 3618 64
+ 3621 2473
= 24435 1
+ 70 64
+ 163 2473
= 24438 7313
spec 66 1 2408
spec 65 5 24440
refl 24437
law 24442
subst 24439 64 59 24441 24443
= 24435 3720
spec 65 17 24440
refl 24434
law 24447
subst 24445 3618 70 24446 24448
subst 24436 24437 77 24444 24449
* 5 128
+ 3621 59
= 24451 24452
spec 73 17 5660
spec 24453 5 24454
subst 24433 24434 77 24450 24455
* 2134 1
* 1 2134
= 24457 24458
spec 66 18 2408
spec 24459 1 24460
subst 24430 24431 77 24456 24461
gen 24462
gen 24463
gen 24464
mp 81 24428 24465
intro 24466
* 17 8897
+ 69 235
= 24468 24469
imp 72 24470
all 24471
* 5 3650
+ 59 5374
= 24473 24474
ind 72
* 17 2538
= 24477 1
= 69 1
+ 59 0
+ 69 0
= 24481 1207
refl 24480
law 24483
subst 24482 0 5374 5381 24484
= 1 24481
add0 59
law 24487
subst 24486 24480 59 24488 24484
subst 24479 24480 24474 24485 24489
= 24477 70
refl 24473
law 24492
subst 24491 3650 1 3654 24493
subst 24478 59 24474 24490 24494
mp 24475 24476 24495
* 127 8898
= 24497 1
* 17 9
* 127 8885
= 24500 1
+ 68 17
* 127 18
+ 24503 127
= 24504 1
+ 71 17
+ 463 163
+ 24507 127
= 24508 1
+ 70 17
+ 69 24510
+ 163 127
+ 463 24512
= 24513 1407
mulS 17 1
law 24515
subst 23131 235 24510 24516 23133
refl 24511
law 24518
subst 24514 24510 235 24517 24519
+ 24507 1
+ 463 7313
= 24521 24522
+ 10741 1
+ 1438 8
= 24524 24525
all 24526
spec 23 69 2408
spec 24527 70 24528
spec 24523 17 24529
subst 24509 24511 24469 24520 24530
= 24504 2503
refl 24502
law 24533
subst 24532 68 71 2408 24534
subst 24505 24506 24469 24531 24535
mulS 17 8
law 24537
subst 24501 24502 24469 24536 24538
= 24497 368
refl 24468
law 24541
subst 24540 8897 9 23409 24542
subst 24498 24499 24469 24539 24543
intro 24544
gen 24545
mp 24472 24496 24546
gen 24547
gen 24548
mp 75 24467 24549
intro 24550
= 236 3711
imp 65 24552
all 24553
= 24339 48
ind 65
= 5374 1
subst 24557 0 48 3583 24343
mp 24555 24556 24558
= 23210 1
= 24394 1
spec 62 1 2408
spec 61 5 24562
subst 3714 3711 3713 24563 3731
= 24394 42
refl 24392
law 24566
subst 24565 59 64 2408 24567
subst 24561 3713 3711 24564 24568
subst 24560 24392 3711 24569 24399
intro 24570
gen 24571
mp 24554 24559 24572
gen 24573
mp 67 24551 24574
intro 24575
* 6 208
+ 236 208
= 24577 24578
imp 61 24579
all 24580
+ 24339 0
= 22342 24582
ind 61
= 22346 1
+ 5374 0
= 1 24586
add0 24339
law 24588
refl 24582
law 24590
subst 24587 24582 24339 24589 24591
subst 4091 24339 24582 24592 24376
subst 24585 0 24582 24593 22350
mp 24583 24584 24594
* 183 6
= 24596 1
+ 11020 183
= 24598 1
+ 60 6
+ 69 5
+ 24601 183
= 24602 1
+ 60 5
s 24604
+ 24601 17
s 24606
= 24607 1
+ 24392 1
s 24609
+ 24394 5
s 24611
= 24612 1
+ 24392 208
+ 24394 6
= 24615 5788
refl 24614
law 24617
subst 24616 24392 236 24402 24618
= 1 24615
addS 24392 1
law 24621
subst 24620 24614 24610 24622 24618
subst 24613 24614 24578 24619 24623
= 24607 208
+ 24601 1
+ 1207 5
= 24626 24627
+ 556 1
+ 1407 5
= 24629 24630
all 24631
spec 29 59 2408
spec 24632 1 24633
spec 24628 5 24634
refl 24605
law 24636
subst 24625 24604 24609 24635 24637
subst 24608 24610 24578 24624 24638
addS 60 5
law 24640
subst 24603 24605 24578 24639 24641
= 24598 23604
subst 24643 58 60 2408 22463
subst 24599 24600 24578 24642 24644
mulS 6 1
law 24646
subst 24597 22461 24578 24645 24647
intro 24648
gen 24649
mp 24581 24595 24650
gen 24651
mp 63 24576 24652
intro 24653
* 51 208
= 24655 208
imp 56 24656
all 24657
= 22983 0
ind 56
mp 24659 24660 23063
* 51 6
= 24662 1
+ 55 51
+ 247 51
= 24665 1
+ 55 0
s 24667
+ 247 0
s 24669
= 24670 1
s 55
= 248 208
refl 24672
law 24674
subst 24673 55 1 2408 24675
= 24670 208
add0 55
law 24678
refl 24668
law 24680
subst 24677 24667 55 24679 24681
subst 24671 24672 208 24676 24682
addS 55 0
law 24684
subst 24666 24668 208 24683 24685
mulS 51 1
law 24687
subst 24663 24664 208 24686 24688
intro 24689
gen 24690
mp 24658 24661 24691
mp 57 24654 24692
intro 24693
= 5650 1
+ 24339 1
+ 5374 5
= 24697 1
= 24697 13
refl 24696
law 24700
subst 24699 24339 0 24343 24701
subst 24698 2 1 5417 24702
mulS 1 0
law 24704
subst 24695 24696 1 24703 24705
gen 24706
mp 54 24694 24707
intro 24708
* 0 208
= 24710 0
imp 49 24711
all 24712
* 0 0
= 24714 0
ind 49
mul0 0
law 24717
mp 24715 24716 24718
* 0 6
= 24720 1
+ 48 0
+ 3558 0
= 24723 1
add0 48
law 24725
subst 24724 48 0 2408 24726
mulS 0 1
law 24728
subst 24721 24722 0 24727 24729
intro 24730
gen 24731
mp 24713 24719 24732
mp 50 24709 24733
intro 24734
= 128 25
imp 24736 13612
= 143 8
imp 24738 10760
all 24739
spec 40 17 2408
spec 24740 5 24741
spec 24737 1 24742
= 150 1
spec 14 5 3646
subst 2484 13 8 24745 2408
subst 24744 42 8 24746 12184
mp 36 24743 24747
intro 24748
gen 24749
gen 24750
gen 24751
mp 47 24735 24752
intro 24753
+ 17 208
= 24755 8897
imp 24756 37
imp 38 24757
all 24758
= 2538 3650
imp 24760 119
ind 38
subst 24308 3650 1 3654 2408
subst 1454 2538 1 24763 4176
intro 24764
mp 24761 24762 24765
= 23637 9
inj 25 8
law 24768
+ 127 6
= 24770 1
subst 24771 8897 9 23409 2408
= 1 24770
addS 17 1
law 24774
refl 24755
law 24776
subst 24773 24755 23637 24775 24777
subst 23640 24755 9 24772 24778
mp 24767 24769 24779
mp 36 2408 24780
intro 24781
intro 24782
gen 24783
mp 24759 24766 24784
gen 24785
gen 24786
mp 41 24754 24787
intro 24788
+ 127 18
= 24790 1
+ 2134 5
= 24792 1
+ 12701 1
= 24794 19070
spec 18340 17 18341
spec 24795 1 24796
= 24792 13
spec 2504 5 2505
refl 19
law 24800
subst 24798 18 2984 24799 24801
subst 24793 7968 31 24797 24802
= 1 24792
+ 2134 1
= 24805 19069
spec 4651 5 4652
spec 24806 1 24807
subst 24804 19 20 24808 24801
subst 24791 19 31 24803 24809
gen 24810
gen 24811
gen 24812
mp 35 24789 24813
intro 24814
+ 17 13
+ 150 17
= 1 24817
spec 4651 1 4652
spec 18339 5 24819
refl 26
law 24821
subst 24818 26 24816 24820 24822
= 24790 128
refl 20
law 24825
subst 24824 8 13 5758 24826
subst 24791 24816 26 24823 24827
subst 24793 20 26 24828 24808
gen 24829
gen 24830
gen 24831
mp 30 24815 24832
intro 24833
+ 18 208
+ 17 8897
= 24835 24836
imp 21 24837
all 24838
+ 8 0
+ 5 3650
= 24840 24841
ind 21
+ 18 0
= 24844 1
= 1 2538
refl 3650
law 24847
subst 24846 3650 1 3654 24848
subst 8659 1 3650 24849 5420
add0 8
law 24851
subst 24845 8 24841 24850 24852
mp 24842 24843 24853
+ 2134 6
= 24855 1
s 19
s 24792
= 24858 1
s 20
s 24790
= 24861 1
+ 17 9
+ 127 8885
= 24864 128
refl 24863
law 24866
subst 24865 9 8897 23410 24867
= 1 24864
addS 17 8
law 24870
subst 24869 24863 24860 24871 24867
subst 24862 24863 24836 24868 24872
= 24858 208
refl 24857
law 24875
subst 24874 19 20 2408 24876
subst 24859 24860 24836 24873 24877
addS 18 1
law 24879
subst 24856 24857 24836 24878 24880
intro 24881
gen 24882
mp 24839 24854 24883
gen 24884
gen 24885
mp 24 24834 24886
intro 24887
= 8897 7945
imp 14 24889
all 24890
= 3650 2
ind 14
= 1 12643
refl 2
law 24895
subst 24894 2 1 5417 24896
subst 24306 1 2 24897 3654
mp 24892 24893 24898
spec 11 1 2408
spec 10 5 24900
subst 7947 7945 7889 24901 7953
subst 8907 8 13 2408 8909
subst 8896 7889 7945 24902 24903
subst 8900 9 7945 24904 23409
intro 24905
gen 24906
mp 24891 24899 24907
gen 24908
mp 16 24888 24909
intro 24910
+ 6 208
s 8897
= 24912 24913
imp 10 24914
all 24915
+ 208 0
= 24917 3651
ind 10
+ 6 0
= 24920 1
subst 23555 1 3650 24849 23577
add0 208
law 24923
subst 24921 208 3651 24922 24924
mp 24918 24919 24925
+ 183 6
= 24927 1
s 7
s 20778
= 24930 1
s 9
s 8885
= 24933 208
refl 24932
law 24935
subst 24934 9 8897 23410 24936
= 24930 208
refl 24929
law 24939
subst 24938 7 9 2408 24940
subst 24931 24932 24913 24937 24941
addS 6 1
law 24943
subst 24928 24929 24913 24942 24944
intro 24945
gen 24946
mp 24916 24926 24947
gen 24948
mp 12 24911 24949
intro 24950
+ 0 208
= 24952 208
imp 3 24953
all 24954
= 23080 0
ind 3
mp 24956 24957 23082
+ 0 6
= 24959 1
s 2
s 12643
= 24962 208
refl 24961
law 24964
subst 24963 2 1 2408 24965
addS 0 1
law 24967
subst 24960 24961 208 24966 24968
intro 24969
gen 24970
mp 24955 24958 24971
mp 4 24951 24972"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 12 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 3 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((Nat.succ n3) = n0) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 * n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n3 * n2)) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + (n3 * n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, ((n0 * n4) = n1)) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → (((Nat.succ n3) = n0) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 * n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n3 * n2)) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + (n3 * n2))))))))))))))))) :=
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
