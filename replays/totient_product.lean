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
v n0
* 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
+ 15 1
* 15 0
s 21
= 20 22
imp 23 5
all 24
imp 25 5
v n2
* 1 22
+ 28 14
= 27 29
imp 30 5
all 31
imp 32 5
imp 33 5
imp 26 34
imp 35 5
s 27
+ 37 1
v n8
= 38 39
imp 40 5
all 41
imp 42 5
s 0
+ 44 1
v n3
* 37 46
s 47
= 45 48
imp 49 5
all 50
imp 51 5
* 1 48
+ 53 0
= 9 54
imp 55 5
all 56
imp 57 5
imp 58 5
imp 52 59
imp 60 5
v n9
= 2 62
imp 63 5
all 64
imp 65 5
= 2 46
imp 67 5
all 68
imp 69 5
imp 70 16
imp 66 71
all 72
s 44
+ 74 1
s 37
* 76 46
s 77
= 75 78
imp 79 5
all 80
imp 81 5
* 1 78
+ 83 44
= 9 84
imp 85 5
all 86
imp 87 5
imp 88 5
imp 82 89
imp 90 5
imp 73 91
imp 73 5
= 45 78
imp 94 5
all 95
imp 96 5
+ 83 0
= 9 98
imp 99 5
all 100
imp 101 5
imp 102 5
imp 97 103
imp 104 5
imp 93 105
imp 106 5
imp 92 107
imp 108 5
imp 61 109
imp 43 110
all 111
all 112
s 9
+ 114 1
v n6
s 116
* 117 0
s 118
= 115 119
imp 120 5
all 121
imp 122 5
* 1 119
+ 124 9
= 27 125
imp 126 5
all 127
imp 128 5
imp 129 5
imp 123 130
imp 131 5
imp 132 5
imp 113 133
imp 134 5
imp 135 5
imp 36 136
imp 137 5
imp 138 5
all 139
imp 140 5
imp 141 5
all 142
imp 143 5
v n7
= 38 145
imp 146 5
all 147
imp 148 5
= 2 39
imp 150 5
all 151
imp 152 5
imp 153 71
all 154
imp 155 91
imp 155 5
imp 157 105
imp 158 5
imp 156 159
imp 160 5
imp 61 161
imp 149 162
all 163
all 164
s 46
+ 166 1
s 3
* 168 0
s 169
= 167 170
imp 171 5
all 172
imp 173 5
* 1 170
+ 175 46
= 27 176
imp 177 5
all 178
imp 179 5
imp 180 5
imp 174 181
imp 182 5
imp 183 5
imp 165 184
imp 185 5
imp 186 5
imp 36 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 192 5
all 193
imp 194 5
* 39 145
= 38 196
imp 197 5
all 198
imp 199 5
* 62 39
= 2 201
imp 202 5
all 203
imp 204 5
imp 205 71
all 206
imp 207 91
imp 207 5
imp 209 105
imp 210 5
imp 208 211
imp 212 5
imp 61 213
imp 200 214
all 215
all 216
* 9 46
s 218
+ 219 1
* 116 3
s 221
* 222 0
s 223
= 220 224
imp 225 5
all 226
imp 227 5
* 1 224
+ 229 218
= 27 230
imp 231 5
all 232
imp 233 5
imp 234 5
imp 228 235
imp 236 5
imp 237 5
imp 217 238
imp 239 5
imp 240 5
imp 36 241
imp 242 5
imp 243 5
all 244
imp 245 5
imp 246 5
all 247
imp 248 5
imp 195 249
imp 144 250
imp 19 251
all 252
all 253
all 254
all 255"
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
* 51 5
s 557
= 298 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 0
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
= 184 0
imp 572 89
all 573
imp 574 89
* 183 127
s 576
= 7 577
imp 578 89
all 579
imp 580 89
* 1 577
+ 582 5
= 142 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 581 588
imp 589 89
v n6
= 59 591
imp 592 89
all 593
imp 594 89
imp 510 259
imp 595 596
all 597
s 6
+ 599 1
s 183
* 601 127
s 602
= 600 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 6
= 142 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
imp 598 616
imp 598 89
= 7 603
imp 619 89
all 620
imp 621 89
+ 608 5
= 142 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 622 628
imp 629 89
imp 618 630
imp 631 89
imp 617 632
imp 633 89
imp 590 634
imp 575 635
all 636
all 637
imp 571 89
imp 638 639
imp 640 89
imp 641 89
imp 571 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
= 298 6
imp 652 89
all 653
imp 654 89
all 655
= 298 69
imp 657 89
all 658
imp 659 89
imp 302 660
imp 443 661
all 662
all 663
= 330 69
imp 665 89
all 666
imp 667 89
imp 334 668
all 669
all 670
all 671
= 8 127
imp 673 89
all 674
imp 675 89
imp 676 258
imp 302 677
all 678
imp 136 89
imp 679 680
imp 681 89
imp 682 89
imp 302 683
imp 684 89
imp 685 89
all 686
imp 687 89
all 688
all 689
= 7 394
imp 691 89
all 692
imp 693 89
* 394 1
+ 695 5
= 696 17
imp 697 89
all 698
imp 699 89
imp 700 89
imp 694 701
imp 702 89
imp 703 89
all 704
imp 705 89
all 706
all 707
* 577 1
+ 709 5
= 710 142
imp 711 89
all 712
imp 713 89
imp 714 89
imp 581 715
imp 716 89
imp 717 590
all 718
all 719
all 720
all 721
imp 590 89
all 723
imp 724 89
all 725
all 726
all 727
imp 302 212
all 729
* 5 365
s 731
= 58 732
imp 733 89
all 734
imp 735 89
imp 302 736
all 737
* 127 17
* 739 59
* 163 70
= 740 741
all 742
all 743
all 744
all 745
= 298 142
imp 747 89
all 748
imp 749 89
= 8 142
imp 751 89
all 752
imp 753 89
v n5
= 59 755
imp 756 89
all 757
imp 758 89
imp 754 759
imp 302 760
all 761
= 25 127
imp 763 89
all 764
imp 765 89
* 183 755
s 767
* 768 5
* 394 755
s 770
* 771 1
s 772
= 769 773
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 317 780
imp 766 781
imp 762 782
imp 750 783
all 784
all 785
all 786
all 787
s 70
* 5 789
+ 790 1
* 17 791
s 792
s 69
* 794 789
= 793 795
all 796
all 797
all 798
imp 219 510
imp 302 800
all 801
= 7 127
imp 803 89
all 804
imp 805 89
* 6 142
s 807
* 808 1
* 394 142
s 810
* 811 17
s 812
= 809 813
imp 814 89
all 815
imp 816 89
imp 806 817
all 818
imp 819 89
all 820
imp 821 89
imp 802 822
imp 443 823
all 824
all 825
s 695
+ 739 5
* 827 828
+ 17 829
* 1 828
+ 831 17
* 832 394
+ 833 5
= 830 834
all 835
all 836
all 837
all 838
= 184 811
imp 840 89
all 841
imp 842 89
* 1 811
+ 844 17
= 755 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
* 811 1
= 853 5
imp 854 89
all 855
imp 856 89
+ 755 5
= 858 845
imp 859 89
all 860
imp 861 89
imp 862 89
imp 843 863
imp 864 89
imp 857 865
imp 852 866
all 867
all 868
all 869
all 870
all 871
= 298 127
imp 873 89
all 874
imp 875 89
= 59 142
imp 877 89
all 878
imp 879 89
imp 676 880
imp 302 881
all 882
= 5 845
imp 884 89
all 885
imp 886 89
imp 887 89
imp 843 888
imp 889 89
= 184 755
imp 891 89
all 892
imp 893 89
* 183 591
s 895
= 7 896
imp 897 89
all 898
imp 899 89
v n7
* 1 896
+ 902 5
= 901 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 900 908
imp 909 89
= 127 903
imp 911 89
all 912
imp 913 89
imp 914 89
imp 900 915
imp 916 89
imp 910 917
imp 894 918
all 919
all 920
imp 921 89
imp 890 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 676 927
imp 883 928
imp 876 929
all 930
all 931
all 932
all 933
imp 590 754
all 935
all 936
all 937
all 938
s 755
= 435 940
imp 941 89
all 942
imp 943 89
* 434 5
+ 945 127
= 946 755
* 434 1
+ 948 17
= 949 755
imp 950 219
imp 947 951
imp 944 952
all 953
all 954
all 955
all 956
all 957
all 958
= 184 394
imp 960 89
all 961
imp 962 89
+ 695 17
= 964 142
imp 965 89
all 966
imp 967 89
imp 968 89
imp 963 969
imp 970 89
= 696 142
imp 972 89
all 973
imp 974 89
imp 975 89
imp 694 976
imp 977 89
imp 978 119
imp 971 979
all 980
all 981
all 982
all 983
imp 590 717
all 985
all 986
all 987
all 988
= 7 811
imp 990 89
all 991
imp 992 89
+ 844 5
= 755 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 119
imp 852 1002
all 1003
all 1004
all 1005
all 1006
all 1007
= 143 5
imp 1009 89
all 1010
imp 1011 89
* 183 142
s 1013
= 7 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 5
= 127 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
imp 910 1027
imp 894 1028
all 1029
all 1030
imp 1031 89
all 1032
imp 1033 89
imp 1012 1034
imp 679 1035
imp 302 1036
all 1037
all 1038
all 1039
all 1040
s 945
= 480 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 127
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
= 184 591
imp 1056 89
all 1057
imp 1058 89
* 183 901
s 1060
= 7 1061
imp 1062 89
all 1063
imp 1064 89
v n8
* 1 1061
+ 1067 5
= 1066 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1065 1073
imp 1074 89
imp 1075 590
imp 1059 1076
all 1077
all 1078
imp 1079 89
imp 1055 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
all 1088
all 1089
all 1090
all 1091
* 183 1066
s 1093
= 7 1094
imp 1095 89
all 1096
imp 1097 89
v n9
* 1 1094
+ 1100 5
= 1099 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1098 1106
imp 1107 89
imp 1108 910
imp 894 1109
all 1110
all 1111
= 184 127
imp 1113 89
all 1114
imp 1115 89
= 755 1020
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1018 1121
imp 1122 89
imp 1123 910
imp 1116 1124
imp 1112 1125
all 1126
all 1127
all 1128
all 1129
all 1130
all 1131
all 1132
= 59 1066
imp 1134 89
all 1135
imp 1136 89
imp 1137 596
all 1138
imp 1139 616
imp 1139 89
imp 1141 630
imp 1142 89
imp 1140 1143
imp 1144 89
imp 590 1145
imp 1059 1146
all 1147
all 1148
imp 1055 89
imp 1149 1150
imp 1151 89
imp 1152 89
imp 571 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 880 596
all 1162
imp 1163 89
s 591
= 184 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 1146
all 1170
all 1171
s 434
* 1173 5
s 1174
= 480 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 127
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1172 1189
imp 1190 89
imp 1191 89
imp 571 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1164 1200
imp 1161 1201
all 1202
all 1203
all 1204
= 400 1175
imp 1206 89
all 1207
imp 1208 89
+ 1180 394
= 17 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1209 1215
imp 1216 89
imp 1217 89
imp 1172 1218
imp 1219 89
imp 1220 89
imp 571 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1163 1229
imp 1161 1230
all 1231
all 1232
all 1233
imp 1161 89
all 1235
imp 1236 89
all 1237
all 1238
= 59 901
imp 1240 89
all 1241
imp 1242 89
imp 1243 596
all 1244
imp 1245 616
imp 1245 89
imp 1247 630
imp 1248 89
imp 1246 1249
imp 1250 89
imp 590 1251
imp 575 1252
all 1253
all 1254
= 480 558
imp 1256 89
all 1257
imp 1258 89
+ 563 127
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 89
imp 1255 1268
imp 1269 89
imp 1270 89
imp 571 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 206
all 1280
all 1281
= 184 901
imp 1283 89
all 1284
imp 1285 89
= 59 1099
imp 1287 89
all 1288
imp 1289 89
imp 1290 596
all 1291
imp 1292 616
imp 1292 89
imp 1294 630
imp 1295 89
imp 1293 1296
imp 1297 89
imp 590 1298
imp 1286 1299
all 1300
all 1301
* 940 5
s 1303
= 480 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 127
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
imp 1317 89
imp 1302 1318
imp 1319 89
imp 1320 89
imp 571 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 880 259
imp 759 1330
all 1331
imp 1332 209
imp 1332 89
imp 1334 119
imp 1335 89
imp 1333 1336
imp 1337 89
imp 1338 89
imp 1329 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1200 1344
all 1345
all 1346
all 1347
= 435 1304
imp 1349 89
all 1350
imp 1351 89
+ 1309 142
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1302 1361
imp 1362 89
imp 1363 89
imp 571 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1329 119
imp 1372 1373
all 1374
all 1375
all 1376
all 1377
s 901
= 184 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 1299
all 1384
all 1385
s 940
* 1387 5
s 1388
= 480 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 127
= 17 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
imp 1402 89
imp 1386 1403
imp 1404 89
imp 1405 89
imp 571 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 1 6
imp 1332 1415
imp 1334 261
imp 1417 89
imp 1416 1418
imp 1419 89
imp 1414 1420
imp 1372 1421
all 1422
all 1423
all 1424
all 1425
imp 258 259
imp 510 1427
all 1428
imp 880 1427
all 1430
imp 1429 1431
imp 334 1432
all 1433
all 1434
all 1435
imp 258 596
all 1437
imp 1429 1438
all 1439
all 1440
imp 231 89
all 1442
imp 1443 89
imp 1444 206
all 1445
imp 258 258
imp 102 1447
all 1448
imp 1449 89
imp 92 1450
imp 1451 89
imp 1452 89
imp 102 1453
imp 1454 89
all 1455
+ 69 1
= 1457 127
imp 1458 89
imp 806 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 302 1467
all 1468
all 1469
= 17 0
= 1 127
imp 1471 1472
+ 330 5
= 1474 142
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 806 1479
imp 1480 89
imp 876 1481
imp 1482 89
imp 1473 1483
imp 1484 89
imp 1461 1485
all 1486
all 1487
all 1488
all 1489
imp 292 515
+ 70 5
= 1492 127
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 317 1497
imp 1498 89
imp 443 1499
imp 1500 89
imp 1491 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
all 1506
all 1507
imp 510 258
imp 880 1509
all 1510
imp 1511 89
imp 258 1512
imp 1513 89
imp 1514 89
imp 510 1515
imp 1516 89
imp 880 258
imp 510 1518
all 1519
imp 1520 89
imp 510 1521
imp 1522 89
imp 1523 89
imp 258 1524
imp 1525 89
imp 1517 1526
all 1527
all 1528
all 1529
= 330 18
imp 1531 89
all 1532
imp 1533 89
imp 1534 338
imp 334 1535
all 1536
all 1537
all 1538
imp 1534 334
imp 338 1540
all 1541
all 1542
all 1543
+ 17 163
+ 0 330
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 291
all 1554
all 1555
* 755 5
+ 142 1557
* 755 1
+ 127 1559
= 1558 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
+ 127 1557
+ 17 1559
= 1568 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 1558 1569
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1576 1583
imp 1567 1584
all 1585
all 1586
all 1587
all 1588
* 142 5
+ 127 1590
* 142 1
+ 17 1592
= 1591 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
+ 17 1590
+ 127 1592
= 1601 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1600 1609
all 1610
all 1611
all 1612
= 1592 127
imp 1614 89
all 1615
imp 1616 89
imp 1600 1576
imp 1617 1618
all 1619
all 1620
all 1621
all 1622
imp 291 1553
all 1624
all 1625
imp 759 258
imp 880 1627
all 1628
imp 1629 89
imp 880 1630
imp 1631 89
imp 1632 89
imp 510 1633
imp 1634 89
imp 510 1627
all 1636
imp 1637 89
imp 880 1638
imp 1639 89
imp 1640 89
imp 258 1641
imp 1642 89
imp 1635 1643
imp 1567 1644
all 1645
all 1646
all 1647
all 1648
imp 1471 292
= 7 142
imp 1651 89
all 1652
imp 1653 89
+ 739 1
= 1655 142
imp 1656 89
imp 1654 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 876 1662
imp 1663 89
imp 1650 1664
imp 1665 89
imp 1461 1666
all 1667
all 1668
all 1669
all 1670
imp 292 206
imp 443 1464
imp 1673 89
imp 1672 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
all 1679
all 1680
= 480 755
imp 1682 89
all 1683
imp 1684 89
* 142 127
+ 1686 17
= 1687 755
imp 1688 89
imp 1685 1689
imp 1690 89
= 7 755
imp 1692 89
all 1693
imp 1694 89
+ 1590 1
= 1696 755
imp 1697 89
imp 1695 1698
imp 1699 89
= 127 5
= 17 1
imp 1702 89
imp 1701 1703
imp 1704 89
imp 1700 1705
imp 1691 1706
all 1707
all 1708
all 1709
all 1710
all 1711
all 1712
imp 1485 1461
imp 1666 1714
imp 876 1715
all 1716
all 1717
all 1718
all 1719
imp 1485 1458
imp 1666 1721
all 1722
all 1723
all 1724
all 1725
+ 142 330
= 1545 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1503 1734
all 1735
all 1736
all 1737
= 127 0
= 5 17
imp 1739 1740
= 184 142
imp 1742 89
all 1743
imp 1744 89
+ 1592 17
= 1746 127
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1745 1751
imp 1752 89
imp 750 1753
imp 1754 89
imp 1741 1755
imp 1756 89
imp 759 1518
all 1758
imp 1759 89
imp 510 1760
imp 1761 89
imp 1762 89
imp 880 1763
imp 1764 89
imp 1643 1765
imp 1757 1766
all 1767
all 1768
all 1769
all 1770
imp 1517 89
all 1772
imp 1773 89
imp 766 1774
all 1775
all 1776
all 1777
all 1774
all 1779
* 739 1
= 1781 163
imp 1782 89
all 1783
imp 1784 89
imp 291 1785
all 1786
all 1787
all 1788
imp 1471 89
imp 1785 291
imp 1790 1791
all 1792
all 1793
all 1794
= 330 755
imp 1796 89
all 1797
imp 1798 89
= 330 142
imp 1800 89
all 1801
imp 1802 89
imp 759 880
imp 595 1804
all 1805
imp 1806 89
imp 1803 1807
imp 1808 89
imp 1809 89
imp 1799 1810
imp 1811 89
* 17 755
= 59 1813
imp 1814 89
all 1815
imp 1816 89
* 17 142
= 59 1818
imp 1819 89
all 1820
imp 1821 89
* 17 127
= 59 1823
imp 1824 89
all 1825
imp 1826 89
imp 1822 1827
imp 1817 1828
imp 1812 1829
all 1830
all 1831
all 1832
all 1833
all 1834
imp 119 291
all 1836
all 1837
= 55 17
imp 1839 89
all 1840
imp 1841 89
= 59 51
imp 1843 89
all 1844
imp 1845 89
imp 258 1846
imp 510 1847
all 1848
imp 1849 89
imp 97 1850
imp 1851 89
imp 1852 89
imp 1842 1853
imp 1854 89
imp 1429 1855
all 1856
all 1857
= 59 739
imp 1859 89
all 1860
imp 1861 89
imp 1862 510
imp 510 1862
imp 1864 89
imp 1863 1865
imp 1866 89
imp 1438 1867
all 1868
all 1869
all 1870
imp 258 1330
all 1872
imp 1862 258
imp 258 1862
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1873 1878
all 1879
all 1880
all 1881
= 59 1686
imp 1883 89
all 1884
imp 1885 89
imp 1886 1427
all 1887
imp 1429 89
imp 1431 1889
imp 1890 89
imp 1888 1891
imp 1891 1888
imp 1893 89
imp 1892 1894
imp 1895 89
all 1896
all 1897
all 1898
= 250 127
imp 1900 89
all 1901
imp 1902 89
imp 260 1472
imp 880 1904
all 1905
imp 1906 89
imp 1903 1907
imp 1908 89
imp 334 89
* 1099 901
= 184 1911
imp 1912 89
all 1913
imp 1914 89
v n10
* 1916 1099
= 59 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 596
all 1922
imp 1923 616
imp 1923 89
imp 1925 630
imp 1926 89
imp 1924 1927
imp 1928 89
imp 590 1929
imp 1915 1930
all 1931
all 1932
* 901 755
s 1934
* 1935 5
s 1936
= 435 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 142
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 89
imp 1933 1951
imp 1952 89
imp 1953 89
imp 571 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1915 1299
all 1963
all 1964
+ 142 127
s 1966
+ 1967 1
= 1968 1937
imp 1969 89
all 1970
imp 1971 89
+ 1942 1966
= 17 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 1980 89
imp 1965 1981
imp 1982 89
imp 1983 89
imp 571 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1329 1992
imp 1962 1993
all 1994
all 1995
s 1911
= 184 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 1930
all 2002
all 2003
s 1935
* 2005 5
s 2006
= 435 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 142
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
imp 2020 89
imp 2004 2021
imp 2022 89
imp 2023 89
imp 571 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2001 1299
all 2033
all 2034
= 1968 2007
imp 2036 89
all 2037
imp 2038 89
+ 2012 1966
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2039 2045
imp 2046 89
imp 2047 89
imp 2035 2048
imp 2049 89
imp 2050 89
imp 571 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 1414 2059
imp 2032 2060
all 2061
all 2062
imp 1996 2063
imp 1910 2064
imp 1909 2065
all 2066
all 2067
all 2068
imp 759 596
all 2070
= 184 1066
imp 2072 89
all 2073
imp 2074 89
v n11
* 2076 1916
= 59 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 596
all 2082
imp 2083 616
imp 2083 89
imp 2085 630
imp 2086 89
imp 2084 2087
imp 2088 89
imp 590 2089
imp 2075 2090
all 2091
all 2092
* 1165 5
s 2094
= 435 2095
imp 2096 89
all 2097
imp 2098 89
* 1 2095
+ 2100 142
= 17 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2099 2106
imp 2107 89
imp 2108 89
imp 2093 2109
imp 2110 89
imp 2111 89
imp 571 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
= 59 1916
imp 2121 89
all 2122
imp 2123 89
imp 2124 596
all 2125
imp 2126 616
imp 2126 89
imp 2128 630
imp 2129 89
imp 2127 2130
imp 2131 89
imp 590 2132
imp 1286 2133
all 2134
all 2135
imp 2136 1318
imp 2137 89
imp 2138 89
imp 571 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2075 2133
all 2148
all 2149
= 1968 2095
imp 2151 89
all 2152
imp 2153 89
+ 2100 1966
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 2150 2163
imp 2164 89
imp 2165 89
imp 571 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2147 2174
imp 2120 2175
all 2176
all 2177
s 1066
= 184 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 2090
all 2184
all 2185
s 1165
* 2187 5
s 2188
= 435 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 142
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 89
imp 2186 2203
imp 2204 89
imp 2205 89
imp 571 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2183 2133
all 2215
all 2216
= 1968 2189
imp 2218 89
all 2219
imp 2220 89
+ 2194 1966
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 2217 2230
imp 2231 89
imp 2232 89
imp 571 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2147 2241
imp 2214 2242
all 2243
all 2244
imp 2178 2245
imp 2071 2246
all 2247
all 2248
all 2249
all 2250
* 1916 1066
+ 2252 1379
= 184 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 2090
all 2258
all 2259
* 1066 591
+ 2261 940
s 2262
* 2263 5
s 2264
= 435 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 142
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 89
imp 2260 2279
imp 2280 89
imp 2281 89
imp 571 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 480 2189
imp 2291 89
all 2292
imp 2293 89
+ 2194 127
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
imp 2217 2303
imp 2304 89
imp 2305 89
imp 571 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2257 2133
all 2315
all 2316
= 1968 2265
imp 2318 89
all 2319
imp 2320 89
+ 2270 1966
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 89
imp 2317 2330
imp 2331 89
imp 2332 89
imp 571 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2314 2341
imp 2290 2342
all 2343
all 2344
imp 1654 2345
all 2346
imp 1996 2347
imp 1910 2348
imp 1909 2349
all 2350
all 2351
all 2352
imp 291 89
all 1996
imp 2354 2355
imp 521 2356
all 2357
all 2358
imp 338 1534
imp 334 2360
all 2361
all 2362
all 2363
+ 127 17
= 59 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 259
imp 510 2370
all 2371
imp 2372 1429
imp 1429 2372
imp 2374 89
imp 2373 2375
imp 2376 89
all 2377
all 2378
imp 1059 1252
all 2380
all 2381
imp 2382 1150
imp 2383 89
imp 2384 89
imp 571 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 1059 1299
all 2394
all 2395
imp 2396 1150
imp 2397 89
imp 2398 89
imp 571 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
+ 1066 591
= 184 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 1299
all 2413
all 2414
+ 755 127
s 2416
+ 2417 1
+ 591 142
s 2419
* 2420 5
s 2421
= 2418 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 2416
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2415 2436
imp 2437 89
imp 2438 89
imp 571 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2407 2447
all 2448
all 2449
imp 2393 2450
all 2451
all 2452
* 755 901
= 184 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 1146
all 2459
all 2460
* 127 142
s 2462
+ 2463 1
* 127 755
s 2465
* 2466 5
s 2467
= 2464 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 2462
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 89
imp 2461 2482
imp 2483 89
imp 2484 89
imp 571 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
all 2493
imp 2393 2494
all 2495
all 2496
= 250 142
imp 2498 89
all 2499
imp 2500 89
= 1 142
imp 260 2502
imp 759 2503
all 2504
imp 2505 89
imp 2501 2506
imp 2507 89
imp 1617 89
imp 1286 1146
all 2510
all 2511
imp 2512 1361
imp 2513 89
imp 2514 89
imp 571 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 1066 901
= 184 2524
imp 2525 89
all 2526
imp 2527 89
* 1099 1066
= 59 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 596
all 2534
imp 2535 616
imp 2535 89
imp 2537 630
imp 2538 89
imp 2536 2539
imp 2540 89
imp 590 2541
imp 2528 2542
all 2543
all 2544
* 591 755
s 2546
* 2547 5
s 2548
= 480 2549
imp 2550 89
all 2551
imp 2552 89
* 1 2549
+ 2554 127
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
imp 2562 89
imp 2545 2563
imp 2564 89
imp 2565 89
imp 571 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
= 13 163
imp 2574 2575
imp 2523 2576
imp 2509 2577
imp 2508 2578
all 2579
all 2580
all 2581
all 2582
= 208 127
= 2464 2549
imp 2585 89
all 2586
imp 2587 89
+ 2554 2462
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2545 2597
imp 2598 89
imp 2599 89
imp 571 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2584 2608
imp 2523 2609
imp 2509 2610
imp 2508 2611
all 2612
all 2613
all 2614
all 2615
imp 338 89
imp 668 89
imp 2617 2618
imp 1910 2619
imp 1909 2620
all 2621
all 2622
all 2623
imp 1059 2542
all 2625
all 2626
imp 2627 1150
imp 2628 89
imp 2629 89
imp 571 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 1161 2638
all 2639
all 2640
imp 291 2641
all 2642
all 2643
imp 258 119
imp 291 2645
all 2646
all 2647
imp 1846 259
all 2649
imp 1846 1427
all 2651
imp 89 89
imp 2652 2653
imp 2653 2652
imp 2655 89
imp 2654 2656
imp 2657 89
all 2658
= 184 51
imp 2660 89
all 2661
imp 2662 89
imp 1846 596
all 2664
imp 2665 616
imp 2665 89
imp 2667 630
imp 2668 89
imp 2666 2669
imp 2670 89
imp 590 2671
imp 2663 2672
all 2673
all 2674
* 249 5
s 2676
= 480 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 127
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
imp 2690 89
imp 2675 2691
imp 2692 89
imp 2693 89
imp 571 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 259
all 2703
imp 102 596
all 2705
imp 2706 616
imp 2706 89
imp 2708 630
imp 2709 89
imp 2707 2710
imp 2711 89
imp 590 2712
imp 575 2713
all 2714
all 2715
imp 2716 1268
imp 2717 89
imp 2718 89
imp 571 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 206
all 2728
imp 2075 1299
all 2730
all 2731
imp 2732 2109
imp 2733 89
imp 2734 89
imp 571 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2512 1318
imp 2744 89
imp 2745 89
imp 571 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
s 1686
+ 2755 1
= 2756 2549
imp 2757 89
all 2758
imp 2759 89
+ 2554 1686
= 17 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2760 2766
imp 2767 89
imp 2768 89
imp 2545 2769
imp 2770 89
imp 2771 89
imp 571 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2754 2780
imp 2743 2781
imp 1332 2782
all 2783
all 2784
all 2785
imp 317 2786
all 2787
all 2788
= 7 6
imp 2790 89
all 2791
imp 2792 89
= 7 183
imp 2794 89
all 2795
imp 2796 89
imp 2797 2786
hyp
spec 2788 208 2799
spec 2798 1 2800
spec 107 208 2799
mp 2793 2801 2802
gen 2803
intro 2804
all 2798
imp 2788 2806
all 2807
= 7 0
imp 2809 89
all 2810
imp 2811 89
imp 2812 2786
all 2813
ind 2788
spec 196 1 2799
imp 112 201
imp 575 2817
= 480 17
imp 2819 89
all 2820
imp 2821 89
= 480 5
imp 2823 89
all 2824
imp 2825 89
imp 123 2826
imp 2822 2827
all 2828
spec 140 208 2799
spec 2829 0 2830
spec 2818 1 2831
mp 2812 2832 2799
spec 112 1 2799
mp 112 2833 2834
mp 195 2816 2835
intro 2836
dne 2837
intro 2838
gen 2839
mp 2814 2815 2840
spec 547 1 2799
mp 260 2842 2799
imp 595 1330
all 2844
= 184 1099
imp 2846 89
all 2847
imp 2848 89
imp 2849 2133
all 2850
all 2851
* 1379 5
s 2853
= 435 2854
imp 2855 89
all 2856
imp 2857 89
* 1 2854
+ 2859 142
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2858 2865
imp 2866 89
imp 2867 89
imp 2852 2868
imp 2869 89
imp 2870 89
imp 571 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
= 59 2252
imp 2880 89
all 2881
imp 2882 89
imp 2883 596
all 2884
imp 2885 616
imp 2885 89
imp 2887 630
imp 2888 89
imp 2886 2889
imp 2890 89
imp 590 2891
imp 1915 2892
all 2893
all 2894
= 2756 1937
imp 2896 89
all 2897
imp 2898 89
+ 1942 1686
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 2907 89
imp 2895 2908
imp 2909 89
imp 2910 89
imp 571 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2754 2919
imp 2879 2920
imp 2845 2921
all 2922
all 2923
all 2924
imp 1243 1330
all 2926
= 184 1916
imp 2928 89
all 2929
imp 2930 89
= 59 2076
imp 2932 89
all 2933
imp 2934 89
imp 2935 596
all 2936
imp 2937 616
imp 2937 89
imp 2939 630
imp 2940 89
imp 2938 2941
imp 2942 89
imp 590 2943
imp 2931 2944
all 2945
all 2946
* 2179 5
s 2948
= 435 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 142
= 17 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
imp 2962 89
imp 2947 2963
imp 2964 89
imp 2965 89
imp 571 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
* 1916 901
= 184 2975
imp 2976 89
all 2977
imp 2978 89
* 2076 1066
= 59 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 596
all 2985
imp 2986 616
imp 2986 89
imp 2988 630
imp 2989 89
imp 2987 2990
imp 2991 89
imp 590 2992
imp 2979 2993
all 2994
all 2995
* 1066 755
s 2997
* 2998 5
s 2999
= 2756 3000
imp 3001 89
all 3002
imp 3003 89
* 1 3000
+ 3005 1686
= 17 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3004 3011
imp 3012 89
imp 3013 89
imp 2996 3014
imp 3015 89
imp 3016 89
imp 571 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 2754 3025
imp 2974 3026
imp 2927 3027
all 3028
all 3029
all 3030
= 480 2854
imp 3032 89
all 3033
imp 3034 89
+ 2859 127
= 17 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3035 3041
imp 3042 89
imp 3043 89
imp 2852 3044
imp 3045 89
imp 3046 89
imp 571 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 1059 2944
all 3058
all 3059
imp 3060 1150
imp 3061 89
imp 3062 89
imp 571 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
spec 1238 127 2799
spec 3074 127 3075
* 1917 1066
= 184 3077
imp 3078 89
all 3079
imp 3080 89
* 2077 1099
= 59 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 596
all 3087
imp 3088 616
imp 3088 89
imp 3090 630
imp 3091 89
imp 3089 3092
imp 3093 89
imp 590 3094
imp 3081 3095
all 3096
all 3097
* 755 142
s 3099
+ 3100 1
* 2524 591
s 3102
* 3103 5
s 3104
= 3101 3105
imp 3106 89
all 3107
imp 3108 89
* 1 3105
+ 3110 3099
= 17 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3109 3116
imp 3117 89
imp 3118 89
imp 3098 3119
imp 3120 89
imp 3121 89
imp 571 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
* 591 1
= 3131 755
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
= 591 208
imp 3137 89
all 3138
= 755 0
imp 3140 89
spec 213 755 2799
= 0 755
= 298 591
imp 3144 89
all 3145
imp 3146 89
= 0 1
imp 3148 89
imp 302 3149
spec 204 0 2799
spec 3150 755 3151
= 250 591
imp 3153 89
all 3154
imp 3155 89
= 298 249
imp 3157 89
all 3158
imp 3159 89
imp 254 302
imp 3160 3161
imp 123 302
imp 443 3163
all 3164
spec 140 51 2799
spec 3165 249 3166
spec 3162 755 3167
spec 117 51 2799
mp 3160 3168 3169
= 1 591
imp 260 3171
imp 1243 3172
all 3173
imp 3174 89
imp 3156 3175
mp 3156 2799 2799
intro 3177
intro 3178
mp 3176 2799 3179
intro 3180
dne 3181
mp 3156 3170 3182
mp 3147 3152 3183
refl 755
law 3185
subst 3171 755 0 2799 3186
mp 3143 3184 3187
intro 3188
mp 3141 3142 3189
= 184 3082
imp 3191 89
all 3192
imp 3193 89
v n12
* 3195 2076
* 3196 1916
= 59 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 596
all 3202
imp 3203 616
imp 3203 89
imp 3205 630
imp 3206 89
imp 3204 3207
imp 3208 89
imp 590 3209
imp 3194 3210
all 3211
all 3212
+ 2547 1
* 2529 901
s 3215
* 3216 5
s 3217
= 3214 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 2546
= 17 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
imp 3231 89
imp 3213 3232
imp 3233 89
imp 3234 89
imp 571 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 894 635
all 3244
all 3245
* 901 591
s 3247
+ 3248 1
* 394 5
s 3250
= 3249 3251
imp 3252 89
all 3253
imp 3254 89
* 1 3251
+ 3256 3247
= 17 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3255 3262
imp 3263 89
imp 3264 89
imp 3246 3265
imp 3266 89
imp 3267 89
imp 571 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
* 591 3099
* 2546 142
* 901 2546
= 3279 1
* 755 591
* 142 3281
* 3247 755
= 1 3283
= 3283 1
* 3281 142
* 591 901
* 3287 755
= 3288 1
* 142 591
* 755 3290
* 591 2454
= 3292 1
* 142 755
* 3294 591
* 3281 1
* 755 3131
= 3296 3297
* 591 5
* 3299 1
* 591 59
= 3300 3301
all 3302
spec 86 142 2799
spec 3303 755 3304
spec 3298 591 3305
* 3099 591
* 2546 901
* 1 901
= 3308 3309
* 1 591
= 3131 3311
spec 66 755 2799
spec 3312 142 3313
refl 3307
law 3315
subst 3310 3099 3294 3314 3316
= 1 3308
* 2546 1
* 591 1559
= 3319 3320
* 901 5
* 3322 1
* 901 59
= 3323 3324
all 3325
spec 86 755 2799
spec 3326 142 3327
spec 3321 591 3328
subst 3318 3307 3291 3329 3316
subst 3293 3307 3295 3317 3330
subst 3293 3295 3282 3306 3331
* 591 142
* 755 3333
* 591 1934
= 3335 3131
* 901 1
= 3337 3309
spec 66 591 2799
spec 3338 142 3339
refl 3334
law 3341
subst 3336 3333 3290 3340 3342
* 3287 1
* 591 3337
= 3344 3345
spec 3326 591 3327
spec 3346 142 3347
subst 3289 3334 3291 3343 3348
subst 3289 3291 3282 3332 3349
* 1 755
= 3283 3351
spec 3338 755 3339
refl 3278
law 3354
subst 3352 2546 3281 3353 3355
subst 3285 3286 3282 3350 3356
subst 3284 3278 3282 3357 3355
* 591 3294
* 901 3281
= 3360 1
* 142 2546
* 755 3247
= 3363 1559
refl 3362
law 3365
subst 3364 2546 3281 3353 3366
* 3290 755
* 2454 1
* 755 3337
= 3369 3370
spec 3303 591 3304
spec 3371 755 3372
* 3333 755
* 1934 591
= 3375 3311
refl 3374
law 3377
subst 3376 3333 3290 3340 3378
= 1 3375
* 1934 1
* 901 1559
= 3381 3382
* 1066 5
* 3384 1
* 1066 59
= 3385 3386
all 3387
spec 86 591 2799
spec 3388 142 3389
spec 3383 755 3390
subst 3380 3374 3359 3391 3378
subst 3361 3374 3368 3379 3392
subst 3361 3368 3362 3373 3393
subst 3361 3362 3282 3367 3394
= 3279 3337
refl 3277
law 3397
subst 3396 3099 3294 3314 3398
subst 3280 3359 3282 3395 3399
subst 3280 3282 3278 3358 3400
* 3195 2077
= 184 3402
imp 3403 89
all 3404
imp 3405 89
v n13
* 3407 3196
= 59 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 596
all 3413
imp 3414 616
imp 3414 89
imp 3416 630
imp 3417 89
imp 3415 3418
imp 3419 89
imp 590 3420
imp 3406 3421
all 3422
all 3423
* 1916 2529
s 3425
* 3426 5
s 3427
= 480 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 127
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
imp 3441 89
imp 3424 3442
imp 3443 89
imp 3444 89
imp 571 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
* 5 17
* 1 3454
= 1 1686
* 1 127
* 5 1823
= 3457 3458
= 184 2077
imp 3460 89
all 3461
imp 3462 89
= 59 3196
imp 3464 89
all 3465
imp 3466 89
imp 3467 596
all 3468
imp 3469 616
imp 3469 89
imp 3471 630
imp 3472 89
imp 3470 3473
imp 3474 89
imp 590 3475
imp 3463 3476
all 3477
all 3478
s 2529
* 3480 5
s 3481
= 2464 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 2462
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
imp 3495 89
imp 3479 3496
imp 3497 89
imp 3498 89
imp 571 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
+ 1165 1
= 3508 3482
imp 3509 89
all 3510
imp 3511 89
+ 3487 591
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
imp 3520 89
imp 3479 3521
imp 3522 89
imp 3523 89
imp 571 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
= 184 3196
imp 3533 89
all 3534
imp 3535 89
* 3407 3195
= 59 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 596
all 3542
imp 3543 616
imp 3543 89
imp 3545 630
imp 3546 89
imp 3544 3547
imp 3548 89
imp 590 3549
imp 3536 3550
all 3551
all 3552
+ 1379 1
s 1917
* 3555 5
s 3556
= 3554 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 901
= 17 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
imp 3570 89
imp 3553 3571
imp 3572 89
imp 3573 89
imp 571 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
= 480 3557
imp 3583 89
all 3584
imp 3585 89
+ 3562 127
= 17 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3586 3592
imp 3593 89
imp 3594 89
imp 3553 3595
imp 3596 89
imp 3597 89
imp 571 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
= 142 1
imp 3606 3607
imp 3582 3608
= 184 3537
imp 3610 89
all 3611
imp 3612 89
v n14
* 3614 3407
= 59 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 596
all 3620
imp 3621 616
imp 3621 89
imp 3623 630
imp 3624 89
imp 3622 3625
imp 3626 89
imp 590 3627
imp 3613 3628
all 3629
all 3630
s 2077
* 3632 5
s 3633
= 435 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 142
= 17 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
imp 3647 89
imp 3631 3648
imp 3649 89
imp 3650 89
imp 571 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 480 3634
imp 3660 89
all 3661
imp 3662 89
+ 3639 127
= 17 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3663 3669
imp 3670 89
imp 3671 89
imp 3631 3672
imp 3673 89
imp 3674 89
imp 571 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 119
imp 3659 3684
all 3685
v n15
* 3687 3614
= 59 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 596
all 3693
imp 3694 616
imp 3694 89
imp 3696 630
imp 3697 89
imp 3695 3698
imp 3699 89
imp 590 3700
imp 1286 3701
all 3702
all 3703
imp 3704 1361
imp 3705 89
imp 3706 89
imp 571 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3704 1318
imp 3716 89
imp 3717 89
imp 571 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 119
imp 3715 3727
all 3728
all 3729
spec 1377 2546 2799
spec 3730 2546 3731
spec 3686 127 3732
spec 3609 64 3733
mp 3532 3734 2799
= 208 591
= 3337 591
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
= 250 901
imp 3742 89
all 3743
imp 3744 89
= 1 901
imp 260 3746
imp 1137 3747
all 3748
imp 3749 89
imp 3745 3750
imp 3751 89
= 250 1066
imp 3753 89
all 3754
imp 3755 89
= 1 1066
imp 260 3757
imp 1290 3758
all 3759
imp 3760 89
imp 3756 3761
imp 3762 89
* 1066 1
= 3764 901
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
= 184 2076
imp 3770 89
all 3771
imp 3772 89
= 59 3195
imp 3774 89
all 3775
imp 3776 89
imp 3777 596
all 3778
imp 3779 616
imp 3779 89
imp 3781 630
imp 3782 89
imp 3780 3783
imp 3784 89
imp 590 3785
imp 3773 3786
all 3787
all 3788
+ 940 1
s 1099
* 3791 5
s 3792
= 3790 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 755
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
imp 3806 89
imp 3789 3807
imp 3808 89
imp 3809 89
imp 571 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
= 208 901
+ 2466 1
= 3820 3557
imp 3821 89
all 3822
imp 3823 89
+ 3562 2465
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 3832 89
imp 3553 3833
imp 3834 89
imp 3835 89
imp 571 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3819 3844
imp 3818 3845
imp 3769 3846
imp 3763 3847
= 250 1099
imp 3849 89
all 3850
imp 3851 89
= 1 1099
imp 260 3853
imp 2124 3854
all 3855
imp 3856 89
imp 3852 3857
imp 3858 89
* 1099 1
= 3860 1066
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
= 184 3195
imp 3866 89
all 3867
imp 3868 89
= 59 3407
imp 3870 89
all 3871
imp 3872 89
imp 3873 596
all 3874
imp 3875 616
imp 3875 89
imp 3877 630
imp 3878 89
imp 3876 3879
imp 3880 89
imp 590 3881
imp 3869 3882
all 3883
all 3884
s 1916
* 3886 5
s 3887
= 435 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 142
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
imp 3901 89
imp 3885 3902
imp 3903 89
imp 3904 89
imp 571 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
= 208 1066
= 2464 3634
imp 3915 89
all 3916
imp 3917 89
+ 3639 2462
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
imp 3631 3927
imp 3928 89
imp 3929 89
imp 571 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3914 3938
imp 3913 3939
imp 3865 3940
imp 3859 3941
all 3942
= 250 1916
imp 3944 89
all 3945
imp 3946 89
= 1 1916
imp 260 3948
imp 2935 3949
all 3950
imp 3951 89
imp 3947 3952
imp 3953 89
* 1916 1
= 3955 127
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
= 208 1099
* 3614 901
= 184 3962
imp 3963 89
all 3964
imp 3965 89
* 3687 1066
= 59 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 596
all 3972
imp 3973 616
imp 3973 89
imp 3975 630
imp 3976 89
imp 3974 3977
imp 3978 89
imp 590 3979
imp 3966 3980
all 3981
all 3982
* 3195 755
s 3984
* 3985 5
s 3986
= 2464 3987
imp 3988 89
all 3989
imp 3990 89
* 1 3987
+ 3992 2462
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3991 3998
imp 3999 89
imp 4000 89
imp 3983 4001
imp 4002 89
imp 4003 89
imp 571 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 3961 4012
imp 2523 4013
imp 3960 4014
imp 3954 4015
all 4016
all 4017
spec 2615 591 2799
spec 4018 755 4019
spec 3943 5 4020
spec 3848 1 4021
mp 3752 4022 2799
mp 3741 4023 2799
mp 2974 4024 2799
refl 591
law 4026
subst 3746 591 208 2799 4027
mp 3736 4025 4028
mp 3507 3735 4029
refl 127
law 4031
subst 2502 127 64 4030 4032
* 3454 1
* 5 70
= 4034 4035
spec 86 1 2799
spec 85 5 4037
spec 4036 17 4038
subst 3459 64 127 4033 4039
refl 739
law 4041
subst 3456 739 3455 4040 4042
= 184 1917
imp 4044 89
all 4045
imp 4046 89
imp 4047 2090
all 4048
all 4049
s 3294
+ 4051 1
s 2524
* 4053 5
s 4054
= 4052 4055
imp 4056 89
all 4057
imp 4058 89
* 1 4055
+ 4060 3294
= 17 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4059 4066
imp 4067 89
imp 4068 89
imp 4050 4069
imp 4070 89
imp 4071 89
imp 571 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
= 3337 2546
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
= 3764 3247
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
s 3281
+ 4091 1
= 4092 3482
imp 4093 89
all 4094
imp 4095 89
+ 3487 3281
= 17 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4096 4102
imp 4103 89
imp 4104 89
imp 3479 4105
imp 4106 89
imp 4107 89
imp 571 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
* 127 3281
s 4117
+ 4118 1
= 4119 3428
imp 4120 89
all 4121
imp 4122 89
+ 3433 4117
= 17 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4123 4129
imp 4130 89
imp 4131 89
imp 3424 4132
imp 4133 89
imp 4134 89
imp 571 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 3819 4143
imp 4116 4144
imp 4090 4145
imp 3763 4146
= 3860 2524
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
= 435 3557
imp 4153 89
all 4154
imp 4155 89
+ 3562 142
= 17 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4156 4162
imp 4163 89
imp 4164 89
imp 3553 4165
imp 4166 89
imp 4167 89
imp 571 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
= 184 3408
imp 4177 89
all 4178
imp 4179 89
* 3614 3537
= 59 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 596
all 4186
imp 4187 616
imp 4187 89
imp 4189 630
imp 4190 89
imp 4188 4191
imp 4192 89
imp 590 4193
imp 4180 4194
all 4195
all 4196
* 2076 1917
s 4198
* 4199 5
s 4200
= 2464 4201
imp 4202 89
all 4203
imp 4204 89
* 1 4201
+ 4206 2462
= 17 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4205 4212
imp 4213 89
imp 4214 89
imp 4197 4215
imp 4216 89
imp 4217 89
imp 571 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 3914 4226
imp 4176 4227
imp 4152 4228
imp 3859 4229
all 4230
spec 4018 3099 4019
spec 4231 3454 4232
spec 4147 1 4233
mp 3752 4234 2799
= 3337 755
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
= 3764 5
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
= 3764 3322
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4245 4250
imp 3769 4251
imp 3763 4252
= 3860 17
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
= 3860 5
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
= 3860 69
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4263 4268
imp 4258 4269
imp 3859 4270
all 4271
spec 2623 591 2799
spec 4272 755 4273
spec 4253 142 4274
mp 3752 4275 2799
mp 3741 4276 2799
= 591 51
= 51 591
= 51 1
imp 4280 89
imp 254 4281
spec 204 51 2799
spec 4282 591 4283
mp 3745 2799 2799
intro 4285
intro 4286
mp 3751 2799 4287
intro 4288
dne 4289
mp 3745 4284 4290
subst 3746 591 51 2799 4027
mp 4279 4291 4292
intro 4293
= 3337 901
imp 4295 89
all 4296
imp 4297 89
imp 595 259
imp 1137 4299
= 59 2524
imp 4301 89
all 4302
imp 4303 89
imp 4304 4299
all 4305
= 3337 3247
imp 4307 89
all 4308
imp 4309 89
= 3764 2524
imp 4311 89
all 4312
imp 4313 89
imp 2533 1427
all 4315
imp 1290 1427
all 4317
imp 4316 4318
imp 4314 4319
imp 2124 1427
all 4321
imp 1429 4322
imp 4257 4323
all 4324
spec 1435 591 2799
spec 4325 2546 4326
spec 4320 142 4327
= 2546 2546
spec 4308 755 2799
refl 2546
law 4331
mp 4329 4330 4332
intro 4333
mp 4310 4328 4334
mp 4306 4335 2799
spec 4300 591 4336
spec 92 591 2799
mp 4298 4337 4338
mp 4239 4339 2799
mp 4278 4294 4340
intro 4341
mp 4240 4277 4342
mp 4085 4235 4343
= 3790 2854
imp 4345 89
all 4346
imp 4347 89
+ 2859 755
= 17 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
imp 4356 89
imp 2852 4357
imp 4358 89
imp 4359 89
imp 571 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 1243 4299
all 4369
imp 1243 259
imp 1137 4371
all 4372
= 480 2949
imp 4374 89
all 4375
imp 4376 89
+ 2954 127
= 17 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4377 4383
imp 4384 89
imp 4385 89
imp 2947 4386
imp 4387 89
imp 4388 89
imp 571 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
* 755 127
s 4398
+ 4399 1
= 4400 3482
imp 4401 89
all 4402
imp 4403 89
+ 3487 4398
= 17 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4404 4410
imp 4411 89
imp 4412 89
imp 3479 4413
imp 4414 89
imp 4415 89
imp 571 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4397 4424
imp 3818 4425
imp 4373 4426
imp 1137 259
imp 1290 4428
all 4429
= 480 3793
imp 4431 89
all 4432
imp 4433 89
+ 3798 127
= 17 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4434 4440
imp 4441 89
imp 4442 89
imp 3789 4443
imp 4444 89
imp 4445 89
imp 571 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
= 2756 3557
imp 4455 89
all 4456
imp 4457 89
+ 3562 1686
= 17 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4458 4464
imp 4465 89
imp 4466 89
imp 3553 4467
imp 4468 89
imp 4469 89
imp 571 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4454 4478
imp 3913 4479
imp 4430 4480
all 4481
imp 2124 1330
all 4483
= 184 3407
imp 4485 89
all 4486
imp 4487 89
= 59 3614
imp 4489 89
all 4490
imp 4491 89
imp 4492 596
all 4493
imp 4494 616
imp 4494 89
imp 4496 630
imp 4497 89
imp 4495 4498
imp 4499 89
imp 590 4500
imp 4488 4501
all 4502
all 4503
s 2076
* 4505 5
s 4506
= 435 4507
imp 4508 89
all 4509
imp 4510 89
* 1 4507
+ 4512 142
= 17 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4511 4518
imp 4519 89
imp 4520 89
imp 4504 4521
imp 4522 89
imp 4523 89
imp 571 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
* 3407 901
= 184 4533
imp 4534 89
all 4535
imp 4536 89
* 3614 1066
= 59 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 596
all 4543
imp 4544 616
imp 4544 89
imp 4546 630
imp 4547 89
imp 4545 4548
imp 4549 89
imp 590 4550
imp 4537 4551
all 4552
all 4553
* 2076 755
s 4555
* 4556 5
s 4557
= 2756 4558
imp 4559 89
all 4560
imp 4561 89
* 1 4558
+ 4563 1686
= 17 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4562 4569
imp 4570 89
imp 4571 89
imp 4554 4572
imp 4573 89
imp 4574 89
imp 571 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 2754 4583
imp 4532 4584
imp 4484 4585
all 4586
all 4587
spec 4588 142 2799
spec 4482 5 4589
spec 4427 17 4590
= 3131 3247
imp 4592 89
all 4593
imp 4594 89
= 3337 2524
imp 4596 89
all 4597
imp 4598 89
imp 1137 1427
all 4600
imp 4316 4601
imp 4599 4602
= 3764 17
imp 4604 89
all 4605
imp 4606 89
imp 1429 4318
imp 4607 4608
all 4609
spec 1435 755 2799
spec 4610 2546 4611
spec 4603 142 4612
= 3281 2546
spec 4593 591 2799
= 1 3247
subst 4616 2546 3281 3353 4332
mp 4614 4615 4617
intro 4618
mp 4595 4613 4619
mp 4306 4620 2799
mp 4370 4591 4621
mp 2974 4622 2799
mp 4368 4623 2799
mp 4080 4344 4624
mp 3736 4625 4028
subst 3453 3455 739 4043 4626
subst 3276 3277 3278 3401 4627
mp 3243 2799 4628
intro 4629
gen 4630
mp 3139 3190 4631
intro 4632
dne 4633
mp 3130 2799 4634
intro 4635
= 3214 3251
imp 4637 89
all 4638
imp 4639 89
+ 3256 2546
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4640 4646
imp 4647 89
imp 4648 89
imp 3246 4649
imp 4650 89
imp 4651 89
imp 571 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
* 755 1686
* 3099 127
= 3277 1
* 127 3294
= 1 3278
= 3278 1
* 3294 127
= 3286 1
* 142 2465
= 3291 1
* 2462 755
* 3294 1
* 142 1559
= 4672 4673
* 1557 1
* 755 59
= 4675 4676
all 4677
spec 86 127 2799
spec 4678 142 4679
spec 4674 755 4680
* 1686 755
= 3307 3311
= 1559 3351
spec 66 142 2799
spec 4684 127 4685
refl 4682
law 4687
subst 4683 1686 2462 4686 4688
= 1 3307
* 3099 1
* 755 1592
= 4691 4692
spec 3303 127 3304
spec 4693 755 4694
subst 4690 4682 4669 4695 4688
subst 4670 4682 4671 4689 4696
subst 4670 4671 4664 4681 4697
* 142 4398
= 3334 1559
spec 3312 127 3313
refl 4699
law 4702
subst 4700 4398 2465 4701 4703
spec 3298 127 3305
subst 4668 4699 4669 4704 4705
subst 4668 4669 4664 4698 4706
* 1 142
= 3278 4708
refl 4662
law 4710
subst 4709 3099 3294 3314 4711
subst 4666 4667 4664 4707 4712
subst 4665 4662 4664 4713 4711
* 755 2462
= 3359 1
* 127 3099
= 3362 1592
refl 4717
law 4719
subst 4718 3099 3294 3314 4720
* 2465 142
* 3290 1
* 142 3131
= 4723 4724
spec 4678 755 4679
spec 4725 142 4726
* 4398 142
= 3374 3351
refl 4728
law 4730
subst 4729 4398 2465 4701 4731
= 1 3374
* 3333 1
* 591 1592
= 4734 4735
spec 3326 127 3327
spec 4736 142 4737
subst 4733 4728 4715 4738 4731
subst 4716 4728 4722 4732 4739
subst 4716 4722 4717 4727 4740
subst 4716 4717 4664 4721 4741
= 3277 3131
refl 4661
law 4744
subst 4743 1686 2462 4686 4745
subst 4663 4715 4664 4742 4746
subst 4663 4664 4662 4714 4747
= 184 4198
imp 4749 89
all 4750
imp 4751 89
= 59 3402
imp 4753 89
all 4754
imp 4755 89
imp 4756 596
all 4757
imp 4758 616
imp 4758 89
imp 4760 630
imp 4761 89
imp 4759 4762
imp 4763 89
imp 590 4764
imp 4752 4765
all 4766
all 4767
* 1099 2524
s 4769
* 4770 5
s 4771
= 480 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 127
= 17 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
imp 4785 89
imp 4768 4786
imp 4787 89
imp 4788 89
imp 571 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
* 755 64
= 1 739
* 1 17
* 591 3454
= 4800 4801
* 1066 127
s 4803
+ 4804 1
= 4805 4055
imp 4806 89
all 4807
imp 4808 89
+ 4060 4803
= 17 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4809 4815
imp 4816 89
imp 4817 89
imp 4050 4818
imp 4819 89
imp 4820 89
imp 571 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
= 3790 4055
imp 4830 89
all 4831
imp 4832 89
+ 4060 755
= 17 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
imp 4841 89
imp 4050 4842
imp 4843 89
imp 4844 89
imp 571 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
= 480 3482
imp 4854 89
all 4855
imp 4856 89
+ 3487 127
= 17 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4857 4863
imp 4864 89
imp 4865 89
imp 3479 4866
imp 4867 89
imp 4868 89
imp 571 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
= 127 1
imp 4877 4878
imp 3532 4879
imp 3606 119
imp 4176 4881
all 4882
imp 1286 3628
all 4884
all 4885
imp 4886 1361
imp 4887 89
imp 4888 89
imp 571 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4886 1318
imp 4898 89
imp 4899 89
imp 571 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 119
imp 4897 4909
all 4910
all 4911
spec 1377 3099 2799
spec 4912 3099 4913
spec 4883 17 4914
spec 4880 1559 4915
mp 4853 4916 2799
imp 4047 2133
all 4918
all 4919
imp 4920 4818
imp 4921 89
imp 4922 89
imp 571 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 3463 2944
all 4932
all 4933
imp 4934 4866
imp 4935 89
imp 4936 89
imp 571 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 4877
imp 1059 3786
all 4947
all 4948
imp 4949 1150
imp 4950 89
imp 4951 89
imp 571 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 1059 3550
all 4961
all 4962
imp 4963 1150
imp 4964 89
imp 4965 89
imp 571 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4960 4974
all 4975
= 3337 5
imp 4977 89
all 4978
imp 4979 89
imp 1059 4551
all 4981
all 4982
imp 4983 1150
imp 4984 89
imp 4985 89
imp 571 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 1161 4994
all 4995
all 4996
imp 4980 4997
spec 2643 755 2799
spec 4998 142 4999
mp 3135 5000 2799
spec 4976 3099 5001
spec 4946 1559 5002
* 755 1916
= 184 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 2944
all 5009
all 5010
* 127 1066
s 5012
* 5013 5
s 5014
= 2464 5015
imp 5016 89
all 5017
imp 5018 89
* 1 5015
+ 5020 2462
= 17 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5019 5026
imp 5027 89
imp 5028 89
imp 5011 5029
imp 5030 89
imp 5031 89
imp 571 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
* 755 2076
= 184 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 3786
all 5046
all 5047
* 127 1099
s 5049
* 5050 5
s 5051
= 2464 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 2462
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
imp 5065 89
imp 5048 5066
imp 5067 89
imp 5068 89
imp 571 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
all 5077
imp 4397 5078
spec 2496 142 2799
spec 5079 1 5080
mp 3055 5081 2799
spec 5040 755 5082
mp 4931 5003 5083
mp 4829 4917 5084
refl 17
law 5086
subst 1472 17 1559 5085 5087
* 3299 17
= 5089 1
* 5 755
* 1 5091
= 1 4801
= 4801 1
* 1 1557
* 591 17
* 5 5096
= 5097 59
spec 3312 5 3313
refl 5095
law 5100
subst 5098 1557 5091 5099 5101
* 3351 5
* 5 591
* 5104 1
* 5 3131
= 5105 5106
spec 85 755 4037
spec 5107 5 5108
* 1559 5
= 5089 4800
spec 3312 1 3313
refl 5110
law 5113
subst 5111 1559 3351 5112 5114
= 1 5089
spec 3326 1 3327
spec 3302 5 5117
subst 5116 5110 4798 5118 5114
subst 5094 5110 5103 5115 5119
subst 5094 5103 5095 5109 5120
subst 5094 5095 5092 5102 5121
refl 4798
law 5123
subst 5093 4798 5092 5122 5124
* 5104 17
= 5126 1
subst 5127 5095 5092 5102 5109
subst 5090 5103 5092 5128 5115
subst 5090 5092 4798 5125 5129
subst 4802 1559 17 5088 5130
refl 69
law 5132
subst 4799 69 4798 5131 5133
= 184 3425
imp 5135 89
all 5136
imp 5137 89
imp 5138 1930
all 5139
all 5140
* 1066 2462
s 5142
+ 5143 1
* 1066 3247
s 5145
* 5146 5
s 5147
= 5144 5148
imp 5149 89
all 5150
imp 5151 89
* 1 5148
+ 5153 5142
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5152 5159
imp 5160 89
imp 5161 89
imp 5141 5162
imp 5163 89
imp 5164 89
imp 571 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 4752 2090
all 5174
all 5175
imp 5176 4786
imp 5177 89
imp 5178 89
imp 571 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 4797
imp 1059 3476
all 5189
all 5190
imp 5191 1150
imp 5192 89
imp 5193 89
imp 571 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 1059 3421
all 5203
all 5204
imp 5205 1150
imp 5206 89
imp 5207 89
imp 571 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5202 5216
all 5217
= 3131 3099
imp 5219 89
all 5220
imp 5221 89
spec 4998 1686 4999
= 3337 3299
imp 5224 89
all 5225
imp 5226 89
imp 3740 5227
= 3764 69
imp 5229 89
all 5230
imp 5231 89
imp 4607 5232
all 5233
spec 671 755 2799
spec 5234 142 5235
spec 5228 127 5236
mp 3135 5237 2799
mp 5222 5223 5238
spec 5218 4661 5239
spec 5188 4798 5240
* 755 1917
= 184 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 2090
all 5247
all 5248
s 4664
+ 5250 1
* 127 2524
s 5252
* 5253 5
s 5254
= 5251 5255
imp 5256 89
all 5257
imp 5258 89
* 1 5255
+ 5260 4664
= 17 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
imp 5268 89
imp 5249 5269
imp 5270 89
imp 5271 89
imp 571 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
= 184 2529
imp 5281 89
all 5282
imp 5283 89
imp 5284 1930
all 5285
all 5286
* 3248 5
s 5288
= 2464 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 2462
= 17 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
imp 5302 89
imp 5287 5303
imp 5304 89
imp 5305 89
imp 571 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
= 480 4055
imp 5315 89
all 5316
imp 5317 89
+ 4060 127
= 17 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 5318 5324
imp 5325 89
imp 5326 89
imp 4050 5327
imp 5328 89
imp 5329 89
imp 571 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
* 755 2077
= 184 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 3476
all 5344
all 5345
* 127 2529
s 5347
* 5348 5
s 5349
= 2464 5350
imp 5351 89
all 5352
imp 5353 89
* 1 5350
+ 5355 2462
= 17 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5354 5361
imp 5362 89
imp 5363 89
imp 5346 5364
imp 5365 89
imp 5366 89
imp 571 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
all 5375
imp 5338 5376
spec 2496 1686 2799
spec 5377 64 5378
imp 759 259
imp 595 5380
all 5381
= 2756 4055
imp 5383 89
all 5384
imp 5385 89
+ 4060 1686
= 17 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5386 5392
imp 5393 89
imp 5394 89
imp 4050 5395
imp 5396 89
imp 5397 89
imp 571 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 3055 5406
imp 2974 5407
imp 4370 5408
= 435 3793
imp 5410 89
all 5411
imp 5412 89
+ 3798 142
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
imp 5421 89
imp 3789 5422
imp 5423 89
imp 5424 89
imp 571 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
= 2756 3482
imp 5434 89
all 5435
imp 5436 89
+ 3487 1686
= 17 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5437 5443
imp 5444 89
imp 5445 89
imp 3479 5446
imp 5447 89
imp 5448 89
imp 571 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 4397 5457
imp 5433 5458
imp 4373 5459
all 5460
imp 1290 1330
all 5462
* 3195 901
= 184 5464
imp 5465 89
all 5466
imp 5467 89
* 3407 1066
= 59 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 596
all 5474
imp 5475 616
imp 5475 89
imp 5477 630
imp 5478 89
imp 5476 5479
imp 5480 89
imp 590 5481
imp 5468 5482
all 5483
all 5484
* 1916 755
s 5486
* 5487 5
s 5488
= 2756 5489
imp 5490 89
all 5491
imp 5492 89
* 1 5489
+ 5494 1686
= 17 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5493 5500
imp 5501 89
imp 5502 89
imp 5485 5503
imp 5504 89
imp 5505 89
imp 571 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 2754 5514
imp 3913 5515
imp 5463 5516
all 5517
all 5518
spec 5519 127 2799
spec 5461 1 5520
spec 5409 5 5521
= 59 3247
imp 5523 89
all 5524
imp 5525 89
imp 5526 5380
all 5527
= 1559 2546
imp 5529 89
all 5530
imp 5531 89
imp 4304 1427
all 5533
imp 1243 1427
all 5535
imp 5534 5536
imp 4595 5537
= 3337 17
imp 5539 89
all 5540
imp 5541 89
imp 1429 4601
imp 5542 5543
all 5544
spec 1435 142 2799
spec 5545 3099 5546
spec 5538 127 5547
= 3294 3099
spec 5530 755 2799
= 1 2546
refl 3099
law 5552
subst 5551 3099 3294 3314 5553
mp 5549 5550 5554
intro 5555
mp 5532 5548 5556
mp 5528 5557 2799
mp 5382 5522 5558
mp 3055 5559 2799
mp 2743 5560 2799
mp 5314 5379 5561
spec 5280 755 5562
mp 5173 5241 5563
subst 4797 4798 69 5134 5564
subst 4660 4661 4662 4748 5565
mp 3130 2799 5566
intro 5567
mp 3136 4636 5568
intro 5569
dne 5570
mp 3130 2799 5571
intro 5572
gen 5573
mp 3057 3076 5574
intro 5575
dne 5576
intro 5577
intro 5578
intro 5579
gen 5580
gen 5581
gen 5582
subst 2786 59 17 2799 5583
intro 5584
imp 1654 2786
spec 5586 1 2799
= 7 163
imp 5588 89
all 5589
imp 5590 89
imp 207 5591
imp 1909 5592
spec 555 5 2799
spec 5593 1 5594
mp 521 5595 2799
mp 207 5596 2799
subst 201 59 17 2799 5597
mp 806 5587 5598
mp 2786 5585 5599
intro 5600
spec 296 1 2799
spec 295 17 5602
= 64 17
spec 508 5 2799
= 3454 1
= 1 69
= 70 4800
spec 66 5 2799
spec 5608 1 5609
refl 59
law 5611
subst 5607 59 64 5610 5612
subst 5606 59 17 2799 5613
mp 5604 5605 5614
intro 5615
mp 510 5603 5616
mp 1790 5617 2799
mp 207 5601 5618
mp 3031 2799 5619
intro 5620
gen 5621
mp 257 2799 5622
intro 5623
dne 5624
intro 5625
mp 258 2799 2799
intro 5627
intro 5628
mp 542 2799 5629
intro 5630
dne 5631
mp 258 5626 5632
intro 5633
mp 267 2799 2799
intro 5635
intro 5636
mp 542 2799 5637
intro 5638
dne 5639
mp 267 5634 5640
intro 5641
mp 543 5642 2799
mp 2925 2799 5643
intro 5644
gen 5645
mp 545 2843 5646
intro 5647
dne 5648
mp 2786 2799 5649
intro 5650
refl 1
law 5652
subst 261 1 51 2799 5653
= 3101 3251
imp 5655 89
all 5656
imp 5657 89
+ 3256 3099
= 17 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5658 5664
imp 5665 89
imp 5666 89
imp 3246 5667
imp 5668 89
imp 5669 89
imp 571 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
* 51 17
* 51 127
= 1 5680
spec 56 17 2799
refl 5679
law 5683
subst 5681 5679 17 5682 5684
= 480 2095
imp 5686 89
all 5687
imp 5688 89
+ 2100 127
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5689 5695
imp 5696 89
imp 5697 89
imp 2732 5698
imp 5699 89
imp 5700 89
imp 571 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
= 64 5
= 435 2677
imp 5711 89
all 5712
imp 5713 89
+ 2682 142
= 17 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
imp 5722 89
imp 2675 5723
imp 5724 89
imp 5725 89
imp 571 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
spec 2703 5 2799
mp 5734 5735 2799
refl 5
law 5737
subst 515 5 51 5736 5738
spec 56 1 2799
subst 5710 51 5 5739 5740
subst 5607 59 1 5741 5612
subst 5709 1 59 5742 2799
subst 5678 17 5679 5685 5743
intro 5744
intro 5745
intro 5746
gen 5747
gen 5748
gen 5749
subst 2786 51 1 5654 5750
mp 2786 2799 5751
intro 5752
mp 260 5651 5753
intro 5754
dne 5755
mp 2786 2799 5756
intro 5757
subst 261 1 0 2799 5653
* 0 17
* 0 127
= 1 5761
spec 49 17 2799
refl 5760
law 5764
subst 5762 5760 0 5763 5765
= 64 0
= 435 558
imp 5768 89
all 5769
imp 5770 89
+ 563 142
= 17 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5771 5777
imp 5778 89
imp 5779 89
imp 2716 5780
imp 5781 89
imp 5782 89
imp 571 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
spec 2728 5 2799
mp 5791 5792 2799
subst 515 5 0 5793 5738
spec 49 1 2799
subst 5767 0 5 5794 5795
subst 5607 59 0 5796 5612
spec 650 0 2799
subst 2727 0 59 5797 5798
subst 5678 0 5760 5766 5799
intro 5800
intro 5801
intro 5802
gen 5803
gen 5804
gen 5805
subst 2786 0 1 5759 5806
mp 2786 2799 5807
intro 5808
mp 207 5758 5809
intro 5810
dne 5811
intro 5812
imp 136 201
imp 1116 5814
spec 2829 5 2830
spec 5815 17 5816
mp 317 5817 2799
= 480 6
imp 5819 89
all 5820
imp 5821 89
imp 5822 136
spec 247 5 2799
spec 5823 17 5824
mp 963 5825 2799
mp 766 5818 5826
mp 806 5587 5827
intro 5828
gen 5829
mp 2788 5813 5830
intro 5831
gen 5832
intro 5833
gen 5834
mp 2808 2841 5835
mp 2789 2805 5836
intro 5837
imp 2716 639
imp 5839 89
imp 5840 89
imp 571 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 2727 119
imp 5791 5850
all 5851
imp 1286 2713
all 5853
all 5854
imp 5855 1361
imp 5856 89
imp 5857 89
imp 571 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5855 1318
imp 5867 89
imp 5868 89
imp 571 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 119
imp 5866 5878
all 5879
all 5880
spec 1377 0 2799
spec 5881 0 5882
spec 5852 1 5883
spec 5851 0 5884
mp 2727 5885 2799
mp 5849 5886 5798
intro 5887
gen 5888
mp 2729 5838 5889
intro 5890
= 250 2677
imp 5892 89
all 5893
imp 5894 89
+ 2682 51
= 17 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
imp 5903 89
imp 2675 5904
imp 5905 89
imp 5906 89
imp 571 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 2702 119
imp 5734 5916
all 5917
imp 1286 2672
all 5919
all 5920
imp 5921 1361
imp 5922 89
imp 5923 89
imp 571 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5921 1318
imp 5933 89
imp 5934 89
imp 571 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 119
imp 5932 5944
all 5945
all 5946
spec 1377 51 2799
spec 5947 51 5948
spec 5918 1 5949
spec 5917 51 5950
mp 2702 5951 2799
imp 102 259
imp 1846 5953
all 5954
imp 575 2672
all 5956
all 5957
imp 5958 639
imp 5959 89
imp 5960 89
imp 571 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5958 1268
imp 5970 89
imp 5971 89
imp 571 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
= 400 2677
imp 5981 89
all 5982
imp 5983 89
+ 2682 394
= 17 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5992 89
imp 2675 5993
imp 5994 89
imp 5995 89
imp 571 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 5955 6004
imp 5980 6005
imp 1059 2672
all 6007
all 6008
imp 6009 1150
imp 6010 89
imp 6011 89
imp 571 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 1169 2672
all 6021
all 6022
imp 6023 1218
imp 6024 89
imp 6025 89
imp 571 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 2665 6034
imp 6020 6035
all 6036
spec 1233 51 2799
spec 6037 0 6038
spec 6006 0 6039
spec 650 51 2799
mp 5969 6040 6041
imp 5955 2653
imp 2653 5955
imp 6044 89
imp 6043 6045
spec 2658 0 2799
mp 6044 2799 2799
intro 6048
intro 6049
mp 6046 6047 6050
intro 6051
dne 6052
intro 2799
mp 2653 6053 6054
mp 5955 6042 6055
mp 5915 5952 6056
intro 6057
gen 6058
mp 2704 5891 6059
intro 6060
intro 6054
mp 2654 2799 6062
spec 2649 1 2799
mp 1846 6064 2799
intro 6065
intro 6066
gen 6067
intro 6068
mp 2655 6063 6069
intro 6070
gen 6071
mp 2659 6061 6072
intro 6073
spec 2647 1 2799
spec 2646 51 6075
mp 1846 6076 2799
spec 97 1 2799
mp 97 6077 6078
intro 6079
gen 6080
mp 2650 6074 6081
intro 6082
imp 676 1702
imp 136 6084
spec 229 5 2799
spec 6085 1 6086
imp 207 136
imp 338 6088
spec 312 5 2799
spec 6089 1 6090
mp 291 6091 2799
mp 207 6092 2799
mp 123 6087 6093
spec 312 1 2799
spec 311 5 6095
mp 258 6096 2799
mp 293 6097 2799
mp 219 6094 6098
mp 119 2799 6099
intro 6100
subst 515 5 0 2799 5738
subst 119 0 5 6102 2799
intro 6103
= 48 17
imp 6105 89
all 6106
imp 6107 89
spec 286 5 2799
subst 510 1 0 2799 2799
mp 6108 6109 6110
mp 292 6104 6111
subst 261 1 5 6112 5653
mp 119 2799 6113
intro 6114
mp 207 6101 6115
intro 6116
dne 6117
mp 119 2799 6118
intro 6119
subst 1702 0 1 5759 2799
intro 6121
spec 286 1 2799
subst 258 5 0 2799 2799
mp 285 6123 6124
mp 206 6122 6125
mp 119 2799 6126
intro 6127
mp 293 6120 6128
intro 6129
dne 6130
intro 6131
intro 6132
gen 6133
gen 6134
mp 2648 6083 6135
intro 6136
imp 1169 2542
all 6138
all 6139
imp 6140 1189
imp 6141 89
imp 6142 89
imp 571 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 1200 6151
all 6152
imp 2640 6153
all 6154
imp 4304 596
all 6156
imp 6157 616
imp 6157 89
imp 6159 630
imp 6160 89
imp 6158 6161
imp 6162 89
imp 590 6163
imp 575 6164
all 6165
all 6166
imp 6167 1268
imp 6168 89
imp 6169 89
imp 571 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 1279 6178
all 6179
ind 2640
imp 575 2542
all 6182
all 6183
imp 6184 1268
imp 6185 89
imp 6186 89
imp 571 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 1255 639
imp 6196 89
imp 6197 89
imp 571 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 575 1146
all 6207
all 6208
imp 6209 639
imp 6210 89
imp 6211 89
imp 571 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6209 1268
imp 6221 89
imp 6222 89
imp 571 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 3148
imp 6220 6232
imp 575 1299
all 6234
all 6235
imp 6236 5780
imp 6237 89
imp 6238 89
imp 571 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6236 1268
imp 6248 89
imp 6249 89
imp 571 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 119
imp 6247 6259
all 6260
imp 2136 1361
imp 6262 89
imp 6263 89
imp 571 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 2147 119
imp 6272 6273
all 6274
all 6275
spec 1377 5 2799
spec 6276 0 6277
spec 6261 0 6278
spec 6233 1 6279
spec 650 5 2799
mp 6206 6280 6281
mp 1279 6282 2799
spec 650 69 2799
subst 6195 0 1 6283 6284
intro 6285
gen 6286
mp 6180 6181 6287
imp 1329 89
all 6289
imp 1059 2133
all 6291
all 6292
imp 6293 1150
imp 6294 89
imp 6295 89
imp 571 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
spec 1238 17 2799
spec 6307 5 6308
imp 1383 1930
all 6310
all 6311
= 435 1389
imp 6313 89
all 6314
imp 6315 89
+ 1394 142
= 17 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6316 6322
imp 6323 89
imp 6324 89
imp 6312 6325
imp 6326 89
imp 6327 89
imp 571 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 1286 1930
all 6337
all 6338
imp 6339 1318
imp 6340 89
imp 6341 89
imp 571 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 2186 2303
imp 6351 89
imp 6352 89
imp 571 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 1386 6325
imp 6362 89
imp 6363 89
imp 571 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 2150 2109
imp 6373 89
imp 6374 89
imp 571 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 5382 1415
imp 5382 89
imp 6385 261
imp 6386 89
imp 6384 6387
imp 6388 89
imp 2314 6389
imp 6383 6390
imp 2849 2944
all 6392
all 6393
imp 6394 2868
imp 6395 89
imp 6396 89
imp 571 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
= 184 3791
imp 6406 89
all 6407
imp 6408 89
imp 6409 2944
all 6410
all 6411
s 1379
* 6413 5
s 6414
= 480 6415
imp 6416 89
all 6417
imp 6418 89
* 1 6415
+ 6420 127
= 17 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6419 6426
imp 6427 89
imp 6428 89
imp 6412 6429
imp 6430 89
imp 6431 89
imp 571 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 4370 1415
imp 4370 89
imp 6442 261
imp 6443 89
imp 6441 6444
imp 6445 89
imp 6440 6446
imp 6405 6447
all 6448
imp 1286 3786
all 6450
all 6451
imp 6452 1361
imp 6453 89
imp 6454 89
imp 571 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 1383 3786
all 6464
all 6465
imp 6466 1403
imp 6467 89
imp 6468 89
imp 571 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 1137 1330
all 6478
imp 6479 1415
imp 6479 89
imp 6481 261
imp 6482 89
imp 6480 6483
imp 6484 89
imp 6477 6485
imp 6463 6486
all 6487
all 6488
spec 1425 127 2799
spec 6489 17 6490
spec 6449 1 6491
spec 6391 5 6492
mp 1329 6493 2799
mp 6372 6494 2799
mp 1335 2799 2799
intro 6496
intro 6497
mp 1337 6495 6498
intro 6499
dne 6500
mp 1334 6501 2799
subst 515 5 1 6502 5738
= 59 2546
imp 6504 89
all 6505
imp 6506 89
imp 6507 1330
all 6508
imp 6509 89
imp 2093 5698
imp 6511 89
imp 6512 89
imp 571 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 5528 89
imp 6522 6361
imp 6521 6523
imp 1169 3476
all 6525
all 6526
imp 6527 1189
imp 6528 89
imp 6529 89
imp 571 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6159 6538
imp 5202 6539
all 6540
spec 1204 1686 2799
spec 6541 17 6542
spec 6524 1 6543
mp 6350 6544 2799
= 1592 3099
imp 6546 89
all 6547
imp 6548 89
imp 5526 1427
all 6550
imp 595 1427
all 6552
imp 6551 6553
imp 5532 6554
= 3131 17
imp 6556 89
all 6557
imp 6558 89
imp 1429 5536
imp 6559 6560
all 6561
spec 1435 127 2799
spec 6562 1686 6563
spec 6555 17 6564
= 2462 1686
spec 6547 142 2799
= 1 3099
refl 1686
law 6569
subst 6568 1686 2462 4686 6570
mp 6566 6567 6571
intro 6572
mp 6549 6565 6573
mp 6509 6574 2799
mp 1332 2799 6575
intro 6576
mp 6510 6545 6577
subst 6361 1 5 6503 6578
mp 6336 2799 6579
intro 6580
mp 1333 2799 2799
intro 6582
intro 6583
mp 1337 6495 6584
intro 6585
dne 6586
mp 1332 6587 2799
subst 515 5 208 6588 5738
= 400 2189
imp 6590 89
all 6591
imp 6592 89
+ 2194 394
= 17 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6593 6599
imp 6600 89
imp 6601 89
imp 2186 6602
imp 6603 89
imp 6604 89
imp 571 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 5528 6613
imp 6521 6614
imp 6527 1218
imp 6616 89
imp 6617 89
imp 571 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6157 6626
imp 5202 6627
all 6628
spec 1233 1686 2799
spec 6629 17 6630
spec 6615 1 6631
mp 6350 6632 2799
imp 2845 1334
imp 6634 89
imp 6509 6635
imp 6635 6509
imp 6637 89
imp 6636 6638
imp 6553 89
imp 5536 6640
imp 6641 89
imp 6551 6642
imp 6642 6551
imp 6644 89
imp 6643 6645
imp 6646 89
= 59 4803
imp 6648 89
all 6649
imp 6650 89
imp 6651 1427
all 6652
imp 4601 1889
imp 6654 89
imp 6653 6655
imp 6655 6653
imp 6657 89
imp 6656 6658
imp 6659 89
all 6660
spec 1898 142 2799
spec 6661 127 6662
spec 6647 17 6663
mp 6637 2799 2799
intro 6665
intro 6666
mp 6639 6664 6667
intro 6668
dne 6669
= 1559 142
imp 6671 89
all 6672
imp 6673 89
imp 6553 5536
imp 3135 6675
spec 5545 127 5546
spec 6676 17 6677
mp 6674 6678 2799
mp 1332 6679 2799
mp 2845 2799 6680
mp 1332 6681 2799
intro 6682
mp 6635 6670 6683
mp 6509 6633 6684
subst 6361 208 5 6589 6685
mp 6336 2799 6686
intro 6687
mp 1334 6581 6688
intro 6689
dne 6690
intro 6691
imp 2150 5698
imp 6693 89
imp 6694 89
imp 571 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 6521
spec 6704 1 2799
mp 1329 6705 2799
mp 6350 6692 6706
mp 6336 2799 6707
intro 6708
gen 6709
mp 6290 6309 6710
intro 6711
dne 6712
intro 6713
gen 6714
intro 6715
gen 6716
mp 6155 6288 6717
intro 6718
gen 6719
gen 6720
mp 2644 6137 6721
intro 6722
imp 668 338
imp 338 668
imp 6725 89
imp 6724 6726
imp 258 5380
all 6728
= 59 161
imp 6730 89
all 6731
imp 6732 89
imp 6733 258
imp 258 6733
imp 6735 89
imp 6734 6736
imp 6737 89
imp 6729 6738
all 6739
spec 1881 5 2799
spec 6740 1 6741
spec 1879 17 6742
mp 2505 2799 2799
intro 6744
intro 6745
mp 2507 2799 6746
intro 6747
dne 6748
spec 2504 1 6749
mp 880 6750 2799
mp 260 6751 2799
subst 880 1 127 6752 2799
mp 1617 2799 6753
intro 6754
dne 6755
intro 6756
intro 6757
gen 6758
mp 1163 6743 6759
mp 6724 2799 2799
intro 6761
intro 6762
mp 6727 6760 6763
intro 6764
dne 6765
mp 668 6766 2799
mp 338 2799 6767
intro 6768
intro 6769
intro 6770
intro 6771
gen 6772
gen 6773
gen 6774
mp 2624 6723 6775
intro 6776
= 480 5289
imp 6778 89
all 6779
imp 6780 89
+ 5294 127
= 17 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 89
imp 5287 6790
imp 6791 89
imp 6792 89
imp 571 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 1059 2090
all 6804
all 6805
imp 6806 1150
imp 6807 89
imp 6808 89
imp 571 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
spec 1238 739 2799
spec 6820 739 6821
= 4052 5289
imp 6823 89
all 6824
imp 6825 89
+ 5294 3294
= 17 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6826 6832
imp 6833 89
imp 6834 89
imp 5287 6835
imp 6836 89
imp 6837 89
imp 571 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
+ 3454 17
= 42 6847
+ 1823 1
= 8 6849
= 5 1823
imp 6850 6851
spec 40 1 2799
spec 39 3454 6853
spec 6852 17 6854
+ 5 127
= 6856 1
+ 1823 127
= 3457 6858
= 1 755
= 1 183
refl 6
law 6862
subst 6861 6 142 2799 6863
refl 142
law 6865
subst 6860 142 6 6864 6866
= 576 1
+ 51 5
* 6869 17
+ 51 17
* 6871 127
= 6872 1
+ 17 3454
+ 1 127
= 128 6875
spec 15 17 2799
spec 6876 3454 6877
+ 5679 3454
+ 5680 1823
+ 1 1823
= 6880 6881
refl 6879
law 6883
subst 6882 5679 17 5682 6884
* 6871 1
+ 55 70
= 6886 6887
* 6869 1
+ 55 59
= 6889 6890
all 6891
spec 80 51 2799
spec 6892 5 6893
spec 6888 17 6894
subst 6873 6879 6874 6885 6895
subst 6873 6874 6847 6878 6896
= 576 3457
= 183 1
+ 5 51
= 25 42
spec 15 5 2799
spec 6901 51 6902
+ 17 51
= 1 6904
= 6904 1
+ 5 0
s 6907
+ 17 0
s 6909
= 6910 208
add0 5
law 6912
refl 6908
law 6914
subst 6911 6907 5 6913 6915
addS 5 0
law 6917
subst 6906 6908 6 6916 6918
refl 6900
law 6920
subst 6905 6900 6 6919 6921
subst 6899 6900 6869 6903 6922
* 6 17
refl 6924
law 6925
subst 6898 6 6869 6923 6926
subst 6868 6870 6847 6897 6927
subst 6859 6 142 6867 6928
= 3790 2095
imp 6930 89
all 6931
imp 6932 89
+ 2100 755
= 17 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6933 6939
imp 6940 89
imp 6941 89
imp 2732 6942
imp 6943 89
imp 6944 89
imp 571 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6674 89
= 250 755
imp 6955 89
all 6956
imp 6957 89
imp 260 6860
imp 595 6959
all 6960
imp 6961 89
imp 6958 6962
imp 6963 89
imp 3176 89
= 3508 2854
imp 6966 89
all 6967
imp 6968 89
+ 2859 591
= 17 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 6969 6975
imp 6976 89
imp 6977 89
imp 2852 6978
imp 6979 89
imp 6980 89
imp 571 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
= 6875 4398
imp 5338 6990
imp 6989 6991
imp 3136 6992
imp 6965 6993
= 13 3299
imp 4877 6995
imp 2974 6996
imp 3741 6997
imp 3752 6998
all 6999
= 3764 127
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
= 480 5489
imp 7006 89
all 7007
imp 7008 89
+ 5494 127
= 17 7010
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 7009 7015
imp 7016 89
imp 7017 89
imp 5485 7018
imp 7019 89
imp 7020 89
imp 571 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
= 13 3322
imp 7029 7030
imp 2523 7031
imp 7005 7032
imp 3763 7033
all 7034
all 7035
spec 2582 142 2799
spec 7036 127 7037
spec 7000 17 7038
spec 6994 1 7039
mp 6964 7040 2799
mp 6954 7041 2799
mp 6953 7042 2799
mp 6801 7043 2799
subst 6857 161 6847 6929 7044
mp 6848 6855 7045
subst 5338 1 3454 7046 2799
mp 6846 2799 7047
intro 7048
gen 7049
mp 6803 6822 7050
intro 7051
dne 7052
intro 7053
intro 7054
intro 7055
intro 7056
gen 7057
gen 7058
gen 7059
gen 7060
mp 2616 6777 7061
intro 7062
imp 2528 1146
all 7064
all 7065
s 3333
+ 7067 1
= 7068 2549
imp 7069 89
all 7070
imp 7071 89
+ 2554 3333
= 17 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7072 7078
imp 7079 89
imp 7080 89
imp 7066 7081
imp 7082 89
imp 7083 89
imp 571 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
+ 127 142
s 7093
+ 7094 1
= 7095 2549
imp 7096 89
all 7097
imp 7098 89
+ 2554 7093
= 17 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7099 7105
imp 7106 89
imp 7107 89
imp 7066 7108
imp 7109 89
imp 7110 89
imp 571 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 5284 1299
all 7120
all 7121
+ 142 755
s 7123
+ 7124 1
= 7125 5289
imp 7126 89
all 7127
imp 7128 89
+ 5294 7123
= 17 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
imp 7137 89
imp 7122 7138
imp 7139 89
imp 7140 89
imp 571 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7122 6790
imp 7150 89
imp 7151 89
imp 571 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
+ 5 17
= 7161 1
imp 7160 7162
imp 7149 7163
= 435 4055
imp 7165 89
all 7166
imp 7167 89
+ 4060 142
= 17 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
imp 7176 89
imp 4920 7177
imp 7178 89
imp 7179 89
imp 571 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 4920 5327
imp 7189 89
imp 7190 89
imp 571 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 119
imp 7188 7200
all 7201
imp 1286 2944
all 7203
all 7204
imp 7205 1361
imp 7206 89
imp 7207 89
imp 571 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7205 1318
imp 7217 89
imp 7218 89
imp 571 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 119
imp 7216 7228
all 7229
all 7230
spec 1377 17 2799
spec 7231 739 7232
spec 7202 13 7233
spec 7164 163 7234
= 435 5289
imp 7236 89
all 7237
imp 7238 89
+ 5294 142
= 17 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7239 7245
imp 7246 89
imp 7247 89
imp 5287 7248
imp 7249 89
imp 7250 89
imp 571 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
= 1968 5289
imp 7260 89
all 7261
imp 7262 89
+ 5294 1966
= 17 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7263 7269
imp 7270 89
imp 7271 89
imp 7122 7272
imp 7273 89
imp 7274 89
imp 571 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 5709 7283
imp 7259 7284
imp 4050 7177
imp 7286 89
imp 7287 89
imp 571 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
= 1968 4055
imp 7297 89
all 7298
imp 7299 89
+ 4060 1966
= 17 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7300 7306
imp 7307 89
imp 7308 89
imp 4920 7309
imp 7310 89
imp 7311 89
imp 571 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 3055 7320
imp 7296 7321
all 7322
* 2076 901
= 184 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 3476
all 7329
all 7330
* 1099 755
s 7332
* 7333 5
s 7334
= 435 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 142
= 17 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
imp 7348 89
imp 7331 7349
imp 7350 89
imp 7351 89
imp 571 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7328 2944
all 7361
all 7362
= 1968 7335
imp 7364 89
all 7365
imp 7366 89
+ 7340 1966
= 17 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7367 7373
imp 7374 89
imp 7375 89
imp 7363 7376
imp 7377 89
imp 7378 89
imp 571 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7227 7387
imp 7360 7388
all 7389
all 7390
= 1559 5
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
* 3407 1099
= 59 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 596
all 7402
imp 7403 616
imp 7403 89
imp 7405 630
imp 7406 89
imp 7404 7407
imp 7408 89
imp 590 7409
imp 5468 7410
all 7411
all 7412
= 435 5489
imp 7414 89
all 7415
imp 7416 89
+ 5494 142
= 17 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 7417 7423
imp 7424 89
imp 7425 89
imp 7413 7426
imp 7427 89
imp 7428 89
imp 571 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 5468 1299
all 7438
all 7439
= 1968 5489
imp 7441 89
all 7442
imp 7443 89
+ 5494 1966
= 17 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7444 7450
imp 7451 89
imp 7452 89
imp 7440 7453
imp 7454 89
imp 7455 89
imp 571 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 1329 7464
imp 7437 7465
all 7466
all 7467
all 7468
imp 7396 7469
imp 6964 7470
spec 2358 127 2799
spec 7471 17 7472
mp 2508 7473 2799
mp 2509 7474 2799
spec 7391 17 7475
spec 7323 1 7476
spec 7285 5 7477
mp 2574 7478 2799
mp 2523 7479 2799
mp 7119 7235 7480
* 755 1066
= 184 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 1299
all 7487
all 7488
* 127 591
s 7490
* 7491 5
s 7492
= 3820 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 2465
= 17 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
imp 7506 89
imp 7489 7507
imp 7508 89
imp 7509 89
imp 571 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
* 755 1099
= 184 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 2133
all 7524
all 7525
* 127 901
s 7527
* 7528 5
s 7529
= 2464 7530
imp 7531 89
all 7532
imp 7533 89
* 1 7530
+ 7535 2462
= 17 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7534 7541
imp 7542 89
imp 7543 89
imp 7526 7544
imp 7545 89
imp 7546 89
imp 571 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
all 7555
imp 5709 7556
spec 2496 17 2799
spec 7557 5 7558
mp 2523 7559 2799
spec 7518 127 7560
mp 7092 7481 7561
intro 7562
intro 7563
intro 7564
intro 7565
gen 7566
gen 7567
gen 7568
gen 7569
mp 2583 7063 7570
intro 7571
* 940 901
= 184 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 1146
all 7578
all 7579
+ 811 1
* 771 5
s 7582
= 7581 7583
imp 7584 89
all 7585
imp 7586 89
* 1 7583
+ 7588 810
= 17 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7587 7594
imp 7595 89
imp 7596 89
imp 7580 7597
imp 7598 89
imp 7599 89
imp 571 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 2493 7608
all 7609
* 0 591
= 184 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 1252
all 7616
all 7617
s 5761
+ 7619 1
* 0 142
s 7621
* 7622 5
s 7623
= 7620 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 5761
= 17 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
imp 7637 89
imp 7618 7638
imp 7639 89
imp 7640 89
imp 571 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
ind 2493
imp 894 1146
all 7651
all 7652
+ 7622 1
= 7654 3251
imp 7655 89
all 7656
imp 7657 89
+ 3256 7621
= 17 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7658 7664
imp 7665 89
imp 7666 89
imp 7653 7667
imp 7668 89
imp 7669 89
imp 571 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
* 0 5
= 1 5760
spec 49 5 2799
refl 7679
law 7682
subst 7680 7679 0 7681 7683
= 1 7679
refl 48
law 7686
subst 7685 48 0 5795 7687
subst 6231 0 48 7688 6281
subst 7678 0 7679 7684 7689
mp 7649 7650 7690
imp 894 1299
all 7692
all 7693
* 434 755
s 7695
+ 7696 1
= 7697 3251
imp 7698 89
all 7699
imp 7700 89
+ 3256 7695
= 17 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7701 7707
imp 7708 89
imp 7709 89
imp 7694 7710
imp 7711 89
imp 7712 89
imp 571 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
+ 17 4800
* 208 17
* 5 127
+ 127 7724
= 7725 1
+ 4800 17
* 6 127
= 1 7728
= 7728 1
* 298 17
* 6869 127
= 7732 1
spec 6876 4800 6877
+ 5679 4800
+ 5680 7724
+ 1 7724
= 7736 7737
refl 7735
law 7739
subst 7738 5679 17 5682 7740
spec 6892 1 6893
spec 6891 17 7742
subst 7733 7735 7722 7741 7743
subst 7733 7722 7727 7734 7744
= 7728 3457
= 6 1
+ 1 51
spec 15 1 2799
spec 14 51 7749
= 1 6900
= 6900 1
+ 1 0
s 7753
= 6908 208
add0 1
law 7756
refl 7754
law 7758
subst 7755 7753 1 7757 7759
addS 1 0
law 7761
subst 7752 7754 208 7760 7762
refl 7748
law 7764
subst 7751 7748 208 7763 7765
subst 7747 7748 298 7750 7766
refl 7723
law 7768
subst 7746 208 298 7767 7769
subst 7730 7731 7727 7745 7770
subst 7729 7723 7727 7771 7769
subst 7726 7727 7723 7772 7734
* 591 1066
+ 1066 7774
= 184 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 1299
all 7780
all 7781
+ 591 3290
s 7783
* 7784 5
s 7785
= 480 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 127
= 17 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
imp 7799 89
imp 7782 7800
imp 7801 89
imp 7802 89
imp 571 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
+ 5 64
* 208 5
= 6874 1
+ 64 5
= 1 6924
= 6924 1
* 298 5
= 6870 1
spec 6901 64 6902
+ 557 64
+ 1 3454
= 6879 7822
spec 56 5 2799
refl 7821
law 7825
subst 7823 557 5 7824 7826
spec 6891 5 7742
subst 7819 7821 7812 7827 7828
subst 7819 7812 7815 7820 7829
= 6924 4800
refl 7813
law 7832
subst 7831 208 298 7767 7833
subst 7817 7818 7815 7830 7834
subst 7816 7813 7815 7835 7833
subst 7814 7815 7813 7836 7820
= 184 7774
imp 7838 89
all 7839
imp 7840 89
imp 7841 1299
all 7842
all 7843
s 3290
* 7845 5
s 7846
= 480 7847
imp 7848 89
all 7849
imp 7850 89
* 1 7847
+ 7852 127
= 17 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 7851 7858
imp 7859 89
imp 7860 89
imp 7844 7861
imp 7862 89
imp 7863 89
imp 571 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
= 2418 7786
imp 7873 89
all 7874
imp 7875 89
+ 7791 2416
= 17 7877
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 7876 7882
imp 7883 89
imp 7884 89
imp 7782 7885
imp 7886 89
imp 7887 89
imp 571 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7872 7896
+ 1099 591
= 184 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 2133
all 7903
all 7904
+ 591 127
s 7906
+ 7907 1
+ 901 142
s 7909
* 7910 5
s 7911
= 7908 7912
imp 7913 89
all 7914
imp 7915 89
* 1 7912
+ 7917 7906
= 17 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7916 7923
imp 7924 89
imp 7925 89
imp 7905 7926
imp 7927 89
imp 7928 89
imp 571 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 6304 7937
all 7938
+ 1916 591
= 184 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 2944
all 7945
all 7946
+ 1066 142
s 7948
* 7949 5
s 7950
= 2418 7951
imp 7952 89
all 7953
imp 7954 89
* 1 7951
+ 7956 2416
= 17 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7955 7962
imp 7963 89
imp 7964 89
imp 7947 7965
imp 7966 89
imp 7967 89
imp 571 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 3071 7976
all 7977
all 7978
imp 5709 7979
spec 2452 17 2799
spec 7980 5 7981
mp 2523 7982 2799
spec 7939 4800 7983
spec 7897 64 7984
mp 2493 7985 2799
subst 7811 7812 7813 7837 7986
subst 7721 7722 7723 7773 7987
intro 7988
gen 7989
mp 7610 7691 7990
intro 7991
gen 7992
gen 7993
mp 2497 7572 7994
intro 7995
imp 1169 1299
all 7997
all 7998
imp 7999 1189
imp 8000 89
imp 8001 89
imp 571 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
+ 1066 1165
= 184 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 1299
all 8016
all 8017
+ 591 434
s 8019
* 8020 5
s 8021
= 2418 8022
imp 8023 89
all 8024
imp 8025 89
* 1 8022
+ 8027 2416
= 17 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8026 8033
imp 8034 89
imp 8035 89
imp 8018 8036
imp 8037 89
imp 8038 89
imp 571 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8010 8047
all 8048
imp 2449 8049
all 8050
+ 901 0
= 184 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 1146
all 8057
all 8058
+ 755 0
s 8060
* 8061 5
s 8062
= 1968 8063
imp 8064 89
all 8065
imp 8066 89
* 1 8063
+ 8068 1966
= 17 8069
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 8067 8074
imp 8075 89
imp 8076 89
imp 8059 8077
imp 8078 89
imp 8079 89
imp 571 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 6231 8088
all 8089
ind 2449
+ 1066 0
= 184 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 1299
all 8097
all 8098
+ 591 0
s 8100
* 8101 5
s 8102
= 2418 8103
imp 8104 89
all 8105
imp 8106 89
* 1 8103
+ 8108 2416
= 17 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8107 8114
imp 8115 89
imp 8116 89
imp 8099 8117
imp 8118 89
imp 8119 89
imp 571 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 6236 639
imp 8129 89
imp 8130 89
imp 571 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 6258 3148
imp 8139 8140
imp 575 2133
all 8142
all 8143
imp 8144 5780
imp 8145 89
imp 8146 89
imp 571 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8144 1268
imp 8156 89
imp 8157 89
imp 571 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 119
imp 8155 8167
all 8168
spec 7231 0 7232
spec 8169 0 8170
spec 8141 1 8171
spec 650 17 2799
mp 6220 8172 8173
mp 6231 8174 2799
+ 8061 1
= 8176 3251
imp 8177 89
all 8178
imp 8179 89
+ 3256 8060
= 17 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8180 8186
imp 8187 89
imp 8188 89
imp 7694 8189
imp 8190 89
imp 8191 89
imp 571 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
+ 127 0
= 1 8201
add0 17
law 8203
refl 6909
law 8205
subst 8202 6909 17 8204 8206
= 1 6909
refl 6907
law 8209
subst 8208 6907 5 6913 8210
subst 5709 5 6907 8211 2799
subst 8200 17 6909 8207 8212
subst 8128 0 1 8175 8213
intro 8214
gen 8215
mp 8090 8091 8216
imp 2147 89
all 8218
spec 3074 5 3075
+ 1099 1379
= 184 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 2133
all 8226
all 8227
+ 2420 1
+ 901 940
s 8230
* 8231 5
s 8232
= 8229 8233
imp 8234 89
all 8235
imp 8236 89
* 1 8233
+ 8238 2419
= 17 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8237 8244
imp 8245 89
imp 8246 89
imp 8228 8247
imp 8248 89
imp 8249 89
imp 571 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
+ 1099 901
= 184 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 2133
all 8264
all 8265
+ 901 755
s 8267
* 8268 5
s 8269
= 7908 8270
imp 8271 89
all 8272
imp 8273 89
* 1 8270
+ 8275 7906
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8274 8281
imp 8282 89
imp 8283 89
imp 8266 8284
imp 8285 89
imp 8286 89
imp 571 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 2845 89
+ 1916 2179
= 184 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 2944
all 8302
all 8303
+ 901 127
s 8305
+ 8306 1
s 8011
* 8308 5
s 8309
= 8307 8310
imp 8311 89
all 8312
imp 8313 89
* 1 8310
+ 8315 8305
= 17 8316
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8314 8321
imp 8322 89
imp 8323 89
imp 8304 8324
imp 8325 89
imp 8326 89
imp 571 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 2845 209
imp 8296 119
imp 8337 89
imp 8336 8338
imp 1383 2133
all 8340
all 8341
imp 8342 6325
imp 8343 89
imp 8344 89
imp 571 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 2075 2944
all 8354
all 8355
imp 8356 2109
imp 8357 89
imp 8358 89
imp 571 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 2183 2944
all 8368
all 8369
imp 8370 2303
imp 8371 89
imp 8372 89
imp 571 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 1243 5380
all 8382
imp 8383 1415
imp 8383 89
imp 8385 261
imp 8386 89
imp 8384 8387
imp 8388 89
imp 8381 8389
imp 8367 8390
imp 2849 3786
all 8392
all 8393
imp 8394 2868
imp 8395 89
imp 8396 89
imp 571 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 6409 3786
all 8406
all 8407
imp 8408 6429
imp 8409 89
imp 8410 89
imp 571 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
all 4300
imp 8420 1415
imp 8420 89
imp 8422 261
imp 8423 89
imp 8421 8424
imp 8425 89
imp 8419 8426
imp 8405 8427
all 8428
imp 1286 3882
all 8430
all 8431
imp 8432 1361
imp 8433 89
imp 8434 89
imp 571 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 1383 3882
all 8444
all 8445
imp 8446 1403
imp 8447 89
imp 8448 89
imp 571 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 5463 1415
imp 5463 89
imp 8459 261
imp 8460 89
imp 8458 8461
imp 8462 89
imp 8457 8463
imp 8443 8464
all 8465
all 8466
spec 1425 142 2799
spec 8467 17 8468
spec 8429 1 8469
spec 8391 5 8470
mp 2147 8471 2799
mp 8353 8472 2799
mp 8337 2799 2799
intro 8474
intro 8475
mp 8339 8473 8476
intro 8477
dne 8478
mp 8296 8479 2799
subst 515 5 1 8480 5738
imp 894 2944
all 8482
all 8483
+ 7910 1
= 8485 3251
imp 8486 89
all 8487
imp 8488 89
+ 3256 7909
= 17 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8489 8495
imp 8496 89
imp 8497 89
imp 8484 8498
imp 8499 89
imp 8500 89
imp 571 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
s 148
+ 142 183
= 2417 1
+ 17 142
+ 51 8513
+ 755 394
= 1 8515
= 8515 1
+ 142 6871
+ 51 127
+ 755 8519
= 8520 1
+ 51 148
+ 51 2416
= 8523 298
+ 755 1
+ 1 755
= 8525 8526
spec 15 142 2799
spec 8527 17 8528
refl 8522
law 8530
subst 8524 148 8513 8529 8531
+ 755 298
+ 51 8525
= 8533 8534
+ 591 8
+ 591 1
+ 5 8537
= 8536 8538
all 8539
spec 34 142 2799
spec 8540 51 8541
spec 8535 17 8542
subst 8521 8522 8514 8532 8543
= 8515 8525
= 394 1
spec 6876 51 6877
+ 127 51
= 1 8548
= 8548 1
s 8201
= 8551 208
refl 6910
law 8553
subst 8552 6909 17 8204 8554
addS 17 0
law 8556
subst 8550 6910 183 8555 8557
refl 6904
law 8559
subst 8549 6904 183 8558 8560
subst 8546 6904 6871 8547 8561
refl 8511
law 8563
subst 8545 183 6871 8562 8564
subst 8517 8518 8514 8544 8565
subst 8516 8511 8514 8566 8564
+ 8513 51
+ 127 755
+ 8569 51
= 8570 1
+ 51 142
+ 17 8572
+ 127 298
+ 51 128
= 8574 8575
+ 142 8
+ 5 143
= 8577 8578
all 8579
spec 34 17 2799
spec 8580 51 8581
spec 8576 142 8582
+ 142 51
+ 17 8584
+ 755 51
+ 127 8586
= 8587 128
spec 8527 51 8528
refl 8585
law 8590
subst 8588 8584 8572 8589 8591
+ 8569 1
+ 127 8525
= 8593 8594
+ 142 5
+ 8596 1
= 8597 8577
all 8598
spec 23 17 2799
spec 8599 142 8600
spec 8595 51 8601
subst 8571 8585 8573 8592 8602
subst 8571 8573 8514 8583 8603
s 8513
= 1 8570
+ 8513 0
s 8607
+ 8569 0
s 8609
= 8610 208
add0 8513
law 8612
refl 8608
law 8614
subst 8611 8607 8513 8613 8615
addS 8513 0
law 8617
subst 8571 8608 8605 8616 8618
refl 8568
law 8620
subst 8606 8568 8605 8619 8621
= 2417 208
refl 8510
law 8624
subst 8623 148 8513 8529 8625
subst 8512 8605 8568 8622 8626
subst 8512 8568 8514 8604 8627
subst 8512 8514 8511 8567 8628
+ 1916 1066
s 8630
= 184 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 2944
all 8636
all 8637
s 2408
s 8639
* 8640 5
s 8641
= 480 8642
imp 8643 89
all 8644
imp 8645 89
* 1 8642
+ 8647 127
= 17 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8646 8653
imp 8654 89
imp 8655 89
imp 8638 8656
imp 8657 89
imp 8658 89
imp 571 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
refl 128
law 8668
= 59 2419
imp 8670 89
all 8671
imp 8672 89
imp 8673 259
imp 595 8674
all 8675
imp 8676 89
= 184 8630
imp 8678 89
all 8679
imp 8680 89
imp 8681 2944
all 8682
all 8683
* 8639 5
s 8685
= 480 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 127
= 17 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
imp 8699 89
imp 8684 8700
imp 8701 89
imp 8702 89
imp 571 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
= 59 8267
imp 8712 89
all 8713
imp 8714 89
imp 8715 259
imp 1243 8716
all 8717
imp 8718 89
imp 8719 8667
imp 8711 8720
imp 1169 3786
all 8722
all 8723
imp 8724 1189
imp 8725 89
imp 8726 89
imp 571 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 1141 8735
imp 4960 8736
all 8737
spec 1204 142 2799
spec 8738 148 8739
spec 8721 128 8740
mp 8295 8741 2799
imp 8676 2845
imp 2845 8676
imp 8744 89
imp 8743 8745
+ 901 17
= 59 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 259
imp 1243 8752
all 8753
imp 8754 5536
imp 5536 8754
imp 8756 89
imp 8755 8757
imp 8758 89
spec 2378 142 2799
spec 8759 17 8760
mp 8743 2799 2799
intro 8762
intro 8763
mp 8746 8761 8764
intro 8765
dne 8766
mp 8676 8767 2799
mp 2845 2799 8768
intro 8769
mp 8677 8742 8770
subst 8667 128 128 8669 8771
subst 8509 8510 8511 8629 8772
subst 8335 1 5 8481 8773
mp 8258 2799 8774
intro 8775
mp 8336 2799 2799
intro 8777
intro 8778
mp 8339 8473 8779
intro 8780
dne 8781
mp 2845 8782 2799
subst 515 5 208 8783 5738
+ 901 434
s 8785
+ 8786 1
= 8787 3251
imp 8788 89
all 8789
imp 8790 89
+ 3256 8785
= 17 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8791 8797
imp 8798 89
imp 8799 89
imp 8484 8800
imp 8801 89
imp 8802 89
imp 571 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
s 128
+ 127 208
s 8596
= 8814 1
+ 51 6875
+ 142 6
= 1 8817
= 8817 1
+ 142 6869
= 8820 1
+ 51 8596
= 8822 298
+ 1 142
= 143 8824
spec 15 127 2799
spec 8825 1 8826
refl 8575
law 8828
subst 8823 128 6875 8827 8829
+ 142 298
+ 51 143
= 8831 8832
+ 755 8
+ 5 8525
= 8834 8835
all 8836
spec 34 127 2799
spec 8837 51 8838
spec 8833 1 8839
subst 8821 8575 8816 8830 8840
= 8817 143
refl 8813
law 8843
subst 8842 208 298 7767 8844
subst 8819 8574 8816 8841 8845
subst 8818 8813 8816 8846 8844
+ 6875 51
+ 5 142
+ 8849 51
= 8850 1
+ 1 8519
+ 5 298
+ 51 8
= 8853 8854
spec 34 1 2799
spec 33 51 8856
spec 8855 127 8857
+ 1 8548
+ 5 8584
= 8860 8
spec 8825 51 8826
refl 8859
law 8863
subst 8861 8548 8519 8862 8864
+ 8849 1
= 8866 8578
spec 23 1 2799
spec 22 127 8868
spec 8867 51 8869
subst 8851 8859 8852 8865 8870
subst 8851 8852 8816 8858 8871
s 6875
= 1 8850
+ 6875 0
s 8875
+ 8849 0
s 8877
= 8878 208
add0 6875
law 8880
refl 8876
law 8882
subst 8879 8875 6875 8881 8883
addS 6875 0
law 8885
subst 8851 8876 8873 8884 8886
refl 8848
law 8888
subst 8874 8848 8873 8887 8889
= 8814 208
refl 8812
law 8892
subst 8891 128 6875 8827 8893
subst 8815 8873 8848 8890 8894
subst 8815 8848 8816 8872 8895
subst 8815 8816 8813 8847 8896
= 400 8642
imp 8898 89
all 8899
imp 8900 89
+ 8647 394
= 17 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8901 8907
imp 8908 89
imp 8909 89
imp 8638 8910
imp 8911 89
imp 8912 89
imp 571 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8718 8921
imp 8711 8922
imp 8724 1218
imp 8924 89
imp 8925 89
imp 571 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 1139 8934
imp 4960 8935
all 8936
spec 1233 142 2799
spec 8937 148 8938
spec 8923 128 8939
mp 8295 8940 2799
mp 8744 2799 2799
intro 8942
intro 8943
mp 8746 8761 8944
intro 8945
dne 8946
mp 2845 8947 2799
mp 8676 8941 8948
subst 8667 8812 8813 8897 8949
subst 8811 8510 8511 8629 8950
subst 8335 208 5 8784 8951
mp 8258 2799 8952
intro 8953
mp 8296 8776 8954
intro 8955
dne 8956
intro 8957
imp 8356 5698
imp 8959 89
imp 8960 89
imp 571 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
= 8307 8686
imp 8970 89
all 8971
imp 8972 89
+ 8691 8305
= 17 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8973 8979
imp 8980 89
imp 8981 89
imp 8684 8982
imp 8983 89
imp 8984 89
imp 571 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8969 8993
spec 8994 1 2799
mp 2147 8995 2799
mp 8295 8958 8996
mp 8258 2799 8997
intro 8998
gen 8999
mp 8219 8220 9000
intro 9001
dne 9002
intro 9003
gen 9004
intro 9005
gen 9006
mp 8051 8217 9007
intro 9008
gen 9009
gen 9010
mp 2453 7996 9011
intro 9012
= 59 1966
imp 9014 89
all 9015
imp 9016 89
imp 9017 259
imp 880 9018
spec 9019 1 2799
mp 510 9020 2799
= 70 142
imp 9022 89
all 9023
imp 9024 89
= 70 8596
imp 9026 89
all 9027
imp 9028 89
imp 291 9029
imp 9025 9030
spec 2363 1 2799
spec 2362 17 9032
spec 9031 5 9033
mp 510 9034 2799
mp 258 9035 2799
mp 2369 9021 9036
intro 9037
intro 9038
gen 9039
intro 9040
mp 2373 2799 9041
spec 1162 1 2799
mp 510 9043 2799
imp 9029 291
imp 9025 9045
spec 1538 1 2799
spec 1537 17 9047
spec 9046 5 9048
mp 510 9049 2799
mp 2369 9050 2799
mp 258 9044 9051
intro 9052
intro 9053
gen 9054
intro 9055
mp 2374 9042 9056
intro 9057
gen 9058
gen 9059
mp 2379 9013 9060
intro 9061
= 1592 2365
imp 9063 89
all 9064
imp 9065 89
= 1592 17
imp 9067 89
all 9068
= 1559 1966
imp 9070 89
all 9071
imp 9072 89
* 142 8
= 9074 2365
spec 9071 8 2799
* 755 18
= 9077 1
+ 1590 1592
* 755 17
+ 9080 1557
= 9081 1
= 1558 143
refl 1602
law 9084
subst 9083 1592 17 2799 9085
+ 1 1557
= 9081 9087
refl 9079
law 9089
subst 9088 1590 127 2799 9090
subst 9082 1602 2365 9086 9091
* 755 25
+ 9080 1559
= 9093 9094
* 591 8
+ 3299 3131
= 9096 9097
all 9098
spec 74 142 2799
spec 9099 5 9100
spec 9095 1 9101
subst 9078 9079 2365 9092 9102
mp 9075 9076 9103
intro 9104
mp 9073 2799 9105
intro 9106
gen 9107
mp 9069 2799 9108
intro 9109
dne 9110
mp 9066 2799 9111
intro 9112
gen 9113
mp 333 2799 9114
intro 9115
dne 9116
intro 9117
intro 9118
gen 9119
gen 9120
gen 9121
mp 2364 9062 9122
intro 9123
* 1099 1379
= 184 9125
imp 9126 89
all 9127
imp 9128 89
imp 9129 1930
all 9130
all 9131
* 901 940
s 9133
* 9134 5
s 9135
= 435 9136
imp 9137 89
all 9138
imp 9139 89
* 1 9136
+ 9141 142
= 17 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9140 9147
imp 9148 89
imp 9149 89
imp 9132 9150
imp 9151 89
imp 9152 89
imp 571 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9129 1299
all 9162
all 9163
= 1968 9136
imp 9165 89
all 9166
imp 9167 89
+ 9141 1966
= 17 9169
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9168 9174
imp 9175 89
imp 9176 89
imp 9164 9177
imp 9178 89
imp 9179 89
imp 571 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 1414 9188
imp 9161 9189
all 9190
all 9191
imp 1996 9192
all 9193
* 1066 0
= 184 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 2542
all 9200
all 9201
* 591 0
s 9203
* 9204 5
s 9205
= 435 9206
imp 9207 89
all 9208
imp 9209 89
* 1 9206
+ 9211 142
= 17 9212
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 9210 9217
imp 9218 89
imp 9219 89
imp 9202 9220
imp 9221 89
imp 9222 89
imp 571 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9199 1146
all 9232
all 9233
= 1968 9206
imp 9235 89
all 9236
imp 9237 89
+ 9211 1966
= 17 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 9238 9244
imp 9245 89
imp 9246 89
imp 9234 9247
imp 9248 89
imp 9249 89
imp 571 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 6231 9258
imp 9231 9259
all 9260
all 9261
ind 1996
imp 6339 1361
imp 9264 89
imp 9265 89
imp 571 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
= 1968 1304
imp 9275 89
all 9276
imp 9277 89
+ 1309 1966
= 17 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9278 9284
imp 9285 89
imp 9286 89
imp 1302 9287
imp 9288 89
imp 9289 89
imp 571 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 6258 9298
imp 9274 9299
all 9300
all 9301
* 5 0
* 17 0
= 1 9304
mul0 5
law 9306
refl 9303
law 9308
subst 9305 9303 0 9307 9309
= 1 18
= 13 5
imp 6184 5780
imp 9313 89
imp 9314 89
imp 571 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 575 1930
all 9324
all 9325
imp 9326 1268
imp 9327 89
imp 9328 89
imp 571 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 206
spec 1281 739 2799
spec 9338 5 9339
mp 9323 9340 2799
subst 515 5 0 9341 5738
spec 3 1 2799
subst 9312 0 5 9342 9343
refl 8
law 9345
subst 9311 8 1 9344 9346
subst 6258 1 8 9347 2799
intro 9348
intro 9349
gen 9350
gen 9351
subst 9302 0 9303 9310 9352
mp 9262 9263 9353
= 127 208
imp 9355 89
all 9356
spec 213 17 2799
= 0 17
spec 3150 17 3151
spec 3162 17 3167
mp 3160 9361 3169
mp 1903 2799 2799
intro 9363
intro 9364
mp 1908 2799 9365
intro 9366
dne 9367
mp 1903 9362 9368
mp 876 9360 9369
subst 1472 17 0 2799 5087
mp 9359 9370 9371
intro 9372
mp 1790 9358 9373
* 1916 2179
= 184 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 2090
all 9380
all 9381
* 1066 1165
s 9383
* 9384 5
s 9385
= 435 9386
imp 9387 89
all 9388
imp 9389 89
* 1 9386
+ 9391 142
= 17 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9390 9397
imp 9398 89
imp 9399 89
imp 9382 9400
imp 9401 89
imp 9402 89
imp 571 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9379 2133
all 9412
all 9413
= 1968 9386
imp 9415 89
all 9416
imp 9417 89
+ 9391 1966
= 17 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 9418 9424
imp 9425 89
imp 9426 89
imp 9414 9427
imp 9428 89
imp 9429 89
imp 571 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 2314 9438
imp 9411 9439
all 9440
all 9441
imp 1286 3476
all 9443
all 9444
imp 9445 1361
imp 9446 89
imp 9447 89
imp 571 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 7205 9287
imp 9457 89
imp 9458 89
imp 571 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 6440 9467
imp 9456 9468
all 9469
all 9470
+ 163 208
* 127 6
+ 4800 6
* 1 183
= 9474 9475
subst 2502 127 208 2799 4032
+ 6924 6
= 9478 1
+ 1 7815
+ 51 9480
* 208 6
* 6 183
= 1 9483
= 9483 1
* 298 6869
* 6869 6871
= 9487 1
+ 1 64
+ 6869 9489
+ 5 3454
+ 6871 9491
= 9492 1
+ 5 9489
+ 51 9494
+ 17 9491
+ 51 9496
= 9497 298
= 9496 1
+ 1 7812
+ 5 6874
= 9501 8
refl 9500
law 9503
subst 9502 7812 7815 7820 9504
+ 127 8
+ 5 128
= 9506 9507
all 9508
spec 34 5 2799
spec 9509 1 9510
spec 32 64 9511
subst 9499 9500 9480 9505 9512
refl 9495
law 9514
subst 9498 9494 9480 9513 9515
+ 6871 1
+ 51 25
= 9517 9518
+ 6869 1
= 9520 8854
all 9521
spec 23 51 2799
spec 9522 5 9523
spec 9519 9489 9524
subst 9493 9495 9481 9516 9525
* 51 6869
* 1 6869
+ 9527 9528
* 51 6871
* 5 6871
+ 9530 9531
= 9532 1
+ 6869 9528
+ 6871 9531
= 9535 9517
= 9531 1
+ 52 64
* 5 51
+ 9539 3454
= 9540 7822
spec 53 1 2799
refl 9538
law 9543
subst 9541 52 1 9542 9544
* 5 298
+ 9539 59
= 9546 9547
spec 74 1 2799
spec 73 51 9549
spec 9548 5 9550
subst 9537 9538 9489 9545 9551
refl 9534
law 9553
subst 9536 9528 9489 9552 9554
+ 1 9531
= 9532 9556
= 9530 1
+ 350 557
+ 350 5679
= 9560 1
+ 51 557
+ 51 5679
= 9563 298
refl 9562
law 9565
subst 9564 557 5 7824 9566
+ 1 5679
= 9560 9568
spec 56 51 2799
refl 9559
law 9571
subst 9569 350 51 9570 9572
subst 9561 9562 6869 9567 9573
* 51 298
+ 350 55
= 9575 9576
* 51 8
+ 557 55
= 9578 9579
all 9580
spec 74 51 2799
spec 9581 51 9582
spec 9577 5 9583
subst 9558 9559 6869 9574 9584
refl 9529
law 9586
subst 9557 9527 6869 9585 9587
subst 9533 9534 9490 9555 9588
spec 6891 6869 7742
subst 9488 9529 9490 9589 9590
subst 9488 9490 9481 9526 9591
* 298 6
* 6869 183
= 9594 6889
refl 9593
law 9596
subst 9595 6 6869 6923 9597
= 9483 9475
refl 9482
law 9600
subst 9599 208 298 7767 9601
subst 9485 9593 9486 9598 9602
subst 9485 9486 9481 9592 9603
subst 9484 9482 9481 9604 9601
+ 7815 298
+ 6847 6869
= 9607 1
+ 51 13
+ 64 9609
+ 51 7161
+ 3454 9611
= 9612 1
+ 64 13
+ 51 9614
+ 3454 7161
+ 51 9616
= 9617 298
+ 3454 8
+ 3454 1
+ 5 9620
= 9619 9621
+ 1823 8
+ 5 6849
= 9623 9624
all 9625
spec 34 64 2799
spec 9626 1 9627
spec 9622 5 9628
refl 9615
law 9630
subst 9618 9614 9480 9629 9631
+ 3454 298
+ 51 9620
= 9633 9634
spec 9626 51 9627
spec 9635 13 9636
subst 9613 9615 9481 9632 9637
+ 64 8853
+ 17 6869
+ 3454 9640
= 9641 9620
= 9640 1
+ 51 18
= 9644 298
spec 6901 1 6902
refl 8854
law 9647
subst 9645 8 13 9646 9648
+ 17 298
= 9650 9518
spec 9509 51 9510
spec 9651 1 9652
subst 9643 8854 9609 9649 9653
refl 9639
law 9655
subst 9642 8853 9609 9654 9656
+ 6847 1
+ 3454 25
= 9658 9659
+ 1823 5
+ 9661 1
= 9662 9623
all 9663
spec 23 64 2799
spec 9664 5 9665
spec 9660 298 9666
subst 9608 9639 9610 9657 9667
subst 9608 9610 9481 9638 9668
+ 7815 208
+ 6847 6
= 9671 9658
refl 9670
law 9673
subst 9672 208 298 7767 9674
+ 1 6
= 9478 9676
+ 7813 208
refl 9678
law 9679
subst 9677 7813 7815 7835 9680
subst 9479 9670 9606 9675 9681
subst 9479 9606 9481 9669 9682
subst 9479 9481 9482 9605 9683
subst 9476 208 127 9477 9684
* 2076 1099
+ 9686 1379
= 184 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 3476
all 9692
all 9693
+ 1911 940
s 9695
* 9696 5
s 9697
= 435 9698
imp 9699 89
all 9700
imp 9701 89
* 1 9698
+ 9703 142
= 17 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9702 9709
imp 9710 89
imp 9711 89
imp 9694 9712
imp 9713 89
imp 9714 89
imp 571 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9691 2944
all 9724
all 9725
= 1968 9698
imp 9727 89
all 9728
imp 9729 89
+ 9703 1966
= 17 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9738 89
imp 9726 9739
imp 9740 89
imp 9741 89
imp 571 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 6440 9750
imp 9723 9751
all 9752
all 9753
imp 1695 9754
= 184 2252
imp 9756 89
all 9757
imp 9758 89
imp 9759 2090
all 9760
all 9761
s 2261
* 9763 5
s 9764
= 435 9765
imp 9766 89
all 9767
imp 9768 89
* 1 9765
+ 9770 142
= 17 9771
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
imp 9769 9776
imp 9777 89
imp 9778 89
imp 9762 9779
imp 9780 89
imp 9781 89
imp 571 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9759 2133
all 9791
all 9792
= 1968 9765
imp 9794 89
all 9795
imp 9796 89
+ 9770 1966
= 17 9798
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 9797 9803
imp 9804 89
imp 9805 89
imp 9793 9806
imp 9807 89
imp 9808 89
imp 571 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 6703 9817
imp 9790 9818
all 9819
all 9820
= 7 591
imp 9822 89
all 9823
imp 9824 89
* 3195 1066
+ 9826 1379
= 184 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 3550
all 9832
all 9833
* 1916 591
+ 9835 940
s 9836
* 9837 5
s 9838
= 435 9839
imp 9840 89
all 9841
imp 9842 89
* 1 9839
+ 9844 142
= 17 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 9843 9850
imp 9851 89
imp 9852 89
imp 9834 9853
imp 9854 89
imp 9855 89
imp 571 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 2183 3786
all 9865
all 9866
imp 9867 2303
imp 9868 89
imp 9869 89
imp 571 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9831 3786
all 9879
all 9880
= 1968 9839
imp 9882 89
all 9883
imp 9884 89
+ 9844 1966
= 17 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 9885 9891
imp 9892 89
imp 9893 89
imp 9881 9894
imp 9895 89
imp 9896 89
imp 571 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9878 9905
imp 9864 9906
all 9907
all 9908
imp 9825 9909
all 9910
imp 7391 9911
imp 6954 9912
imp 6964 9913
imp 6559 89
= 7 901
imp 9916 89
all 9917
imp 9918 89
+ 5469 1379
= 184 9920
imp 9921 89
all 9922
imp 9923 89
* 3614 1916
= 59 9925
imp 9926 89
all 9927
imp 9928 89
imp 9929 596
all 9930
imp 9931 616
imp 9931 89
imp 9933 630
imp 9934 89
imp 9932 9935
imp 9936 89
imp 590 9937
imp 9924 9938
all 9939
all 9940
* 2076 591
+ 9942 940
s 9943
* 9944 5
s 9945
= 435 9946
imp 9947 89
all 9948
imp 9949 89
* 1 9946
+ 9951 142
= 17 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9950 9957
imp 9958 89
imp 9959 89
imp 9941 9960
imp 9961 89
imp 9962 89
imp 571 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9924 2133
all 9972
all 9973
= 1968 9946
imp 9975 89
all 9976
imp 9977 89
+ 9951 1966
= 17 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9978 9984
imp 9985 89
imp 9986 89
imp 9974 9987
imp 9988 89
imp 9989 89
imp 571 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 2314 9998
imp 9971 9999
all 10000
all 10001
imp 9919 10002
all 10003
imp 7468 10004
imp 9915 10005
imp 6965 10006
all 10007
spec 2352 127 2799
spec 10008 17 10009
spec 9914 5 10010
mp 2508 10011 2799
mp 2509 10012 2799
mp 9821 10013 2799
spec 9755 1 10014
imp 7747 201
spec 125 208 2799
spec 10016 127 10017
mp 2584 10018 9477
mp 1654 10015 10019
subst 9471 9472 9473 9685 10020
mp 9442 2799 10021
intro 10022
gen 10023
mp 9357 9374 10024
intro 10025
dne 10026
intro 10027
gen 10028
mp 9194 9354 10029
intro 10030
intro 10031
gen 10032
gen 10033
mp 2359 9124 10034
intro 10035
= 600 142
imp 10037 89
all 10038
imp 10039 89
+ 2252 6413
= 184 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 2090
all 10046
all 10047
+ 2261 1387
s 10049
* 10050 5
s 10051
= 435 10052
imp 10053 89
all 10054
imp 10055 89
* 1 10052
+ 10057 142
= 17 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10056 10063
imp 10064 89
imp 10065 89
imp 10048 10066
imp 10067 89
imp 10068 89
imp 571 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10045 2133
all 10078
all 10079
= 1968 10052
imp 10081 89
all 10082
imp 10083 89
+ 10057 1966
= 17 10085
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
imp 10084 10090
imp 10091 89
imp 10092 89
imp 10080 10093
imp 10094 89
imp 10095 89
imp 571 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 2314 10104
imp 10077 10105
all 10106
all 10107
imp 10040 10108
imp 2346 10109
all 10110
+ 1911 51
= 184 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 1930
all 10117
all 10118
+ 1934 51
s 10120
* 10121 5
s 10122
= 435 10123
imp 10124 89
all 10125
imp 10126 89
* 1 10123
+ 10128 142
= 17 10129
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 10127 10134
imp 10135 89
imp 10136 89
imp 10119 10137
imp 10138 89
imp 10139 89
imp 571 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10116 1299
all 10149
all 10150
= 1968 10123
imp 10152 89
all 10153
imp 10154 89
+ 10128 1966
= 17 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10155 10161
imp 10162 89
imp 10163 89
imp 10151 10164
imp 10165 89
imp 10166 89
imp 571 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 1414 10175
imp 10148 10176
all 10177
all 10178
imp 876 10179
ind 2346
imp 1286 2090
all 10182
all 10183
imp 10184 1361
imp 10185 89
imp 10186 89
imp 571 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 2136 9287
imp 10196 89
imp 10197 89
imp 571 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 2314 10206
imp 10195 10207
all 10208
all 10209
+ 70 51
s 163
= 10212 1
+ 51 4800
+ 163 51
= 1 10215
= 10215 1
+ 4800 51
+ 7724 1
= 10219 7737
spec 15 4800 2799
spec 10220 51 10221
= 10215 7748
= 330 3457
spec 66 17 2799
spec 10224 1 10225
refl 10211
law 10227
subst 10223 70 4800 10226 10228
subst 10217 10218 10214 10222 10229
subst 10216 10211 10214 10230 10228
s 4800
+ 7724 51
= 1 10233
= 10233 1
+ 4800 0
s 10236
+ 7724 0
s 10238
= 10239 208
add0 4800
law 10241
refl 10237
law 10243
subst 10240 10236 4800 10242 10244
addS 4800 0
law 10246
subst 10235 10237 10232 10245 10247
refl 10218
law 10249
subst 10234 10218 10232 10248 10250
= 10212 208
refl 789
law 10253
subst 10252 70 4800 10226 10254
subst 10213 10232 10218 10251 10255
subst 10213 10218 10214 10222 10256
subst 10213 10214 10211 10231 10257
imp 2979 2090
all 10259
all 10260
= 435 3000
imp 10262 89
all 10263
imp 10264 89
+ 3005 142
= 17 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10265 10271
imp 10272 89
imp 10273 89
imp 10261 10274
imp 10275 89
imp 10276 89
imp 571 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 2979 2133
all 10286
all 10287
= 1968 3000
imp 10289 89
all 10290
imp 10291 89
+ 3005 1966
= 17 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10292 10298
imp 10299 89
imp 10300 89
imp 10288 10301
imp 10302 89
imp 10303 89
imp 571 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 2147 10312
imp 10285 10313
all 10314
all 10315
s 2975
= 184 10317
imp 10318 89
all 10319
imp 10320 89
imp 10321 2090
all 10322
all 10323
s 2998
* 10325 5
s 10326
= 435 10327
imp 10328 89
all 10329
imp 10330 89
* 1 10327
+ 10332 142
= 17 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 10331 10338
imp 10339 89
imp 10340 89
imp 10324 10341
imp 10342 89
imp 10343 89
imp 571 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 8342 1403
imp 10353 89
imp 10354 89
imp 571 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10321 2133
all 10364
all 10365
= 1968 10327
imp 10367 89
all 10368
imp 10369 89
+ 10332 1966
= 17 10371
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 10370 10376
imp 10377 89
imp 10378 89
imp 10366 10379
imp 10380 89
imp 10381 89
imp 571 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10363 10390
imp 10352 10391
all 10392
all 10393
imp 10316 10394
imp 2509 10395
imp 2508 10396
= 1559 17
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
* 3195 1099
= 59 10403
imp 10404 89
all 10405
imp 10406 89
imp 10407 596
all 10408
imp 10409 616
imp 10409 89
imp 10411 630
imp 10412 89
imp 10410 10413
imp 10414 89
imp 590 10415
imp 7328 10416
all 10417
all 10418
imp 10419 7349
imp 10420 89
imp 10421 89
imp 571 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 7328 1299
all 10431
all 10432
imp 10433 7376
imp 10434 89
imp 10435 89
imp 571 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 1329 10444
imp 10430 10445
all 10446
all 10447
s 7324
= 184 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 10416
all 10454
all 10455
s 7333
* 10457 5
s 10458
= 435 10459
imp 10460 89
all 10461
imp 10462 89
* 1 10459
+ 10464 142
= 17 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 10463 10470
imp 10471 89
imp 10472 89
imp 10456 10473
imp 10474 89
imp 10475 89
imp 571 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10453 1299
all 10485
all 10486
= 1968 10459
imp 10488 89
all 10489
imp 10490 89
+ 10464 1966
= 17 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10491 10497
imp 10498 89
imp 10499 89
imp 10487 10500
imp 10501 89
imp 10502 89
imp 571 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 1414 10511
imp 10484 10512
all 10513
all 10514
imp 10448 10515
imp 10402 10516
imp 6964 10517
all 10518
spec 2068 17 2799
spec 10519 5 10520
spec 10397 1 10521
mp 1909 10522 2799
mp 1910 10523 2799
mp 1996 10524 2799
subst 10210 789 10211 10258 10525
intro 10526
mp 10180 10181 10527
s 9472
s 208
+ 163 10530
+ 161 6
s 10532
= 10533 1
+ 51 7737
+ 51 10535
+ 161 599
= 1 10537
= 10537 1
+ 51 298
+ 7724 10540
+ 51 6869
+ 1818 10542
= 10543 1
+ 7724 298
+ 51 10545
+ 1818 6869
+ 51 10547
= 10548 298
= 10547 1
+ 51 10219
+ 1818 5
+ 51 10552
= 10553 298
+ 1818 1
+ 1 1818
= 10555 10556
spec 15 7724 2799
spec 10557 1 10558
refl 10551
law 10560
subst 10554 10219 7737 10559 10561
+ 1818 298
+ 51 10555
= 10563 10564
+ 2465 8
+ 2465 1
+ 5 10567
= 10566 10568
all 10569
spec 34 7724 2799
spec 10570 51 10571
spec 10565 1 10572
subst 10550 10551 10535 10562 10573
refl 10546
law 10575
subst 10549 10545 10535 10574 10576
spec 10565 298 10572
subst 10544 10546 10536 10577 10578
+ 7724 10530
+ 1818 599
= 10581 10555
= 599 1
+ 298 51
+ 6869 51
= 10585 1
+ 51 7748
+ 51 6900
= 10588 298
refl 10587
law 10590
subst 10589 7748 298 7750 10591
spec 9522 1 9523
spec 9521 51 10593
subst 10586 10587 10540 10592 10594
s 298
= 1 10585
+ 298 0
s 10598
+ 6869 0
s 10600
= 10601 208
add0 298
law 10603
refl 10599
law 10605
subst 10602 10598 298 10604 10606
addS 298 0
law 10608
subst 10586 10599 10596 10607 10609
refl 10584
law 10611
subst 10597 10584 10596 10610 10612
= 599 208
refl 10530
law 10615
subst 10614 208 298 7767 10616
subst 10583 10596 10584 10613 10617
subst 10583 10584 10540 10595 10618
refl 10580
law 10620
subst 10582 10530 10540 10619 10621
+ 1 599
= 10537 10623
= 1592 4708
spec 66 127 2799
spec 10625 5 10626
refl 10531
law 10628
subst 10624 163 7724 10627 10629
subst 10539 10580 10541 10622 10630
subst 10539 10541 10536 10579 10631
subst 10538 10531 10536 10632 10629
+ 10535 51
+ 5 1818
+ 51 10635
+ 10636 51
= 10637 1
+ 7737 51
+ 51 10639
+ 10635 51
+ 51 10641
= 10642 298
= 10641 1
+ 51 7724
+ 1 10645
spec 8855 7724 8857
+ 1 10233
+ 1818 51
+ 5 10649
= 10650 8
spec 10557 51 10558
refl 10648
law 10653
subst 10651 10233 10645 10652 10654
+ 10635 1
+ 5 10555
= 10656 10657
spec 22 7724 8868
spec 10658 51 10659
subst 10644 10648 10646 10655 10660
subst 10644 10646 10535 10647 10661
refl 10640
law 10663
subst 10643 10639 10535 10662 10664
+ 10636 1
+ 51 10656
= 10666 10667
spec 9522 7737 9523
spec 10668 51 10669
subst 10638 10640 10536 10665 10670
s 10535
= 1 10637
+ 10535 0
s 10674
+ 10636 0
s 10676
= 10677 208
add0 10535
law 10679
refl 10675
law 10681
subst 10678 10674 10535 10680 10682
addS 10535 0
law 10684
subst 10638 10675 10672 10683 10685
refl 10634
law 10687
subst 10673 10634 10672 10686 10688
= 10533 208
= 10532 1
+ 7724 208
+ 1818 6
= 10693 10555
refl 10692
law 10695
subst 10694 208 298 7767 10696
= 10532 9676
refl 9472
law 10699
subst 10698 163 7724 10627 10700
subst 10691 10692 10545 10697 10701
subst 10691 10545 10535 10574 10702
refl 10529
law 10704
subst 10690 9472 10535 10703 10705
subst 10534 10672 10634 10689 10706
subst 10534 10634 10536 10671 10707
subst 10534 10536 10531 10633 10708
+ 4398 183
= 59 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 259
imp 759 10715
all 10716
+ 3333 394
= 59 10718
imp 10719 89
all 10720
imp 10721 89
imp 10722 259
imp 595 10723
all 10724
+ 9686 2179
= 184 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 3476
all 10731
all 10732
+ 1911 1165
s 10734
* 10735 5
s 10736
= 435 10737
imp 10738 89
all 10739
imp 10740 89
* 1 10737
+ 10742 142
= 17 10743
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 10741 10748
imp 10749 89
imp 10750 89
imp 10733 10751
imp 10752 89
imp 10753 89
imp 571 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10730 2944
all 10763
all 10764
= 1968 10737
imp 10766 89
all 10767
imp 10768 89
+ 10742 1966
= 17 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10769 10775
imp 10776 89
imp 10777 89
imp 10765 10778
imp 10779 89
imp 10780 89
imp 571 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 7227 10789
imp 10762 10790
all 10791
all 10792
s 10726
= 184 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 3476
all 10799
all 10800
s 10735
* 10802 5
s 10803
= 435 10804
imp 10805 89
all 10806
imp 10807 89
* 1 10804
+ 10809 142
= 17 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10808 10815
imp 10816 89
imp 10817 89
imp 10801 10818
imp 10819 89
imp 10820 89
imp 571 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10798 2944
all 10830
all 10831
= 1968 10804
imp 10833 89
all 10834
imp 10835 89
+ 10809 1966
= 17 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10836 10842
imp 10843 89
imp 10844 89
imp 10832 10845
imp 10846 89
imp 10847 89
imp 571 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 7227 10856
imp 10829 10857
all 10858
all 10859
imp 10793 10860
imp 10725 10861
imp 2075 3550
all 10863
all 10864
imp 10865 2109
imp 10866 89
imp 10867 89
imp 571 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 6452 1318
imp 10877 89
imp 10878 89
imp 571 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 2075 3786
all 10888
all 10889
imp 10890 2163
imp 10891 89
imp 10892 89
imp 571 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10887 10901
imp 10876 10902
all 10903
all 10904
imp 2183 3550
all 10906
all 10907
imp 10908 2203
imp 10909 89
imp 10910 89
imp 571 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 9867 2230
imp 10920 89
imp 10921 89
imp 571 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10887 10930
imp 10919 10931
all 10932
all 10933
imp 10905 10934
imp 1245 10935
all 10936
imp 2075 9938
all 10938
all 10939
imp 10940 2109
imp 10941 89
imp 10942 89
imp 571 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 2175
all 10952
all 10953
imp 2183 9938
all 10955
all 10956
imp 10957 2203
imp 10958 89
imp 10959 89
imp 571 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 2242
all 10969
all 10970
imp 10954 10971
imp 1139 10972
all 10973
all 10974
spec 2250 127 2799
spec 10975 17 10976
spec 10937 9472 10977
spec 10862 6 10978
= 1559 10710
imp 10980 89
all 10981
imp 10982 89
+ 601 1
= 10984 183
imp 10985 89
all 10986
imp 10987 89
spec 196 6 2799
= 8525 183
imp 10990 89
all 10991
imp 10992 89
= 10984 755
imp 10994 89
all 10995
imp 10996 89
= 400 591
imp 10998 89
all 10999
imp 11000 89
= 8537 5
imp 11002 89
all 11003
imp 11004 89
= 400 5
imp 11006 89
all 11007
imp 11008 89
imp 11005 11009
imp 11001 11010
+ 1173 1
= 11012 17
imp 11013 89
all 11014
imp 11015 89
= 11012 5
imp 11017 89
all 11018
imp 11019 89
imp 123 11020
imp 11016 11021
all 11022
spec 140 599 2799
spec 11023 142 11024
spec 11011 6 11025
mp 10997 11026 2799
= 6 0
imp 11028 89
= 1559 183
imp 11030 89
all 11031
imp 11032 89
= 3131 5
imp 11034 89
all 11035
imp 11036 89
imp 207 11005
imp 11037 11038
spec 312 142 2799
spec 11039 6 11040
= 1559 4398
imp 11042 89
all 11043
imp 11044 89
= 3131 3333
imp 11046 89
all 11047
imp 11048 89
+ 3333 5
= 3131 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 11037
imp 11049 11055
= 3337 18
imp 11057 89
all 11058
imp 11059 89
imp 11060 4980
imp 5542 11061
all 11062
spec 1538 142 2799
spec 11063 161 11064
spec 11056 6 11065
= 161 161
spec 11043 17 2799
refl 161
law 11069
mp 11067 11068 11070
intro 11071
mp 11045 11066 11072
mp 10983 11073 2799
mp 11033 11041 11074
nz 5
law 11076
mp 11029 11075 11077
mp 10993 11027 11078
mp 10988 10989 11079
intro 11080
mp 6961 2799 2799
intro 11082
intro 11083
mp 6963 2799 11084
intro 11085
dne 11086
spec 6960 1 11087
mp 759 11088 2799
mp 260 11089 2799
subst 10722 1 142 11090 2799
mp 10983 11081 11091
intro 11092
dne 11093
intro 11094
intro 11095
gen 11096
mp 10717 10979 11097
= 7 599
imp 11099 89
all 11100
imp 11101 89
= 184 601
imp 11103 89
all 11104
imp 11105 89
= 10984 5
imp 11107 89
all 11108
imp 11109 89
imp 11110 201
imp 11106 11111
spec 2829 10530 2830
spec 11112 127 11113
spec 190 1 2799
spec 189 208 11115
spec 117 1 2799
mp 117 11116 11117
mp 11102 11114 11118
mp 10040 11119 2799
mp 1654 2799 11120
mp 2345 11098 11121
subst 9471 10529 10531 10709 11122
intro 11123
intro 11124
gen 11125
mp 10111 10528 11126
intro 11127
intro 11128
intro 11129
gen 11130
gen 11131
gen 11132
mp 2353 10036 11133
intro 11134
imp 2849 3476
all 11136
all 11137
imp 11138 3044
imp 11139 89
imp 11140 89
imp 571 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 4974 89
all 11152
imp 11153 89
spec 1238 3099 2799
spec 11154 127 11155
+ 755 142
s 11157
+ 11158 1
= 11159 6415
imp 11160 89
all 11161
imp 11162 89
+ 6420 11157
= 17 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
imp 11171 89
imp 6412 11172
imp 11173 89
imp 11174 89
imp 571 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
= 7095 2854
imp 11184 89
all 11185
imp 11186 89
+ 2859 7093
= 17 11188
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
imp 11187 11193
imp 11194 89
imp 11195 89
imp 6394 11196
imp 11197 89
imp 11198 89
imp 571 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
= 184 3886
imp 11208 89
all 11209
imp 11210 89
imp 11211 3786
all 11212
all 11213
s 2179
* 11215 5
s 11216
= 480 11217
imp 11218 89
all 11219
imp 11220 89
* 1 11217
+ 11222 127
= 17 11223
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 11221 11228
imp 11229 89
imp 11230 89
imp 11214 11231
imp 11232 89
imp 11233 89
imp 571 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
= 7161 42
imp 4306 89
= 17 208
imp 4306 11245
imp 11244 1702
imp 11247 89
imp 11246 11248
imp 6409 3476
all 11250
all 11251
= 3790 6415
imp 11253 89
all 11254
imp 11255 89
+ 6420 755
= 17 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 11256 11262
imp 11263 89
imp 11264 89
imp 11252 11265
imp 11266 89
imp 11267 89
imp 571 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 2931 3550
all 11277
all 11278
imp 11279 2963
imp 11280 89
imp 11281 89
imp 571 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11211 3550
all 11291
all 11292
imp 11293 11231
imp 11294 89
imp 11295 89
imp 571 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 2533 4371
all 11305
imp 11306 1415
imp 11306 89
imp 11308 261
imp 11309 89
imp 11307 11310
imp 11311 89
imp 11304 11312
imp 11290 11313
imp 3773 3628
all 11315
all 11316
imp 11317 5422
imp 11318 89
imp 11319 89
imp 571 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
= 184 4505
imp 11329 89
all 11330
imp 11331 89
imp 11332 3628
all 11333
all 11334
s 3791
* 11336 5
s 11337
= 480 11338
imp 11339 89
all 11340
imp 11341 89
* 1 11338
+ 11343 127
= 17 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11342 11349
imp 11350 89
imp 11351 89
imp 11335 11352
imp 11353 89
imp 11354 89
imp 571 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 1921 4428
all 11364
imp 11365 1415
imp 11365 89
imp 11367 261
imp 11368 89
imp 11366 11369
imp 11370 89
imp 11363 11371
imp 11328 11372
all 11373
imp 1383 3701
all 11375
all 11376
imp 11377 1403
imp 11378 89
imp 11379 89
imp 571 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 2081 1330
all 11389
imp 11390 1415
imp 11390 89
imp 11392 261
imp 11393 89
imp 11391 11394
imp 11395 89
imp 11388 11396
imp 3715 11397
all 11398
all 11399
spec 1425 2546 2799
spec 11400 142 11401
spec 11374 1 11402
spec 11314 17 11403
mp 11149 11404 2799
mp 11276 11405 2799
mp 11247 2799 2799
intro 11407
intro 11408
mp 11249 11406 11409
intro 11410
dne 11411
mp 4370 2799 4621
intro 11413
mp 11244 11412 11414
subst 1472 17 1 11415 5087
refl 13
law 11417
subst 11243 1 17 11416 11418
imp 2931 3786
all 11420
all 11421
imp 11422 4386
imp 11423 89
imp 11424 89
imp 571 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 4373 89
imp 11434 11242
imp 11433 11435
imp 1059 3882
all 11437
all 11438
imp 11439 1150
imp 11440 89
imp 11441 89
imp 571 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 1169 3882
all 11451
all 11452
imp 11453 1189
imp 11454 89
imp 11455 89
imp 571 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 1294 11464
imp 11450 11465
all 11466
spec 1204 755 2799
spec 11467 142 11468
spec 11436 13 11469
mp 11207 11470 2799
mp 6442 11471 2799
subst 11242 13 18 11419 11472
mp 11183 2799 11473
intro 11474
s 13
s 7161
= 11477 42
mp 11246 2799 2799
intro 11479
intro 11480
mp 11249 11406 11481
intro 11482
dne 11483
imp 8420 6442
imp 11485 89
imp 4306 11486
imp 11486 4306
imp 11488 89
imp 11487 11489
imp 4601 89
imp 4318 11491
imp 11492 89
imp 4316 11493
imp 11493 4316
imp 11495 89
imp 11494 11496
imp 11497 89
* 1916 127
= 59 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 1427
all 11504
imp 4322 1889
imp 11506 89
imp 11505 11507
imp 11507 11505
imp 11509 89
imp 11508 11510
imp 11511 89
all 11512
spec 1898 591 2799
spec 11513 755 11514
spec 11498 142 11515
mp 11488 2799 2799
intro 11517
intro 11518
mp 11490 11516 11519
intro 11520
dne 11521
mp 8420 2799 2799
mp 4370 11523 2799
intro 11524
mp 11486 11522 11525
mp 4306 11484 11526
subst 1472 17 208 11527 5087
= 11477 1
+ 208 5
+ 6 17
= 1 11531
= 11531 1
+ 298 5
spec 9521 5 10593
= 11531 42
refl 11530
law 11537
subst 11536 208 298 7767 11538
subst 11533 11534 9609 11535 11539
subst 11532 11530 9609 11540 11538
+ 13 51
+ 7161 51
= 11543 1
+ 1 6869
spec 8855 5 8857
+ 1 6900
+ 5 6904
= 11548 8
refl 11547
law 11550
subst 11549 6900 6869 6903 11551
+ 7161 1
= 11553 31
spec 22 5 8868
spec 11554 51 11555
subst 11544 11547 11545 11552 11556
subst 11544 11545 9609 11546 11557
= 1 11543
+ 13 0
s 11560
+ 7161 0
s 11562
= 11563 208
add0 13
law 11565
refl 11561
law 11567
subst 11564 11560 13 11566 11568
addS 13 0
law 11570
subst 11544 11561 11476 11569 11571
refl 11542
law 11573
subst 11559 11542 11476 11572 11574
subst 11529 11542 9609 11558 11575
subst 11529 9609 11530 11541 11576
subst 11478 208 17 11528 11577
= 400 11217
imp 11579 89
all 11580
imp 11581 89
+ 11222 394
= 17 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11582 11588
imp 11589 89
imp 11590 89
imp 11214 11591
imp 11592 89
imp 11593 89
imp 571 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 4373 11602
imp 11433 11603
imp 11453 1218
imp 11605 89
imp 11606 89
imp 571 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 1292 11615
imp 11450 11616
all 11617
spec 1233 755 2799
spec 11618 142 11619
spec 11604 13 11620
mp 11207 11621 2799
mp 4370 11622 2799
subst 11242 11476 18 11578 11623
mp 11183 2799 11624
intro 11625
mp 6442 11475 11626
intro 11627
dne 11628
intro 11629
imp 8394 3044
imp 11631 89
imp 11632 89
imp 571 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
= 1968 2949
imp 11642 89
all 11643
imp 11644 89
+ 2954 1966
= 17 11646
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11645 11651
imp 11652 89
imp 11653 89
imp 11422 11654
imp 11655 89
imp 11656 89
imp 571 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11641 11665
imp 11290 11666
imp 2931 3882
all 11668
all 11669
imp 11670 4386
imp 11671 89
imp 11672 89
imp 571 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 3773 3882
all 11682
all 11683
= 1968 3793
imp 11685 89
all 11686
imp 11687 89
+ 3798 1966
= 17 11689
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
imp 11688 11694
imp 11695 89
imp 11696 89
imp 11684 11697
imp 11698 89
imp 11699 89
imp 571 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11681 11708
imp 11328 11709
all 11710
spec 11711 1 2799
spec 11667 5 11712
mp 11149 11713 2799
mp 8367 11714 2799
mp 11207 11630 11715
mp 11183 2799 11716
intro 11717
gen 11718
mp 11151 11156 11719
intro 11720
dne 11721
intro 11722
intro 11723
gen 11724
gen 11725
intro 11726
intro 11727
gen 11728
gen 11729
gen 11730
gen 11731
mp 2251 11135 11732
intro 11733
= 480 9765
imp 11735 89
all 11736
imp 11737 89
+ 9770 127
= 17 11739
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
imp 11738 11744
imp 11745 89
imp 11746 89
imp 9762 11747
imp 11748 89
imp 11749 89
imp 571 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 5202 89
all 11761
imp 11762 89
spec 1238 1686 2799
spec 11763 161 11764
s 2252
= 184 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 2133
all 11771
all 11772
s 9763
* 11774 5
s 11775
= 11159 11776
imp 11777 89
all 11778
imp 11779 89
* 1 11776
+ 11781 11157
= 17 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11780 11787
imp 11788 89
imp 11789 89
imp 11773 11790
imp 11791 89
imp 11792 89
imp 571 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 6394 3044
imp 11802 89
imp 11803 89
imp 571 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 4960 89
all 11815
imp 11816 89
spec 1238 142 2799
spec 11817 127 11818
s 9686
= 184 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 2944
all 11825
all 11826
+ 591 755
s 11828
+ 11829 1
s 1997
* 11831 5
s 11832
= 11830 11833
imp 11834 89
all 11835
imp 11836 89
* 1 11833
+ 11838 11828
= 17 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11837 11844
imp 11845 89
imp 11846 89
imp 11827 11847
imp 11848 89
imp 11849 89
imp 571 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
= 184 9686
imp 11859 89
all 11860
imp 11861 89
imp 11862 2944
all 11863
all 11864
* 1997 5
s 11866
= 1968 11867
imp 11868 89
all 11869
imp 11870 89
* 1 11867
+ 11872 1966
= 17 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11871 11878
imp 11879 89
imp 11880 89
imp 11865 11881
imp 11882 89
imp 11883 89
imp 571 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
* 3195 1916
s 11893
= 184 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 3786
all 11899
all 11900
s 11766
* 11902 5
s 11903
= 480 11904
imp 11905 89
all 11906
imp 11907 89
* 1 11904
+ 11909 127
= 17 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 11908 11915
imp 11916 89
imp 11917 89
imp 11901 11918
imp 11919 89
imp 11920 89
imp 571 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
= 18 6875
= 59 2261
imp 11931 89
all 11932
imp 11933 89
imp 11934 259
imp 4304 11935
all 11936
imp 11937 89
= 127 6
imp 11937 11939
imp 11938 1701
imp 11941 89
imp 11940 11942
imp 11824 3476
all 11944
all 11945
= 3508 11833
imp 11947 89
all 11948
imp 11949 89
+ 11838 591
= 17 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11950 11956
imp 11957 89
imp 11958 89
imp 11946 11959
imp 11960 89
imp 11961 89
imp 571 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11862 3476
all 11971
all 11972
= 435 11867
imp 11974 89
all 11975
imp 11976 89
+ 11872 142
= 17 11978
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
imp 11977 11983
imp 11984 89
imp 11985 89
imp 11973 11986
imp 11987 89
imp 11988 89
imp 571 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
= 184 11893
imp 11998 89
all 11999
imp 12000 89
imp 12001 3550
all 12002
all 12003
* 11766 5
s 12005
= 3790 12006
imp 12007 89
all 12008
imp 12009 89
* 1 12006
+ 12011 755
= 17 12012
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 12010 12017
imp 12018 89
imp 12019 89
imp 12004 12020
imp 12021 89
imp 12022 89
imp 571 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 11898 3550
all 12032
all 12033
imp 12034 11918
imp 12035 89
imp 12036 89
imp 571 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
= 59 1911
imp 12046 89
all 12047
imp 12048 89
imp 12049 259
imp 2533 12050
all 12051
imp 12052 6861
imp 12052 89
imp 12054 515
imp 12055 89
imp 12053 12056
imp 12057 89
imp 12045 12058
imp 12031 12059
* 3407 2076
= 184 12061
imp 12062 89
all 12063
imp 12064 89
imp 12065 3628
all 12066
all 12067
* 11820 5
s 12069
= 435 12070
imp 12071 89
all 12072
imp 12073 89
* 1 12070
+ 12075 142
= 17 12076
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
imp 12074 12081
imp 12082 89
imp 12083 89
imp 12068 12084
imp 12085 89
imp 12086 89
imp 571 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
s 12061
= 184 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 3628
all 12101
all 12102
s 11820
* 12104 5
s 12105
= 480 12106
imp 12107 89
all 12108
imp 12109 89
* 1 12106
+ 12111 127
= 17 12112
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12110 12117
imp 12118 89
imp 12119 89
imp 12103 12120
imp 12121 89
imp 12122 89
imp 571 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 2883 259
imp 1921 12132
all 12133
imp 12134 1415
imp 12134 89
imp 12136 261
imp 12137 89
imp 12135 12138
imp 12139 89
imp 12131 12140
imp 12095 12141
all 12142
spec 11400 3333 11401
spec 12143 5 12144
spec 12060 127 12145
mp 11997 12146 2799
mp 11970 12147 2799
mp 11941 2799 2799
intro 12149
intro 12150
mp 11943 12148 12151
intro 12152
dne 12153
= 3337 1934
imp 12155 89
all 12156
imp 12157 89
imp 1137 11935
spec 4320 3333 4327
mp 4310 12160 4334
mp 11937 12161 2799
spec 12159 591 12162
mp 4298 12163 4338
mp 12158 12164 2799
mp 4278 4294 12165
intro 12166
= 3333 3333
spec 12156 142 2799
refl 3333
law 12170
mp 12168 12169 12171
intro 12172
mp 12158 12167 12173
intro 12174
mp 11938 12154 12175
subst 2502 127 5 12176 4032
= 18 25
imp 4370 11245
imp 6442 1702
imp 12180 89
imp 12179 12181
imp 6412 11265
imp 12183 89
imp 12184 89
imp 571 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 11422 2963
imp 12194 89
imp 12195 89
imp 571 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 4373 1415
imp 11434 261
imp 12206 89
imp 12205 12207
imp 12208 89
imp 11242 12209
imp 12204 12210
imp 11684 5422
imp 12212 89
imp 12213 89
imp 571 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 11332 3882
all 12223
all 12224
imp 12225 11352
imp 12226 89
imp 12227 89
imp 571 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 4430 1415
imp 4430 89
imp 12238 261
imp 12239 89
imp 12237 12240
imp 12241 89
imp 12236 12242
imp 12222 12243
all 12244
imp 1286 4501
all 12246
all 12247
imp 12248 1361
imp 12249 89
imp 12250 89
imp 571 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 1383 4501
all 12260
all 12261
imp 12262 1403
imp 12263 89
imp 12264 89
imp 571 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 4484 1415
imp 4484 89
imp 12275 261
imp 12276 89
imp 12274 12277
imp 12278 89
imp 12273 12279
imp 12259 12280
all 12281
all 12282
spec 1425 755 2799
spec 12283 142 12284
spec 12245 1 12285
spec 12211 17 12286
mp 11812 12287 2799
mp 12193 12288 2799
mp 12180 2799 2799
intro 12290
intro 12291
mp 12182 12289 12292
intro 12293
dne 12294
mp 6442 12295 2799
subst 1472 17 1 12296 5087
subst 12178 1 17 12297 9346
subst 11930 5 127 12177 12298
imp 1243 11935
all 12300
imp 12301 89
imp 12001 3786
all 12303
all 12304
= 480 12006
imp 12306 89
all 12307
imp 12308 89
+ 12011 127
= 17 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12309 12315
imp 12316 89
imp 12317 89
imp 12305 12318
imp 12319 89
imp 12320 89
imp 571 12321
imp 12322 89
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 1137 12050
all 12330
imp 12331 89
imp 12332 11929
imp 12329 12333
spec 11467 3333 11468
spec 12334 8 12335
mp 11892 12336 2799
imp 595 4371
all 12338
imp 258 4371
all 12340
imp 5536 12341
spec 1440 142 2799
spec 12342 755 12343
imp 11934 4371
all 12345
= 1559 1934
imp 12347 89
all 12348
imp 12349 89
= 3131 2261
imp 12351 89
all 12352
imp 12353 89
imp 12049 1427
all 12355
imp 12356 5536
imp 12354 12357
spec 5545 3333 5546
spec 12358 755 12359
= 3290 3333
spec 12348 591 2799
= 1 1934
subst 12363 3333 3290 3340 12171
mp 12361 12362 12364
intro 12365
mp 12350 12360 12366
imp 258 4428
all 12368
imp 4601 12369
spec 1440 755 2799
spec 12370 3333 12371
mp 12301 12372 2799
mp 12346 12367 12373
mp 12339 12344 12374
mp 4370 2799 12375
intro 12376
mp 12302 12337 12377
subst 11929 8 2365 12299 12378
mp 11858 2799 12379
intro 12380
s 18
= 12382 6875
= 12382 25
mp 12179 2799 2799
intro 12385
intro 12386
mp 12182 12289 12387
intro 12388
dne 12389
mp 4370 12390 2799
subst 1472 17 208 12391 5087
= 12382 1
+ 5 208
+ 17 6
= 1 12395
= 12395 1
= 12395 25
refl 12394
law 12399
subst 12398 208 298 7767 12400
subst 12397 8853 9609 9654 12401
subst 12396 12394 9609 12402 12400
= 12382 208
refl 9
law 12405
subst 12404 8 13 9646 12406
subst 12393 11476 11542 11575 12407
subst 12393 11542 9609 11558 12408
subst 12393 9609 12394 12403 12409
subst 12384 208 17 12392 12410
subst 12383 5 127 12177 12411
= 400 11904
imp 12413 89
all 12414
imp 12415 89
+ 11909 394
= 17 12417
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
imp 12416 12422
imp 12423 89
imp 12424 89
imp 11901 12425
imp 12426 89
imp 12427 89
imp 571 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12331 12436
imp 12329 12437
spec 11618 3333 11619
spec 12438 8 12439
mp 11892 12440 2799
imp 258 12050
all 12442
imp 12356 12443
spec 1440 3333 2799
spec 12444 755 12445
imp 12339 89
imp 4373 12447
imp 12448 89
imp 12346 12449
imp 12449 12346
imp 12451 89
imp 12450 12452
imp 5536 89
imp 4318 12454
imp 12455 89
imp 12356 12456
imp 12456 12356
imp 12458 89
imp 12457 12459
imp 12460 89
spec 11513 142 11514
spec 12461 755 12462
mp 12451 2799 2799
intro 12464
intro 12465
mp 12453 12463 12466
intro 12467
dne 12468
mp 3760 2799 2799
intro 12470
intro 12471
mp 3762 2799 12472
intro 12473
dne 12474
spec 3759 1 12475
mp 1137 12476 2799
mp 260 12477 2799
subst 1137 1 901 12478 2799
mp 3768 2799 12479
intro 12480
dne 12481
intro 12482
intro 12483
gen 12484
mp 4373 2799 12485
spec 12370 142 12371
mp 4370 12487 2799
mp 12339 12486 12488
intro 12489
mp 12449 12469 12490
mp 12346 12446 12491
mp 12301 12441 12492
subst 11929 9 2365 12412 12493
mp 11858 2799 12494
intro 12495
mp 6442 12381 12496
intro 12497
dne 12498
intro 12499
= 2418 12006
imp 12501 89
all 12502
imp 12503 89
+ 12011 2416
= 17 12505
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12504 12510
imp 12511 89
imp 12512 89
imp 12305 12513
imp 12514 89
imp 12515 89
imp 571 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 11433 12524
imp 12031 12525
imp 11684 4443
imp 12527 89
imp 12528 89
imp 571 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12065 3882
all 12538
all 12539
= 1968 12070
imp 12541 89
all 12542
imp 12543 89
+ 12075 1966
= 17 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12544 12550
imp 12551 89
imp 12552 89
imp 12540 12553
imp 12554 89
imp 12555 89
imp 571 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12537 12564
imp 12095 12565
all 12566
spec 12567 5 2799
spec 12526 1 12568
mp 11997 12569 2799
mp 11812 12570 2799
mp 11892 12500 12571
mp 11858 2799 12572
intro 12573
gen 12574
mp 11814 11819 12575
intro 12576
dne 12577
mp 11801 2799 12578
intro 12579
gen 12580
mp 11760 11765 12581
intro 12582
dne 12583
intro 12584
intro 12585
gen 12586
gen 12587
intro 12588
intro 12589
intro 12590
gen 12591
gen 12592
gen 12593
mp 2069 11734 12594
intro 12595
= 330 739
imp 12597 89
all 12598
imp 12599 89
= 1592 1686
imp 12601 89
all 12602
imp 12603 89
= 59 3099
imp 12605 89
all 12606
imp 12607 89
imp 12608 1427
all 12609
imp 759 1427
all 12611
imp 12610 12612
imp 12604 12613
imp 1429 6553
imp 10401 12615
all 12616
spec 1435 17 2799
spec 12617 69 12618
spec 12614 1 12619
= 69 69
spec 12598 5 2799
mp 12621 12622 5133
intro 12623
mp 12600 12620 12624
mp 1888 12625 2799
mp 1431 2799 12626
= 70 739
imp 12628 89
all 12629
imp 12630 89
= 330 1686
imp 12632 89
all 12633
imp 12634 89
imp 12610 1431
imp 12635 12636
imp 9069 89
imp 1429 12612
imp 12638 12639
all 12640
spec 1435 5 2799
spec 12641 69 12642
spec 12637 1 12643
= 3454 69
spec 12629 17 2799
spec 10224 5 10225
subst 4799 69 3454 12647 5133
mp 12645 12646 12648
intro 12649
mp 12631 12644 12650
mp 1888 12651 2799
mp 1429 12627 12652
intro 12653
intro 12654
mp 1892 2799 12655
imp 1886 510
imp 510 1886
imp 12658 89
imp 12657 12659
imp 258 4299
all 12661
imp 12608 880
imp 880 12608
imp 12664 89
imp 12663 12665
imp 12666 89
imp 12662 12667
= 59 5096
imp 12669 89
all 12670
imp 12671 89
imp 12672 258
imp 258 12672
imp 12674 89
imp 12673 12675
imp 12676 89
imp 12341 12677
all 12678
spec 1881 127 2799
spec 12679 17 12680
spec 12668 1 12681
imp 510 5380
all 12683
= 70 127
imp 12685 89
all 12686
imp 12687 89
imp 1431 1429
imp 12688 12689
spec 1435 1 2799
spec 1434 5 12691
spec 12690 127 12692
mp 258 12693 2799
imp 6553 12662
spec 1440 127 2799
spec 12695 5 12696
mp 2071 12697 2799
mp 12684 12694 12698
mp 6729 12682 12699
mp 12657 2799 2799
intro 12701
intro 12702
mp 12660 12700 12703
intro 12704
dne 12705
mp 1886 12706 2799
mp 510 9043 12707
mp 258 12708 2799
intro 12709
intro 12710
gen 12711
intro 12712
mp 1429 2799 2799
intro 12714
intro 12715
mp 1890 2799 12716
intro 12717
dne 12718
mp 1429 12713 12719
intro 12720
mp 1431 2799 2799
intro 12722
intro 12723
mp 1890 2799 12724
intro 12725
dne 12726
mp 1431 12721 12727
intro 12728
mp 1891 12729 2799
intro 12730
mp 1893 12656 12731
intro 12732
gen 12733
gen 12734
gen 12735
mp 1899 12596 12736
intro 12737
imp 1827 258
imp 258 1827
imp 12740 89
imp 12739 12741
= 59 2462
imp 12743 89
all 12744
imp 12745 89
imp 12746 510
imp 510 12746
imp 12748 89
imp 12747 12749
imp 12750 89
imp 6729 12751
imp 6733 880
imp 880 6733
imp 12754 89
imp 12753 12755
imp 12756 89
imp 1438 12757
all 12758
spec 1870 5 2799
spec 12759 17 12760
spec 12752 1 12761
mp 1873 12762 2799
mp 12739 2799 2799
intro 12764
intro 12765
mp 12742 12763 12766
intro 12767
dne 12768
subst 291 69 3454 12647 2799
mp 1827 12769 12770
intro 12771
mp 1874 2799 12772
= 70 163
imp 12774 89
all 12775
imp 12776 89
imp 12688 12777
spec 671 1 2799
spec 670 5 12779
spec 12778 17 12780
mp 258 12781 2799
subst 291 3454 69 12648 12782
intro 12783
mp 1875 12773 12784
intro 12785
intro 12786
gen 12787
gen 12788
gen 12789
mp 1882 12738 12790
intro 12791
* 17 51
spec 53 17 2799
= 59 163
imp 12795 89
all 12796
imp 12797 89
imp 510 1846
imp 258 12799
all 12800
imp 12801 89
imp 1842 12802
imp 12803 89
imp 12804 89
imp 97 12805
imp 12806 89
= 55 127
imp 12808 89
all 12809
imp 12810 89
imp 880 1846
imp 510 12812
all 12813
imp 12814 89
imp 12811 12815
imp 12816 89
imp 12817 89
imp 1842 12818
imp 12819 89
* 142 51
= 59 12821
imp 12822 89
all 12823
imp 12824 89
imp 1886 12825
imp 6733 12826
imp 12820 12827
= 55 142
imp 12829 89
all 12830
imp 12831 89
imp 759 1846
imp 880 12833
all 12834
imp 12835 89
imp 12832 12836
imp 12837 89
imp 12838 89
imp 12811 12839
imp 12840 89
= 59 12793
imp 12842 89
all 12843
imp 12844 89
imp 1822 12845
imp 1827 12846
imp 12841 12847
all 12848
imp 595 880
imp 759 12850
all 12851
imp 12852 89
imp 1799 12853
imp 12854 89
imp 12855 89
imp 1803 12856
imp 12857 89
imp 1817 1827
imp 1822 12859
imp 12858 12860
all 12861
all 12862
spec 1834 1 2799
spec 1833 5 12864
spec 12863 51 12865
spec 12849 17 12866
spec 12828 1 12867
spec 1857 1 2799
spec 1856 5 12869
mp 1438 12870 2799
mp 12807 12868 12871
= 4800 70
spec 12796 17 2799
= 1 163
refl 70
law 12876
subst 12875 70 4800 10226 12877
mp 12873 12874 12878
intro 12879
mp 12798 12872 12880
mp 1862 12881 2799
subst 291 12793 17 12794 12882
intro 12883
mp 1863 2799 12884
= 70 1590
imp 12886 89
all 12887
imp 12888 89
imp 9025 12889
spec 670 17 12779
spec 12890 5 12891
mp 510 12892 2799
intro 12893
mp 1864 12885 12894
intro 12895
intro 12896
gen 12897
gen 12898
gen 12899
mp 1871 12792 12900
intro 12901
spec 97 5 2799
mp 1842 2799 12903
mp 97 2799 6078
spec 1837 1 2799
spec 1836 51 12906
mp 258 9044 2799
mp 259 12907 12908
intro 12909
intro 12910
gen 12911
mp 1849 12905 12912
intro 12913
mp 1852 12904 12914
intro 12915
intro 12916
gen 12917
gen 12918
mp 1858 12902 12919
intro 12920
spec 92 5 2799
subst 338 5 1 2799 12922
intro 12923
gen 12924
gen 12925
mp 1838 12921 12926
intro 12927
= 59 7490
imp 12929 89
all 12930
imp 12931 89
= 59 2465
imp 12933 89
all 12934
imp 12935 89
* 142 901
= 59 12937
imp 12938 89
all 12939
imp 12940 89
= 59 3290
imp 12942 89
all 12943
imp 12944 89
imp 12945 258
imp 12941 12946
all 12947
imp 12948 89
imp 12936 12949
imp 12950 89
imp 12951 89
imp 12932 12952
imp 12953 89
imp 12954 89
all 12955
= 59 7482
imp 12957 89
all 12958
imp 12959 89
imp 12960 1509
all 12961
imp 12962 89
imp 258 12963
imp 12964 89
imp 12965 89
imp 12941 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
* 5 142
spec 1779 12972 2799
spec 12971 7724 12973
= 70 2462
imp 12975 89
all 12976
imp 12977 89
= 330 2465
imp 12979 89
all 12980
imp 12981 89
= 330 7490
imp 12983 89
all 12984
imp 12985 89
mp 12951 2799 2799
intro 12987
intro 12988
mp 12953 2799 12989
intro 12990
dne 12991
mp 12948 2799 2799
intro 12993
intro 12994
mp 12950 12992 12995
intro 12996
dne 12997
spec 12947 17 12998
= 1813 1813
spec 12984 755 2799
refl 1813
law 13002
mp 13000 13001 13003
intro 13004
mp 12986 12999 13005
= 1818 1818
spec 12980 142 2799
refl 1818
law 13009
mp 13007 13008 13010
intro 13011
mp 12982 13006 13012
= 330 3294
imp 13014 89
all 13015
imp 13016 89
= 70 3294
imp 13018 89
all 13019
imp 13020 89
= 1592 5
imp 13022 89
all 13023
imp 13024 89
imp 338 13025
imp 1617 13026
imp 291 7395
imp 10401 13028
all 13029
spec 342 17 2799
spec 13030 5 13031
spec 13027 2462 13032
= 330 3290
imp 13034 89
all 13035
imp 13036 89
= 330 12937
imp 13038 89
all 13039
imp 13040 89
= 59 2454
imp 13042 89
all 13043
imp 13044 89
imp 13045 510
imp 12960 13046
= 70 3290
imp 13048 89
all 13049
imp 13050 89
all 13047
imp 13052 89
imp 13051 13053
= 70 12937
imp 13055 89
all 13056
imp 13057 89
imp 13054 89
imp 13059 89
imp 13058 13060
mp 13059 2799 2799
intro 13062
intro 13063
mp 13061 2799 13064
intro 13065
dne 13066
mp 13052 2799 2799
intro 13068
intro 13069
mp 13054 13067 13070
intro 13071
dne 13072
spec 13047 17 13073
mp 13041 13074 2799
mp 13037 13075 2799
mp 334 13033 13076
= 59 3281
imp 13078 89
all 13079
imp 13080 89
* 9080 1
= 13082 1557
imp 13083 89
all 13084
imp 13085 89
imp 291 13086
* 5096 1
= 13088 3299
imp 13089 89
all 13090
imp 13091 89
imp 291 13092
all 13093
spec 1788 127 2799
spec 13094 1 13095
spec 13087 142 13096
imp 1243 595
imp 1137 13098
= 1559 591
imp 13100 89
all 13101
imp 13102 89
all 13099
imp 13104 89
imp 13103 13105
= 1559 901
imp 13107 89
all 13108
imp 13109 89
imp 13106 89
imp 13111 89
imp 13110 13112
mp 13111 2799 2799
intro 13114
intro 13115
mp 13113 2799 13116
intro 13117
dne 13118
mp 13104 2799 2799
intro 13120
intro 13121
mp 13106 13119 13122
intro 13123
dne 13124
spec 13099 1 13125
* 1590 1
= 13127 12937
imp 13128 89
all 13129
imp 13130 89
imp 1739 89
= 142 0
imp 13133 89
imp 13086 291
imp 13134 13135
imp 13092 291
imp 3141 13137
all 13138
spec 1794 127 2799
spec 13139 1 13140
spec 13136 591 13141
mp 13132 13142 2799
= 1 1590
refl 330
law 13145
subst 13144 330 5 2799 13146
mp 13058 2799 2799
intro 13148
intro 13149
mp 13061 2799 13150
intro 13151
dne 13152
subst 12960 5 330 13147 13153
mp 13131 13143 13154
mp 1243 13126 13155
= 13127 3290
imp 13157 89
all 13158
imp 13159 89
spec 13136 755 13141
mp 13132 13161 2799
mp 13051 2799 2799
intro 13163
intro 13164
mp 13054 13067 13165
intro 13166
dne 13167
subst 13045 5 330 13147 13168
mp 13160 13162 13169
mp 595 13156 13170
mp 759 13097 13171
subst 13081 330 5 2799 13172
mp 13021 13077 13173
mp 13017 2799 13174
intro 13175
gen 13176
mp 337 13013 13177
intro 13178
dne 13179
mp 12978 2799 13180
intro 13181
gen 13182
mp 12956 12974 13183
intro 13184
dne 13185
mp 1827 2799 13186
intro 13187
= 1 1823
= 3457 0
subst 13190 0 5 6102 5763
refl 3454
law 13192
subst 13189 3454 0 13191 13193
spec 102 1 2799
subst 291 0 3454 13194 13195
mp 1827 2799 13196
intro 13197
mp 293 13188 13198
intro 13199
dne 13200
intro 13201
intro 13202
intro 13203
gen 13204
gen 13205
gen 13206
gen 13207
gen 13208
mp 1835 12928 13209
intro 13210
spec 332 1 2799
= 142 208
imp 13213 89
all 13214
spec 213 127 2799
mp 13132 13216 2799
= 163 17
* 163 208
= 13219 235
* 161 208
* 127 208
= 13221 13222
= 161 127
imp 13223 13224
* 4398 208
= 13226 236
= 4398 5
imp 13227 13228
all 13229
spec 244 163 2799
spec 13230 17 13231
spec 13225 1 13232
* 161 1
= 13234 330
* 161 755
= 13236 1
* 1686 5
* 3099 17
= 13239 1
spec 4684 17 4685
subst 13240 161 1818 13241 2799
* 5 2462
= 1 13239
* 2462 5
* 3294 17
= 13246 1
* 127 12972
* 142 1813
= 13249 1
* 7724 142
* 1818 1
* 17 1592
= 13252 13253
* 163 1
* 127 59
= 13255 13256
all 13257
spec 86 5 2799
spec 13258 127 13259
spec 13254 142 13260
* 163 142
= 13236 3351
refl 13262
law 13264
subst 13263 163 7724 10627 13265
= 1 13236
* 142 70
= 13234 13268
spec 4678 5 4679
spec 13269 142 13270
subst 13267 13262 13248 13271 13265
subst 13250 13262 13251 13266 13272
subst 13250 13251 13243 13261 13273
* 127 1590
* 142 9080
= 13276 1592
spec 4684 5 4685
refl 13275
law 13279
subst 13277 1590 12972 13278 13280
spec 4674 5 4680
subst 13247 13275 13248 13281 13282
subst 13247 13248 13243 13274 13283
= 13239 4800
refl 13238
law 13286
subst 13285 1686 2462 4686 13287
subst 13240 13245 13243 13284 13288
subst 13244 13238 13243 13289 13287
subst 13237 13251 13243 13261 13266
subst 13237 13243 13238 13290 13291
subst 13237 13238 1818 13242 13292
subst 13235 142 208 2799 13293
mp 13220 13233 13294
mp 13218 2799 13295
intro 13296
gen 13297
mp 13215 13217 13298
intro 13299
dne 13300
mp 288 13212 13301
intro 13302
mp 334 2799 13303
intro 13304
gen 13305
mp 1784 2799 13306
intro 13307
dne 13308
intro 13309
intro 13310
gen 13311
gen 13312
gen 13313
mp 1795 13211 13314
intro 13315
* 1686 1
= 13317 161
imp 13318 89
all 13319
imp 13320 89
spec 13319 1 2799
= 13238 1
* 127 70
* 142 163
= 13325 1592
refl 13324
law 13327
subst 13326 70 5 2799 13328
* 1 1823
= 1 13325
= 13325 1
* 127 4800
* 142 7724
= 13334 1
* 1 739
* 5 1686
= 13337 59
spec 10625 17 10626
refl 13336
law 13340
subst 13338 739 1823 13339 13341
* 3457 17
* 12972 1
* 5 1592
= 13344 13345
spec 85 127 4037
spec 13346 17 13347
* 330 17
* 1590 127
= 13350 3457
spec 10625 1 10626
refl 13349
law 13353
subst 13351 330 3457 13352 13354
= 1 13350
* 142 59
= 13127 13357
spec 4678 1 4679
spec 13358 17 13359
subst 13356 13349 13333 13360 13354
subst 13335 13349 13343 13355 13361
subst 13335 13343 13336 13348 13362
subst 13335 13336 13330 13342 13363
subst 13326 70 4800 10226 13328
subst 13332 13333 13330 13364 13365
subst 13331 13324 13330 13366 13328
* 1823 1
= 13245 1
* 17 3457
= 13248 1
* 4800 127
* 7724 1
* 5 330
= 13373 13374
spec 85 17 4037
spec 13375 127 13376
* 70 127
= 13262 4708
refl 13378
law 13380
subst 13379 70 4800 10226 13381
= 1 13262
all 13358
spec 86 17 2799
spec 13384 1 13385
spec 13257 127 13386
subst 13383 13378 13370 13387 13381
subst 13371 13378 13372 13382 13388
subst 13371 13372 13330 13377 13389
* 17 330
= 13275 330
refl 13391
law 13393
subst 13392 330 3457 13352 13394
* 2462 1
* 127 1592
= 13396 13397
spec 13384 127 13385
spec 13398 1 13399
subst 13369 13391 13370 13395 13400
subst 13369 13370 13330 13390 13401
= 13238 64
refl 1781
law 13404
subst 13403 739 1823 13339 13405
subst 13323 13368 13330 13402 13406
subst 13323 13330 13324 13367 13407
subst 13323 13324 163 13329 13408
mp 1782 13322 13409
intro 13410
mp 13321 2799 13411
intro 13412
gen 13413
mp 290 2799 13414
intro 13415
dne 13416
intro 13417
gen 13418
gen 13419
gen 13420
mp 1789 13316 13421
intro 13422
= 25 17
imp 13424 89
all 13425
imp 13426 89
= 128 127
imp 13428 89
all 13429
imp 13430 89
imp 759 1509
all 13432
imp 13433 89
imp 258 13434
imp 13435 89
imp 13436 89
imp 880 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13431 13442
= 25 142
imp 13444 89
all 13445
imp 13446 89
imp 13447 1774
all 13448
spec 1777 5 2799
spec 13449 5 13450
spec 13443 1 13451
spec 107 5 2799
mp 13427 13452 13453
gen 13454
gen 13455
mp 1780 13423 13456
intro 13457
= 25 394
imp 13459 89
all 13460
imp 13461 89
imp 13462 1774
all 13463
all 13464
imp 1777 13465
all 13466
= 25 0
imp 13468 89
all 13469
imp 13470 89
imp 13471 1774
all 13472
all 13473
ind 1777
imp 510 1447
all 13476
imp 13477 89
imp 92 13478
imp 13479 89
imp 13480 89
imp 258 13481
imp 13482 89
spec 1772 1 2799
= 70 17
imp 13485 89
all 13486
imp 13487 89
imp 510 510
imp 258 13489
all 13490
imp 13491 89
imp 13488 13492
imp 13493 89
imp 13494 89
imp 291 13495
imp 13496 89
spec 1445 5 2799
mp 13471 13498 2799
subst 515 5 0 13499 5738
spec 1455 1 2799
subst 13497 0 5 13500 13501
mp 13483 13484 13502
intro 13503
intro 13504
gen 13505
gen 13506
mp 13474 13475 13507
imp 1471 261
= 1474 17
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 806 13514
imp 13515 89
imp 876 13516
imp 13517 89
imp 13509 13518
imp 13519 89
imp 13520 89
all 13521
spec 1507 1 2799
spec 1506 5 13523
imp 1765 89
all 13525
imp 13526 89
imp 1643 89
all 13528
= 25 755
imp 13530 89
all 13531
imp 13532 89
imp 13533 1774
= 25 591
imp 13535 89
all 13536
imp 13537 89
imp 13538 1774
all 13539
spec 13540 1 2799
spec 13534 17 13541
= 7 434
imp 13543 89
all 13544
imp 13545 89
spec 247 1 2799
spec 246 127 13547
= 128 434
imp 13549 89
all 13550
imp 13551 89
imp 1012 201
imp 1745 13553
spec 2829 17 2830
spec 13554 394 13555
mp 13517 2799 2799
intro 13557
intro 13558
mp 13519 2799 13559
intro 13560
dne 13561
imp 9359 89
= 2 127
imp 13564 89
all 13565
imp 13566 89
imp 3149 302
imp 112 13568
spec 225 0 2799
spec 13569 17 13570
spec 112 17 2799
mp 13567 13571 13572
refl 0
law 13574
subst 206 0 17 2799 13575
mp 1471 2799 13576
intro 13577
mp 13563 13573 13578
mp 876 13562 13579
mp 806 2799 2799
intro 13581
intro 13582
mp 13515 13580 13583
intro 13584
dne 13585
mp 806 13556 13586
mp 13552 13587 2799
mp 13546 13548 13588
mp 754 13542 13589
imp 595 1627
all 13591
imp 13592 89
imp 880 13593
imp 13594 89
imp 13595 89
imp 759 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
spec 13599 1 2799
= 17 127
imp 13133 13603
= 298 755
imp 13605 89
all 13606
imp 13607 89
+ 1559 127
= 13609 142
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 1685 13614
imp 13615 89
imp 13608 13616
imp 13617 89
imp 13604 13618
imp 13619 89
imp 595 258
imp 880 13621
all 13622
imp 13623 89
imp 759 13624
imp 13625 89
imp 13626 89
imp 510 13627
imp 13628 89
imp 13629 13598
imp 13620 13630
= 5 142
imp 3140 13632
+ 3131 17
= 13634 755
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 1059 13639
imp 13640 89
imp 3147 13641
imp 13642 89
imp 13633 13643
imp 13644 89
imp 1243 258
imp 510 13646
all 13647
imp 13648 89
imp 595 13649
imp 13650 89
imp 13651 89
imp 258 13652
imp 13653 89
imp 1243 13621
all 13655
imp 13656 89
imp 759 13657
imp 13658 89
imp 13659 89
imp 595 13660
imp 13661 89
imp 13654 13662
imp 13645 13663
all 13664
= 591 0
imp 13666 1740
= 298 901
imp 13668 89
all 13669
imp 13670 89
+ 3337 17
= 13672 127
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 1286 13677
imp 13678 89
imp 13671 13679
imp 13680 89
imp 13667 13681
imp 13682 89
imp 1137 258
imp 510 13684
all 13685
imp 13686 89
imp 1243 13687
imp 13688 89
imp 13689 89
imp 258 13690
imp 13691 89
imp 1137 1518
all 13693
imp 13694 89
imp 510 13695
imp 13696 89
imp 13697 89
imp 1243 13698
imp 13699 89
imp 13692 13700
imp 13683 13701
all 13702
all 13703
spec 1770 127 2799
spec 13704 17 13705
spec 13665 5 13706
spec 13631 1 13707
mp 1757 13708 2799
mp 1643 13709 2799
mp 1765 13602 13710
intro 13711
mp 13601 2799 13712
intro 13713
gen 13714
mp 13529 13590 13715
intro 13716
dne 13717
mp 13527 2799 13718
intro 13719
gen 13720
mp 13522 13524 13721
intro 13722
dne 13723
mp 1774 2799 13724
intro 13725
subst 13497 0 5 6102 13501
mp 13483 13484 13727
intro 13728
mp 1774 2799 13729
intro 13730
mp 293 13726 13731
intro 13732
dne 13733
intro 13734
gen 13735
gen 13736
intro 13737
gen 13738
mp 13467 13508 13739
mp 1778 13458 13740
intro 13741
imp 759 13621
all 13743
imp 13744 89
imp 759 13745
imp 13746 89
imp 13747 89
imp 880 13748
imp 13749 89
imp 13750 13598
imp 595 1509
all 13752
imp 13753 89
imp 258 13754
imp 13755 89
imp 13756 89
imp 759 13757
imp 13758 89
imp 510 13621
all 13760
imp 13761 89
imp 759 13762
imp 13763 89
imp 13764 89
imp 258 13765
imp 13766 89
imp 13759 13767
all 13768
spec 1529 17 2799
spec 13769 127 13770
spec 13751 1 13771
+ 142 1559
= 1568 13773
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
+ 142 3299
+ 755 3131
= 13781 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13629 13750
imp 13789 13790
+ 755 3322
+ 127 3337
= 13792 13793
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 759 13646
all 13801
imp 13802 89
imp 595 13803
imp 13804 89
imp 13805 89
imp 880 13806
imp 13807 89
imp 13808 13654
imp 13800 13809
all 13810
+ 142 3384
+ 127 3764
= 13812 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 880 13684
all 13821
imp 13822 89
imp 1243 13823
imp 13824 89
imp 13825 89
imp 510 13826
imp 13827 89
imp 13828 13692
imp 13820 13829
all 13830
all 13831
spec 1648 127 2799
spec 13832 5 13833
spec 13811 17 13834
spec 13791 1 13835
imp 13133 1472
+ 1559 5
= 13838 142
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 1695 13843
imp 13844 89
imp 13608 13845
imp 13846 89
imp 13837 13847
imp 13848 89
+ 17 3299
= 13850 13782
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13849 13857
imp 292 2502
= 1492 755
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 317 13864
imp 13865 89
imp 443 13866
imp 13867 89
imp 13859 13868
imp 13869 89
+ 591 330
= 1545 13871
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 13870 13878
all 13879
spec 1737 17 2799
spec 13880 127 13881
spec 13858 5 13882
mp 1757 13883 2799
mp 13780 13836 13884
mp 1643 13885 2799
mp 1635 13772 13886
intro 13887
intro 13888
gen 13889
gen 13890
gen 13891
gen 13892
mp 1771 13742 13893
intro 13894
imp 1471 206
+ 163 1
= 13897 142
imp 13898 89
imp 1654 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 876 13904
imp 13905 89
imp 13896 13906
imp 13907 89
imp 13908 89
all 13909
= 1457 755
imp 13911 89
imp 806 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 443 13917
imp 13918 89
imp 1672 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
spec 1680 17 2799
spec 13924 5 13925
+ 755 1592
= 1591 13927
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
spec 13932 1 2799
+ 5 70
+ 127 9304
= 13936 13937
spec 1729 0 2799
= 1545 1
+ 163 17
= 13941 1
* 127 0
+ 142 13943
= 1 13944
= 13944 1
add0 127
law 13947
= 13944 143
mul0 17
law 13950
refl 13937
law 13952
subst 13949 9304 0 13951 13953
subst 13946 8201 127 13948 13954
subst 13945 13937 127 13955 13953
= 5 127
imp 1471 13957
+ 330 17
= 13959 142
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 1116 13964
imp 13965 89
imp 876 13966
imp 13967 89
imp 13958 13968
imp 13969 89
imp 1739 292
= 162 755
imp 13972 89
imp 1695 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 750 13978
imp 13979 89
imp 13971 13980
imp 13981 89
imp 1739 2502
+ 1592 5
= 13984 755
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 1654 13989
imp 13990 89
imp 750 13991
imp 13992 89
imp 13983 13993
imp 13994 89
imp 13995 13898
imp 13982 13996
imp 13133 292
+ 9080 1
= 13999 591
imp 14000 89
imp 9825 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 13608 14006
imp 14007 89
imp 13998 14008
imp 14009 89
imp 13133 6860
= 13838 591
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
imp 1695 14016
imp 14017 89
imp 13608 14018
imp 14019 89
imp 14011 14020
imp 14021 89
imp 14022 1697
imp 14010 14023
all 14024
= 1655 901
imp 14026 89
imp 1654 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 876 14032
imp 14033 89
imp 1650 14034
imp 14035 89
imp 1471 3171
= 1474 901
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 806 14042
imp 14043 89
imp 876 14044
imp 14045 89
imp 14037 14046
imp 14047 89
= 1457 591
imp 14048 14049
imp 14036 14050
all 14051
all 14052
spec 1725 127 2799
spec 14053 17 14054
spec 14025 1 14055
spec 13997 5 14056
mp 13908 14057 2799
mp 13970 14058 2799
subst 13942 127 13937 13956 14059
+ 4800 5
= 1 13941
= 13941 42
refl 1492
law 14064
subst 14063 70 4800 10226 14065
subst 14062 1492 14061 14066 14065
+ 5 4800
spec 6901 4800 6902
= 1545 25
refl 13936
law 14071
subst 14070 70 4800 10226 14072
subst 13940 14068 14061 14069 14073
subst 13940 14061 1492 14067 14074
subst 13940 1492 13937 14060 14075
mp 13938 13939 14076
intro 14077
mp 1731 13935 14078
intro 14079
mp 13934 2799 14080
intro 14081
gen 14082
mp 13910 13926 14083
intro 14084
dne 14085
intro 14086
gen 14087
gen 14088
gen 14089
mp 1738 13895 14090
intro 14091
imp 1739 1471
+ 1686 1
= 14094 755
imp 14095 89
imp 1695 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 750 14101
imp 14102 89
imp 14093 14103
imp 14104 89
imp 13995 1659
imp 14105 14106
imp 750 14107
imp 14022 1700
imp 14010 14109
imp 13608 14110
all 14111
imp 14049 89
imp 806 14113
imp 14114 89
imp 14048 14115
imp 14036 14116
imp 876 14117
all 14118
all 14119
spec 1719 127 2799
spec 14120 17 14121
spec 14112 5 14122
spec 14108 1 14123
mp 876 14124 13579
mp 1666 14125 2799
mp 1485 14126 2799
mp 1458 2799 2799
intro 14128
intro 14129
mp 1460 14127 14130
intro 14131
dne 14132
mp 1458 2799 14133
intro 14134
= 828 1
mp 1473 2799 2799
intro 14137
intro 14138
mp 1484 2799 14139
intro 14140
dne 14141
mp 1471 14142 2799
= 828 13
= 739 1
= 739 4800
subst 14146 17 0 2799 5133
subst 14145 7679 0 7681 14147
refl 1457
law 14149
subst 14144 69 0 14148 14150
subst 14136 2 1 9343 14151
subst 14136 1 127 14143 14152
mp 1458 2799 14153
intro 14154
mp 1790 14135 14155
intro 14156
dne 14157
intro 14158
intro 14159
gen 14160
gen 14161
gen 14162
gen 14163
mp 1726 14092 14164
intro 14165
mp 1663 2799 2799
intro 14167
intro 14168
mp 1665 2799 14169
intro 14170
dne 14171
mp 876 14172 2799
= 828 142
imp 14174 89
imp 1745 14175
imp 14176 89
= 1746 755
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 1745 14182
imp 14183 89
imp 1685 14179
imp 14185 89
+ 3099 1
= 14187 591
imp 14188 89
imp 9825 14189
imp 14190 89
imp 1740 89
imp 4878 14192
+ 1686 5
= 14194 755
imp 14195 89
imp 894 14196
imp 14197 89
= 480 591
imp 14199 89
all 14200
imp 14201 89
+ 3099 17
= 14203 591
imp 14204 89
imp 14202 14205
imp 14206 89
+ 1557 1
= 14208 591
imp 14209 89
imp 9825 14210
imp 14211 89
= 142 5
imp 14213 1703
imp 14214 89
imp 14212 14215
imp 14207 14216
= 435 901
imp 14218 89
all 14219
imp 14220 89
+ 2546 127
= 14222 901
imp 14223 89
imp 14221 14224
imp 14225 89
+ 3299 1
= 14227 901
imp 14228 89
imp 9919 14229
imp 14230 89
= 755 5
imp 4878 89
imp 14232 14233
imp 14234 89
imp 14231 14235
imp 14226 14236
all 14237
= 480 1066
imp 14239 89
all 14240
imp 14241 89
+ 3247 17
= 14243 1066
imp 14244 89
imp 14242 14245
imp 14246 89
= 7 1066
imp 14248 89
all 14249
imp 14250 89
+ 3322 1
= 14252 1066
imp 14253 89
imp 14251 14254
imp 14255 89
= 591 5
imp 14257 1703
imp 14258 89
imp 14256 14259
imp 14247 14260
all 14261
all 14262
= 480 1099
imp 14264 89
all 14265
imp 14266 89
+ 4803 17
= 14268 1099
imp 14269 89
imp 14267 14270
imp 14271 89
= 7 1099
imp 14273 89
all 14274
imp 14275 89
+ 3384 1
= 14277 1099
imp 14278 89
imp 14276 14279
imp 14280 89
imp 14281 1705
imp 14272 14282
all 14283
all 14284
all 14285
= 1687 1916
imp 14287 89
imp 1685 14288
imp 14289 89
= 1696 1916
imp 14291 89
imp 1695 14292
imp 14293 89
imp 14294 1705
imp 14290 14295
all 14296
all 14297
all 14298
all 14299
spec 1712 755 2799
spec 14300 142 14301
spec 14286 127 14302
spec 14263 5 14303
spec 14238 1 14304
spec 14217 17 14305
mp 14198 14306 2799
mp 14186 14307 2799
mp 1740 2799 2799
intro 14309
intro 14310
mp 14193 14308 14311
intro 14312
dne 14313
subst 14191 5 17 14314 2799
intro 14315
mp 1685 2799 2799
mp 14178 14317 2799
intro 14318
mp 14186 14316 14319
mp 1691 2799 14320
intro 14321
gen 14322
mp 14180 2799 14323
intro 14324
dne 14325
intro 14326
mp 14181 2799 2799
intro 14328
intro 14329
mp 14183 2799 14330
intro 14331
dne 14332
mp 14181 14327 14333
intro 14334
mp 1745 2799 2799
intro 14336
intro 14337
mp 14183 2799 14338
intro 14339
dne 14340
mp 1745 14335 14341
intro 14342
imp 1739 13632
imp 750 14184
imp 14345 89
imp 14344 14346
mp 14345 2799 2799
intro 14348
intro 14349
mp 14347 2799 14350
intro 14351
dne 14352
mp 750 14353 2799
mp 14184 14343 14354
intro 14355
mp 1656 2799 2799
intro 14357
intro 14358
mp 1658 2799 14359
intro 14360
dne 14361
mp 1656 14356 14362
intro 14363
mp 1654 2799 2799
intro 14365
intro 14366
mp 1658 2799 14367
intro 14368
dne 14369
mp 1654 14364 14370
intro 14371
mp 1659 14372 2799
mp 14177 2799 14373
intro 14374
gen 14375
mp 1661 14173 14376
intro 14377
dne 14378
intro 14379
intro 14380
intro 14381
gen 14382
gen 14383
gen 14384
gen 14385
mp 1720 14166 14386
intro 14387
= 755 208
imp 14389 89
all 14390
spec 729 142 2799
= 298 394
imp 14393 89
all 14394
imp 14395 89
= 298 434
imp 14397 89
all 14398
imp 14399 89
= 435 5
imp 14401 89
all 14402
imp 14403 89
imp 14404 302
imp 14400 14405
spec 3165 183 3166
spec 14406 142 14407
imp 112 655
spec 190 0 2799
spec 14409 17 14410
mp 13567 14411 13572
mp 14396 14408 14412
intro 14317
intro 14414
mp 1690 2799 14415
intro 14416
dne 14417
mp 1685 14413 14418
mp 13608 14392 14419
= 142 17
imp 1701 89
imp 14421 14422
imp 14423 89
= 435 6
imp 14425 89
all 14426
imp 14427 89
* 208 142
+ 14429 127
= 14430 591
imp 14431 89
imp 14428 14432
imp 14433 89
+ 7723 5
= 14435 591
imp 14436 89
imp 188 14437
imp 14438 89
= 128 755
imp 14440 89
all 14441
imp 14442 89
= 8525 127
imp 14444 89
all 14445
imp 14446 89
= 8 591
imp 14448 89
all 14449
imp 14450 89
= 755 1
imp 14451 14452
imp 11005 14453
spec 229 142 2799
spec 14454 17 14455
= 480 183
imp 14457 89
all 14458
imp 14459 89
+ 7728 17
= 14461 901
+ 58 142
= 14463 901
imp 14464 754
imp 14462 14465
imp 14460 14466
= 435 394
imp 14468 89
all 14469
imp 14470 89
* 183 5
+ 14472 127
= 14473 1066
* 183 1
+ 14475 755
= 14476 1066
imp 14477 219
imp 14474 14478
imp 14471 14479
all 14480
= 3790 434
imp 14482 89
all 14483
imp 14484 89
+ 3250 142
= 14486 1099
= 964 1099
imp 14488 219
imp 14487 14489
imp 14485 14490
all 14491
all 14492
= 946 1916
= 949 1916
imp 14495 219
imp 14494 14496
imp 944 14497
all 14498
all 14499
all 14500
= 946 2076
= 949 2076
imp 14503 219
imp 14502 14504
imp 944 14505
all 14506
all 14507
all 14508
all 14509
spec 958 591 2799
spec 14510 1 14511
spec 14501 5 14512
spec 14493 127 14513
spec 14481 17 14514
spec 14467 142 14515
mp 188 14516 2799
mp 14436 14517 2799
mp 14431 14518 2799
mp 14447 14456 14519
= 3790 183
imp 14521 89
all 14522
imp 14523 89
* 6 755
+ 14525 142
= 14526 901
+ 58 17
= 14528 901
imp 14529 14451
imp 14527 14530
imp 14524 14531
= 3508 394
imp 14533 89
all 14534
imp 14535 89
+ 14472 755
= 14537 1066
+ 14475 127
= 14539 1066
imp 14540 219
imp 14538 14541
imp 14536 14542
all 14543
= 3554 434
imp 14545 89
all 14546
imp 14547 89
+ 3250 591
= 14549 1099
imp 14550 14489
imp 14548 14551
all 14552
all 14553
spec 14501 127 14512
spec 14554 5 14555
spec 14544 142 14556
spec 14532 17 14557
mp 14428 14558 2799
mp 14431 14559 2799
mp 14436 14560 2799
mp 14443 14520 14561
mp 14421 2799 14562
+ 14429 5
= 14430 14564
= 8824 42
imp 14566 14421
= 8526 13
imp 14568 14232
all 14569
spec 46 127 2799
spec 14570 5 14571
spec 14567 14429 14572
= 14526 1
= 901 1
= 14461 14528
subst 6860 142 17 14562 6866
refl 14435
law 14578
subst 14576 17 142 14577 14579
= 1 14461
subst 14581 14435 591 2799 14579
subst 14575 14435 14564 14580 14582
subst 14574 591 14564 14583 2799
mp 14565 14573 14584
mp 1701 14563 14585
intro 14586
intro 14587
mp 14436 2799 2799
intro 14589
intro 14590
mp 14438 2799 14591
intro 14592
dne 14593
mp 14436 14588 14594
intro 14595
mp 188 2799 2799
intro 14597
intro 14598
mp 14438 2799 14599
intro 14600
dne 14601
mp 188 14596 14602
intro 14603
+ 3457 17
= 14605 901
imp 14606 89
imp 2826 14607
imp 14608 89
subst 14609 755 208 2799 2799
mp 14439 14604 14610
intro 14611
mp 14431 2799 2799
intro 14613
intro 14614
mp 14433 2799 14615
intro 14616
dne 14617
mp 14431 14612 14618
intro 14619
mp 14428 2799 2799
intro 14621
intro 14622
mp 14433 2799 14623
intro 14624
dne 14625
mp 14428 14620 14626
intro 14627
= 3790 5
imp 14629 89
all 14630
imp 14631 89
+ 3351 142
= 14633 901
imp 14634 89
imp 14632 14635
imp 14636 89
subst 14637 755 208 2799 2799
mp 14434 14628 14638
mp 14424 2799 14639
intro 14640
gen 14641
mp 14391 14420 14642
intro 14643
dne 14644
intro 14645
intro 14646
gen 14647
gen 14648
gen 14649
gen 14650
gen 14651
gen 14652
mp 1713 14388 14653
intro 14654
= 1457 142
imp 14656 89
imp 806 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 302 14665
spec 1469 5 2799
spec 14666 1 14667
spec 13569 1 13570
mp 112 14669 2834
subst 206 0 1 2799 13575
mp 206 2799 14671
intro 14672
mp 3149 14670 14673
mp 302 14668 14674
imp 13910 89
imp 1739 206
imp 1700 89
all 14678
imp 14679 89
imp 750 14680
imp 14681 89
imp 14677 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
spec 14685 5 2799
imp 1659 14105
imp 1700 14010
all 14690
imp 14115 14036
all 14692
all 14693
spec 1670 127 2799
spec 14694 17 14695
spec 14691 5 14696
spec 14689 1 14697
mp 1461 14698 2799
mp 1666 14688 14699
intro 14700
mp 14687 2799 14701
intro 14702
gen 14703
mp 1463 2799 14704
intro 14705
dne 14706
mp 14676 2799 14707
intro 14708
gen 14709
mp 1466 14675 14710
intro 14711
dne 14712
mp 1679 2799 14713
intro 14714
= 0 0
imp 206 14716
+ 9303 1
= 14718 17
imp 14719 89
imp 317 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 302 14725
imp 14726 89
imp 14717 14727
imp 14728 89
spec 1677 0 2799
intro 13575
mp 14717 2799 14731
spec 3150 1 3151
mp 302 14733 2799
mp 3148 14734 5759
intro 14735
dne 14736
intro 14737
mp 14726 14732 14738
intro 14739
mp 14729 14730 14740
intro 14741
mp 1679 2799 14742
intro 14743
mp 207 14715 14744
intro 14745
dne 14746
gen 14747
gen 14748
mp 1681 14655 14749
intro 14750
= 298 183
imp 14752 89
all 14753
imp 14754 89
imp 201 302
imp 14755 14756
spec 3165 208 3166
spec 14757 17 14758
spec 14409 1 14410
mp 112 14760 2834
mp 655 14759 14761
mp 1460 2799 13583
intro 14763
dne 14764
mp 806 14762 14765
mp 876 9360 14766
mp 9359 14767 9371
intro 14768
dne 14769
intro 14770
mp 1650 2799 14771
spec 1660 1 2799
mp 1461 14773 2799
intro 14774
intro 14775
mp 1663 14772 14776
intro 14777
intro 14778
gen 14779
gen 14780
gen 14781
gen 14782
mp 1671 14751 14783
intro 14784
+ 127 69
+ 0 70
= 14786 14787
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
spec 1555 1 2799
spec 1554 5 14795
+ 142 69
= 14797 14787
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
+ 142 70
= 14786 14805
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
+ 142 163
+ 755 330
= 14813 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
+ 755 163
+ 17 330
= 14822 14823
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
= 14813 14823
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14830 14837
imp 14821 14838
+ 755 1590
= 14840 1602
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
= 14840 1593
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 1600 14854
imp 14847 14855
all 14856
spec 1588 1 2799
spec 1587 5 14858
spec 14857 17 14859
spec 14839 0 14860
+ 127 70
= 14797 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
= 1545 14814
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14830 14876
spec 1612 1 2799
spec 1611 17 14878
spec 14877 5 14879
= 70 755
imp 14881 89
all 14882
imp 14883 89
+ 755 3299
+ 17 3131
= 14885 14886
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 14830
imp 14884 14894
= 330 591
imp 14896 89
all 14897
imp 14898 89
+ 127 3322
+ 17 3337
= 14900 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 1600
imp 14899 14909
all 14910
spec 1622 1 2799
spec 1621 127 14912
spec 14911 17 14913
spec 14895 5 14914
mp 1632 2799 2799
intro 14916
intro 14917
mp 1634 2799 14918
intro 14919
dne 14920
mp 880 2799 2799
intro 14922
intro 14923
mp 1631 14921 14924
intro 14925
dne 14926
mp 880 14915 14927
mp 1567 14928 2799
mp 14869 14880 14929
mp 14812 14861 14930
spec 1625 1 2799
spec 1624 17 14932
mp 510 2799 2799
intro 14934
intro 14935
mp 1634 2799 14936
intro 14937
dne 14938
mp 510 14933 14939
mp 14804 14931 14940
mp 14794 14796 14941
mp 258 2799 14942
mp 880 2799 14927
imp 595 510
imp 759 14945
all 14946
imp 14947 89
imp 14884 14948
imp 14949 89
imp 14950 89
imp 9025 14951
mp 14950 2799 2799
intro 14953
intro 14954
mp 14952 2799 14955
intro 14956
dne 14957
mp 14947 2799 2799
intro 14959
intro 14960
mp 14949 14958 14961
intro 14962
dne 14963
spec 14946 1 14964
+ 755 69
= 14966 14787
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
spec 1554 127 14795
= 14966 14805
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
+ 591 163
= 14982 14814
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
= 14982 14823
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14830 14996
imp 14989 14997
+ 901 1590
= 14999 1602
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
= 14999 1593
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 1600 15013
imp 15006 15014
all 15015
spec 1587 127 14858
spec 15016 17 15017
spec 14998 0 15018
+ 755 70
= 14797 15020
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
spec 14877 127 14879
= 70 591
imp 15029 89
all 15030
imp 15031 89
= 13792 14901
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 14830
imp 15032 15040
= 330 901
imp 15042 89
all 15043
imp 15044 89
+ 127 3384
+ 17 3764
= 15046 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 15054 1600
imp 15045 15055
all 15056
spec 1621 142 14912
spec 15057 17 15058
spec 15041 127 15059
mp 759 15060 2799
+ 142 3131
= 14885 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
+ 591 3322
= 15070 14901
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
+ 17 3322
+ 591 3337
= 15078 15079
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 15077 15086
+ 17 3384
= 15088 13813
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15054 15095
all 15096
spec 1612 142 2799
spec 15097 127 15098
spec 15087 17 15099
mp 15069 15100 2799
mp 13789 15061 15101
mp 15027 15028 15102
mp 14981 15019 15103
mp 510 14933 2799
mp 14804 15104 15105
mp 14973 14974 15106
mp 880 14965 15107
mp 759 15108 2799
intro 15109
intro 15110
gen 15111
mp 1637 14944 15112
intro 15113
mp 1640 14943 15114
intro 15115
intro 15116
intro 15117
gen 15118
gen 15119
gen 15120
gen 15121
mp 1649 14785 15122
intro 15123
+ 0 1592
= 1591 15125
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
+ 17 13943
= 15133 1546
imp 15134 89
all 15135
imp 15136 89
spec 15130 0 2799
+ 5 9304
= 15139 14787
spec 15135 1 2799
= 15133 1
= 163 1
+ 0 163
= 1 15144
= 15144 1
+ 0 4800
spec 3 4800 2799
= 15144 2
refl 14787
law 15150
subst 15149 70 4800 10226 15151
subst 15146 15147 4800 15148 15152
subst 15145 14787 4800 15153 15151
subst 15143 4800 14787 15154 10226
subst 12875 70 5 2799 12877
subst 1702 70 14787 15155 15156
= 15133 25
refl 15139
law 15159
subst 15158 9304 0 13951 15160
subst 15142 6907 5 6913 15161
subst 15142 5 14787 15157 15162
mp 15140 15141 15163
intro 15164
mp 15137 15138 15165
intro 15166
mp 15132 2799 15167
intro 15168
gen 15169
mp 290 2799 15170
intro 15171
dne 15172
intro 15173
gen 15174
gen 15175
mp 1626 15124 15176
intro 15177
+ 127 3131
= 13781 15179
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
+ 142 3337
= 13792 15187
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
+ 591 3384
+ 755 3764
= 15195 15196
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
* 901 739
+ 755 15204
= 15205 15187
imp 15206 89
all 15207
imp 15208 89
spec 15201 69 2799
* 591 69
+ 142 15211
* 591 70
+ 127 15213
= 15212 15214
spec 15207 70 2799
= 15205 1
* 5096 5
+ 142 15218
* 901 127
* 15220 17
+ 755 15221
= 15222 1
+ 755 5096
= 15224 1
= 13781 1
+ 127 13088
* 15220 5
+ 142 15228
= 15229 1
* 17 591
* 1 15231
+ 15232 127
* 901 163
+ 142 15234
= 1 15235
= 15235 1
+ 127 15232
spec 8825 15232 8826
= 15235 143
= 15234 1
* 591 4800
* 901 7724
= 15243 1
* 1 5096
* 5 15220
= 15246 59
spec 3338 17 3339
refl 15245
law 15249
subst 15247 5096 15231 15248 15250
* 3311 17
* 5 901
* 15253 1
* 5 3337
= 15254 15255
spec 85 591 4037
spec 15256 17 15257
* 3131 17
* 3322 127
= 15260 3457
spec 3338 1 3339
refl 15259
law 15263
subst 15261 3131 3311 15262 15264
= 1 15260
spec 3388 1 3389
spec 3325 17 15267
subst 15266 15259 15242 15268 15264
subst 15244 15259 15252 15265 15269
subst 15244 15252 15245 15258 15270
subst 15244 15245 15232 15251 15271
= 15234 3337
refl 15213
law 15274
subst 15273 70 4800 10226 15275
subst 15241 15242 15232 15272 15276
refl 15214
law 15278
subst 15240 15213 15232 15277 15279
subst 15237 15238 15233 15239 15280
subst 15236 15214 15233 15281 15279
= 15229 143
= 15228 1
* 15231 1
* 7527 5
= 15286 1
* 17 3311
* 127 15253
= 15289 1
* 4800 591
spec 13375 591 13376
* 70 591
* 163 901
= 15294 3309
refl 15293
law 15296
subst 15295 70 4800 10226 15297
= 1 15294
spec 13257 591 13386
subst 15299 15293 15288 15300 15297
subst 15290 15293 15291 15298 15301
subst 15290 15291 15232 15292 15302
* 17 3131
* 127 3322
= 15305 330
refl 15304
law 15307
subst 15306 3131 3311 15262 15308
* 7527 1
* 127 3337
= 15310 15311
spec 13384 591 13385
spec 15312 1 15313
subst 15287 15304 15288 15309 15314
subst 15287 15288 15232 15303 15315
= 15228 64
refl 13088
law 15318
subst 15317 5096 15231 15248 15319
subst 15284 15285 15232 15316 15320
refl 15227
law 15322
subst 15283 13088 15232 15321 15323
subst 15230 15238 15233 15239 15324
subst 15230 15233 15214 15282 15325
+ 142 64
= 13781 15327
= 1 15220
refl 5096
law 15330
subst 15329 5096 755 2799 15331
refl 1560
law 15333
subst 15328 755 5096 15332 15334
subst 15226 15227 15214 15326 15335
subst 15225 1560 15214 15336 2799
+ 755 4800
= 15222 15338
refl 15219
law 15340
subst 15339 5096 755 2799 15341
subst 15223 1558 15214 15337 15342
* 5 15231
+ 15344 142
= 1 15222
+ 142 15344
spec 8527 15344 8528
= 15222 8525
= 15221 1
* 15231 5
* 7527 17
= 15352 1
* 17 5104
* 17 901
* 127 15355
= 15356 1
* 3454 591
= 13368 13391
spec 13258 17 13259
spec 15359 591 15360
* 69 591
* 739 901
= 15363 3309
refl 15362
law 15365
subst 15364 69 3454 12647 15366
= 1 15363
= 1781 13324
spec 13384 5 13385
spec 15369 591 15370
subst 15368 15362 15354 15371 15366
subst 15357 15362 15358 15367 15372
subst 15357 15358 15344 15361 15373
* 17 3299
* 901 17
* 127 15376
= 15377 330
spec 3338 5 3339
refl 15375
law 15380
subst 15378 3299 5104 15379 15381
spec 15312 5 15313
subst 15353 15375 15354 15382 15383
subst 15353 15354 15344 15374 15384
= 15221 4800
refl 15218
law 15387
subst 15386 5096 15231 15248 15388
subst 15350 15351 15344 15385 15389
subst 15349 15218 15344 15390 15341
subst 15223 15347 15345 15348 15391
subst 15346 15219 15345 15392 15341
= 15205 8525
= 15204 1
* 901 1823
= 15396 1
* 17 15220
= 15398 70
refl 5097
law 15400
subst 15399 5096 15231 15248 15401
* 15355 1
* 17 3337
= 15403 15404
spec 13258 591 13259
spec 15405 17 15406
* 15376 127
= 15408 3457
refl 5089
law 15410
subst 15409 3299 5104 15379 15411
= 1 15408
* 15376 1
* 901 70
= 15414 15415
spec 3388 5 3389
spec 15416 17 15417
subst 15413 5089 4801 15418 15411
subst 15397 5089 5126 15412 15419
subst 15397 5126 5097 15407 15420
subst 15397 5097 15344 15402 15421
= 15204 3337
refl 15211
law 15424
subst 15423 69 3454 12647 15425
subst 15395 4801 15344 15422 15426
refl 15212
law 15428
subst 15394 15211 15344 15427 15429
subst 15217 15347 15345 15348 15430
subst 15217 15345 15219 15393 15431
subst 15217 15219 15214 15343 15432
mp 15215 15216 15433
intro 15434
mp 15209 15210 15435
intro 15436
mp 15203 2799 15437
intro 15438
gen 15439
mp 1563 2799 15440
intro 15441
dne 15442
mp 15194 2799 15443
intro 15444
gen 15445
mp 1566 2799 15446
intro 15447
dne 15448
mp 15186 2799 15449
intro 15450
gen 15451
mp 1616 2799 15452
intro 15453
dne 15454
intro 15455
intro 15456
gen 15457
gen 15458
gen 15459
gen 15460
mp 1623 15178 15461
intro 15462
spec 13787 1 2799
= 1593 1591
spec 13775 5 2799
+ 142 9080
= 1 15467
refl 1591
law 15469
subst 15468 1591 1593 2799 15470
mp 15465 15466 15471
intro 15472
mp 13777 15464 15473
intro 15474
mp 13789 2799 15475
intro 15476
gen 15477
mp 1596 2799 15478
intro 15479
dne 15480
mp 13780 2799 15481
intro 15482
gen 15483
mp 1599 2799 15484
intro 15485
dne 15486
intro 15487
gen 15488
gen 15489
gen 15490
mp 1613 15463 15491
intro 15492
= 14885 15179
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
= 15070 15187
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
+ 901 3384
= 15508 15196
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
* 1099 5
+ 1066 15516
+ 591 3860
= 15517 15518
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
* 1066 148
+ 901 15526
= 15527 15196
imp 15528 89
all 15529
imp 15530 89
spec 15523 150 2799
* 901 150
+ 591 15533
* 901 25
+ 142 15535
= 15534 15536
spec 15529 25 2799
= 15527 1
+ 591 15220
+ 15540 3322
* 1066 142
+ 901 15542
* 1066 17
+ 15543 15544
= 15545 1
+ 755 15376
+ 15547 3322
+ 591 4803
+ 15549 15544
= 15550 1
+ 13792 15376
+ 591 15544
+ 15553 4803
= 15554 1
+ 15187 15376
+ 755 3384
+ 15557 4803
= 15558 1
+ 15355 142
+ 3309 15560
* 1066 150
+ 755 15562
= 1 15563
= 15563 1
+ 3309 15355
+ 142 15566
* 5 1066
+ 15568 5012
+ 755 15569
= 15570 1
+ 142 15355
+ 3309 15572
+ 755 5012
+ 15568 15574
+ 15568 1
= 15575 15576
spec 8527 15355 8528
refl 15573
law 15579
subst 15577 15572 15560 15578 15580
+ 755 15576
+ 15568 8525
= 15582 15583
spec 8540 3309 8541
spec 15584 15355 15585
subst 15571 15573 15561 15581 15586
= 15563 8525
= 15562 1
* 901 42
* 1066 6856
= 15591 1
+ 3337 15376
+ 3384 4803
= 15594 1
+ 3309 15376
+ 15568 4803
= 15597 15576
* 1 1066
= 3764 15599
spec 66 901 2799
spec 15600 17 15601
refl 15596
law 15603
subst 15598 15376 15355 15602 15604
+ 1 4803
= 15594 15606
spec 15600 1 15601
refl 15593
law 15609
subst 15607 3337 3309 15608 15610
subst 15595 15596 15566 15605 15611
* 1066 8
+ 3384 3764
= 15613 15614
* 1099 8
+ 15516 3860
= 15616 15617
all 15618
spec 74 901 2799
spec 15619 1 15620
spec 15615 17 15621
subst 15592 15593 15566 15612 15622
= 15562 3764
spec 6876 1 6877
refl 15535
law 15626
subst 15624 25 42 15625 15627
subst 15589 15590 15566 15623 15628
refl 15536
law 15630
subst 15588 15535 15566 15629 15631
subst 15565 15567 15561 15587 15632
subst 15564 15536 15561 15633 15631
+ 3309 142
+ 15635 15355
+ 15568 755
+ 15637 5012
= 15638 1
+ 15637 1
= 15640 15583
* 17 1099
+ 15642 5
+ 15643 1
+ 15642 8
= 15644 15645
all 15646
spec 23 3309 2799
spec 15647 142 15648
spec 15641 15355 15649
subst 15639 15573 15561 15581 15650
+ 15635 15376
+ 15637 4803
= 15653 15640
refl 15652
law 15655
subst 15654 15376 15355 15602 15656
= 15558 15606
= 15557 1
+ 142 3309
spec 8527 3309 8528
= 15557 8525
refl 15187
law 15663
subst 15662 3337 3309 15608 15664
subst 15659 15660 15635 15661 15665
refl 15556
law 15667
subst 15658 15187 15635 15666 15668
subst 15559 15652 15636 15657 15669
subst 15559 15636 15561 15651 15670
subst 15559 15561 15536 15634 15671
= 15554 15606
refl 15552
law 15674
subst 15673 13792 15187 2799 15675
subst 15555 15556 15536 15672 15676
+ 15355 755
+ 15253 15678
= 1 15554
+ 15253 755
+ 15681 15355
* 17 1066
+ 15683 591
+ 15684 5012
= 15685 1
+ 755 15355
+ 15253 15687
+ 591 5012
+ 15683 15689
+ 15683 1
= 15690 15691
+ 1 591
= 8537 15693
spec 15 755 2799
spec 15694 15355 15695
refl 15688
law 15697
subst 15692 15687 15678 15696 15698
+ 15684 1
+ 15683 8537
= 15700 15701
+ 5049 5
+ 15703 1
+ 5049 8
= 15704 15705
all 15706
spec 23 15253 2799
spec 15707 755 15708
spec 15702 15355 15709
subst 15686 15688 15679 15699 15710
+ 15681 15376
+ 15684 4803
= 15713 15700
refl 15712
law 15715
subst 15714 15376 15355 15602 15716
= 15553 1
+ 755 15253
spec 15694 15253 15695
= 15553 8537
spec 15600 5 15601
refl 13792
law 15723
subst 15721 3322 15253 15722 15724
subst 15718 15719 15681 15720 15725
subst 15673 13792 15681 15726 15675
subst 15555 15712 15682 15717 15727
subst 15555 15682 15679 15711 15728
subst 15680 15552 15679 15729 15675
+ 15678 15253
+ 5012 591
+ 15732 15683
= 15733 1
+ 15355 15681
+ 5012 15691
+ 5012 1
+ 15683 15737
= 15736 15738
* 142 1099
+ 15740 8
+ 15740 1
+ 5 15742
= 15741 15743
all 15744
spec 34 15355 2799
spec 15745 15253 15746
spec 15739 755 15747
+ 15355 15719
+ 591 15683
+ 5012 15750
= 15751 15737
refl 15749
law 15753
subst 15752 15719 15681 15720 15754
+ 15732 1
+ 5012 8537
= 15756 15757
+ 15740 5
+ 15759 1
= 15760 15741
all 15761
spec 23 15355 2799
spec 15762 755 15763
spec 15758 15253 15764
subst 15734 15749 15735 15755 15765
subst 15734 15735 15679 15748 15766
+ 15678 3322
+ 15732 15544
= 15769 15756
refl 15768
law 15771
subst 15770 3322 15253 15722 15772
+ 1 15544
= 15550 15774
= 15549 1
= 15549 8537
refl 15547
law 15778
subst 15777 15376 15355 15602 15779
subst 15776 15687 15678 15696 15780
refl 15548
law 15782
subst 15775 15547 15678 15781 15783
subst 15551 15768 15731 15773 15784
subst 15551 15731 15679 15767 15785
subst 15551 15679 15552 15730 15786
subst 15551 15552 15536 15677 15787
= 15545 15774
refl 15541
law 15790
subst 15789 15540 15547 2799 15791
subst 15546 15548 15536 15788 15792
+ 7527 591
+ 15253 15794
= 1 15545
+ 15794 15253
* 142 1066
+ 15798 901
+ 15799 15683
= 15800 1
+ 15253 591
+ 7527 15802
+ 15798 15691
+ 15798 1
+ 15683 15805
= 15804 15806
+ 7519 8
+ 7519 1
+ 5 15809
= 15808 15810
all 15811
spec 34 7527 2799
spec 15812 15253 15813
spec 15807 591 15814
+ 591 15253
+ 7527 15816
+ 901 15683
+ 15798 15818
= 15819 15805
+ 901 1
+ 1 901
= 15821 15822
spec 15 591 2799
spec 15823 15253 15824
refl 15817
law 15826
subst 15820 15816 15802 15825 15827
+ 15799 1
+ 15798 15821
= 15829 15830
+ 7519 5
+ 15832 1
= 15833 15808
all 15834
spec 23 7527 2799
spec 15835 591 15836
spec 15831 15253 15837
subst 15801 15817 15803 15828 15838
subst 15801 15803 15795 15815 15839
+ 15794 3322
+ 15799 15544
= 15842 15829
refl 15841
law 15844
subst 15843 3322 15253 15722 15845
= 15543 1
+ 591 7527
spec 15823 7527 15824
= 15543 15821
spec 15600 127 15601
refl 15540
law 15852
subst 15850 15220 7527 15851 15853
subst 15847 15848 15794 15849 15854
subst 15789 15540 15794 15855 15791
subst 15546 15841 15797 15846 15856
subst 15546 15797 15795 15840 15857
subst 15796 15541 15795 15858 15791
+ 15253 7527
+ 591 15860
+ 15683 15798
+ 901 15862
= 15863 1
+ 15253 15848
+ 901 15798
+ 15683 15866
= 15867 15691
refl 15865
law 15869
subst 15868 15848 15794 15849 15870
+ 901 15691
+ 15683 15821
= 15872 15873
+ 1066 8
+ 1066 1
+ 5 15876
= 15875 15877
all 15878
spec 34 591 2799
spec 15879 15253 15880
spec 15874 7527 15881
subst 15864 15865 15795 15871 15882
= 15527 15821
= 15526 1
* 901 6856
* 1066 8513
= 15887 1
+ 3322 15220
+ 15544 15542
= 15890 1
+ 15253 15220
+ 15683 15542
= 15893 15691
refl 15892
law 15895
subst 15894 15220 7527 15851 15896
+ 1 15542
= 15890 15898
refl 15889
law 15900
subst 15899 3322 15253 15722 15901
subst 15891 15892 15860 15897 15902
* 1066 25
+ 15544 3764
= 15904 15905
spec 15619 5 15620
spec 15906 127 15907
subst 15888 15889 15860 15903 15908
= 15526 3764
spec 8825 5 8826
refl 15533
law 15912
subst 15910 150 6856 15911 15913
subst 15885 15886 15860 15909 15914
refl 15534
law 15916
subst 15884 15533 15860 15915 15917
subst 15539 15861 15795 15883 15918
subst 15539 15795 15541 15859 15919
subst 15539 15541 15536 15793 15920
mp 15537 15538 15921
intro 15922
mp 15531 15532 15923
intro 15924
mp 15525 2799 15925
intro 15926
gen 15927
mp 15190 2799 15928
intro 15929
dne 15930
mp 15515 2799 15931
intro 15932
gen 15933
mp 15193 2799 15934
intro 15935
dne 15936
mp 15507 2799 15937
intro 15938
gen 15939
mp 1563 2799 15940
intro 15941
dne 15942
mp 15500 2799 15943
intro 15944
gen 15945
mp 1566 2799 15946
intro 15947
dne 15948
intro 15949
intro 15950
gen 15951
gen 15952
gen 15953
gen 15954
mp 1589 15493 15955
intro 15956
+ 127 161
= 1592 15958
imp 15959 89
all 15960
imp 15961 89
= 1592 161
imp 15963 89
all 15964
imp 15965 89
= 1559 8596
imp 15967 89
all 15968
imp 15969 89
imp 15970 6674
imp 7395 15971
= 3131 18
imp 15973 89
all 15974
imp 15975 89
imp 15976 6559
imp 11037 15977
all 15978
spec 1543 127 2799
spec 15979 17 15980
spec 15972 163 15981
= 163 163
spec 15964 5 2799
refl 163
law 15985
mp 15983 15984 15986
intro 15987
mp 15966 15982 15988
= 330 1545
spec 15960 1 2799
= 1590 1
= 1 15958
refl 1545
law 15994
subst 15993 1545 1546 2799 15995
+ 0 1590
= 1 15997
= 15997 1
+ 0 3457
spec 3 3457 2799
= 15997 2
refl 1546
law 16003
subst 16002 330 3457 13352 16004
subst 15999 16000 3457 16001 16005
subst 15998 1546 3457 16006 16004
subst 15992 3457 1546 16007 13352
subst 15992 1546 1545 15996 16008
mp 15990 15991 16009
intro 16010
mp 15962 15989 16011
mp 1617 2799 16012
intro 16013
gen 16014
mp 1549 2799 16015
intro 16016
dne 16017
mp 334 2799 16018
intro 16019
gen 16020
mp 1552 2799 16021
intro 16022
dne 16023
intro 16024
gen 16025
gen 16026
mp 1556 15957 16027
intro 16028
= 330 7161
imp 16030 89
all 16031
imp 16032 89
= 1592 18
imp 16034 89
all 16035
imp 16036 89
imp 16037 13025
imp 12638 16038
= 1559 18
imp 16040 89
all 16041
imp 16042 89
imp 16043 7395
imp 10401 16044
all 16045
spec 1538 17 2799
spec 16046 1 16047
spec 16039 5 16048
mp 338 16049 2799
subst 13025 8 13 9646 2799
mp 16033 16050 16051
intro 16052
intro 16053
gen 16054
gen 16055
gen 16056
mp 1544 16029 16057
intro 16058
= 1559 127
imp 16060 89
all 16061
imp 16062 89
+ 1966 1
= 16064 142
imp 16065 89
all 16066
imp 16067 89
spec 102 142 2799
subst 11037 0 17 9371 16069
intro 16070
= 128 0
imp 16072 89
all 16073
imp 16074 89
spec 1445 17 2799
+ 7093 1
+ 0 142
= 16077 16078
imp 16079 89
all 16080
imp 16081 89
+ 0 5
= 8597 16083
imp 16084 89
all 16085
imp 16086 89
= 143 0
imp 16088 89
all 16089
imp 16090 89
imp 16087 16091
+ 858 1
= 16093 18
imp 16094 89
all 16095
imp 16096 89
= 8525 17
imp 16098 89
all 16099
imp 16100 89
imp 16097 16101
all 16102
spec 181 17 2799
spec 16103 0 16104
spec 16092 127 16105
= 16064 16078
imp 16107 89
all 16108
imp 16109 89
= 16077 1966
imp 16111 89
all 16112
imp 16113 89
+ 7123 1
= 16115 11157
imp 16116 89
all 16117
imp 16118 89
+ 11157 1
= 16120 5
imp 16121 89
all 16122
imp 16123 89
= 16115 5
imp 16125 89
all 16126
imp 16127 89
imp 16124 16128
imp 16119 16129
+ 0 127
+ 755 591
+ 16132 1
= 16133 17
imp 16134 89
all 16135
imp 16136 89
= 16133 5
imp 16138 89
all 16139
imp 16140 89
imp 123 16141
imp 16137 16142
all 16143
+ 17 127
spec 140 16145 2799
spec 16144 2365 16146
spec 16130 16131 16147
= 16145 2365
= 7093 1
imp 16150 16128
spec 125 16145 2799
spec 16151 2365 16152
= 1 1966
spec 8825 17 8826
refl 2365
law 16156
subst 16154 2365 16145 16155 16157
mp 16149 16153 16158
mp 16114 16148 16159
= 143 16078
imp 16161 89
all 16162
imp 16163 89
= 16120 755
imp 16165 89
all 16166
imp 16167 89
= 8525 5
imp 16169 89
all 16170
imp 16171 89
imp 16172 16124
imp 16168 16173
+ 11828 1
= 16175 17
imp 16176 89
all 16177
imp 16178 89
= 16175 5
imp 16180 89
all 16181
imp 16182 89
imp 123 16183
imp 16179 16184
all 16185
spec 140 2365 2799
spec 16186 127 16187
spec 16174 16131 16188
mp 16068 16189 2799
= 127 16131
imp 3607 16172
spec 125 127 2799
spec 16192 16131 16193
= 1 16078
spec 3 127 2799
refl 16131
law 16197
subst 16195 16131 127 16196 16198
mp 16191 16194 16199
mp 16164 16190 16200
mp 16110 16160 16201
mp 16082 16106 16202
mp 16075 16076 16203
mp 1471 16071 16204
intro 16205
= 14208 142
imp 16207 89
all 16208
imp 16209 89
= 16064 1557
imp 16211 89
all 16212
imp 16213 89
= 16120 5096
imp 16215 89
all 16216
imp 16217 89
+ 5096 1
= 16219 5
imp 16220 89
all 16221
imp 16222 89
imp 16223 16124
imp 16218 16224
spec 16186 1592 16187
spec 16225 127 16226
= 2365 1592
= 1966 1
imp 16229 16124
spec 125 2365 2799
spec 16230 1592 16231
= 1 1557
refl 1592
law 16234
subst 16233 1592 2365 2799 16235
mp 16228 16232 16236
mp 16214 16227 16237
= 13999 142
imp 16239 89
all 16240
imp 16241 89
= 14208 9080
imp 16243 89
all 16244
imp 16245 89
* 591 127
= 16219 16247
imp 16248 89
all 16249
imp 16250 89
+ 16247 1
= 16252 5
imp 16253 89
all 16254
imp 16255 89
imp 16256 16223
imp 16251 16257
+ 15220 1
= 16259 17
imp 16260 89
all 16261
imp 16262 89
= 16259 5
imp 16264 89
all 16265
imp 16266 89
imp 123 16267
imp 16263 16268
all 16269
spec 140 1592 2799
spec 16270 1590 16271
spec 16258 127 16272
= 8525 755
imp 16274 89
all 16275
imp 16276 89
= 8537 591
imp 16278 89
all 16279
imp 16280 89
= 16219 3299
imp 16282 89
all 16283
imp 16284 89
imp 123 16285
imp 16281 16286
= 15821 901
imp 16288 89
all 16289
imp 16290 89
+ 15376 1
= 16292 3322
imp 16293 89
all 16294
imp 16295 89
imp 123 16296
imp 16291 16297
all 16298
= 15876 127
imp 16300 89
all 16301
imp 16302 89
+ 15544 1
= 16304 163
imp 16305 89
all 16306
imp 16307 89
imp 123 16308
imp 16303 16309
all 16310
all 16311
spec 172 142 2799
spec 16312 142 16313
spec 16299 1 16314
spec 16287 5 16315
spec 107 142 2799
mp 16277 16316 16317
imp 680 676
spec 221 5 2799
spec 16319 1 16320
mp 215 16321 2799
mp 219 16318 16322
mp 16246 16273 16323
= 1590 127
= 9080 1
imp 16326 16256
spec 125 1590 2799
spec 16327 127 16328
mp 16325 16329 2799
mp 16242 16324 16330
mp 16210 16238 16331
mp 16068 16206 16332
mp 16063 2799 16333
intro 16334
= 3131 142
imp 16336 89
all 16337
imp 16338 89
spec 16337 1 2799
= 13773 1966
+ 1 3299
= 16342 8824
= 3299 142
imp 16343 16344
+ 1 15376
= 16346 13
= 15376 5
imp 16347 16348
all 16349
spec 46 1559 2799
spec 16350 127 16351
spec 16345 142 16352
= 14885 1
+ 16247 3299
= 16355 1
* 591 150
= 16357 1
= 16357 3131
refl 9093
law 16360
subst 16359 25 5 2799 16361
subst 16358 1557 1966 2799 16362
= 1 16357
* 591 128
+ 16247 3131
= 16365 16366
* 901 8
+ 3322 3337
= 16368 16369
all 16370
spec 74 755 2799
spec 16371 17 16372
spec 16367 1 16373
subst 16364 9093 9094 16374 16361
subst 16356 9093 1966 16363 16375
= 14885 16342
= 1 16247
refl 9080
law 16379
subst 16378 9080 142 2799 16380
refl 13773
law 16382
subst 16377 142 9080 16381 16383
subst 16354 9094 1966 16376 16384
mp 16341 16353 16385
mp 16060 16340 16386
intro 16387
mp 16339 2799 16388
intro 16389
gen 16390
mp 122 2799 16391
intro 16392
dne 16393
mp 16063 2799 16394
intro 16395
mp 215 16335 16396
intro 16397
dne 16398
mp 16063 2799 16399
intro 16400
gen 16401
mp 9065 2799 16402
intro 16403
dne 16404
mp 12638 2799 16405
intro 16406
gen 16407
mp 333 2799 16408
intro 16409
dne 16410
intro 16411
intro 16412
gen 16413
gen 16414
gen 16415
mp 1539 16059 16416
intro 16417
mp 1514 2799 2799
intro 16419
intro 16420
mp 1516 2799 16421
intro 16422
dne 16423
mp 1513 16424 5629
intro 16425
dne 16426
mp 258 2799 16427
mp 1516 2799 14936
intro 16429
dne 16430
mp 510 2799 16431
imp 880 510
imp 759 16433
all 16434
imp 16435 89
imp 12688 16436
imp 16437 89
imp 16438 89
imp 9025 16439
mp 16438 2799 2799
intro 16441
intro 16442
mp 16440 2799 16443
intro 16444
dne 16445
mp 16435 2799 2799
intro 16447
intro 16448
mp 16437 16446 16449
intro 16450
dne 16451
spec 16434 1 16452
mp 880 16453 2799
mp 510 16454 2799
intro 16455
intro 16456
gen 16457
mp 1520 16432 16458
intro 16459
mp 1523 16428 16460
intro 16461
intro 16462
gen 16463
gen 16464
gen 16465
mp 1530 16418 16466
intro 16467
imp 1485 89
all 16469
imp 16470 89
imp 13995 89
all 16472
imp 16473 89
spec 16472 1 2799
imp 1659 13995
imp 1700 14022
all 16477
imp 14115 14048
all 16479
all 16480
spec 1489 127 2799
spec 16481 17 16482
spec 16478 5 16483
spec 16476 1 16484
mp 1461 16485 2799
mp 1485 16475 16486
intro 16487
mp 16474 2799 16488
intro 16489
gen 16490
mp 1463 2799 16491
intro 16492
dne 16493
mp 16471 2799 16494
intro 16495
gen 16496
mp 1466 14675 16497
intro 16498
dne 16499
mp 1506 2799 16500
intro 16501
= 5 5
imp 206 16503
+ 59 17
= 16505 17
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 201 16510
imp 16511 89
imp 302 16512
imp 16513 89
imp 16504 16514
imp 16515 89
spec 1504 5 2799
intro 5738
mp 16504 2799 16518
mp 16513 16519 14738
intro 16520
mp 16516 16517 16521
intro 16522
mp 1506 2799 16523
intro 16524
mp 207 16502 16525
intro 16526
dne 16527
gen 16528
gen 16529
mp 1508 16468 16530
intro 16531
mp 1473 2799 14771
mp 806 2799 14765
spec 1476 5 2799
mp 1460 2799 14130
intro 16536
dne 16537
mp 1458 16535 16538
intro 16539
mp 1478 16534 16540
intro 16541
intro 16542
mp 1482 16533 16543
intro 16544
intro 16545
gen 16546
gen 16547
gen 16548
gen 16549
mp 1490 16532 16550
intro 16551
spec 729 1 2799
mp 302 16553 2799
imp 13904 89
all 16555
imp 16556 89
imp 13917 89
all 16558
imp 16559 89
subst 515 5 208 2799 5738
+ 14475 5
= 16562 142
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 2797 16567
imp 16568 89
imp 16569 89
all 16570
spec 707 1 2799
spec 706 17 16572
+ 3250 1
= 16574 755
imp 16575 89
imp 13546 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
= 7 940
imp 16585 89
all 16586
imp 16587 89
+ 945 1
= 16589 591
imp 16590 89
imp 16588 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
spec 16597 1 2799
imp 963 16564
imp 16601 89
spec 16579 5 2799
mp 963 2799 2799
mp 16563 16604 2799
intro 16605
mp 16602 16603 16606
intro 16607
mp 16581 16600 16608
intro 16609
mp 16599 2799 16610
intro 16611
gen 16612
mp 16565 2799 16613
intro 16614
dne 16615
intro 16616
mp 16566 2799 2799
intro 16618
intro 16619
mp 16568 2799 16620
intro 16621
dne 16622
mp 16566 16617 16623
intro 16624
mp 2797 2799 2799
intro 16626
intro 16627
mp 16568 2799 16628
intro 16629
dne 16630
mp 2797 16625 16631
intro 16632
mp 16569 16633 2799
mp 16584 2799 16634
intro 16635
gen 16636
mp 16571 16573 16637
intro 16638
dne 16639
subst 16560 208 5 16561 16640
mp 16557 2799 16641
intro 16642
gen 16643
mp 211 16554 16644
intro 16645
dne 16646
intro 16647
gen 16648
gen 16649
mp 1470 16552 16650
intro 16651
mp 102 2799 13195
spec 92 1 2799
mp 92 2799 16654
gen 6062
mp 1449 16655 16656
intro 16657
mp 1452 16653 16658
intro 16659
gen 16660
mp 1456 16652 16661
intro 16662
spec 229 1 2799
spec 228 0 16664
mp 1444 16665 2799
mp 112 16666 2834
intro 16667
gen 16668
mp 1446 16663 16669
intro 16670
intro 12908
intro 16672
gen 16673
intro 16674
gen 16675
gen 16676
mp 1441 16671 16677
intro 16678
imp 7395 291
imp 14884 16680
spec 342 1 2799
spec 341 127 16682
spec 16681 17 16683
mp 880 16684 2799
mp 1617 16685 2799
mp 510 9043 16686
mp 258 16687 2799
intro 16688
intro 16689
gen 16690
intro 16691
intro 16692
gen 16693
gen 16694
gen 16695
mp 1436 16679 16696
intro 16697
= 11012 1389
imp 16699 89
all 16700
imp 16701 89
+ 1394 434
= 17 16703
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 16702 16708
imp 16709 89
imp 16710 89
imp 1386 16711
imp 16712 89
imp 16713 89
imp 571 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 2217 2203
imp 16723 89
imp 16724 89
imp 571 16725
imp 16726 89
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 2314 119
imp 16733 16734
= 435 6415
imp 16736 89
all 16737
imp 16738 89
+ 6420 142
= 17 16740
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
imp 16739 16745
imp 16746 89
imp 16747 89
imp 6412 16748
imp 16749 89
imp 16750 89
imp 571 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 6440 119
imp 16759 16760
all 16761
imp 10887 119
imp 6463 16763
all 16764
all 16765
spec 1377 127 2799
spec 16766 183 16767
spec 16762 1 16768
spec 16735 6 16769
mp 1414 16770 2799
imp 2217 6602
imp 16772 89
imp 16773 89
imp 571 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
all 16780
imp 16781 89
imp 5382 16782
imp 6703 16783
imp 1169 2944
all 16785
all 16786
imp 16787 1218
imp 16788 89
imp 16789 89
imp 571 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 1245 16798
imp 3071 16799
all 16800
spec 1233 127 2799
spec 16801 17 16802
spec 16784 5 16803
mp 1372 16804 2799
mp 1332 16805 2799
mp 16722 16771 16806
intro 16807
mp 1416 2799 16808
spec 16735 5 16769
mp 1414 16810 2799
imp 6385 2314
imp 6703 16812
imp 16787 1189
imp 16814 89
imp 16815 89
imp 571 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 1247 16824
imp 3071 16825
all 16826
spec 1204 127 2799
spec 16827 17 16828
spec 16813 5 16829
mp 1372 16830 2799
mp 1334 16831 2799
mp 6372 16811 16832
intro 16833
mp 1417 16809 16834
intro 16835
intro 16836
intro 16837
gen 16838
gen 16839
gen 16840
gen 16841
mp 1426 16698 16842
intro 16843
imp 1414 119
imp 6372 16845
all 16846
all 16847
imp 1376 16848
all 16849
imp 6209 5780
imp 16851 89
imp 16852 89
imp 571 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 6231 119
imp 16861 16862
all 16863
all 16864
ind 1376
imp 6258 206
spec 1281 17 2799
spec 16867 1 16868
mp 6231 16869 2799
subst 261 1 0 16870 5653
spec 16867 5 16868
mp 16861 16872 2799
subst 1702 0 1 16871 16873
intro 16874
intro 16875
gen 16876
gen 16877
mp 16865 16866 16878
imp 5382 11245
imp 6385 1702
imp 16881 89
imp 16880 16882
imp 16883 89
imp 16884 89
imp 6703 16885
imp 16886 89
imp 16887 89
all 16888
imp 4370 209
imp 6442 119
imp 16891 89
imp 16890 16892
imp 16893 89
imp 16894 89
imp 11812 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 2314 16900
imp 6479 209
imp 6481 119
imp 16903 89
imp 16902 16904
imp 16905 89
imp 16906 89
imp 10887 16907
imp 16908 89
imp 16909 89
all 16910
imp 16911 89
imp 16824 16912
all 16913
spec 1347 127 2799
spec 16914 17 16915
spec 16901 5 16916
mp 6372 16917 2799
imp 12182 89
imp 16919 89
imp 11812 16920
imp 16921 89
imp 16922 89
all 16923
imp 4373 209
imp 11434 119
imp 16926 89
imp 16925 16927
imp 16928 89
imp 16929 89
imp 11433 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 6440 16935
imp 8432 1318
imp 16937 89
imp 16938 89
imp 571 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 5463 209
imp 8459 119
imp 16949 89
imp 16948 16950
imp 16951 89
imp 16952 89
imp 16947 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
imp 8735 16958
all 16959
spec 1347 142 2799
spec 16960 127 16961
spec 16936 5 16962
mp 16733 16963 2799
= 127 17
mp 12182 2799 12292
intro 16966
dne 16967
mp 6442 16968 2799
subst 1472 17 1 16969 5087
= 3790 2949
imp 16971 89
all 16972
imp 16973 89
+ 2954 755
= 17 16975
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
imp 16974 16980
imp 16981 89
imp 16982 89
imp 11422 16983
imp 16984 89
imp 16985 89
imp 571 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 11433 1702
imp 16994 16995
imp 12537 119
imp 12222 16997
all 16998
spec 16999 5 2799
spec 16996 1 17000
mp 6405 17001 2799
mp 11812 17002 2799
subst 1702 1 17 16970 17003
imp 4370 11939
imp 6442 1701
imp 17006 89
imp 17005 17007
mp 17006 2799 2799
intro 17009
intro 17010
mp 17008 2799 17011
intro 17012
dne 17013
mp 6442 17014 2799
subst 3607 5 17 17004 17015
mp 16965 2799 17016
intro 17017
mp 12182 2799 12387
intro 17019
dne 17020
mp 4370 17021 2799
subst 1472 17 208 17022 5087
= 183 208
subst 17024 5 1 17003 6863
subst 6899 208 17 17023 17025
mp 17005 2799 2799
intro 17027
intro 17028
mp 17008 2799 17029
intro 17030
dne 17031
mp 4370 17032 2799
subst 3607 6 17 17026 17033
mp 16965 2799 17034
intro 17035
mp 6442 17018 17036
intro 17037
dne 17038
intro 17039
mp 16919 2799 2799
intro 17041
intro 17042
mp 16921 2799 17043
intro 17044
dne 17045
mp 16919 17040 17046
intro 17047
mp 11812 2799 2799
intro 17049
intro 17050
mp 16921 2799 17051
intro 17052
dne 17053
mp 11812 17048 17054
intro 17055
mp 16922 17056 2799
mp 16965 2799 17057
intro 17058
gen 17059
mp 16924 16964 17060
intro 17061
dne 17062
intro 17063
mp 16884 2799 2799
intro 17065
intro 17066
mp 16886 2799 17067
intro 17068
dne 17069
mp 16884 17064 17070
intro 17071
mp 6703 2799 2799
intro 17073
intro 17074
mp 16886 2799 17075
intro 17076
dne 17077
mp 6703 17072 17078
intro 17079
mp 16887 17080 2799
mp 37 2799 17081
intro 17082
gen 17083
mp 16889 16918 17084
intro 17085
dne 17086
intro 17087
intro 17088
gen 17089
gen 17090
intro 17091
gen 17092
mp 16850 16879 17093
gen 17094
mp 1378 16844 17095
intro 17096
imp 16889 89
imp 4370 9355
imp 6442 4878
imp 17100 89
imp 17099 17101
imp 17102 89
imp 17103 89
imp 11812 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
* 940 17
s 17110
= 7 17111
imp 17112 89
all 17113
imp 17114 89
* 1 17111
+ 17116 5
= 127 17117
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
imp 17115 17122
imp 17123 89
imp 17124 89
all 17125
= 755 583
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
imp 581 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
all 17136
spec 727 5 2799
spec 17137 1 17138
spec 725 127 17139
imp 4373 13213
imp 11434 3607
imp 17142 89
imp 17141 17143
imp 17144 89
imp 17145 89
imp 11433 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
spec 17149 1 2799
= 142 564
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 562 17157
imp 17158 89
= 591 583
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
imp 581 17164
imp 17165 89
= 591 609
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 607 17171
imp 17172 89
imp 2126 17173
= 591 623
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 622 17179
imp 17180 89
imp 2128 17181
imp 17182 89
imp 17174 17183
imp 17184 89
imp 17166 17185
imp 2075 17186
all 17187
all 17188
= 184 2095
imp 17190 89
all 17191
imp 17192 89
+ 2100 17
= 142 17194
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
imp 17193 17199
imp 17200 89
imp 17201 89
imp 17189 17202
imp 17203 89
imp 17204 89
imp 17159 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
spec 11810 17 2799
s 5679
= 298 17212
imp 17213 89
all 17214
imp 17215 89
* 1 17212
+ 17217 0
= 127 17218
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
imp 17216 17223
imp 17224 89
* 601 142
s 17226
= 600 17227
imp 17228 89
all 17229
imp 17230 89
* 1 17227
+ 17232 6
= 755 17233
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 17231 17238
imp 17239 89
imp 1292 17240
= 7 17227
imp 17242 89
all 17243
imp 17244 89
+ 17232 5
= 755 17246
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 17245 17251
imp 17252 89
imp 1294 17253
imp 17254 89
imp 17241 17255
imp 17256 89
imp 1123 17257
imp 1286 17258
all 17259
all 17260
imp 17261 17125
imp 17262 89
imp 17263 89
imp 17225 17264
imp 17265 89
spec 17208 5 2799
mp 17225 2799 2799
= 480 2179
imp 17269 89
all 17270
imp 17271 89
= 7 771
imp 17273 89
all 17274
imp 17275 89
* 1 771
+ 17277 5
= 591 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 17276 17283
imp 17284 89
* 399 755
s 17286
= 600 17287
imp 17288 89
all 17289
imp 17290 89
* 1 17287
+ 17292 6
= 591 17293
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
imp 17291 17298
imp 17299 89
imp 4484 17300
= 7 17287
imp 17302 89
all 17303
imp 17304 89
+ 17292 5
= 591 17306
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
imp 17305 17311
imp 17312 89
imp 12275 17313
imp 17314 89
imp 17301 17315
imp 17316 89
imp 17285 17317
imp 17272 17318
* 601 591
s 17320
= 600 17321
imp 17322 89
all 17323
imp 17324 89
* 1 17321
+ 17326 6
= 901 17327
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
imp 17325 17332
imp 17333 89
imp 2937 17334
= 7 17321
imp 17336 89
all 17337
imp 17338 89
+ 17326 5
= 901 17340
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
imp 17339 17345
imp 17346 89
imp 2939 17347
imp 17348 89
imp 17335 17349
imp 17350 89
imp 910 17351
imp 6409 17352
all 17353
spec 17354 5 2799
spec 17319 1 17355
= 15821 1379
imp 17357 89
all 17358
imp 17359 89
= 15876 5
imp 17361 89
all 17362
imp 17363 89
imp 17364 2826
imp 14242 17365
= 435 17
imp 17367 89
all 17368
imp 17369 89
imp 123 14404
imp 17370 17371
all 17372
spec 140 6 2799
spec 17373 591 17374
spec 17366 1165 17375
mp 1286 17376 2799
spec 117 591 2799
mp 17360 17377 17378
mp 1383 17356 17379
mp 1123 17380 2799
intro 17381
intro 17382
gen 17383
gen 17384
mp 17261 2799 17385
mp 17124 17386 2799
intro 17387
mp 17263 17268 17388
intro 17389
mp 17266 17267 17390
intro 17391
mp 17210 17211 17392
intro 17393
mp 11812 2799 17394
* 1387 17
s 17396
= 600 17397
imp 17398 89
all 17399
imp 17400 89
* 1 17397
+ 17402 6
= 127 17403
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 17401 17408
imp 17409 89
= 435 17397
imp 17411 89
all 17412
imp 17413 89
+ 17402 142
= 127 17415
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
imp 17414 17420
imp 17421 89
* 2187 127
s 17423
= 3790 17424
imp 17425 89
all 17426
imp 17427 89
* 1 17424
+ 17429 755
= 142 17430
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
imp 17428 17435
imp 17436 89
= 7 17424
imp 17438 89
all 17439
imp 17440 89
+ 17429 5
= 142 17442
imp 17443 89
all 17444
imp 17445 89
imp 17446 89
imp 17441 17447
imp 17448 89
imp 17449 3607
imp 17437 17450
* 6413 142
s 17452
= 184 17453
imp 17454 89
all 17455
imp 17456 89
* 1 17453
+ 17458 17
= 755 17459
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
imp 17457 17464
imp 17465 89
= 7 17453
imp 17467 89
all 17468
imp 17469 89
+ 17458 5
= 755 17471
imp 17472 89
all 17473
imp 17474 89
imp 17475 89
imp 17470 17476
imp 17477 89
imp 17478 119
imp 17466 17479
all 17480
= 184 771
imp 17482 89
all 17483
imp 17484 89
+ 17277 17
= 591 17486
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 17485 17491
imp 17492 89
imp 17285 119
imp 17493 17494
all 17495
all 17496
= 901 845
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 843 17502
imp 17503 89
= 901 994
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
imp 993 17509
imp 17510 89
imp 17511 119
imp 17504 17512
all 17513
all 17514
all 17515
spec 1007 17 2799
spec 17516 5 17517
spec 17497 434 17518
spec 17481 127 17519
spec 17451 208 17520
mp 17422 17521 2799
imp 4370 17410
= 7 17397
imp 17524 89
all 17525
imp 17526 89
+ 17402 5
= 127 17528
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 17527 17533
imp 17534 89
imp 6442 17535
imp 17536 89
imp 17523 17537
= 3790 940
imp 17539 89
all 17540
imp 17541 89
= 3508 1165
imp 17543 89
all 17544
imp 17545 89
* 1165 127
s 17547
= 7 17548
imp 17549 89
all 17550
imp 17551 89
* 1 17548
+ 17553 5
= 142 17554
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
imp 17552 17559
imp 17560 89
= 600 17424
imp 17562 89
all 17563
imp 17564 89
+ 17429 6
= 142 17566
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
imp 17565 17571
imp 17572 89
imp 4373 17573
imp 11434 17449
imp 17575 89
imp 17574 17576
imp 17577 89
imp 17561 17578
imp 17546 17579
imp 1383 17258
all 17581
spec 17582 142 2799
spec 17580 1 17583
spec 107 434 2799
mp 17542 17584 17585
mp 17124 17586 2799
mp 17523 2799 2799
intro 17588
intro 17589
mp 17538 17587 17590
intro 17591
dne 17592
mp 4370 17593 2799
mp 17410 17522 17594
intro 17595
mp 17099 2799 17596
spec 17451 1 17520
mp 17422 17598 2799
mp 17536 2799 2799
intro 17600
intro 17601
mp 17538 17587 17602
intro 17603
dne 17604
mp 6442 17605 2799
mp 17535 17599 17606
intro 17607
mp 17100 17597 17608
intro 17609
mp 17103 17395 17610
intro 17611
mp 17106 17152 17612
intro 17613
mp 17151 2799 17614
intro 17615
gen 17616
mp 17126 17140 17617
intro 17618
dne 17619
intro 17620
mp 1188 2799 2799
intro 17622
intro 17623
mp 1190 2799 17624
intro 17625
dne 17626
mp 1188 17621 17627
intro 17628
mp 1172 2799 2799
intro 17630
intro 17631
mp 1190 2799 17632
intro 17633
dne 17634
mp 1172 17629 17635
intro 17636
mp 1191 2799 2799
intro 17638
intro 17639
mp 1193 2799 17640
intro 17641
dne 17642
mp 1191 17637 17643
intro 17644
mp 571 2799 2799
intro 17646
intro 17647
mp 1193 2799 17648
intro 17649
dne 17650
mp 571 17645 17651
intro 17652
mp 1194 17653 2799
mp 17109 2799 17654
intro 17655
gen 17656
mp 1196 2799 17657
intro 17658
dne 17659
mp 17098 2799 17660
intro 17661
gen 17662
mp 1199 2799 17663
intro 17664
dne 17665
intro 17666
gen 17667
gen 17668
gen 17669
mp 1348 17097 17670
intro 17671
= 435 17212
imp 17673 89
all 17674
imp 17675 89
+ 17217 142
= 127 17677
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 17676 17682
imp 17683 89
= 7 17212
imp 17685 89
all 17686
imp 17687 89
+ 17217 5
= 127 17689
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 17688 17694
imp 17695 89
imp 17696 4878
imp 17684 17697
s 5680
= 184 17699
imp 17700 89
all 17701
imp 17702 89
* 1 17699
+ 17704 17
= 142 17705
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
imp 17703 17710
imp 17711 89
= 7 17699
imp 17713 89
all 17714
imp 17715 89
+ 17704 5
= 142 17717
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
imp 17716 17722
imp 17723 89
imp 17724 119
imp 17712 17725
all 17726
= 591 845
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 843 17732
imp 17733 89
= 591 994
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
imp 993 17739
imp 17740 89
imp 17741 119
imp 17734 17742
all 17743
all 17744
all 17745
spec 1007 5 2799
spec 17746 1 17747
spec 1005 0 17748
spec 17727 17 17749
spec 17698 0 17750
mp 1267 17751 2799
mp 571 17752 2799
intro 17753
mp 1267 2799 2799
intro 17755
intro 17756
mp 1269 2799 17757
intro 17758
dne 17759
mp 1267 17754 17760
intro 17761
mp 1255 2799 2799
intro 17763
intro 17764
mp 1269 2799 17765
intro 17766
dne 17767
mp 1255 17762 17768
intro 17769
mp 1270 2799 2799
intro 17771
intro 17772
mp 1272 2799 17773
intro 17774
dne 17775
mp 1270 17770 17776
intro 17777
mp 1272 2799 17648
intro 17779
dne 17780
mp 571 17778 17781
intro 17782
mp 1273 17783 2799
mp 1471 2799 17784
intro 17785
gen 17786
mp 1275 2799 17787
intro 17788
dne 17789
mp 292 2799 17790
intro 17791
gen 17792
mp 1278 2799 17793
intro 17794
dne 17795
intro 17796
gen 17797
gen 17798
mp 1282 17672 17799
intro 17800
imp 1200 89
all 17802
imp 17803 89
imp 1237 17804
all 17805
imp 1279 89
all 17807
imp 17808 89
ind 1237
spec 17807 0 2799
spec 650 1 2799
mp 650 17811 17812
intro 17813
mp 17809 17810 17814
imp 1414 89
all 17816
imp 17817 89
spec 17816 1 2799
imp 1334 1414
imp 1329 17820
imp 1169 2133
all 17822
all 17823
imp 17824 1189
imp 17825 89
imp 17826 89
imp 571 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
imp 618 17835
imp 6304 17836
all 17837
spec 1204 17 2799
spec 17838 5 17839
spec 17821 1 17840
mp 1161 17841 2799
mp 1164 17842 2799
mp 1200 17819 17843
intro 17844
mp 17818 2799 17845
intro 17846
spec 17816 208 2799
= 400 1389
imp 17849 89
all 17850
imp 17851 89
+ 1394 394
= 17 17853
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
imp 17852 17858
imp 17859 89
imp 17860 89
imp 1386 17861
imp 17862 89
imp 17863 89
imp 571 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 1332 17872
imp 1329 17873
imp 17824 1218
imp 17875 89
imp 17876 89
imp 571 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 598 17885
imp 6304 17886
all 17887
spec 1233 17 2799
spec 17888 5 17889
spec 17874 1 17890
mp 1161 17891 2799
mp 1163 17892 2799
mp 1229 17848 17893
intro 17894
mp 17818 2799 17895
intro 17896
mp 1164 17847 17897
intro 17898
dne 17899
mp 17818 2799 17900
intro 17901
gen 17902
mp 1236 2799 17903
intro 17904
dne 17905
intro 17906
gen 17907
mp 17806 17815 17908
gen 17909
mp 1239 17801 17910
intro 17911
+ 1387 1
= 17913 2189
imp 17914 89
all 17915
imp 17916 89
+ 2194 940
= 17 17918
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
imp 17917 17923
imp 17924 89
imp 17925 89
imp 2217 17926
imp 17927 89
imp 17928 89
imp 571 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
= 7 768
imp 17938 89
all 17939
imp 17940 89
* 1 768
+ 17942 5
= 591 17943
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
imp 17941 17948
imp 17949 89
imp 17950 590
imp 2183 17951
all 17952
all 17953
imp 17954 89
imp 17925 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 910 590
imp 6409 17963
all 17964
all 17965
imp 17966 89
imp 6428 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
= 1099 1068
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
imp 1065 17980
imp 17981 89
imp 17982 590
imp 1059 17983
all 17984
all 17985
imp 17986 89
imp 1055 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
all 17995
all 17996
spec 1091 5 2799
spec 17997 1 17998
spec 1089 394 17999
spec 17975 183 18000
+ 2187 1
= 18002 6415
imp 18003 89
all 18004
imp 18005 89
+ 6420 1165
= 17 18007
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
imp 18006 18012
imp 18013 89
imp 18014 89
imp 6412 18015
imp 18016 89
imp 18017 89
imp 571 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
+ 6413 1
= 18027 11217
imp 18028 89
all 18029
imp 18030 89
+ 11222 1379
= 17 18032
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
imp 18031 18037
imp 18038 89
imp 18039 89
imp 11214 18040
imp 18041 89
imp 18042 89
imp 571 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
imp 4373 17925
= 3790 2189
imp 18053 89
all 18054
imp 18055 89
+ 2194 755
= 17 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18056 18062
imp 18063 89
imp 11434 18064
imp 18065 89
imp 18052 18066
imp 18067 89
= 127 564
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 562 18073
imp 18074 89
= 755 609
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
imp 607 18080
imp 18081 89
imp 2937 18082
= 755 623
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
imp 622 18088
imp 18089 89
imp 2939 18090
imp 18091 89
imp 18083 18092
imp 18093 89
imp 17133 18094
imp 6409 18095
all 18096
all 18097
= 127 18007
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 18006 18103
imp 18104 89
imp 18105 89
imp 18098 18106
imp 18107 89
imp 18108 89
imp 18075 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
spec 18049 5 2799
spec 18112 1 2799
= 298 17699
imp 18117 89
all 18118
imp 18119 89
+ 17704 0
= 142 18121
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
imp 18120 18126
imp 18127 89
= 298 1165
imp 18129 89
all 18130
imp 18131 89
= 298 1379
imp 18133 89
all 18134
imp 18135 89
* 51 142
s 18137
= 7 18138
imp 18139 89
all 18140
imp 18141 89
* 1 18138
+ 18143 5
= 755 18144
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
imp 18142 18149
imp 18150 89
imp 18151 17696
imp 18136 18152
spec 17953 0 2799
spec 18153 0 18154
spec 655 755 2799
mp 18132 18155 18156
mp 18128 18157 2799
mp 571 2799 18158
= 5 901
imp 18160 89
* 601 755
s 18162
= 600 18163
imp 18164 89
all 18165
imp 18166 89
* 1 18163
+ 18168 6
= 591 18169
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 18167 18174
imp 18175 89
= 10984 2179
imp 18177 89
all 18178
imp 18179 89
= 400 3791
imp 18181 89
all 18182
imp 18183 89
* 399 591
s 18185
= 7 18186
imp 18187 89
all 18188
imp 18189 89
* 1 18186
+ 18191 5
= 901 18192
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 18190 18197
imp 18198 89
* 399 142
s 18200
= 7 18201
imp 18202 89
all 18203
imp 18204 89
* 1 18201
+ 18206 5
= 755 18207
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
imp 18205 18212
imp 18213 89
imp 18199 18214
imp 18184 18215
imp 1075 17950
imp 11211 18217
all 18218
spec 18219 6 2799
spec 18216 208 18220
= 400 6
imp 18222 89
all 18223
imp 18224 89
imp 2826 18225
spec 190 6 2799
spec 18226 901 18227
mp 2075 18228 2799
mp 18180 18221 18229
imp 2126 18176
= 7 18163
imp 18232 89
all 18233
imp 18234 89
+ 18168 5
= 591 18236
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
imp 18235 18241
imp 18242 89
imp 2128 18243
imp 18244 89
imp 18231 18245
* 394 591
s 18247
= 7 18248
imp 18249 89
all 18250
imp 18251 89
* 1 18248
+ 18253 5
= 901 18254
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
imp 18252 18259
imp 18260 89
imp 2935 1330
all 18262
= 600 18186
imp 18264 89
all 18265
imp 18266 89
+ 18191 6
= 901 18268
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
imp 18267 18273
imp 18274 89
imp 18263 18275
imp 18263 89
imp 18277 18199
imp 18278 89
imp 18276 18279
imp 18280 89
imp 18261 18281
imp 14267 18282
* 601 901
s 18284
= 600 18285
imp 18286 89
all 18287
imp 18288 89
* 1 18285
+ 18290 6
= 1066 18291
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 18289 18296
imp 18297 89
imp 3779 18298
= 7 18285
imp 18300 89
all 18301
imp 18302 89
+ 18290 5
= 1066 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18303 18309
imp 18310 89
imp 3781 18311
imp 18312 89
imp 18299 18313
imp 18314 89
imp 1075 18315
imp 2931 18316
all 18317
spec 18318 5 2799
spec 18283 1 18319
mp 2075 18320 2799
all 18219
imp 11332 1109
all 18323
all 18324
= 480 3791
imp 18326 89
all 18327
imp 18328 89
imp 1001 18261
imp 18329 18330
imp 18325 18331
s 3195
= 184 18333
imp 18334 89
all 18335
imp 18336 89
* 183 1099
s 18338
= 7 18339
imp 18340 89
all 18341
imp 18342 89
* 1 18339
+ 18344 5
= 1916 18345
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
imp 18343 18350
imp 18351 89
imp 18352 1075
imp 18337 18353
all 18354
all 18355
imp 17950 1075
imp 11211 18357
imp 18356 18358
all 18359
* 183 1916
s 18361
= 7 18362
imp 18363 89
all 18364
imp 18365 89
* 1 18362
+ 18367 5
= 2076 18368
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
imp 18366 18373
imp 18374 89
imp 18375 1108
imp 894 18376
all 18377
all 18378
imp 910 1108
imp 1116 18380
imp 18379 18381
all 18382
all 18383
* 183 2076
s 18385
= 7 18386
imp 18387 89
all 18388
imp 18389 89
* 1 18386
+ 18391 5
= 3195 18392
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
imp 18390 18397
imp 18398 89
= 1916 903
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
imp 900 18404
imp 18405 89
imp 18399 18406
imp 894 18407
all 18408
all 18409
= 1066 1020
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
imp 1018 18415
imp 18416 89
imp 18417 18352
imp 1116 18418
imp 18410 18419
all 18420
all 18421
all 18422
* 183 3195
s 18424
= 7 18425
imp 18426 89
all 18427
imp 18428 89
* 1 18425
+ 18430 5
= 3407 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
imp 18429 18436
imp 18437 89
imp 18438 910
imp 894 18439
all 18440
all 18441
imp 1123 18375
imp 1116 18443
imp 18442 18444
all 18445
all 18446
all 18447
all 18448
= 3614 1101
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
imp 1098 18454
imp 18455 89
imp 18456 910
imp 894 18457
all 18458
all 18459
= 3195 903
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
imp 900 18465
imp 18466 89
imp 1123 18467
imp 1116 18468
imp 18460 18469
all 18470
all 18471
all 18472
all 18473
all 18474
spec 1132 755 2799
spec 18475 142 18476
spec 18449 127 18477
spec 18423 17 18478
spec 18384 1379 18479
spec 18360 5 18480
spec 18332 1 18481
mp 18322 18482 2799
mp 2183 18483 2799
mp 590 18484 2799
mp 17950 18321 18485
mp 18231 2799 2799
intro 18487
intro 18488
mp 18246 18486 18489
intro 18490
dne 18491
mp 2126 18492 2799
mp 18176 18230 18493
intro 18494
mp 2127 2799 18495
spec 18216 1 18220
mp 18180 18497 18229
mp 18244 2799 2799
intro 18499
intro 18500
mp 18246 18486 18501
intro 18502
dne 18503
mp 2128 18504 2799
mp 18243 18498 18505
intro 18506
mp 2129 18496 18507
intro 18508
intro 18509
= 25 1066
imp 18511 89
all 18512
imp 18513 89
imp 1703 2826
imp 136 18515
spec 225 5 2799
spec 18516 901 18517
spec 5823 901 5824
mp 2183 18519 2799
mp 18514 18518 18520
mp 18161 18521 2799
mp 2075 18510 18522
mp 2132 2799 18523
intro 18524
imp 2935 1427
all 18526
* 599 142
s 18528
= 10984 18529
imp 18530 89
all 18531
imp 18532 89
* 1 18529
+ 18534 183
= 755 18535
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
imp 18533 18540
imp 18541 89
imp 18527 18542
imp 18527 89
= 184 18529
imp 18545 89
all 18546
imp 18547 89
+ 18534 17
= 755 18549
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
imp 18548 18554
imp 18555 89
imp 18544 18556
imp 18557 89
imp 18543 18558
imp 18559 89
subst 515 5 901 2799 5738
imp 2124 259
imp 2935 18562
all 18563
* 11336 142
s 18565
= 600 18566
imp 18567 89
all 18568
imp 18569 89
* 1 18566
+ 18571 6
= 755 18572
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
imp 18570 18577
imp 18578 89
imp 18564 18579
imp 18564 89
= 7 18566
imp 18582 89
all 18583
imp 18584 89
+ 18571 5
= 755 18586
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18585 18591
imp 18592 89
imp 18581 18593
imp 18594 89
imp 18580 18595
imp 18596 89
* 2179 127
s 18598
= 7 18599
imp 18600 89
all 18601
imp 18602 89
* 1 18599
+ 18604 5
= 142 18605
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
imp 18603 18610
imp 18611 89
= 3554 18599
imp 18613 89
all 18614
imp 18615 89
+ 18604 901
= 142 18617
imp 18618 89
all 18619
imp 18620 89
imp 18621 89
imp 18616 18622
imp 18623 89
+ 2179 1
* 3791 142
s 18626
= 18625 18627
imp 18628 89
all 18629
imp 18630 89
* 1 18627
+ 18632 1066
= 755 18633
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
imp 18631 18638
imp 18639 89
= 7 18627
imp 18641 89
all 18642
imp 18643 89
+ 18632 5
= 755 18645
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
imp 18644 18650
imp 18651 89
imp 18652 14575
imp 18640 18653
* 3886 755
s 18655
= 184 18656
imp 18657 89
all 18658
imp 18659 89
* 1 18656
+ 18661 17
= 591 18662
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
imp 18660 18667
imp 18668 89
= 7 18656
imp 18670 89
all 18671
imp 18672 89
+ 18661 5
= 591 18674
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 18673 18679
imp 18680 89
imp 18681 119
imp 18669 18682
all 18683
= 184 18248
imp 18685 89
all 18686
imp 18687 89
+ 18253 17
= 901 18689
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
imp 18688 18694
imp 18695 89
imp 18261 119
imp 18696 18697
all 18698
all 18699
= 1066 845
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
imp 843 18705
imp 18706 89
= 1066 994
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
imp 993 18712
imp 18713 89
imp 18714 119
imp 18707 18715
all 18716
all 18717
all 18718
spec 1007 127 2799
spec 18719 17 18720
spec 18700 901 18721
spec 18684 591 18722
spec 18654 1 18723
* 2179 755
s 18725
= 3554 18726
imp 18727 89
all 18728
imp 18729 89
* 1 18726
+ 18731 901
= 591 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 18730 18737
imp 18738 89
= 18625 2179
imp 18740 89
all 18741
imp 18742 89
+ 3791 1
= 18744 3791
imp 18745 89
all 18746
imp 18747 89
* 3791 591
s 18749
= 7 18750
imp 18751 89
all 18752
imp 18753 89
* 1 18750
+ 18755 5
= 901 18756
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
imp 18754 18761
imp 18762 89
imp 18763 18652
imp 18748 18764
spec 18219 901 2799
spec 18765 591 18766
spec 107 1379 2799
mp 18743 18767 18768
mp 18739 18769 2799
mp 18624 18724 18770
= 184 808
imp 18772 89
all 18773
imp 18774 89
* 1 808
+ 18776 17
= 755 18777
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
imp 18775 18782
imp 18783 89
subst 18784 5 901 2799 2799
mp 18612 18771 18785
subst 18597 591 1 18786 2799
subst 18560 901 5 18561 18787
mp 2132 2799 18788
intro 18789
mp 18161 18525 18790
intro 18791
dne 18792
intro 18793
intro 18794
gen 18795
gen 18796
mp 2217 2799 18797
mp 17925 18798 2799
intro 18799
mp 17928 18159 18800
intro 18801
mp 17931 18116 18802
intro 18803
mp 18114 18115 18804
intro 18805
intro 18806
mp 18052 2799 6054
mp 4373 2799 2799
intro 18809
dne 18810
intro 18811
mp 18065 18808 18812
intro 18813
mp 18068 18807 18814
intro 18815
mp 17954 2799 2799
intro 18817
intro 18818
mp 17956 2799 18819
intro 18820
dne 18821
mp 17954 18816 18822
intro 18823
mp 17925 2799 2799
intro 18825
intro 18826
mp 17956 2799 18827
intro 18828
dne 18829
mp 17925 18824 18830
intro 18831
mp 17957 18832 2799
mp 18051 2799 18833
intro 18834
gen 18835
mp 17959 2799 18836
intro 18837
dne 18838
mp 18026 2799 18839
intro 18840
gen 18841
mp 17962 18001 18842
intro 18843
dne 18844
intro 18845
mp 1055 2799 2799
intro 18847
intro 18848
mp 1151 2799 18849
intro 18850
dne 18851
mp 1055 18846 18852
intro 18853
mp 1149 2799 2799
intro 18855
intro 18856
mp 1151 2799 18857
intro 18858
dne 18859
mp 1149 18854 18860
intro 18861
mp 1152 2799 2799
intro 18863
intro 18864
mp 1154 2799 18865
intro 18866
dne 18867
mp 1152 18862 18868
intro 18869
mp 1154 2799 17648
intro 18871
dne 18872
mp 571 18870 18873
intro 18874
mp 1155 18875 2799
mp 17937 2799 18876
intro 18877
gen 18878
mp 1157 2799 18879
intro 18880
dne 18881
mp 16722 2799 18882
intro 18883
gen 18884
mp 1160 2799 18885
intro 18886
dne 18887
intro 18888
intro 18889
gen 18890
gen 18891
gen 18892
mp 1234 17912 18893
intro 18894
imp 18064 89
imp 2217 18896
imp 18897 89
imp 18898 89
imp 571 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
all 18905
imp 18906 89
imp 18064 17955
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
all 18913
spec 17975 17 18000
= 3508 6415
imp 18916 89
all 18917
imp 18918 89
+ 6420 591
= 17 18920
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
imp 18919 18925
imp 18926 89
imp 18927 89
imp 6412 18928
imp 18929 89
imp 18930 89
imp 571 18931
imp 18932 89
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
all 18937
imp 18938 89
= 3554 11217
imp 18940 89
all 18941
imp 18942 89
+ 11222 901
= 17 18944
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 18943 18949
imp 18950 89
imp 18951 89
imp 11214 18952
imp 18953 89
imp 18954 89
imp 571 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
= 127 18920
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
imp 18919 18968
imp 18969 89
imp 18970 89
imp 18098 18971
imp 18972 89
imp 18973 89
imp 18075 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
spec 18961 5 2799
spec 18977 1 2799
mp 18064 18798 2799
intro 18982
mp 18898 18159 18983
intro 18984
mp 18901 18981 18985
intro 18986
mp 18979 18980 18987
intro 18988
intro 18989
mp 18052 2799 18812
mp 18065 18991 6054
intro 18992
mp 18068 18990 18993
intro 18994
mp 18908 2799 18819
intro 18996
dne 18997
mp 17954 18995 18998
intro 18999
mp 18064 2799 2799
intro 19001
intro 19002
mp 18908 2799 19003
intro 19004
dne 19005
mp 18064 19000 19006
intro 19007
mp 18909 19008 2799
mp 18963 2799 19009
intro 19010
gen 19011
mp 18911 2799 19012
intro 19013
dne 19014
mp 18939 2799 19015
intro 19016
gen 19017
mp 18914 18915 19018
intro 19019
dne 19020
intro 19021
mp 1055 19022 18852
intro 19023
mp 1149 19024 18860
intro 19025
mp 1152 19026 18868
intro 19027
mp 571 19028 18873
intro 19029
mp 1155 19030 2799
mp 18907 2799 19031
intro 19032
gen 19033
mp 1157 2799 19034
intro 19035
dne 19036
mp 6372 2799 19037
intro 19038
gen 19039
mp 1160 2799 19040
intro 19041
dne 19042
intro 19043
intro 19044
gen 19045
gen 19046
gen 19047
mp 1205 18895 19048
intro 19049
* 394 901
s 19051
= 7 19052
imp 19053 89
all 19054
imp 19055 89
* 1 19052
+ 19057 5
= 1066 19058
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
imp 19056 19063
imp 19064 89
imp 19065 89
all 19066
imp 1108 89
all 19068
imp 19069 89
= 1916 583
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
imp 581 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
all 19080
spec 727 591 2799
spec 19081 755 19082
spec 19070 5 19083
= 184 19052
imp 19085 89
all 19086
imp 19087 89
+ 19057 17
= 1066 19089
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
imp 19088 19094
imp 19095 89
* 434 1066
s 19097
= 7 19098
imp 19099 89
all 19100
imp 19101 89
* 1 19098
+ 19103 5
= 1099 19104
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
imp 19102 19109
imp 19110 89
* 434 591
s 19112
= 184 19113
imp 19114 89
all 19115
imp 19116 89
* 1 19113
+ 19118 17
= 901 19119
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
imp 19117 19124
imp 19125 89
= 7 19113
imp 19127 89
all 19128
imp 19129 89
+ 19118 5
= 901 19131
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
imp 19130 19136
imp 19137 89
imp 19138 119
imp 19126 19139
s 7573
= 184 19141
imp 19142 89
all 19143
imp 19144 89
* 1 19141
+ 19146 17
= 1066 19147
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
imp 19145 19152
imp 19153 89
= 7 19141
imp 19155 89
all 19156
imp 19157 89
+ 19146 5
= 1066 19159
imp 19160 89
all 19161
imp 19162 89
imp 19163 89
imp 19158 19164
imp 19165 89
imp 19166 119
imp 19154 19167
all 19168
* 394 1066
s 19170
= 184 19171
imp 19172 89
all 19173
imp 19174 89
* 1 19171
+ 19176 17
= 1099 19177
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
imp 19175 19182
imp 19183 89
= 7 19171
imp 19185 89
all 19186
imp 19187 89
+ 19176 5
= 1099 19189
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
imp 19188 19194
imp 19195 89
imp 19196 119
imp 19184 19197
all 19198
all 19199
= 1916 845
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
imp 843 19205
imp 19206 89
= 1916 994
imp 19208 89
all 19209
imp 19210 89
imp 19211 89
imp 993 19212
imp 19213 89
imp 19214 119
imp 19207 19215
all 19216
all 19217
all 19218
spec 1007 755 2799
spec 19219 142 19220
spec 19200 17 19221
spec 19169 1 19222
spec 19140 5 19223
= 480 142
imp 19225 89
all 19226
imp 19227 89
= 435 755
imp 19229 89
all 19230
imp 19231 89
imp 19111 19138
imp 19232 19233
imp 1059 18353
all 19235
spec 19236 17 2799
spec 19234 1 19237
mp 19228 19238 2799
mp 19065 19239 2799
mp 17285 19224 19240
mp 17493 19241 2799
subst 19111 1 5 19242 2799
mp 19096 2799 19243
intro 19244
gen 19245
mp 19067 19084 19246
intro 19247
dne 19248
intro 19249
intro 19250
intro 19251
gen 19252
gen 19253
gen 19254
gen 19255
gen 19256
gen 19257
gen 19258
mp 1133 19050 19259
intro 19260
imp 754 258
imp 302 19262
all 19263
+ 755 17
+ 19265 1
= 19266 5
imp 19267 89
all 19268
imp 19269 89
imp 19270 89
imp 19264 19271
imp 19272 89
imp 19273 89
imp 302 19274
imp 19275 89
imp 19276 89
all 19277
+ 7906 1
= 19279 5
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 679 19284
imp 19285 89
imp 19286 89
imp 302 19287
imp 19288 89
imp 19289 89
all 19290
imp 19291 89
spec 689 128 2799
spec 19292 5 19293
imp 1108 590
imp 1286 19295
all 19296
all 19297
imp 19298 89
imp 1360 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 1075 1027
imp 1059 19308
all 19309
all 19310
imp 19311 89
all 19312
= 8 755
imp 19314 89
all 19315
imp 19316 89
imp 19317 258
imp 302 19318
all 19319
imp 1108 1027
imp 1286 19321
all 19322
all 19323
imp 19324 89
all 19325
imp 19326 89
imp 11005 19327
imp 19320 19328
imp 302 19329
= 15821 5
imp 19331 89
all 19332
imp 19333 89
imp 18352 1027
imp 894 19335
all 19336
all 19337
imp 19338 89
all 19339
imp 19340 89
imp 19334 19341
imp 679 19342
imp 302 19343
all 19344
= 2076 903
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
imp 900 19350
imp 19351 89
imp 19352 1027
imp 894 19353
all 19354
all 19355
imp 19356 89
all 19357
imp 19358 89
imp 17364 19359
imp 679 19360
imp 302 19361
all 19362
all 19363
spec 1040 142 2799
spec 19364 127 19365
spec 19345 17 19366
spec 19330 1 19367
mp 302 19368 2799
mp 19264 19369 2799
= 8525 19265
imp 19371 89
all 19372
imp 19373 89
= 8537 7906
imp 19375 89
all 19376
imp 19377 89
imp 19283 11005
imp 19378 19379
= 15821 17
imp 19381 89
all 19382
imp 19383 89
imp 123 19334
imp 19384 19385
all 19386
spec 140 142 2799
spec 19387 8596 19388
spec 19380 1 19389
= 8596 8596
spec 19372 5 2799
refl 8596
law 19393
mp 19391 19392 19394
intro 19395
mp 19374 19390 19396
mp 19270 19397 2799
mp 16172 19370 19398
imp 18352 590
imp 2075 19400
all 19401
all 19402
imp 19403 89
imp 6941 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
* 940 127
s 19413
= 435 19414
imp 19415 89
all 19416
imp 19417 89
* 1 19414
+ 19419 142
= 5 19420
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
imp 19418 19425
imp 19426 89
= 142 17943
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 17941 19432
imp 19433 89
= 127 17943
imp 19435 89
all 19436
imp 19437 89
imp 19438 89
imp 17941 19439
imp 19440 89
imp 19434 19441
imp 1286 19442
all 19443
all 19444
imp 19445 89
imp 19427 19446
imp 19447 89
imp 19448 89
all 19449
imp 19317 510
imp 302 19451
all 19452
imp 14451 880
imp 302 19454
all 19455
* 1165 142
s 19457
= 184 19458
imp 19459 89
all 19460
imp 19461 89
* 1 19458
+ 19463 17
= 5 19464
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
imp 19462 19469
imp 19470 89
= 755 903
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
imp 900 19476
imp 19477 89
imp 19478 917
imp 2075 19479
all 19480
all 19481
imp 19482 89
imp 19471 19483
imp 19484 89
imp 19485 89
all 19486
imp 19487 89
imp 676 19488
imp 19456 19489
imp 876 19490
imp 676 759
imp 302 19492
all 19493
= 5 17486
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
imp 17485 19499
imp 19500 89
= 591 1068
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
imp 1065 19506
imp 19507 89
= 127 1068
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
imp 1065 19513
imp 19514 89
imp 19508 19515
imp 894 19516
all 19517
all 19518
imp 19519 89
imp 19501 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
imp 754 19525
imp 19494 19526
imp 750 19527
all 19528
spec 933 1 2799
spec 932 5 19530
spec 19529 127 19531
spec 19491 17 19532
mp 443 19533 2799
mp 19453 19534 2799
= 19279 17
imp 19536 89
all 19537
imp 19538 89
= 128 7906
imp 19540 89
all 19541
imp 19542 89
= 143 7909
imp 19544 89
all 19545
imp 19546 89
+ 7909 1
= 19548 5
imp 19549 89
all 19550
imp 19551 89
imp 19552 1012
imp 19547 19553
imp 123 16172
imp 16101 19555
all 19556
spec 140 17 2799
spec 19557 19265 19558
spec 19554 5 19559
+ 17 755
= 19561 19265
spec 19541 755 2799
spec 6876 755 6877
mp 19562 19563 19564
intro 19565
mp 19543 19560 19566
mp 19539 19567 2799
mp 132 19535 19568
imp 18375 590
imp 2849 19570
all 19571
all 19572
imp 19573 89
imp 6977 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
spec 19580 1 2799
imp 1108 19441
imp 1286 19584
all 19585
all 19586
imp 19587 89
imp 19427 19588
imp 19589 89
spec 19407 17 2799
mp 19427 2799 2799
= 755 18254
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 18252 19597
imp 19598 89
= 142 18254
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
imp 18252 19604
imp 19605 89
imp 19599 19606
imp 14242 19607
= 755 1068
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
imp 1065 19613
imp 19614 89
imp 19508 19615
imp 2849 19616
all 19617
spec 19618 5 2799
spec 19608 1 19619
mp 1286 19620 2799
* 394 1099
s 19622
= 7 19623
imp 19624 89
all 19625
imp 19626 89
* 1 19623
+ 19628 5
= 1916 19629
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
imp 19627 19634
imp 19635 89
imp 19636 19599
imp 14242 19637
imp 18375 19508
imp 2849 19639
all 19640
spec 19641 5 2799
spec 19638 1 19642
mp 1286 19643 2799
mp 1108 19644 2799
mp 19434 19621 19645
intro 19646
intro 19647
gen 19648
gen 19649
mp 19587 19592 19650
intro 19651
mp 19590 19591 19652
intro 19653
mp 19409 19583 19654
intro 19655
intro 19656
mp 19445 2799 2799
intro 19658
intro 19659
mp 19447 2799 19660
intro 19661
dne 19662
mp 19445 19657 19663
intro 19664
intro 19592
intro 19666
mp 19447 2799 19667
intro 19668
dne 19669
mp 19427 19665 19670
intro 19671
mp 19448 19672 2799
mp 19582 2799 19673
intro 19674
gen 19675
mp 19450 19569 19676
intro 19677
dne 19678
mp 19412 2799 19679
intro 19680
gen 19681
mp 19313 19399 19682
intro 19683
dne 19684
intro 19685
mp 19270 2799 2799
intro 19687
intro 19688
mp 19272 2799 19689
intro 19690
dne 19691
mp 19270 19686 19692
intro 19693
mp 19264 2799 2799
intro 19695
intro 19696
mp 19272 2799 19697
intro 19698
dne 19699
mp 19264 19694 19700
intro 19701
mp 19273 2799 2799
intro 19703
intro 19704
mp 19275 2799 19705
intro 19706
dne 19707
mp 19273 19702 19708
intro 19709
mp 302 2799 2799
intro 19711
intro 19712
mp 19275 2799 19713
intro 19714
dne 19715
mp 302 19710 19716
intro 19717
mp 19276 19718 2799
mp 19307 2799 19719
intro 19720
gen 19721
mp 19278 19294 19722
intro 19723
dne 19724
gen 19725
gen 19726
gen 19727
gen 19728
mp 1092 19261 19729
intro 19730
imp 1075 19441
imp 1745 19732
all 19733
all 19734
imp 19735 89
all 19736
imp 19737 89
imp 676 19738
all 19739
spec 19739 5 2799
mp 13427 19741 13453
intro 19742
= 184 434
imp 19744 89
all 19745
imp 19746 89
imp 19747 19732
all 19748
all 19749
imp 19750 89
all 19751
imp 19752 89
imp 806 19753
imp 19739 19754
all 19755
= 2 17
imp 19757 89
all 19758
imp 19759 89
imp 575 1028
all 19761
all 19762
imp 19763 89
all 19764
imp 19765 89
imp 19760 19766
ind 19739
= 0 583
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
imp 581 19773
imp 19774 89
imp 17950 19775
imp 575 19776
all 19777
all 19778
spec 19764 0 2799
= 184 17
imp 19781 89
all 19782
imp 19783 89
spec 196 5 2799
= 480 0
imp 19786 89
all 19787
imp 19788 89
imp 112 2826
imp 19789 19790
spec 17373 0 17374
spec 19791 5 19792
mp 575 19793 2799
spec 112 5 2799
mp 19760 19794 19795
mp 19784 19785 19796
intro 19797
dne 19798
intro 19799
intro 19800
gen 19801
gen 19802
mp 19779 19780 19803
intro 19804
intro 19805
mp 19767 19768 19806
mp 676 2799 2799
= 184 940
imp 19809 89
all 19810
imp 19811 89
imp 1108 917
imp 19812 19813
all 19814
all 19815
imp 19816 89
all 19817
imp 19818 89
imp 18261 89
all 19820
imp 1075 89
all 19822
imp 19823 89
= 1099 583
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
imp 581 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
all 19834
spec 727 755 2799
spec 19835 142 19836
spec 19824 5 19837
imp 18352 19515
imp 1169 19839
all 19840
all 19841
imp 19842 89
all 19843
imp 19844 89
= 184 7696
imp 19846 89
all 19847
imp 19848 89
* 1 7696
+ 19850 17
= 5 19851
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
imp 19849 19856
imp 19857 89
imp 19615 19515
imp 1059 19859
all 19860
all 19861
imp 19862 89
imp 19858 19863
imp 19864 89
imp 19865 89
all 19866
imp 19317 595
imp 302 19868
all 19869
* 940 591
s 19871
= 184 19872
imp 19873 89
all 19874
imp 19875 89
* 1 19872
+ 19877 17
= 5 19878
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
imp 19876 19883
imp 19884 89
= 591 1101
imp 19886 89
all 19887
imp 19888 89
imp 19889 89
imp 1098 19890
imp 19891 89
= 127 1101
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
imp 1098 19897
imp 19898 89
imp 19892 19899
imp 1286 19900
all 19901
all 19902
imp 19903 89
imp 19885 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19317 19909
imp 19870 19910
imp 13608 19911
imp 676 1243
imp 302 19913
all 19914
= 5 19089
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
imp 19088 19920
imp 19921 89
= 901 18345
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
imp 18343 19927
imp 19928 89
= 127 18345
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
imp 18343 19934
imp 19935 89
imp 19929 19936
imp 894 19937
all 19938
all 19939
imp 19940 89
imp 19922 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 14451 19946
imp 19915 19947
imp 3147 19948
all 19949
= 1066 903
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 900 19955
imp 19956 89
imp 19957 917
imp 894 19958
all 19959
all 19960
imp 19961 89
imp 890 19962
imp 19963 89
imp 19964 89
all 19965
imp 19966 89
imp 676 19967
imp 883 19968
imp 876 19969
all 19970
all 19971
spec 933 5 2799
spec 19972 127 19973
spec 19950 17 19974
spec 19912 1 19975
mp 750 19976 2799
= 8 901
imp 19978 89
all 19979
imp 19980 89
imp 19981 595
imp 302 19982
spec 19983 1 2799
mp 302 19984 2799
= 143 591
imp 19986 89
all 19987
imp 19988 89
imp 16172 123
imp 13533 19990
spec 140 1 2799
spec 139 127 19992
spec 19991 755 19993
mp 754 19994 2799
mp 19989 19995 2799
mp 14451 19985 19996
intro 19997
intro 19998
gen 19999
mp 762 19977 20000
= 15821 142
imp 20002 89
all 20003
imp 20004 89
imp 17364 123
imp 18514 20006
spec 139 591 19992
spec 20007 127 20008
* 434 901
s 20010
= 7 20011
imp 20012 89
all 20013
imp 20014 89
* 1 20011
+ 20016 5
= 1066 20017
imp 20018 89
all 20019
imp 20020 89
imp 20021 89
imp 20015 20022
imp 20023 89
= 8 1066
imp 20025 89
all 20026
imp 20027 89
imp 20024 20028
= 8 1099
imp 20030 89
all 20031
imp 20032 89
imp 1108 20033
all 20034
= 8 1916
imp 20036 89
all 20037
imp 20038 89
imp 19077 20039
all 20040
all 20041
spec 938 591 2799
spec 20042 755 20043
spec 20035 17 20044
spec 20029 1 20045
mp 18261 20046 2799
mp 19981 20009 20047
mp 20005 20048 2799
mp 754 20001 20049
imp 18375 19899
imp 1383 20051
all 20052
all 20053
imp 20054 89
all 20055
imp 20056 89
spec 20055 1 2799
= 5 755
imp 20059 89
= 480 901
imp 20061 89
all 20062
imp 20063 89
= 591 19189
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
imp 19188 20069
imp 20070 89
= 142 19189
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
imp 19188 20076
imp 20077 89
imp 20071 20078
imp 20064 20079
= 755 18345
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
imp 18343 20085
imp 20086 89
imp 19929 20087
imp 2075 20088
all 20089
spec 20090 5 2799
spec 20080 1 20091
mp 1059 20092 2799
* 394 1916
s 20094
= 7 20095
imp 20096 89
all 20097
imp 20098 89
* 1 20095
+ 20100 5
= 2076 20101
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 20099 20106
imp 20107 89
imp 20108 20071
imp 20064 20109
imp 18399 19929
imp 2075 20111
all 20112
spec 20113 5 2799
spec 20110 1 20114
mp 1059 20115 2799
mp 18352 20116 2799
mp 19615 20093 20117
intro 20118
spec 18516 755 18517
spec 5823 755 5824
mp 1169 20121 2799
mp 13538 20120 20122
mp 20060 20123 2799
mp 1059 20119 20124
mp 19515 2799 20125
intro 20126
* 6 1066
s 20128
= 184 20129
imp 20130 89
all 20131
imp 20132 89
* 1 20129
+ 20134 17
= 142 20135
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 20133 20140
imp 20141 89
subst 515 5 755 2799 5738
* 1165 1099
s 20144
= 7 20145
imp 20146 89
all 20147
imp 20148 89
* 1 20145
+ 20150 5
= 1916 20151
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 20149 20156
imp 20157 89
* 1379 1066
s 20159
= 7 20160
imp 20161 89
all 20162
imp 20163 89
* 1 20160
+ 20165 5
= 142 20166
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
imp 20164 20171
imp 20172 89
= 435 20145
imp 20174 89
all 20175
imp 20176 89
+ 20150 142
= 1916 20178
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
imp 20177 20183
imp 20184 89
* 1379 1916
s 20186
= 3790 20187
imp 20188 89
all 20189
imp 20190 89
* 1 20187
+ 20192 755
= 2076 20193
imp 20194 89
all 20195
imp 20196 89
imp 20197 89
imp 20191 20198
imp 20199 89
= 7 20187
imp 20201 89
all 20202
imp 20203 89
+ 20192 5
= 2076 20205
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
imp 20204 20210
imp 20211 89
imp 20212 3607
imp 20200 20213
* 2179 2076
s 20215
= 184 20216
imp 20217 89
all 20218
imp 20219 89
* 1 20216
+ 20221 17
= 3195 20222
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
imp 20220 20227
imp 20228 89
= 7 20216
imp 20230 89
all 20231
imp 20232 89
+ 20221 5
= 3195 20234
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
imp 20233 20239
imp 20240 89
imp 20241 119
imp 20229 20242
all 20243
* 394 3195
s 20245
= 184 20246
imp 20247 89
all 20248
imp 20249 89
* 1 20246
+ 20251 17
= 3407 20252
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
imp 20250 20257
imp 20258 89
= 7 20246
imp 20260 89
all 20261
imp 20262 89
+ 20251 5
= 3407 20264
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
imp 20263 20269
imp 20270 89
imp 20271 119
imp 20259 20272
all 20273
all 20274
= 3614 845
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
imp 843 20280
imp 20281 89
= 3614 994
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
imp 993 20287
imp 20288 89
imp 20289 119
imp 20282 20290
all 20291
all 20292
all 20293
spec 1007 1099 2799
spec 20294 1066 20295
spec 20275 755 20296
spec 20244 127 20297
spec 20214 1 20298
mp 20185 20299 2799
mp 20158 20300 2799
subst 20173 127 1 20301 2799
intro 20302
* 6 1916
s 20304
= 184 20305
imp 20306 89
all 20307
imp 20308 89
* 1 20305
+ 20310 17
= 2076 20311
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 20309 20316
imp 20317 89
subst 3171 755 5 20143 3186
subst 20318 5 755 20319 2799
mp 20158 20303 20320
subst 20142 755 5 20143 20321
mp 19515 2799 20322
intro 20323
mp 20060 20127 20324
intro 20325
dne 20326
intro 20327
intro 20328
gen 20329
gen 20330
mp 19842 20058 20331
intro 20332
intro 20333
mp 19862 2799 2799
intro 20335
intro 20336
mp 19864 2799 20337
intro 20338
dne 20339
mp 19862 20334 20340
intro 20341
mp 19858 2799 2799
intro 20343
intro 20344
mp 19864 2799 20345
intro 20346
dne 20347
mp 19858 20342 20348
intro 20349
mp 19865 20350 2799
mp 20057 2799 20351
intro 20352
gen 20353
mp 19867 20050 20354
intro 20355
dne 20356
mp 19845 2799 20357
intro 20358
gen 20359
mp 19821 19838 20360
intro 20361
dne 20362
mp 19819 2799 20363
intro 20364
gen 20365
mp 19737 19808 20366
intro 20367
dne 20368
intro 20369
= 25 183
imp 20371 89
all 20372
imp 20373 89
imp 201 123
imp 20374 20375
spec 139 208 19992
spec 20376 17 20377
mp 117 20378 11117
mp 806 20379 2799
mp 676 20370 20380
intro 20381
intro 20382
gen 20383
mp 19756 19807 20384
mp 19740 19743 20385
intro 20386
intro 20387
intro 20388
gen 20389
gen 20390
gen 20391
gen 20392
mp 1041 19731 20393
intro 20394
+ 853 5
= 20396 755
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
imp 993 20401
imp 20402 89
+ 853 17
= 20404 755
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
imp 843 20409
imp 20410 89
= 480 7696
imp 20412 89
all 20413
imp 20414 89
* 7696 1
+ 20416 127
= 20417 591
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
imp 20415 20422
imp 20423 89
= 7 7696
imp 20425 89
all 20426
imp 20427 89
+ 20416 5
= 20429 591
imp 20430 89
all 20431
imp 20432 89
imp 20433 89
imp 20428 20434
imp 20435 89
imp 20436 1702
imp 20424 20437
* 19872 1
+ 20439 17
= 20440 901
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
imp 19876 20445
imp 20446 89
= 7 19872
imp 20448 89
all 20449
imp 20450 89
+ 20439 5
= 20452 901
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
imp 20451 20457
imp 20458 89
imp 20459 119
imp 20447 20460
all 20461
= 964 1066
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
imp 963 20467
imp 20468 89
= 696 1066
imp 20470 89
all 20471
imp 20472 89
imp 20473 89
imp 694 20474
imp 20475 89
imp 20476 119
imp 20469 20477
all 20478
all 20479
spec 983 142 2799
spec 20480 576 20481
spec 20462 5 20482
spec 20438 1 20483
+ 19850 5
= 591 20485
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
imp 20428 20490
imp 20491 89
imp 20492 20436
* 896 1
+ 20494 5
= 20495 901
imp 20496 89
all 20497
imp 20498 89
imp 20499 89
imp 900 20500
imp 20501 89
imp 910 20502
all 20503
= 1066 583
imp 20505 89
all 20506
imp 20507 89
imp 20508 89
imp 581 20509
imp 20510 89
= 710 1066
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
imp 581 20516
imp 20517 89
imp 20511 20518
all 20519
all 20520
spec 988 142 2799
spec 20521 127 20522
spec 20504 17 20523
spec 20493 5 20524
mp 852 20525 2799
mp 20411 20484 20526
spec 20493 1 20524
mp 1001 20528 2799
mp 20403 20527 20529
intro 20530
intro 20531
gen 20532
gen 20533
gen 20534
gen 20535
gen 20536
mp 1008 20395 20537
intro 20538
mp 581 2799 2799
intro 20540
intro 20541
mp 589 2799 20542
intro 20543
dne 20544
mp 581 2799 20545
mp 587 2799 2799
intro 20547
intro 20548
mp 589 2799 20549
intro 20550
dne 20551
spec 20406 1 2799
* 811 5
+ 20554 17
= 20555 1
subst 6860 142 583 2799 6866
= 20555 42
= 853 844
spec 66 577 2799
spec 20559 1 20560
refl 710
law 20562
subst 20558 709 582 20561 20563
subst 20556 583 142 20557 20564
mp 711 20553 20565
intro 20566
mp 20408 2799 20567
intro 20568
gen 20569
mp 586 20552 20570
intro 20571
dne 20572
mp 714 20546 20573
intro 20574
intro 20575
gen 20576
gen 20577
gen 20578
gen 20579
mp 989 20539 20580
intro 20581
imp 950 89
all 20583
+ 945 17
= 946 20585
= 8824 6875
= 142 127
imp 20587 20588
spec 14570 17 14571
spec 20589 945 20590
+ 17110 142
= 20592 1
= 591 1
* 940 1
+ 20595 127
+ 17110 127
= 20596 20597
= 480 940
imp 20599 89
all 20600
imp 20601 89
= 435 1165
imp 20603 89
all 20604
imp 20605 89
+ 1303 127
= 20607 591
+ 20595 142
= 20609 591
imp 20610 219
imp 20608 20611
imp 20606 20612
= 3790 1379
imp 20614 89
all 20615
imp 20616 89
+ 2094 142
= 20618 901
* 1165 1
+ 20620 755
= 20621 901
imp 20622 219
imp 20619 20623
imp 20617 20624
all 20625
= 3508 2179
imp 20627 89
all 20628
imp 20629 89
+ 2853 755
= 20631 1066
* 1379 1
+ 20633 17
= 20634 1066
imp 20635 219
imp 20632 20636
imp 20630 20637
all 20638
all 20639
= 435 3791
imp 20641 89
all 20642
imp 20643 89
+ 2948 127
= 20645 1099
* 2179 1
+ 20647 17
= 20648 1099
imp 20649 219
imp 20646 20650
imp 20644 20651
all 20652
all 20653
all 20654
all 14501
spec 958 755 2799
spec 20656 142 20657
spec 20655 17 20658
spec 20640 127 20659
spec 20626 1 20660
spec 20613 5 20661
mp 20602 20662 2799
mp 950 20663 2799
mp 947 20664 2799
mp 123 6087 20665
= 3790 1165
imp 20667 89
all 20668
imp 20669 89
= 20592 591
= 20596 591
imp 20672 676
imp 20671 20673
imp 20670 20674
= 3508 1379
imp 20676 89
all 20677
imp 20678 89
+ 2094 755
= 20680 901
+ 20620 142
= 20682 901
imp 20683 219
imp 20681 20684
imp 20679 20685
all 20686
= 3554 2179
imp 20688 89
all 20689
imp 20690 89
+ 2853 591
= 20692 1066
imp 20693 20636
imp 20691 20694
all 20695
all 20696
spec 20655 127 20658
spec 20697 17 20698
spec 20687 5 20699
spec 20675 1 20700
mp 944 20701 2799
mp 947 20702 2799
mp 950 20703 2799
mp 219 20666 20704
subst 515 5 1 20705 5738
subst 261 1 5 20706 5653
refl 20585
law 20708
subst 20598 5 1 20707 20709
= 1 20607
refl 949
law 20712
subst 20711 949 755 2799 20713
subst 20594 949 20585 20710 20714
subst 20593 755 20585 20715 2799
mp 20586 20591 20716
mp 16965 2799 20717
intro 20718
gen 20719
mp 20584 2799 20720
intro 20721
dne 20722
mp 37 2799 20723
intro 20724
gen 20725
mp 967 2799 20726
intro 20727
dne 20728
intro 20729
mp 975 2799 2799
intro 20731
intro 20732
mp 977 2799 20733
intro 20734
dne 20735
mp 975 20730 20736
intro 20737
mp 694 2799 2799
intro 20739
intro 20740
mp 977 2799 20741
intro 20742
dne 20743
mp 694 20738 20744
intro 20745
mp 978 20746 2799
intro 20747
mp 968 2799 2799
intro 20749
intro 20750
mp 970 2799 20751
intro 20752
dne 20753
mp 968 20748 20754
intro 20755
intro 16604
intro 20757
mp 970 2799 20758
intro 20759
dne 20760
mp 963 20756 20761
intro 20762
mp 971 20763 2799
intro 20764
intro 20765
gen 20766
gen 20767
gen 20768
gen 20769
mp 984 20582 20770
intro 20771
s 20592
+ 20773 1
= 20774 20592
imp 20775 89
all 20776
imp 20777 89
spec 196 946 2799
+ 20607 1
= 20780 20592
imp 20781 89
all 20782
imp 20783 89
= 20774 20607
imp 20785 89
all 20786
imp 20787 89
+ 17547 755
s 20789
+ 20790 1
* 1165 17
+ 20792 142
= 20791 20793
imp 20794 89
all 20795
imp 20796 89
+ 20793 1
= 20798 5
imp 20799 89
all 20800
imp 20801 89
= 20791 5
imp 20803 89
all 20804
imp 20805 89
imp 20802 20806
imp 20797 20807
* 1379 142
+ 20809 591
s 20810
+ 20811 1
= 20812 17
imp 20813 89
all 20814
imp 20815 89
= 20812 5
imp 20817 89
all 20818
imp 20819 89
imp 123 20820
imp 20816 20821
all 20822
s 946
spec 140 20824 2799
spec 20823 949 20825
spec 20808 946 20826
+ 17110 940
+ 20828 1
= 20829 20607
imp 20830 89
all 20831
imp 20832 89
= 20774 20828
imp 20834 89
all 20835
imp 20836 89
+ 17547 1165
= 20791 20838
imp 20839 89
all 20840
imp 20841 89
+ 20838 1
= 20843 5
imp 20844 89
all 20845
imp 20846 89
imp 20847 20806
imp 20842 20848
+ 945 434
spec 20823 20850 20825
spec 20849 949 20851
+ 17110 434
+ 20853 1
= 20854 20828
imp 20855 89
all 20856
imp 20857 89
= 20774 20853
imp 20859 89
all 20860
imp 20861 89
+ 17547 940
= 20791 20863
imp 20864 89
all 20865
imp 20866 89
+ 20863 1
= 20868 5
imp 20869 89
all 20870
imp 20871 89
imp 20872 20806
imp 20867 20873
+ 945 394
spec 20823 20875 20825
spec 20874 20850 20876
= 20824 20875
= 20773 1
imp 20879 20806
spec 125 20824 2799
spec 20880 20875 20881
= 1 20853
addS 945 127
law 20884
refl 20875
law 20886
subst 20883 20875 20824 20885 20887
mp 20878 20882 20888
mp 20862 20877 20889
+ 17110 1
= 20891 17110
imp 20892 89
all 20893
imp 20894 89
+ 17547 1
= 20896 17547
imp 20897 89
all 20898
imp 20899 89
+ 17547 5
= 20868 20901
imp 20902 89
all 20903
imp 20904 89
imp 14632 20905
imp 20900 20906
+ 20809 1
= 20908 20809
imp 20909 89
all 20910
imp 20911 89
+ 20809 17
+ 20913 1
+ 20809 5
= 20914 20915
imp 20916 89
all 20917
imp 20918 89
imp 123 20919
imp 20912 20920
all 20921
+ 18725 1
= 20923 127
imp 20924 89
all 20925
imp 20926 89
+ 18725 17
+ 20928 1
= 20929 150
imp 20930 89
all 20931
imp 20932 89
imp 123 20933
imp 20927 20934
all 20935
all 20936
spec 159 945 2799
spec 20937 945 20938
spec 20922 394 20939
spec 20907 434 20940
spec 107 945 2799
mp 20895 20941 20942
mp 944 20943 2799
mp 20858 20890 20944
mp 20837 20852 20945
+ 1303 1
= 20947 20607
imp 20948 89
all 20949
imp 20950 89
= 20829 1303
imp 20952 89
all 20953
imp 20954 89
= 20843 20792
imp 20956 89
all 20957
imp 20958 89
+ 20792 1
= 20960 5
imp 20961 89
all 20962
imp 20963 89
imp 20964 20847
imp 20959 20965
+ 20809 1379
+ 20967 1
= 20968 17
imp 20969 89
all 20970
imp 20971 89
= 20968 5
imp 20973 89
all 20974
imp 20975 89
imp 123 20976
imp 20972 20977
all 20978
spec 140 20850 2799
spec 20979 948 20980
spec 20966 949 20981
* 940 183
+ 20983 1
= 20984 1303
imp 20985 89
all 20986
imp 20987 89
= 20829 20983
imp 20989 89
all 20990
imp 20991 89
* 1165 394
= 20843 20993
imp 20994 89
all 20995
imp 20996 89
+ 20993 1
= 20998 5
imp 20999 89
all 21000
imp 21001 89
imp 21002 20847
imp 20997 21003
* 434 6
spec 20979 21005 20980
spec 21004 948 21006
= 20850 21005
= 20828 1
imp 21009 20847
spec 125 20850 2799
spec 21010 21005 21011
= 1 20983
mulS 434 5
law 21014
refl 21005
law 21016
subst 21013 21005 20850 21015 21017
mp 21008 21012 21018
mp 20992 21007 21019
= 20998 2094
imp 21021 89
all 21022
imp 21023 89
imp 2826 21024
imp 17546 21025
= 3554 1379
imp 21027 89
all 21028
imp 21029 89
* 1379 17
+ 21031 1
= 21032 2853
imp 21033 89
all 21034
imp 21035 89
imp 123 21036
imp 21030 21037
all 21038
= 18625 127
imp 21040 89
all 21041
imp 21042 89
* 2179 17
+ 21044 1
= 21045 163
imp 21046 89
all 21047
imp 21048 89
imp 123 21049
imp 21043 21050
all 21051
all 21052
spec 172 434 2799
spec 21053 434 21054
spec 21039 6 21055
spec 21026 1 21056
mp 17542 21057 17585
mp 201 21058 2799
mp 20988 21020 21059
mp 20955 20982 21060
= 949 949
spec 20949 17 2799
mp 21062 21063 20713
intro 21064
mp 20951 21061 21065
mp 20833 20946 21066
mp 20788 20827 21067
= 949 946
= 20607 1
imp 21070 20802
spec 125 949 2799
spec 21071 946 21072
= 1 20592
refl 946
law 21075
subst 21074 946 755 2799 21076
subst 21070 755 946 21077 2799
mp 21069 21073 21078
mp 20784 21068 21079
mp 20778 20779 21080
intro 21081
imp 219 89
spec 359 1 2799
spec 358 5 21084
mp 21083 21085 2799
mp 201 21082 21086
intro 21087
dne 21088
intro 21089
intro 21090
intro 21091
gen 21092
gen 21093
gen 21094
gen 21095
gen 21096
gen 21097
mp 959 20772 21098
intro 21099
+ 5 582
= 21101 142
spec 13531 582 2799
* 5 811
+ 17 21104
= 21105 1
spec 6901 582 6902
subst 21106 583 142 20557 21107
mp 21102 21103 21108
intro 21109
mp 13533 2799 21110
intro 21111
gen 21112
mp 586 20552 21113
intro 21114
dne 21115
intro 21116
gen 21117
gen 21118
gen 21119
gen 21120
mp 939 21100 21121
intro 21122
s 14525
* 21124 1
* 7696 17
s 21126
= 21125 21127
imp 21128 89
all 21129
imp 21130 89
imp 1654 21131
all 21132
imp 21133 89
all 21134
imp 219 759
imp 302 21136
all 21137
* 6 591
s 21139
* 21140 1
* 18248 17
s 21142
= 21141 21143
imp 21144 89
all 21145
imp 21146 89
imp 806 21147
all 21148
imp 21149 89
all 21150
imp 21151 89
imp 21138 21152
imp 750 21153
spec 825 17 2799
spec 21154 5 21155
mp 876 21156 2799
mp 883 21157 2799
+ 19850 127
= 5 21159
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
imp 20415 21164
imp 21165 89
imp 1075 19515
imp 1059 21167
all 21168
all 21169
imp 21170 89
imp 21166 21171
imp 21172 89
imp 21173 89
all 21174
imp 21175 89
s 20554
* 810 755
+ 21178 17
* 21177 21179
+ 755 21180
= 21181 845
imp 21182 89
all 21183
imp 21184 89
imp 21185 89
imp 843 21186
imp 21187 89
* 19872 127
s 21189
* 19871 901
+ 21191 142
* 21190 21192
+ 901 21193
= 21194 903
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 900 21199
imp 21200 89
imp 910 21201
imp 894 21202
all 21203
all 21204
imp 21205 89
imp 21188 21206
imp 21207 89
s 709
* 576 142
+ 21210 5
* 21209 21211
+ 142 21212
spec 21174 21213 2799
= 25 810
imp 21215 89
all 21216
imp 21217 89
imp 136 5822
spec 190 5 2799
spec 21219 576 21220
= 143 810
imp 21222 89
all 21223
imp 21224 89
imp 16172 136
imp 14443 21226
= 143 17
imp 21228 89
all 21229
imp 21230 89
imp 123 1012
imp 21231 21232
all 21233
spec 140 5 2799
spec 21234 127 21235
spec 21227 576 21236
mp 13447 21237 2799
+ 18137 1
= 21239 810
imp 21240 89
all 21241
imp 21242 89
= 143 18137
imp 21244 89
all 21245
imp 21246 89
* 51 755
= 8525 21248
imp 21249 89
all 21250
imp 21251 89
+ 21248 1
= 21253 5
imp 21254 89
all 21255
imp 21256 89
imp 21257 16172
imp 21252 21258
= 8537 17
imp 21260 89
all 21261
imp 21262 89
imp 123 11005
imp 21263 21264
all 21265
spec 140 127 2799
spec 21266 5680 21267
spec 21259 576 21268
= 127 5680
spec 16192 5680 16193
= 1 18137
spec 56 127 2799
refl 5680
law 21274
subst 21272 5680 127 21273 21275
mp 21270 21271 21276
mp 21247 21269 21277
= 143 142
imp 21279 89
all 21280
imp 21281 89
= 21253 945
imp 21283 89
all 21284
imp 21285 89
imp 16172 21286
imp 14400 21287
= 298 940
imp 21289 89
all 21290
imp 21291 89
+ 5679 1
= 21293 1303
imp 21294 89
all 21295
imp 21296 89
imp 123 21297
imp 21292 21298
all 21299
= 21293 163
imp 21301 89
all 21302
imp 21303 89
imp 123 21304
imp 876 21305
all 21306
all 21307
spec 172 51 2799
spec 21308 183 21309
spec 21300 127 21310
spec 21288 127 21311
spec 655 17 2799
mp 14396 21312 21313
spec 107 127 2799
mp 21282 21314 21315
mp 21243 21278 21316
mp 21225 21238 21317
mp 21218 21221 21318
mp 843 2799 21319
* 1 21211
+ 21321 142
* 21322 577
+ 21323 5
= 21213 21324
spec 21183 21322 2799
s 853
* 21327 21179
+ 755 21328
* 1 21179
+ 21330 755
* 21331 811
+ 21332 17
= 21329 21333
s 20416
* 7695 591
+ 21336 5
* 21335 21337
+ 591 21338
* 1 21337
+ 21340 591
* 21341 7696
+ 21342 5
= 21339 21343
all 21344
s 20439
* 19871 17
+ 21347 5
* 21346 21348
+ 17 21349
* 1 21348
+ 21351 17
* 21352 19872
+ 21353 5
= 21350 21354
all 21355
all 21356
spec 838 576 2799
spec 21357 142 21358
spec 21345 5 21359
spec 21334 1 21360
mp 21325 21326 21361
intro 21362
mp 21185 21320 21363
intro 21364
mp 21188 2799 21365
= 20494 21193
imp 21367 89
all 21368
imp 21369 89
* 19052 1
= 21371 5
imp 21372 89
all 21373
imp 21374 89
+ 1066 5
= 21376 19089
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
imp 19088 21381
imp 21382 89
imp 21375 21383
imp 19096 21384
+ 21336 127
* 21127 21386
= 184 19098
imp 21388 89
all 21389
imp 21390 89
+ 19103 17
= 1099 21392
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
imp 21391 21397
imp 21398 89
* 19098 1
= 21400 5
imp 21401 89
all 21402
imp 21403 89
+ 1099 5
= 21405 21392
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
imp 21391 21410
imp 21411 89
imp 21404 21412
imp 21399 21413
all 21414
= 184 19623
imp 21416 89
all 21417
imp 21418 89
+ 19628 17
= 1916 21420
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
imp 21419 21425
imp 21426 89
* 19623 1
= 21428 5
imp 21429 89
all 21430
imp 21431 89
+ 1916 5
= 21433 21420
imp 21434 89
all 21435
imp 21436 89
imp 21437 89
imp 21419 21438
imp 21439 89
imp 21432 21440
imp 21427 21441
all 21442
all 21443
= 2076 845
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
imp 843 21449
imp 21450 89
+ 2076 5
= 21452 845
imp 21453 89
all 21454
imp 21455 89
imp 21456 89
imp 843 21457
imp 21458 89
imp 857 21459
imp 21451 21460
all 21461
all 21462
all 21463
spec 871 591 2799
spec 21464 755 21465
spec 21444 5 21466
spec 21415 1 21467
spec 21385 21387 21468
mp 910 21469 2799
= 20494 21190
imp 21471 89
all 21472
imp 21473 89
* 1165 901
s 21475
* 21476 142
s 21477
= 21371 21478
imp 21479 89
all 21480
imp 21481 89
* 21478 5
= 21371 21483
imp 21484 89
all 21485
imp 21486 89
imp 21482 21487
= 21400 17
imp 21489 89
all 21490
imp 21491 89
= 21400 69
imp 21493 89
all 21494
imp 21495 89
imp 21492 21496
all 21497
spec 671 21124 2799
spec 21498 21127 21499
spec 21488 21386 21500
* 6 901
s 21502
* 21503 1
= 21504 21478
imp 21505 89
all 21506
imp 21507 89
imp 9825 21508
spec 21509 5 2799
mp 894 21510 2799
mp 21474 21501 21511
mp 21370 21470 21512
intro 21513
intro 21514
gen 21515
gen 21516
mp 21205 21366 21517
intro 21518
mp 21208 21214 21519
intro 21520
mp 21176 2799 21521
intro 21522
gen 21523
mp 21135 21158 21524
intro 21525
dne 21526
intro 21527
intro 21528
intro 21529
gen 21530
gen 21531
gen 21532
gen 21533
mp 934 21123 21534
intro 21535
mp 843 2799 2799
intro 21537
intro 21538
mp 851 2799 21539
intro 21540
dne 21541
mp 843 2799 21542
mp 849 2799 2799
intro 21544
intro 21545
mp 851 2799 21546
intro 21547
dne 21548
+ 591 17
= 21550 21159
imp 21551 89
all 21552
imp 21553 89
= 20416 17
imp 21555 89
all 21556
+ 19877 142
= 8305 21558
imp 21559 89
all 21560
imp 21561 89
* 8 7696
+ 21563 127
= 21550 21564
spec 21560 8 2799
* 18 19872
+ 21567 142
= 6875 21568
* 5 7696
+ 21570 127
subst 3746 591 21571 2799 4027
* 17 19872
+ 21573 142
+ 21574 1
= 21575 21568
* 19872 5
= 1 21577
refl 20416
law 21579
subst 21578 20416 17 2799 21580
subst 1472 17 20416 21581 5087
+ 21574 21577
= 21583 1
* 1 3294
* 5 3294
+ 5091 127
+ 21586 21587
+ 5 21588
+ 3351 21589
+ 21585 21590
+ 1 21591
= 1 21568
= 21568 1
+ 21586 5091
+ 5 21595
+ 3351 21596
+ 21585 21597
+ 1 21598
+ 21599 127
* 5 3281
* 17 3281
+ 21602 15231
+ 17 21603
+ 5104 21604
+ 21601 21605
+ 5 21606
+ 21607 142
= 21608 1
+ 21598 127
+ 1 21610
+ 21606 142
+ 5 21612
= 21613 8
= 21612 1
+ 21597 127
+ 21585 21616
+ 21605 142
+ 21601 21618
+ 21601 1
= 21619 21620
= 21618 1
+ 21596 127
+ 3351 21623
+ 21604 142
+ 5104 21625
+ 5104 1
= 21626 21627
= 21625 1
+ 21595 127
+ 5 21630
+ 21603 142
+ 17 21632
= 21633 25
+ 21603 1
+ 15231 1
+ 21602 21636
= 21635 21637
* 127 3287
+ 21639 5
+ 21640 1
+ 21639 8
= 21641 21642
all 21643
spec 23 21586 2799
spec 21644 5091 21645
spec 21638 127 21646
refl 21631
law 21648
subst 21634 21630 21588 21647 21649
+ 21604 1
+ 17 21635
= 21651 21652
= 174 9506
all 21654
spec 23 5 2799
spec 21655 21595 21656
spec 21653 127 21657
subst 21629 21631 21589 21650 21658
refl 21624
law 21660
subst 21628 21623 21589 21659 21661
+ 21605 1
+ 5104 21651
= 21663 21664
+ 15355 5
+ 21666 1
+ 15355 8
= 21667 21668
all 21669
spec 23 3351 2799
spec 21670 21596 21671
spec 21665 127 21672
subst 21622 21624 21590 21662 21673
refl 21617
law 21675
subst 21621 21616 21590 21674 21676
+ 21606 1
+ 21601 21663
= 21678 21679
* 17 3287
+ 21681 5
+ 21682 1
+ 21681 8
= 21683 21684
all 21685
spec 23 21585 2799
spec 21686 21597 21687
spec 21680 127 21688
subst 21615 21617 21591 21677 21689
refl 21611
law 21691
subst 21614 21610 21591 21690 21692
+ 21607 1
+ 5 21678
= 21694 21695
spec 22 21598 8868
spec 21696 127 21697
subst 21609 21611 21592 21693 21698
= 21568 8824
= 21567 1
+ 3294 755
+ 51 21702
* 13 21703
+ 3281 591
+ 51 21705
* 7161 21706
= 21707 1
+ 21585 3351
+ 1 21709
+ 21710 21596
+ 21601 5104
+ 5 21712
+ 21713 21604
= 21714 1
+ 21709 21596
+ 1 21716
+ 21712 21604
+ 5 21718
= 21719 8
+ 21712 1
+ 21601 21627
= 21721 21722
spec 21686 3351 21687
spec 21723 21596 21724
refl 21717
law 21726
subst 21720 21716 21598 21725 21727
+ 21713 1
+ 5 21721
= 21729 21730
spec 22 21709 8868
spec 21731 21596 21732
subst 21715 21717 21599 21728 21733
* 1 21703
* 5 21703
+ 21735 21736
* 5 21706
* 17 21706
+ 21738 21739
= 21740 1
+ 21710 21736
+ 21713 21739
= 21743 21729
= 21739 1
* 5 21702
+ 9539 21746
* 17 21705
+ 12793 21748
= 21749 1
+ 5 21746
+ 17 21748
= 21752 25
+ 3281 1
* 17 21754
+ 21602 70
= 21755 21756
* 127 8
+ 163 330
= 21758 21759
all 21760
spec 74 5 2799
spec 21761 3294 21762
spec 21757 755 21763
refl 21751
law 21765
subst 21753 21746 21595 21764 21766
+ 1 21748
= 21749 21768
spec 53 5 2799
refl 21747
law 21771
subst 21769 9539 5 21770 21772
subst 21750 21751 21596 21767 21773
* 17 298
+ 12793 70
= 21775 21776
spec 21761 51 21762
spec 21777 21702 21778
subst 21745 21747 21596 21774 21779
refl 21742
law 21781
subst 21744 21736 21596 21780 21782
+ 1 21739
= 21740 21784
= 21738 1
* 1 21702
+ 52 21787
* 5 21705
+ 9539 21789
= 21790 1
+ 1 21787
+ 5 21789
= 21793 8
* 5 21754
+ 21601 59
= 21795 21796
spec 73 3294 9549
spec 21797 755 21798
refl 21792
law 21800
subst 21794 21787 21709 21799 21801
+ 1 21789
= 21790 21803
refl 21788
law 21805
subst 21804 52 1 9542 21806
subst 21791 21792 21710 21802 21807
spec 9548 21702 9550
subst 21786 21788 21710 21808 21809
refl 21737
law 21811
subst 21785 21735 21710 21810 21812
subst 21741 21742 21711 21783 21813
* 7161 1
+ 59 70
= 21815 21816
spec 80 1 2799
spec 79 5 21818
spec 21817 21703 21819
subst 21708 21737 21711 21814 21820
subst 21708 21711 21599 21734 21821
* 13 7696
* 7161 19872
= 21824 21815
= 19872 1
+ 21702 51
+ 21705 51
= 21828 1
+ 51 755
+ 3294 21830
+ 3281 298
+ 51 21754
= 21832 21833
+ 3287 8
+ 3287 1
+ 5 21836
= 21835 21837
all 21838
spec 34 3294 2799
spec 21839 51 21840
spec 21834 755 21841
+ 3294 8586
+ 591 51
+ 3281 21844
= 21845 21754
spec 15694 51 15695
refl 21843
law 21848
subst 21846 8586 21830 21847 21849
+ 21705 1
+ 3281 8537
= 21851 21852
+ 3287 5
+ 21854 1
= 21855 21835
all 21856
spec 23 3294 2799
spec 21857 755 21858
spec 21853 51 21859
subst 21829 21843 21831 21850 21860
subst 21829 21831 21703 21842 21861
s 21702
= 1 21828
+ 21702 0
s 21865
+ 21705 0
s 21867
= 21868 208
add0 21702
law 21870
refl 21866
law 21872
subst 21869 21865 21702 21871 21873
addS 21702 0
law 21875
subst 21829 21866 21863 21874 21876
refl 21827
law 21878
subst 21864 21827 21863 21877 21879
= 19872 208
= 19871 1
* 8572 755
* 21830 591
= 21884 1
+ 755 3294
spec 15694 3294 15695
+ 21248 3294
* 51 591
+ 21889 3281
+ 1 3281
= 21890 21891
spec 56 755 2799
refl 21888
law 21894
subst 21892 21248 755 21893 21895
* 21830 1
+ 55 1559
= 21897 21898
spec 6892 142 6893
spec 21899 755 21900
subst 21885 21888 21886 21896 21901
subst 21885 21886 21702 21887 21902
= 19871 3311
= 940 1
= 1 8586
= 8586 1
+ 142 0
s 21908
= 8061 208
add0 142
law 21911
refl 21909
law 21913
subst 21910 21908 142 21912 21914
addS 142 0
law 21916
subst 21907 21909 434 21915 21917
refl 8584
law 21919
subst 21906 8584 434 21918 21920
subst 21905 8584 8572 8589 21921
refl 7695
law 21923
subst 21904 434 8572 21922 21924
subst 21882 21883 21702 21903 21925
refl 7696
law 21927
subst 21881 7695 21702 21926 21928
subst 21826 21863 21827 21880 21929
subst 21826 21827 21703 21862 21930
refl 21823
law 21932
subst 21825 7696 21703 21931 21933
= 21567 19877
refl 21563
law 21936
subst 21935 8 13 9646 21937
subst 21701 21823 21704 21934 21938
subst 21701 21704 21599 21822 21939
refl 21564
law 21941
subst 21700 21563 21599 21940 21942
subst 21594 21600 21592 21699 21943
subst 21593 21564 21592 21944 21942
+ 21589 21710
+ 15231 142
+ 21602 21947
+ 17 21948
+ 21949 21713
= 21950 1
+ 3351 21588
+ 21585 21952
+ 1 21953
+ 5 21954
+ 5104 21948
+ 21601 21956
+ 5 21957
+ 17 21958
= 21959 1
+ 5 21953
+ 1 21961
+ 17 21957
+ 5 21963
= 21964 8
= 21963 1
+ 5 21952
+ 21585 21967
+ 17 21956
+ 21601 21969
= 21970 21620
+ 17 21627
+ 5104 25
= 21972 21973
spec 9509 3351 9510
spec 21974 21588 21975
refl 21968
law 21977
subst 21971 21967 21590 21976 21978
+ 17 21620
+ 21601 25
= 21980 21981
spec 9509 21585 9510
spec 21982 21952 21983
subst 21966 21968 21591 21979 21984
refl 21962
law 21986
subst 21965 21961 21591 21985 21987
spec 32 21953 9511
subst 21960 21962 21592 21988 21989
+ 21588 21710
+ 5 21991
+ 21948 21713
+ 17 21993
= 21994 25
= 21993 1
+ 3351 21587
+ 21585 21997
+ 1 21998
+ 21586 21999
+ 5104 21947
+ 21601 22001
+ 5 22002
+ 21602 22003
= 22004 1
+ 21586 21998
+ 1 22006
+ 21602 22002
+ 5 22008
= 22009 8
= 22008 1
+ 21586 21997
+ 21585 22012
+ 21602 22001
+ 21601 22014
= 22015 21620
+ 21602 21627
+ 21602 1
+ 5104 22018
= 22017 22019
+ 21639 1
+ 5 22021
= 21642 22022
all 22023
spec 34 21586 2799
spec 22024 3351 22025
spec 22020 21587 22026
refl 22013
law 22028
subst 22016 22012 21952 22027 22029
+ 21602 21620
+ 21601 22018
= 22031 22032
spec 22024 21585 22025
spec 22033 21997 22034
subst 22011 22013 21953 22030 22035
refl 22007
law 22037
subst 22010 22006 21953 22036 22038
+ 21602 8
+ 5 22018
= 22040 22041
spec 22024 1 22025
spec 22042 21998 22043
subst 22005 22007 21954 22039 22044
+ 21587 21710
+ 21586 22046
+ 21947 21713
+ 21602 22048
= 22049 22018
= 22048 1
+ 3351 127
+ 21585 22052
+ 1 22053
+ 5091 22054
+ 5104 142
+ 21601 22056
+ 5 22057
+ 15231 22058
= 22059 1
+ 5091 22053
+ 1 22061
+ 15231 22057
+ 5 22063
= 22064 8
= 22063 1
+ 5091 22052
+ 21585 22067
+ 15231 22056
+ 21601 22069
= 22070 21620
+ 15231 21627
+ 5104 21636
= 22072 22073
+ 7527 8
+ 7527 1
+ 5 22076
= 22075 22077
all 22078
spec 34 5091 2799
spec 22079 3351 22080
spec 22074 127 22081
refl 22068
law 22083
subst 22071 22067 21997 22082 22084
+ 15231 21620
+ 21601 21636
= 22086 22087
spec 22079 21585 22080
spec 22088 22052 22089
subst 22066 22068 21998 22085 22090
refl 22062
law 22092
subst 22065 22061 21998 22091 22093
+ 15231 8
+ 5 21636
= 22095 22096
spec 22079 1 22080
spec 22097 22053 22098
subst 22060 22062 21999 22094 22099
+ 127 21710
+ 5091 22101
+ 142 21713
+ 15231 22103
= 22104 21636
= 22103 1
+ 127 21709
+ 1 22107
+ 142 21712
+ 5 22109
= 22110 8
= 22109 1
+ 127 3351
+ 21585 22113
+ 142 5104
+ 21601 22115
= 22116 21620
spec 8825 3351 8826
refl 22114
law 22119
subst 22117 22113 22052 22118 22120
+ 142 21620
+ 21601 143
= 22122 22123
spec 8837 21585 8838
spec 22124 3351 22125
subst 22112 22114 22053 22121 22126
refl 22108
law 22128
subst 22111 22107 22053 22127 22129
spec 8837 1 8838
spec 8579 21709 22131
subst 22106 22108 22054 22130 22132
refl 22102
law 22134
subst 22105 22101 22054 22133 22135
+ 21947 1
+ 15231 143
= 22137 22138
+ 7527 5
+ 22140 1
= 22141 22075
all 22142
spec 23 5091 2799
spec 22143 127 22144
spec 22139 21710 22145
subst 22051 22102 22055 22136 22146
subst 22051 22055 21999 22100 22147
refl 22047
law 22149
subst 22050 22046 21999 22148 22150
+ 21948 1
+ 21602 22137
= 22152 22153
spec 21644 21587 21645
spec 22154 21710 22155
subst 21996 22047 22000 22151 22156
subst 21996 22000 21954 22045 22157
refl 21992
law 22159
subst 21995 21991 21954 22158 22160
+ 21949 1
+ 17 22152
= 22162 22163
spec 21655 21588 21656
spec 22164 21710 22165
subst 21951 21992 21955 22161 22166
subst 21951 21955 21592 21990 22167
+ 21589 20416
+ 21949 21577
= 22170 22162
= 21577 1
* 21703 1
* 21706 5
= 22174 1
* 21702 1
+ 55 22176
* 21705 5
+ 557 22178
= 22179 1
+ 1 22176
+ 5 22178
= 22182 8
= 22178 1
+ 4672 1559
* 3281 5
+ 22186 3299
= 22187 1
+ 21585 1559
+ 21601 3299
= 22190 21620
refl 22189
law 22192
subst 22191 1559 3351 5112 22193
= 22187 16342
= 22186 1
* 142 3351
* 755 5104
= 22198 1
* 4708 755
* 5091 1
* 5 1559
= 22201 22202
spec 85 142 4037
spec 22203 755 22204
* 1592 755
* 1557 591
= 22207 3311
spec 4684 1 4685
refl 22206
law 22210
subst 22208 1592 4708 22209 22211
= 1 22207
spec 3303 1 3304
spec 4677 755 22214
subst 22213 22206 22197 22215 22211
subst 22199 22206 22200 22212 22216
subst 22199 22200 21585 22205 22217
* 755 3299
= 22219 1559
refl 4673
law 22221
subst 22220 1559 3351 5112 22222
spec 3298 1 3305
subst 22196 4673 22197 22223 22224
subst 22196 22197 21585 22218 22225
refl 22185
law 22227
subst 22195 4672 21585 22226 22228
subst 22188 22189 21709 22194 22229
* 21705 1
+ 3296 3131
= 22231 22232
* 21854 1
+ 3344 59
= 22234 22235
all 22236
spec 80 3294 2799
spec 22237 755 22238
spec 22233 1 22239
subst 22184 22185 21709 22230 22240
refl 22181
law 22242
subst 22183 22176 21709 22241 22243
+ 1 22178
= 22179 22245
refl 22177
law 22247
subst 22246 55 1 5740 22248
subst 22180 22181 21710 22244 22249
* 21706 1
+ 55 22231
= 22251 22252
spec 6892 21702 6893
spec 22253 1 22254
subst 22175 22177 21710 22250 22255
= 21577 64
subst 22257 7696 21703 21931 21580
subst 22172 22173 21710 22256 22258
refl 22169
law 22260
subst 22171 20416 21710 22259 22261
+ 1 21577
= 21583 22263
= 21574 1
= 21574 8824
= 21573 1
= 21573 70
refl 21570
law 22269
subst 22268 7696 21703 21931 22270
subst 22267 21736 21596 21780 22271
refl 21571
law 22273
subst 22266 21570 21596 22272 22274
subst 22265 21623 21589 21659 22275
+ 21571 20416
refl 22277
law 22278
subst 22264 21571 21589 22276 22279
subst 21584 22169 21946 22262 22280
subst 21584 21946 21592 22168 22281
subst 21584 21592 21564 21945 22282
subst 21576 20416 17 21582 22283
subst 21569 21571 591 21572 22284
mp 21565 21566 22285
intro 22286
mp 21562 2799 22287
intro 22288
gen 22289
mp 21557 2799 22290
intro 22291
dne 22292
mp 21554 2799 22293
intro 22294
gen 22295
mp 848 21549 22296
intro 22297
dne 22298
mp 862 21543 22299
intro 22300
intro 22301
intro 22302
gen 22303
gen 22304
gen 22305
gen 22306
gen 22307
mp 872 21536 22308
intro 22309
* 1042 1687
+ 127 22311
= 22312 1
* 1 7724
* 127 127
* 17 22315
* 1 22316
+ 17 1823
+ 5 22318
+ 22317 22319
+ 13330 22320
+ 22314 22321
+ 64 22322
* 5 1687
+ 22324 127
* 22325 434
+ 22326 17
= 1 22327
= 22327 1
+ 22317 22318
+ 13330 22330
+ 22314 22331
+ 64 22332
+ 22333 5
* 5 1818
* 142 142
* 127 22336
* 5 22337
+ 127 2462
+ 22338 22339
+ 13243 22340
+ 22335 22341
+ 3454 22342
+ 22343 17
= 22344 1
+ 22332 5
+ 64 22346
+ 22342 17
+ 3454 22348
= 22349 9620
= 22348 1
+ 22331 5
+ 22314 22352
+ 22341 17
+ 22335 22354
+ 22335 1
= 22355 22356
= 22354 1
+ 22330 5
+ 13330 22359
+ 22340 17
+ 13243 22361
+ 13243 1
= 22362 22363
= 22361 1
+ 22318 5
+ 22317 22366
+ 22339 17
+ 22338 22368
+ 22338 1
= 22369 22370
= 22368 1
+ 5 1823
+ 17 22373
+ 127 25
+ 17 128
= 22375 22376
spec 8580 5 8581
spec 22377 1823 22378
+ 17 9661
+ 2462 17
+ 127 22381
= 22382 128
+ 2462 1
+ 1 2462
= 22384 22385
spec 15 1823 2799
spec 22386 5 22387
refl 22380
law 22389
subst 22383 9661 22373 22388 22390
+ 22339 1
+ 127 22384
= 22392 22393
spec 8599 1823 8600
spec 22394 5 22395
subst 22372 22380 22374 22391 22396
subst 22372 22374 22319 22379 22397
refl 22367
law 22399
subst 22371 22366 22319 22398 22400
+ 22340 1
+ 22338 22392
= 22402 22403
* 755 755
* 142 22405
* 17 22406
+ 22407 5
+ 22408 1
+ 22407 8
= 22409 22410
all 22411
spec 23 22317 2799
spec 22412 22318 22413
spec 22404 5 22414
subst 22365 22367 22320 22401 22415
refl 22360
law 22417
subst 22364 22359 22320 22416 22418
+ 22341 1
+ 13243 22402
= 22420 22421
* 17 3294
+ 22423 5
+ 22424 1
+ 22423 8
= 22425 22426
all 22427
spec 23 13330 2799
spec 22428 22330 22429
spec 22422 5 22430
subst 22358 22360 22321 22419 22431
refl 22353
law 22433
subst 22357 22352 22321 22432 22434
+ 22342 1
+ 22335 22420
= 22436 22437
* 17 2465
+ 22439 5
+ 22440 1
+ 22439 8
= 22441 22442
all 22443
spec 23 22314 2799
spec 22444 22331 22445
spec 22438 5 22446
subst 22351 22353 22322 22435 22447
refl 22347
law 22449
subst 22350 22346 22322 22448 22450
+ 22343 1
+ 3454 22436
= 22452 22453
spec 9664 22332 9665
spec 22454 5 22455
subst 22345 22347 22323 22451 22456
= 22327 42
= 22326 1
+ 13330 17
+ 64 22460
* 22461 8519
+ 13243 127
+ 3454 22463
* 22464 8572
= 22465 1
+ 64 22314
+ 22467 22331
+ 3454 22335
+ 22469 1
+ 3454 22356
= 22470 22471
spec 9664 22314 9665
spec 22472 22331 22473
* 64 8519
* 22460 8519
+ 22475 22476
* 3454 8572
* 22463 8572
+ 22478 22479
= 22480 1
+ 22467 22476
+ 22469 22479
= 22483 22470
= 22479 1
+ 13330 22317
+ 22486 22318
+ 13243 22338
+ 22488 1
+ 13243 22370
= 22489 22490
spec 22428 22317 22429
spec 22491 22318 22492
* 13330 8519
* 17 8519
+ 22494 22495
* 13243 8572
* 127 8572
+ 22497 22498
= 22499 1
+ 22486 22495
+ 22488 22498
= 22502 22489
= 22498 1
+ 12793 1823
* 127 51
+ 22506 2462
= 22507 22385
refl 22505
law 22509
subst 22508 12793 17 12794 22510
* 127 298
+ 22506 330
= 22512 22513
= 9074 9079
all 22515
spec 74 17 2799
spec 22516 51 22517
spec 22514 127 22518
subst 22504 22505 22318 22511 22519
refl 22501
law 22521
subst 22503 22495 22318 22520 22522
+ 1 22498
= 22499 22524
= 22497 1
* 13330 51
* 13330 127
+ 22527 22528
* 13243 51
* 13243 142
+ 22530 22531
= 22532 1
+ 13330 22528
+ 13243 22531
= 22535 22363
= 22531 1
* 1823 127
* 1 22538
* 2462 142
* 5 22540
= 22541 59
spec 13398 127 13399
refl 22539
law 22544
subst 22542 22538 22316 22543 22545
* 13243 1
* 5 13396
= 22547 22548
spec 85 1823 4037
spec 22549 127 22550
subst 22537 22539 22317 22546 22551
refl 22534
law 22553
subst 22536 22528 22317 22552 22554
+ 1 22531
= 22532 22556
spec 53 13330 2799
refl 22529
law 22559
subst 22557 22527 13330 22558 22560
subst 22533 22534 22486 22555 22561
* 13243 298
+ 22530 22547
= 22563 22564
* 22423 8
* 22423 5
* 22423 1
+ 22567 22568
= 22566 22569
all 22570
spec 74 13330 2799
spec 22571 51 22572
spec 22565 127 22573
subst 22526 22529 22486 22562 22574
refl 22496
law 22576
subst 22525 22494 22486 22575 22577
subst 22500 22501 22487 22523 22578
* 22463 1
+ 22547 330
= 22580 22581
* 22424 1
+ 22568 59
= 22583 22584
all 22585
spec 80 13330 2799
spec 22586 17 22587
spec 22582 8519 22588
subst 22485 22496 22487 22579 22589
subst 22485 22487 22331 22493 22590
refl 22482
law 22592
subst 22484 22476 22331 22591 22593
+ 1 22479
= 22480 22595
= 22478 1
* 64 51
* 64 127
+ 22598 22599
* 3454 51
* 3454 142
+ 22601 22602
= 22603 1
+ 64 22599
+ 3454 22602
= 22606 9620
spec 4036 127 4038
refl 22605
law 22609
subst 22607 22599 22314 22608 22610
+ 1 22602
= 22603 22612
spec 53 64 2799
refl 22600
law 22615
subst 22613 22598 64 22614 22616
subst 22604 22605 22467 22611 22617
* 3454 298
+ 22601 4034
= 22619 22620
* 1823 8
* 1823 5
+ 22623 13368
= 22622 22624
all 22625
spec 74 64 2799
spec 22626 51 22627
spec 22621 127 22628
subst 22597 22600 22467 22618 22629
refl 22477
law 22631
subst 22596 22475 22467 22630 22632
subst 22481 22482 22468 22594 22633
* 22464 1
+ 4034 22580
= 22635 22636
* 9661 1
+ 13368 59
= 22638 22639
all 22640
spec 80 64 2799
spec 22641 22460 22642
spec 22637 8519 22643
subst 22466 22477 22468 22634 22644
subst 22466 22468 22333 22474 22645
* 22461 394
* 22464 434
= 22648 22635
= 434 1
= 1 8584
= 8584 1
= 21909 208
refl 8551
law 22654
subst 22653 8201 127 13948 22655
addS 127 0
law 22657
subst 22652 8551 394 22656 22658
refl 8548
law 22660
subst 22651 8548 394 22659 22661
subst 22650 8548 8519 8862 22662
refl 22647
law 22664
subst 22649 394 8519 22663 22665
* 1 434
= 22326 22667
= 22325 1
+ 64 13330
+ 22670 17
+ 3454 13243
+ 22672 1
+ 3454 22363
= 22673 22674
spec 9664 13330 9665
spec 22675 17 22676
= 22325 6875
= 22324 1
* 1 22373
* 5 25
+ 3454 59
= 22681 22682
spec 73 5 9549
spec 22683 1823 22684
= 22324 59
= 1687 1
= 1687 42
refl 828
law 22689
subst 22688 739 1823 13339 22690
subst 22687 9661 22373 22388 22691
refl 831
law 22693
subst 22686 828 22373 22692 22694
subst 22679 22680 22670 22685 22695
refl 832
law 22697
subst 22678 831 22670 22696 22698
subst 22669 22671 22461 22677 22699
refl 833
law 22701
subst 22668 832 22461 22700 22702
subst 22459 22647 22462 22666 22703
subst 22459 22462 22333 22646 22704
refl 834
law 22706
subst 22458 833 22333 22705 22707
subst 22329 22334 22323 22457 22708
subst 22328 834 22323 22709 22707
+ 22317 22373
+ 13330 22711
+ 22314 22712
+ 64 22713
+ 17 22714
+ 17 2462
+ 22338 22716
+ 13243 22717
+ 22335 22718
+ 3454 22719
+ 127 22720
= 22721 1
+ 17 22713
+ 64 22723
+ 127 22719
+ 3454 22725
= 22726 9620
= 22725 1
+ 17 22712
+ 22314 22729
+ 127 22718
+ 22335 22731
= 22732 22356
= 22731 1
+ 17 22711
+ 13330 22735
+ 127 22717
+ 13243 22737
= 22738 22363
= 22737 1
+ 22317 22374
+ 127 22716
+ 22338 22742
= 22743 22370
refl 22741
law 22745
subst 22744 22374 22319 22379 22746
+ 127 22370
+ 22338 128
= 22748 22749
spec 8580 22317 8581
spec 22750 22373 22751
subst 22740 22741 22320 22747 22752
refl 22736
law 22754
subst 22739 22735 22320 22753 22755
+ 127 22363
+ 13243 128
= 22757 22758
spec 8580 13330 8581
spec 22759 22711 22760
subst 22734 22736 22321 22756 22761
refl 22730
law 22763
subst 22733 22729 22321 22762 22764
+ 127 22356
+ 22335 128
= 22766 22767
spec 8580 22314 8581
spec 22768 22712 22769
subst 22728 22730 22322 22765 22770
refl 22724
law 22772
subst 22727 22723 22322 22771 22773
+ 127 9620
+ 3454 128
= 22775 22776
spec 8580 64 8581
spec 22777 22713 22778
subst 22722 22724 22323 22774 22779
= 22312 128
= 22311 1
+ 1 3457
+ 51 22783
* 22784 22373
+ 5 12972
+ 51 22786
* 22787 22716
= 22788 1
+ 22314 22486
+ 64 22790
+ 22373 22791
+ 22335 22488
+ 3454 22793
+ 22716 22794
= 22795 1
+ 22317 1823
+ 13330 22797
+ 22314 22798
+ 64 22799
+ 5 22800
+ 22338 2462
+ 13243 22802
+ 22335 22803
+ 3454 22804
+ 17 22805
= 22806 1
+ 5 22799
+ 64 22808
+ 17 22804
+ 3454 22810
= 22811 9620
= 22810 1
+ 5 22798
+ 22314 22814
+ 17 22803
+ 22335 22816
= 22817 22356
= 22816 1
+ 5 22797
+ 13330 22820
+ 17 22802
+ 13243 22822
= 22823 22363
+ 17 22370
+ 22338 25
= 22825 22826
spec 9509 22317 9510
spec 22827 1823 22828
refl 22821
law 22830
subst 22824 22820 22711 22829 22831
+ 17 22363
+ 13243 25
= 22833 22834
spec 9509 13330 9510
spec 22835 22797 22836
subst 22819 22821 22712 22832 22837
refl 22815
law 22839
subst 22818 22814 22712 22838 22840
+ 17 22356
+ 22335 25
= 22842 22843
spec 9509 22314 9510
spec 22844 22798 22845
subst 22813 22815 22713 22841 22846
refl 22809
law 22848
subst 22812 22808 22713 22847 22849
+ 17 9620
= 22851 9659
spec 9509 64 9510
spec 22852 22799 22853
subst 22807 22809 22714 22850 22854
+ 1823 22791
+ 5 22856
+ 2462 22794
+ 17 22858
= 22859 25
= 22858 1
+ 1823 22790
+ 64 22862
+ 2462 22793
+ 3454 22864
= 22865 9620
= 22864 1
+ 1823 22486
+ 22314 22868
+ 2462 22488
+ 22335 22870
= 22871 22356
= 22870 1
+ 1823 22317
+ 13330 22874
+ 2462 22338
+ 13243 22876
= 22877 22363
spec 22386 22317 22387
refl 22875
law 22880
subst 22878 22874 22797 22879 22881
+ 2462 22363
+ 13243 22384
= 22883 22884
+ 3294 8
+ 3294 1
+ 5 22887
= 22886 22888
all 22889
spec 34 1823 2799
spec 22890 13330 22891
spec 22885 22317 22892
subst 22873 22875 22798 22882 22893
refl 22869
law 22895
subst 22872 22868 22798 22894 22896
+ 2462 22356
+ 22335 22384
= 22898 22899
spec 22890 22314 22891
spec 22900 22486 22901
subst 22867 22869 22799 22897 22902
refl 22863
law 22904
subst 22866 22862 22799 22903 22905
+ 2462 9620
+ 3454 22384
= 22907 22908
spec 22890 64 22891
spec 22909 22790 22910
subst 22861 22863 22800 22906 22911
refl 22857
law 22913
subst 22860 22856 22800 22912 22914
+ 22716 1
+ 17 22384
= 22916 22917
spec 21655 1823 21656
spec 22918 22791 22919
subst 22796 22857 22801 22915 22920
subst 22796 22801 22714 22855 22921
* 51 22373
* 22783 22373
+ 22923 22924
* 51 22716
* 22786 22716
+ 22926 22927
= 22928 1
+ 22373 22924
+ 22716 22927
= 22931 22916
= 22927 1
+ 22314 22317
+ 22670 22934
+ 22335 22338
+ 22672 22936
= 22937 1
+ 13330 22934
+ 64 22939
+ 13243 22936
+ 3454 22941
= 22942 9620
+ 13243 22356
+ 22335 22363
= 22944 22945
+ 22423 1
+ 5 22947
= 22426 22948
all 22949
spec 34 13330 2799
spec 22950 22314 22951
spec 22946 22317 22952
refl 22940
law 22954
subst 22943 22939 22790 22953 22955
spec 22675 22934 22676
subst 22938 22940 22791 22956 22957
* 3457 22373
+ 22680 22959
* 5 22716
* 12972 22716
+ 22961 22962
= 22963 1
+ 22670 22959
+ 22672 22962
= 22966 22673
= 22962 1
* 3457 5
* 3457 1823
+ 22969 22970
* 12972 17
* 12972 2462
+ 22972 22973
= 22974 1
+ 22314 22970
+ 22335 22973
= 22977 22356
= 22973 1
* 127 1823
* 1 22980
* 142 2462
* 5 22982
= 22983 59
= 22982 1
* 739 127
* 1686 142
= 22987 4708
refl 22986
law 22989
subst 22988 739 1823 13339 22990
= 1 22987
* 142 330
= 13317 22993
spec 4678 17 4679
spec 22994 127 22995
subst 22992 22986 22980 22996 22990
subst 22985 22986 22538 22991 22997
subst 22985 22538 22316 22543 22998
refl 22981
law 23000
subst 22984 22980 22316 22999 23001
spec 13346 1823 13347
subst 22979 22981 22317 23002 23003
refl 22976
law 23005
subst 22978 22970 22317 23004 23006
+ 1 22973
= 22974 23008
= 22972 1
* 1 163
* 5 161
= 23012 59
refl 23011
law 23014
subst 23013 163 7724 10627 23015
spec 13346 5 13347
subst 23010 23011 22314 23016 23017
refl 22971
law 23019
subst 23009 22969 22314 23018 23020
subst 22975 22976 22934 23007 23021
* 12972 25
+ 22972 13344
= 23023 23024
* 1813 8
* 1813 5
* 1813 1
+ 23027 23028
= 23026 23029
all 23030
spec 74 3457 2799
spec 23031 5 23032
spec 23025 1823 23033
subst 22968 22971 22934 23022 23034
refl 22965
law 23036
subst 22967 22959 22934 23035 23037
+ 1 22962
= 22963 23039
refl 22960
law 23041
subst 23040 22680 22670 22685 23042
subst 22964 22965 22935 23038 23043
* 22786 1
+ 59 13344
= 23045 23046
spec 79 3457 21818
spec 23047 22373 23048
subst 22933 22960 22935 23044 23049
subst 22933 22935 22791 22958 23050
refl 22930
law 23052
subst 22932 22924 22791 23051 23053
+ 1 22927
= 22928 23055
= 22926 1
* 51 1823
+ 557 23058
* 51 2462
+ 5679 23060
= 23061 1
+ 5 23058
+ 17 23060
= 23064 25
spec 56 1823 2799
refl 23063
law 23067
subst 23065 23058 1823 23066 23068
+ 1 23060
= 23061 23070
refl 23059
law 23072
subst 23071 557 5 7824 23073
subst 23062 23063 22373 23069 23074
* 51 25
+ 5679 55
= 23076 23077
spec 9581 5 9582
spec 23078 1823 23079
subst 23057 23059 22373 23075 23080
refl 22925
law 23082
subst 23056 22923 22373 23081 23083
subst 22929 22930 22792 23054 23084
* 22787 1
+ 55 23045
= 23086 23087
spec 6892 22783 6893
spec 23088 22373 23089
subst 22789 22925 22792 23085 23090
subst 22789 22792 22714 22922 23091
* 22784 828
* 22787 1687
= 23094 23086
refl 23093
law 23096
subst 23095 828 22373 22692 23097
* 1 1687
= 22311 23099
= 1042 1
+ 22783 51
+ 22786 51
= 23103 1
+ 51 3457
+ 1 23105
spec 8855 3457 8857
+ 3457 51
+ 1 23108
+ 12972 51
+ 5 23110
= 23111 8
+ 12972 1
+ 1 12972
= 23113 23114
spec 15 3457 2799
spec 23115 51 23116
refl 23109
law 23118
subst 23112 23108 23105 23117 23119
+ 22786 1
+ 5 23113
= 23121 23122
spec 22 3457 8868
spec 23123 51 23124
subst 23104 23109 23106 23120 23125
subst 23104 23106 22784 23107 23126
s 22783
= 1 23103
+ 22783 0
s 23130
+ 22786 0
s 23132
= 23133 208
add0 22783
law 23135
refl 23131
law 23137
subst 23134 23130 22783 23136 23138
addS 22783 0
law 23140
subst 23104 23131 23128 23139 23141
refl 23102
law 23143
subst 23129 23102 23128 23142 23144
= 1042 208
= 945 1
* 8519 1
* 8572 5
= 23149 1
+ 55 330
+ 557 1590
= 23152 1
+ 1 330
+ 5 1590
= 23155 8
refl 23154
law 23157
subst 23156 330 3457 13352 23158
+ 1 1590
= 23152 23160
refl 23151
law 23162
subst 23161 55 1 5740 23163
subst 23153 23154 22783 23159 23164
* 8572 1
+ 55 1592
= 23166 23167
spec 6892 127 6893
spec 23168 1 23169
subst 23150 23151 22783 23165 23170
= 945 64
refl 695
law 23173
subst 23172 394 8519 22663 23174
subst 23147 23148 22783 23171 23175
refl 827
law 23177
subst 23146 695 22783 23176 23178
subst 23101 23128 23102 23145 23179
subst 23101 23102 22784 23127 23180
refl 829
law 23182
subst 23100 827 22784 23181 23183
subst 22782 23093 22785 23098 23184
subst 22782 22785 22714 23092 23185
refl 830
law 23187
subst 22781 829 22714 23186 23188
subst 22313 22715 22323 22780 23189
subst 22313 22323 834 22710 23190
gen 23191
gen 23192
gen 23193
gen 23194
mp 839 22310 23195
intro 23196
imp 806 21131
all 23198
imp 23199 89
all 23200
imp 23201 89
imp 219 23202
all 23203
spec 23203 1 2799
spec 107 1 2799
mp 107 23205 23206
intro 23207
imp 694 21131
all 23209
imp 23210 89
all 23211
imp 23212 89
imp 317 23213
imp 23203 23214
all 23215
imp 2812 817
all 23217
imp 23218 89
all 23219
imp 23220 89
imp 112 23221
ind 23203
s 7728
* 23224 1
* 577 0
s 23226
= 23225 23227
imp 23228 89
all 23229
imp 23230 89
imp 2812 23231
all 23232
spec 23219 0 2799
mp 23233 23234 2840
intro 23235
intro 23236
mp 23222 23223 23237
spec 20376 5 20377
mp 117 23239 11117
mp 317 23240 2799
mp 219 2799 23241
* 19872 17
s 23243
= 21141 23244
imp 23245 89
all 23246
imp 23247 89
imp 13546 23248
all 23249
imp 23250 89
all 23251
imp 23252 89
= 7582 21335
imp 23254 89
all 23255
imp 23256 89
imp 23257 89
all 23258
* 896 5
= 23260 21346
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 1654 23267
imp 21282 23268
imp 19870 23269
imp 13608 23270
imp 14451 1243
imp 302 23272
all 23273
* 1061 5
s 21371
= 23275 23276
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 317 23283
imp 13533 23284
imp 23274 23285
imp 3147 23286
all 23287
imp 754 1137
imp 302 23289
all 23290
* 1094 5
* 19171 1
s 23293
= 23292 23294
imp 23295 89
all 23296
imp 23297 89
imp 23298 89
all 23299
imp 23300 89
imp 317 23301
imp 766 23302
imp 23291 23303
imp 13671 23304
all 23305
all 23306
spec 787 127 2799
spec 23307 17 23308
spec 23288 17 23309
spec 23271 5 23310
mp 750 23311 2799
mp 762 23312 2799
spec 107 17 2799
mp 13431 23313 23314
mp 1116 23315 2799
* 21476 17
s 23317
= 21504 23318
imp 23319 89
all 23320
imp 23321 89
imp 16588 23322
all 23323
imp 23324 89
all 23325
imp 23326 89
= 7 1165
imp 23328 89
all 23329
imp 23330 89
* 20129 1
* 20160 17
s 23333
= 23332 23334
imp 23335 89
all 23336
imp 23337 89
imp 23331 23338
all 23339
imp 23340 89
all 23341
imp 23342 89
* 142 23318
+ 23344 17
* 21476 23345
s 23346
= 21504 23347
imp 23348 89
all 23349
imp 23350 89
imp 16588 23351
all 23352
* 17 21335
+ 23354 1
spec 23341 23355 2799
* 1094 1
= 23357 5
imp 23358 89
all 23359
imp 23360 89
s 21577
* 21190 23362
* 127 23362
+ 23364 5
* 19872 23365
s 23366
= 1 23347
* 21476 1
s 23369
* 142 23370
+ 23371 1
* 21476 23372
s 23373
* 21478 23370
= 23374 23375
* 20160 1
s 23377
* 5 23378
+ 23379 1
* 20160 23380
s 23381
* 20160 5
s 23383
* 23384 23378
= 23382 23385
all 23386
spec 798 19872 2799
spec 23387 127 23388
spec 23376 5 23389
refl 23367
law 23391
subst 23368 23367 23363 23390 23392
imp 2502 89
* 21478 23318
= 21504 23395
imp 23396 89
all 23397
imp 23398 89
* 20160 755
s 23400
= 23357 23401
imp 23402 89
all 23403
imp 23404 89
* 23401 5
= 23357 23406
imp 23407 89
all 23408
imp 23409 89
imp 23405 23410
= 21428 17
imp 23412 89
all 23413
imp 23414 89
= 21428 69
imp 23416 89
all 23417
imp 23418 89
imp 23415 23419
all 23420
* 208 591
s 23422
spec 671 23423 2799
spec 23421 21190 23424
spec 23411 23362 23425
= 23332 23401
imp 23427 89
all 23428
imp 23429 89
imp 9825 23430
spec 23431 1 2799
spec 225 1 2799
spec 224 142 23433
spec 246 142 13547
mp 16588 23435 2799
mp 19317 23434 23436
mp 23394 23437 2799
mp 1695 23432 23438
mp 21508 23426 23439
mp 23399 2799 23440
intro 23441
* 20160 127
s 23443
* 23401 23444
= 23332 23445
imp 23446 89
all 23447
imp 23448 89
subst 261 1 142 2799 5653
* 1165 1066
s 23451
* 23452 1
= 23453 5
imp 23454 89
all 23455
imp 23456 89
* 23362 21190
= 1 23395
* 21478 1
* 1 21478
= 23460 23461
spec 66 21190 2799
spec 23462 23362 23463
refl 23363
law 23465
subst 23459 23363 23458 23464 23466
* 19141 1
= 23468 23318
imp 23469 89
all 23470
imp 23471 89
= 23453 23444
imp 23473 89
all 23474
imp 23475 89
* 23444 5
= 23453 23477
imp 23478 89
all 23479
imp 23480 89
imp 23476 23481
* 1379 1099
s 23483
* 23484 1
= 23485 17
imp 23486 89
all 23487
imp 23488 89
= 23485 69
imp 23490 89
all 23491
imp 23492 89
imp 23489 23493
all 23494
spec 671 19113 2799
spec 23495 23362 23496
spec 23482 21190 23497
* 19113 17
= 23499 23362
spec 23470 17 2799
mp 23500 23501 2799
intro 23502
mp 23472 23498 23503
subst 23457 23458 23363 23467 23504
subst 23449 142 1 23450 23505
mp 23399 2799 23506
intro 23507
mp 23394 23442 23508
intro 23509
dne 23510
subst 23361 23363 23367 23393 23511
intro 23512
gen 23513
mp 23353 23356 23514
intro 23515
mp 23343 2799 23516
intro 23517
gen 23518
mp 23256 2799 23519
intro 23520
dne 23521
mp 23327 2799 23522
intro 23523
gen 23524
mp 23259 23316 23525
intro 23526
dne 23527
mp 23253 2799 23528
intro 23529
gen 23530
mp 23201 23242 23531
intro 23532
dne 23533
intro 23534
intro 23535
gen 23536
mp 23216 23238 23537
mp 23204 23208 23538
intro 23539
intro 23540
gen 23541
gen 23542
mp 826 23197 23543
intro 23544
* 17 10212
+ 23546 5
* 127 23547
s 23548
= 23549 1
* 5 470
* 1 23551
+ 4800 3454
+ 23552 23553
+ 51 23554
s 739
* 23556 10212
= 1 23557
= 23557 1
+ 51 3454
* 23560 10214
+ 51 1823
* 23562 10645
= 23563 1
+ 23552 3454
+ 10214 23565
* 5 22316
+ 23567 1823
+ 10645 23568
= 23569 1
+ 4800 23565
+ 51 23571
+ 7724 23568
+ 51 23573
= 23574 298
+ 23567 1
+ 7724 23576
+ 23567 10219
= 23577 23578
+ 1818 8
= 23580 10657
all 23581
spec 34 4800 2799
spec 23582 23552 23583
spec 23579 3454 23584
refl 23572
law 23586
subst 23575 23571 23554 23585 23587
+ 10645 1
= 23589 10551
spec 9522 4800 9523
spec 23590 23565 23591
subst 23570 23572 23555 23588 23592
* 51 10214
* 3454 10214
+ 23594 23595
* 51 10645
* 1823 10645
+ 23597 23598
= 23599 1
+ 10214 23595
+ 10645 23598
= 23602 23589
= 23598 1
+ 3454 23552
= 6849 6881
spec 15 3454 2799
spec 23606 23552 23607
* 3454 4800
+ 22601 23609
* 1823 51
* 1823 7724
+ 23611 23612
= 23613 1
+ 3454 23609
+ 1823 23612
= 23616 6849
= 23612 1
* 1 470
* 5 23619
* 5 22315
* 17 23621
= 23622 1
* 64 470
spec 4036 470 4038
* 59 470
* 69 22315
* 1 22315
= 23627 23628
refl 23626
law 23630
subst 23629 59 64 5610 23631
= 1 23627
spec 13258 1 13259
spec 84 470 23634
subst 23633 23626 23620 23635 23631
subst 23623 23626 23624 23632 23636
subst 23623 23624 23552 23625 23637
* 17 4800
* 5 23639
* 127 7724
* 17 23641
= 23642 70
= 23641 1
* 4800 17
spec 13375 17 13376
* 70 17
* 163 127
= 23648 3457
refl 23647
law 23650
subst 23649 70 4800 10226 23651
= 1 23648
spec 13257 17 13386
subst 23653 23647 23639 23654 23651
subst 23644 23647 23645 23652 23655
subst 23644 23645 23619 23646 23656
refl 23640
law 23658
subst 23643 23639 23619 23657 23659
spec 15359 4800 15360
subst 23618 23640 23620 23660 23661
subst 23618 23620 23552 23638 23662
refl 23615
law 23664
subst 23617 23609 23552 23663 23665
+ 1 23612
= 23613 23667
spec 53 3454 2799
refl 23610
law 23670
subst 23668 22601 3454 23669 23671
subst 23614 23615 23605 23666 23672
* 1823 298
+ 23611 13368
= 23674 23675
* 2462 8
+ 13245 13396
= 23677 23678
all 23679
spec 74 3454 2799
spec 23680 51 23681
spec 23676 4800 23682
subst 23604 23610 23605 23673 23683
subst 23604 23605 23565 23608 23684
refl 23601
law 23686
subst 23603 23595 23565 23685 23687
+ 1 23598
= 23599 23689
= 23597 1
* 51 4800
+ 350 23692
* 51 7724
+ 350 23694
= 23695 1
+ 51 23692
+ 51 23694
= 23698 298
spec 56 4800 2799
refl 23697
law 23701
subst 23699 23692 4800 23700 23702
+ 1 23694
= 23695 23704
refl 23693
law 23706
subst 23705 350 51 9570 23707
subst 23696 23697 10214 23703 23708
spec 9577 4800 9583
subst 23691 23693 10214 23709 23710
refl 23596
law 23712
subst 23690 23594 10214 23711 23713
subst 23600 23601 23566 23688 23714
* 23562 1
+ 55 13368
= 23716 23717
spec 6892 3454 6893
spec 23718 10214 23719
subst 23564 23596 23566 23715 23720
subst 23564 23566 23555 23593 23721
* 23560 789
* 23562 10212
= 23724 23716
refl 23723
law 23726
subst 23725 789 10214 10257 23727
* 1 10212
= 23557 23729
= 23556 1
+ 3454 51
spec 23606 51 23607
s 3454
+ 1823 51
= 1 23735
= 23735 1
+ 3454 0
s 23738
+ 1823 0
s 23740
= 23741 208
add0 3454
law 23743
refl 23739
law 23745
subst 23742 23738 3454 23744 23746
addS 3454 0
law 23748
subst 23737 23739 23734 23747 23749
refl 23732
law 23751
subst 23736 23732 23734 23750 23752
= 23556 208
refl 794
law 23755
subst 23754 69 3454 12647 23756
subst 23731 23734 23732 23753 23757
subst 23731 23732 23560 23733 23758
refl 795
law 23760
subst 23730 794 23560 23759 23761
subst 23559 23723 23561 23728 23762
subst 23559 23561 23555 23722 23763
subst 23558 795 23555 23764 23761
+ 23554 51
+ 7724 1823
+ 23567 23767
+ 23768 51
= 23769 1
+ 51 23553
+ 23552 23771
+ 23567 298
+ 51 23576
= 23773 23774
* 17 22337
+ 23776 8
+ 23776 1
+ 5 23778
= 23777 23779
all 23780
spec 34 23552 2799
spec 23781 51 23782
spec 23775 23553 23783
+ 23553 51
+ 23552 23785
+ 23767 51
+ 23567 23787
= 23788 23576
= 23787 1
+ 4800 23560
= 10545 10551
spec 23582 51 23583
spec 23792 3454 23793
+ 4800 23732
+ 7724 23735
= 23796 10219
refl 23795
law 23798
subst 23797 23732 23560 23733 23799
+ 23767 1
+ 7724 6849
= 23801 23802
+ 10552 1
= 23804 23580
all 23805
spec 23 4800 2799
spec 23806 3454 23807
spec 23803 51 23808
subst 23790 23795 23791 23800 23809
subst 23790 23791 23771 23794 23810
refl 23786
law 23812
subst 23789 23785 23771 23811 23813
+ 23768 1
+ 23567 23801
= 23815 23816
+ 23776 5
+ 23818 1
= 23819 23777
all 23820
spec 23 23552 2799
spec 23821 23553 23822
spec 23817 51 23823
subst 23770 23786 23772 23814 23824
subst 23770 23772 23555 23784 23825
s 23554
= 1 23769
+ 23554 0
s 23829
+ 23768 0
s 23831
= 23832 208
add0 23554
law 23834
refl 23830
law 23836
subst 23833 23829 23554 23835 23837
addS 23554 0
law 23839
subst 23770 23830 23827 23838 23840
refl 23766
law 23842
subst 23828 23766 23827 23841 23843
= 23549 208
= 23548 1
+ 3455 5
+ 1 23847
* 17 23848
+ 3458 17
+ 5 23850
* 127 23851
= 23852 1
* 17 23847
+ 70 23854
* 127 23850
+ 163 23856
= 23857 1
+ 4800 23854
+ 7724 23856
= 23860 10219
= 23856 1
* 17 3455
+ 23863 69
* 127 3458
+ 23865 739
= 23866 1
+ 23552 69
+ 23567 739
= 23869 23576
refl 23868
law 23871
subst 23870 69 3454 12647 23872
+ 1 739
= 23866 23874
= 23865 1
* 17 3454
* 1 23877
* 5 22980
= 23879 59
= 22980 1
* 3454 17
spec 15359 17 15360
* 69 17
= 22986 3457
refl 23884
law 23886
subst 23885 69 3454 12647 23887
= 1 22986
spec 15369 17 15370
subst 23889 23884 23877 23890 23887
subst 23881 23884 23882 23888 23891
subst 23881 23882 23551 23883 23892
refl 23878
law 23894
subst 23880 23877 23551 23893 23895
* 4800 3454
spec 13375 3454 13376
* 70 3454
* 163 1823
= 23900 13330
refl 23899
law 23902
subst 23901 70 4800 10226 23903
= 1 23900
spec 13257 3454 13386
subst 23905 23899 23863 23906 23903
subst 23876 23899 23897 23904 23907
subst 23876 23897 23878 23898 23908
subst 23876 23878 23552 23896 23909
refl 23864
law 23911
subst 23875 23863 23552 23910 23912
subst 23867 23868 23565 23873 23913
+ 3458 1
* 127 23915
+ 23865 330
= 23916 23917
spec 22516 3455 22517
spec 23918 5 23919
subst 23862 23864 23565 23914 23920
refl 23859
law 23922
subst 23861 23854 23565 23921 23923
+ 1 23856
= 23857 23925
refl 23855
law 23927
subst 23926 70 4800 10226 23928
subst 23858 23859 23571 23924 23929
spec 22516 1 22517
spec 21760 23847 23931
subst 23853 23855 23571 23930 23932
subst 23853 23571 23554 23585 23933
= 23548 330
= 23547 1
+ 23847 1
+ 23850 5
= 23938 1
+ 3455 13
+ 3458 8
+ 5 23915
= 23941 23942
* 17 2462
+ 23944 8
+ 23944 1
+ 5 23946
= 23945 23947
all 23948
spec 34 3455 2799
spec 23949 1 23950
spec 23943 5 23951
+ 3455 8
+ 3458 18
= 23954 23915
refl 23953
law 23956
subst 23955 8 13 9646 23957
+ 23850 1
+ 3458 25
= 23959 23960
+ 23944 5
+ 23962 1
= 23963 23945
all 23964
spec 23 3455 2799
spec 23965 5 23966
spec 23961 1 23967
subst 23939 23953 23940 23958 23968
subst 23939 23940 23848 23952 23969
= 23547 13
= 23546 1
* 5 10214
* 17 10645
= 23974 1
+ 5 3455
spec 6901 3455 6902
* 5 4800
+ 9539 23978
* 17 7724
+ 12793 23980
= 23981 1
+ 5 23978
+ 17 23980
= 23984 25
= 23980 1
* 64 17
* 59 17
* 69 127
= 23989 3457
refl 23988
law 23991
subst 23990 59 64 5610 23992
= 1 23989
spec 84 17 23634
subst 23994 23988 23978 23995 23992
subst 23986 23988 23987 23993 23996
subst 23986 23987 3455 4039 23997
refl 23983
law 23999
subst 23985 23978 3455 23998 24000
+ 1 23980
= 23981 24002
refl 23979
law 24004
subst 24003 9539 5 21770 24005
subst 23982 23983 23976 24001 24006
spec 21777 4800 21778
subst 23975 23979 23976 24007 24008
subst 23975 23976 23847 23977 24009
= 23546 70
refl 790
law 24012
subst 24011 789 10214 10257 24013
subst 23972 23973 23847 24010 24014
refl 791
law 24016
subst 23971 790 23847 24015 24017
subst 23936 23937 23848 23970 24018
refl 792
law 24020
subst 23935 791 23848 24019 24021
subst 23846 23849 23554 23934 24022
refl 793
law 24024
subst 23845 792 23554 24023 24025
subst 23550 23827 23766 23844 24026
subst 23550 23766 23555 23826 24027
subst 23550 23555 795 23765 24028
gen 24029
gen 24030
gen 24031
mp 799 23545 24032
intro 24033
* 18248 5
* 19113 1
s 24036
= 24035 24037
imp 24038 89
all 24039
imp 24040 89
imp 24041 89
all 24042
imp 24043 89
= 58 755
imp 24045 89
all 24046
spec 19869 208 2799
spec 655 1 2799
mp 655 24048 24049
= 128 142
imp 24051 89
all 24052
imp 24053 89
spec 13554 127 13555
= 11530 17
spec 804 5 2799
+ 183 5
= 1 24058
= 24058 1
+ 6871 5
= 24061 1
spec 9519 1 9524
subst 24062 8854 9609 9649 24063
= 24058 13
refl 7
law 24066
subst 24065 6 6869 6923 24067
subst 24060 9520 9609 24064 24068
subst 24059 7 9609 24069 24067
subst 11533 9609 7 24070 11540
subst 11533 7 17 2799 24071
mp 24056 24057 24072
intro 24073
mp 806 24055 24074
mp 24054 24075 2799
mp 1654 24050 24076
* 20011 5
s 23468
= 24078 24079
imp 24080 89
all 24081
imp 24082 89
imp 24083 89
all 24084
imp 24085 89
* 18248 1
* 18247 18247
* 18247 24088
s 24089
= 24087 24090
imp 24091 89
all 24092
= 298 18247
imp 24094 89
all 24095
imp 24096 89
spec 737 767 2799
= 298 945
imp 24099 89
all 24100
imp 24101 89
imp 302 24102
imp 14400 24103
spec 663 183 2799
spec 24104 755 24105
mp 14396 24106 21313
mp 3147 24107 2799
mp 24097 24098 24108
* 940 1066
s 24110
* 24111 5
s 23453
= 24112 24113
imp 24114 89
all 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
* 434 17
* 434 20010
* 24121 24122
+ 24123 5
* 20011 24124
= 24125 24079
imp 24126 89
all 24127
imp 24128 89
* 394 18247
* 3250 24130
+ 24131 1
spec 24118 24132 2799
* 18248 24132
* 19113 24131
s 24135
= 24134 24136
spec 24127 24131 2799
= 24125 1
* 18248 24131
+ 24140 24087
* 20011 24123
+ 24142 24078
= 24143 1
+ 24140 24090
* 20010 20010
* 20010 24146
s 24147
+ 24142 24148
= 24149 1
* 895 24131
s 24151
+ 24140 24152
* 19051 24123
s 24154
+ 24142 24155
= 24156 1
+ 18248 895
* 24158 24131
s 24159
+ 20011 19051
* 24161 24123
s 24162
* 1 24123
s 24164
= 24163 24165
= 1 19141
= 19141 1
+ 394 183
* 24169 591
s 24170
+ 434 394
* 24172 901
s 24173
= 24174 1
+ 18247 895
s 24176
= 1 24161
+ 20011 1
+ 20010 1
s 24180
= 24179 24181
spec 11 18247 2799
spec 24182 895 24183
refl 24158
law 24185
subst 24178 24158 24177 24184 24186
= 24174 208
* 24172 1
+ 948 695
= 24189 24190
+ 940 5
* 24192 1
+ 20595 59
= 24193 24194
all 24195
spec 80 394 2799
spec 24196 183 24197
spec 24191 591 24198
refl 24171
law 24200
subst 24188 24170 24176 24199 24201
subst 24175 24177 24158 24187 24202
s 3309
= 19141 24204
+ 394 17
s 24206
= 1 24172
addS 394 17
law 24209
refl 24169
law 24211
subst 24208 24169 24207 24210 24212
= 940 208
+ 434 127
= 1 24215
refl 24206
law 24217
subst 24216 24206 142 2799 24218
refl 434
law 24220
subst 24214 142 24206 24219 24221
subst 21905 24207 24169 24213 24222
refl 19113
law 24224
subst 24205 434 24169 24223 24225
subst 24168 24171 24158 24203 24226
subst 24167 19113 24158 24227 24225
refl 24160
law 24229
subst 24166 24158 19113 24228 24230
+ 24140 24151
s 24232
+ 24142 24154
s 24234
= 24235 208
= 1 24162
* 24161 1
* 20011 1
* 19051 1
+ 24239 24240
= 24238 24241
+ 24111 5
* 24243 1
* 24111 1
+ 24245 59
= 24244 24246
all 24247
spec 80 18248 2799
spec 24248 895 24249
spec 24242 24131 24250
refl 24159
law 24252
subst 24237 24159 24232 24251 24253
refl 24233
law 24255
subst 24236 24232 24159 24254 24256
addS 24140 24151
law 24258
subst 24157 24233 24160 24257 24259
subst 24157 24160 24136 24231 24260
+ 24142 208
= 24149 24262
= 1 24154
= 24154 1
* 183 3250
* 591 24130
* 24266 24267
* 901 24122
* 1 24269
= 24270 24147
* 394 24121
= 1 24272
= 24272 1
* 394 14472
* 394 17
* 434 24276
= 24277 948
refl 24275
law 24279
subst 24278 14472 591 2799 24280
+ 3458 7724
+ 3454 24282
+ 5 24283
= 1 24277
= 24277 1
* 8519 9491
* 8572 22318
= 24288 1
+ 9491 24282
+ 22318 1
+ 17 6849
= 24291 24292
spec 21655 3454 21656
spec 24293 24282 24294
* 51 9491
* 127 9491
+ 24296 24297
* 51 22318
* 142 22318
+ 24299 24300
= 24301 1
+ 9491 24297
+ 22318 24300
= 24304 24291
= 24300 1
+ 7724 3458
spec 10557 3458 10558
* 127 3454
+ 163 24309
* 142 1823
+ 161 24311
= 24312 1
+ 7724 24309
+ 1818 24311
= 24315 10555
= 24311 1
* 5 739
* 17 1686
= 24319 70
refl 24318
law 24321
subst 24320 739 1823 13339 24322
* 7724 17
spec 13254 17 13260
* 163 17
* 161 127
= 24327 3457
refl 24326
law 24329
subst 24328 163 7724 10627 24330
= 1 24327
spec 13269 17 13270
subst 24332 24326 24309 24333 24330
subst 24317 24326 24324 24331 24334
subst 24317 24324 24318 24325 24335
subst 24317 24318 3458 24323 24336
refl 24314
law 24338
subst 24316 24309 3458 24337 24339
+ 1 24311
= 24312 24341
refl 24310
law 24343
subst 24342 163 7724 10627 24344
subst 24313 24314 24307 24340 24345
* 142 25
+ 161 1592
= 24347 24348
* 755 8
+ 1557 1559
= 24350 24351
all 24352
spec 74 127 2799
spec 24353 5 24354
spec 24349 3454 24355
subst 24306 24310 24307 24346 24356
subst 24306 24307 24282 24308 24357
refl 24303
law 24359
subst 24305 24297 24282 24358 24360
+ 1 24300
= 24301 24362
= 24299 1
* 51 3454
+ 557 24365
+ 5679 23058
= 24367 1
+ 5 24365
+ 17 23058
= 24370 25
spec 56 3454 2799
refl 24369
law 24373
subst 24371 24365 3454 24372 24374
+ 1 23058
= 24367 24376
refl 24366
law 24378
subst 24377 557 5 7824 24379
subst 24368 24369 9491 24375 24380
spec 23078 3454 23079
subst 24364 24366 9491 24381 24382
refl 24298
law 24384
subst 24363 24296 9491 24383 24385
subst 24302 24303 24290 24361 24386
spec 23168 9491 23169
subst 24289 24298 24290 24387 24388
subst 24289 24290 24284 24295 24389
* 8519 14472
* 8572 24276
= 24392 23166
= 24276 1
* 6871 5
* 8519 17
= 24396 1
+ 557 69
+ 5679 739
= 24399 1
+ 5 69
+ 17 739
= 24402 25
refl 24401
law 24404
subst 24403 69 3454 12647 24405
= 24399 23874
refl 24398
law 24408
subst 24407 557 5 7824 24409
subst 24400 24401 9491 24406 24410
= 23148 23151
spec 6892 17 6893
spec 24412 5 24413
subst 24397 24398 9491 24411 24414
= 24276 4800
refl 14472
law 24417
subst 24416 183 6871 8562 24418
subst 24394 24395 9491 24415 24419
refl 24391
law 24421
subst 24393 14472 9491 24420 24422
* 1 24276
= 24277 24424
subst 24425 394 8519 22663 24280
subst 24286 24391 24287 24423 24426
subst 24286 24287 24284 24390 24427
subst 24285 24275 24284 24428 24280
+ 5 7724
* 6871 24430
+ 17 1818
* 8519 24432
= 24433 1
+ 3454 3458
+ 24430 24435
+ 1823 23944
+ 24432 24437
= 24438 1
+ 7724 24435
+ 5 24440
+ 1818 24437
+ 17 24442
= 24443 25
= 24442 1
+ 3454 24307
+ 1818 23944
+ 1823 24447
= 24448 6849
refl 24446
law 24450
subst 24449 24307 24282 24308 24451
+ 1818 6849
+ 1823 10555
= 24453 24454
spec 10570 3454 10571
spec 24455 3458 24456
subst 24445 24446 24283 24452 24457
refl 24441
law 24459
subst 24444 24440 24283 24458 24460
+ 24432 1
+ 17 10555
= 24462 24463
spec 21655 7724 21656
spec 24464 24435 24465
subst 24439 24441 24284 24461 24466
* 51 24430
* 17 24430
+ 24468 24469
* 51 24432
* 127 24432
+ 24471 24472
= 24473 1
+ 24430 24469
+ 24432 24472
= 24476 24462
= 24472 1
+ 69 23980
* 127 1818
+ 739 24480
= 24481 1
+ 3454 23980
+ 1823 24480
= 24484 6849
= 24480 1
* 3454 127
spec 15359 127 15360
* 739 142
= 24489 4708
refl 23989
law 24491
subst 24490 69 3454 12647 24492
= 1 24489
spec 15369 127 15370
subst 24494 23989 23980 24495 24492
subst 24486 23989 24487 24493 24496
subst 24486 24487 3458 24488 24497
refl 24483
law 24499
subst 24485 23980 3458 24498 24500
+ 1 24480
= 24481 24502
refl 24479
law 24504
subst 24503 69 3454 12647 24505
subst 24482 24483 24435 24501 24506
* 127 25
+ 739 330
= 24508 24509
spec 22516 5 22517
spec 24510 7724 24511
subst 24478 24479 24435 24507 24512
refl 24475
law 24514
subst 24477 24469 24435 24513 24515
+ 1 24472
= 24473 24517
= 24471 1
+ 557 23694
* 51 1818
+ 5679 24521
= 24522 1
+ 5 23694
+ 17 24521
= 24525 25
spec 56 7724 2799
refl 24524
law 24528
subst 24526 23694 7724 24527 24529
+ 1 24521
= 24522 24531
refl 24520
law 24533
subst 24532 557 5 7824 24534
subst 24523 24524 24430 24530 24535
spec 23078 7724 23079
subst 24519 24520 24430 24536 24537
refl 24470
law 24539
subst 24518 24468 24430 24538 24540
subst 24474 24475 24436 24516 24541
spec 24412 24430 24413
subst 24434 24470 24436 24542 24543
subst 24434 24436 24284 24467 24544
* 6871 3250
* 8519 24121
= 24547 23148
= 24121 1
* 8519 5
* 8572 17
= 24551 1
+ 557 163
+ 5679 161
= 24554 1
+ 5 163
+ 17 161
= 24557 25
refl 24556
law 24559
subst 24558 163 7724 10627 24560
+ 1 161
= 24554 24562
refl 24553
law 24564
subst 24563 557 5 7824 24565
subst 24555 24556 24430 24561 24566
spec 23168 5 23169
subst 24552 24553 24430 24567 24568
= 24121 4800
refl 3250
law 24571
subst 24570 394 8519 22663 24572
subst 24549 24550 24430 24569 24573
refl 24546
law 24575
subst 24548 3250 24430 24574 24576
* 1 24121
= 24272 24578
refl 24266
law 24580
subst 24579 183 6871 8562 24581
subst 24274 24546 24431 24577 24582
subst 24274 24431 24284 24545 24583
subst 24274 24284 24275 24429 24584
subst 24274 24275 18247 24281 24585
subst 24273 24266 18247 24586 24581
* 20010 1
= 24588 24147
= 1 24269
= 24269 1
* 591 394
* 24592 18247
* 901 434
* 24594 20010
* 1 20010
= 24595 24596
spec 3338 394 3339
refl 24593
law 24599
subst 24597 24592 18247 24598 24600
= 1 24595
* 24594 1
* 901 948
= 24603 24604
spec 3388 394 3389
spec 24605 18247 24606
subst 24602 24593 24267 24607 24600
subst 24591 24593 24088 24601 24608
refl 24267
law 24610
subst 24590 24267 24088 24609 24611
refl 24089
law 24613
subst 24589 24088 24267 24612 24614
subst 24271 18247 24266 24587 24615
* 24121 1
* 19051 24617
* 24272 3337
= 24618 24619
* 19097 59
* 945 3764
= 24621 24622
all 24623
* 17110 59
* 1303 70
= 24625 24626
all 24627
all 24628
spec 745 183 2799
spec 24629 591 24630
spec 24624 3250 24631
spec 24620 24130 24632
subst 24265 24268 24089 24616 24633
refl 24151
law 24635
subst 24264 24151 24089 24634 24636
refl 24145
law 24638
subst 24263 24089 24151 24637 24639
subst 24150 24153 24136 24261 24640
+ 24142 1
= 24143 24642
refl 24141
law 24644
subst 24643 24087 24090 2799 24645
subst 24144 24145 24136 24641 24646
+ 24123 1
* 20011 24648
+ 24142 24239
= 24649 24650
* 24111 8
+ 24112 24245
= 24652 24653
all 24654
spec 74 18248 2799
spec 24655 24131 24656
spec 24651 1 24657
subst 24139 24141 24136 24647 24658
mp 24137 24138 24659
intro 24660
mp 24129 24133 24661
intro 24662
mp 24120 2799 24663
intro 24664
gen 24665
mp 24093 24109 24666
intro 24667
dne 24668
mp 24086 2799 24669
intro 24670
gen 24671
mp 24047 24077 24672
intro 24673
dne 24674
mp 24044 2799 24675
intro 24676
gen 24677
mp 316 2799 24678
intro 24679
dne 24680
intro 24681
intro 24682
intro 24683
intro 24684
gen 24685
gen 24686
gen 24687
gen 24688
mp 788 24034 24689
intro 24690
* 1686 69
= 24692 1
* 127 83
* 127 69
* 142 24695
= 24696 1
* 127 4035
* 161 163
= 1 24699
spec 13269 70 13270
refl 741
law 24702
subst 24700 741 24698 24701 24703
= 24696 1592
= 24695 1
* 17 163
= 1 24707
= 24707 1
= 24707 70
refl 4035
law 24711
subst 24710 70 4800 10226 24712
subst 24709 23978 3455 23998 24713
subst 24708 4035 3455 24714 24712
* 17 64
= 24309 1
* 1 69
= 24318 59
refl 24718
law 24720
subst 24719 69 3454 12647 24721
* 4800 5
spec 13375 5 13376
* 70 5
= 24326 4800
refl 24725
law 24727
subst 24726 70 4800 10226 24728
= 1 24326
spec 13257 5 13386
subst 24730 24725 24716 24731 24728
subst 24717 24725 24723 24729 24732
subst 24717 24723 24718 24724 24733
subst 24717 24718 3455 24722 24734
= 24695 330
refl 83
law 24737
subst 24736 59 64 5610 24738
subst 24706 24716 3455 24735 24739
subst 24706 3455 4035 24715 24740
refl 24694
law 24742
subst 24705 83 4035 24741 24743
subst 24697 24698 741 24704 24744
spec 22994 59 22995
subst 24693 24694 741 24745 24746
gen 24747
gen 24748
gen 24749
gen 24750
mp 746 24691 24751
intro 24752
* 17 470
s 24754
= 14475 24755
imp 24756 89
all 24757
imp 24758 89
s 59
* 6 24760
= 24761 732
spec 24757 24760 2799
s 64
* 208 24764
* 1 1
* 1 24766
s 24767
= 24765 24768
* 6 5
s 24770
* 599 24771
= 24772 1
+ 24766 24767
+ 24766 24774
+ 24766 24775
+ 1 24776
+ 1 24777
+ 1 24778
+ 51 24779
+ 51 24780
* 208 208
* 208 24782
s 24783
* 6 368
s 24785
= 1 24786
= 24786 1
+ 24780 51
+ 365 731
+ 365 24790
+ 365 24791
+ 5 24792
+ 5 24793
+ 5 24794
+ 51 24795
+ 24796 51
= 24797 1
+ 24779 51
+ 51 24799
+ 24795 51
+ 51 24801
= 24802 298
= 24801 1
+ 51 24778
+ 1 24805
spec 8855 24778 8857
+ 24778 51
+ 1 24808
+ 24794 51
+ 5 24810
= 24811 8
= 24810 1
+ 51 24777
+ 1 24814
spec 8855 24777 8857
+ 24777 51
+ 1 24817
+ 24793 51
+ 5 24819
= 24820 8
= 24819 1
+ 51 24776
+ 1 24823
spec 8855 24776 8857
+ 24776 51
+ 1 24826
+ 24792 51
+ 5 24828
= 24829 8
= 24828 1
+ 51 24775
+ 24766 24832
+ 365 298
+ 51 374
= 24834 24835
+ 470 8
+ 5 471
= 24837 24838
all 24839
spec 34 24766 2799
spec 24840 51 24841
spec 24836 24775 24842
+ 24775 51
+ 24766 24844
+ 24791 51
+ 365 24846
= 24847 374
= 24846 1
+ 51 24774
+ 24766 24850
spec 24836 24774 24842
+ 24774 51
+ 24766 24853
+ 24790 51
+ 365 24855
= 24856 374
= 24855 1
+ 51 24767
+ 24766 24859
spec 24836 24767 24842
+ 24767 51
+ 24766 24862
+ 731 51
+ 365 24864
= 24865 374
+ 731 1
+ 1 731
= 24867 24868
spec 15 24767 2799
spec 24869 51 24870
refl 24863
law 24872
subst 24866 24862 24859 24871 24873
+ 24790 1
+ 365 24867
= 24875 24876
+ 470 5
+ 24878 1
= 24879 24837
all 24880
spec 23 24766 2799
spec 24881 24767 24882
spec 24877 51 24883
subst 24858 24863 24860 24874 24884
subst 24858 24860 24850 24861 24885
refl 24854
law 24887
subst 24857 24853 24850 24886 24888
+ 24791 1
+ 365 24875
= 24890 24891
spec 24881 24774 24882
spec 24892 51 24893
subst 24849 24854 24851 24889 24894
subst 24849 24851 24832 24852 24895
refl 24845
law 24897
subst 24848 24844 24832 24896 24898
+ 24792 1
+ 365 24890
= 24900 24901
spec 24881 24775 24882
spec 24902 51 24903
subst 24831 24845 24833 24899 24904
subst 24831 24833 24823 24843 24905
refl 24827
law 24907
subst 24830 24826 24823 24906 24908
+ 24793 1
+ 5 24900
= 24910 24911
spec 22 24776 8868
spec 24912 51 24913
subst 24822 24827 24824 24909 24914
subst 24822 24824 24814 24825 24915
refl 24818
law 24917
subst 24821 24817 24814 24916 24918
+ 24794 1
+ 5 24910
= 24920 24921
spec 22 24777 8868
spec 24922 51 24923
subst 24813 24818 24815 24919 24924
subst 24813 24815 24805 24816 24925
refl 24809
law 24927
subst 24812 24808 24805 24926 24928
+ 24795 1
+ 5 24920
= 24930 24931
spec 22 24778 8868
spec 24932 51 24933
subst 24804 24809 24806 24929 24934
subst 24804 24806 24780 24807 24935
refl 24800
law 24937
subst 24803 24799 24780 24936 24938
+ 24796 1
+ 51 24930
= 24940 24941
spec 9522 24779 9523
spec 24942 51 24943
subst 24798 24800 24781 24939 24944
s 24780
= 1 24797
+ 24780 0
s 24948
+ 24796 0
s 24950
= 24951 208
add0 24780
law 24953
refl 24949
law 24955
subst 24952 24948 24780 24954 24956
addS 24780 0
law 24958
subst 24798 24949 24946 24957 24959
refl 24789
law 24961
subst 24947 24789 24946 24960 24962
= 24786 208
= 24785 1
+ 1 24766
+ 1 24966
+ 51 24967
* 298 24968
+ 5 365
+ 5 24970
+ 51 24971
* 6869 24972
= 24973 1
+ 1 24775
+ 24968 24975
+ 5 24791
+ 24972 24977
= 24978 1
+ 24967 24975
+ 51 24980
+ 24971 24977
+ 51 24982
= 24983 298
= 24982 1
+ 24966 24975
+ 1 24986
+ 24970 24977
+ 5 24988
= 24989 8
= 24988 1
+ 24766 24975
+ 1 24992
+ 365 24977
+ 5 24994
= 24995 8
+ 365 8
+ 5 374
= 24997 24998
spec 24840 1 24841
spec 24999 24775 25000
refl 24993
law 25002
subst 24996 24992 24777 25001 25003
+ 24970 1
= 25005 24998
spec 22 24766 8868
spec 25006 24975 25007
subst 24991 24993 24778 25004 25008
refl 24987
law 25010
subst 24990 24986 24778 25009 25011
+ 24971 1
+ 5 25005
= 25013 25014
spec 22 24966 8868
spec 25015 24975 25016
subst 24985 24987 24779 25012 25017
refl 24981
law 25019
subst 24984 24980 24779 25018 25020
+ 24972 1
+ 51 25013
= 25022 25023
spec 9522 24967 9523
spec 25024 24975 25025
subst 24979 24981 24780 25021 25026
* 51 24968
* 1 24968
+ 25028 25029
* 51 24972
* 5 24972
+ 25031 25032
= 25033 1
+ 24968 25029
+ 24972 25032
= 25036 25022
= 25032 1
* 1 24967
+ 52 25039
* 5 24971
+ 9539 25041
= 25042 1
+ 1 25039
+ 5 25041
= 25045 8
= 25041 1
* 1 24966
+ 24766 25048
* 5 24970
+ 365 25050
= 25051 374
* 5 8
+ 365 59
= 25053 25054
spec 73 1 9549
spec 25055 24766 25056
refl 25049
law 25058
subst 25052 25048 24774 25057 25059
spec 25055 24966 25056
subst 25047 25049 24775 25060 25061
refl 25044
law 25063
subst 25046 25039 24775 25062 25064
+ 1 25041
= 25042 25066
refl 25040
law 25068
subst 25067 52 1 9542 25069
subst 25043 25044 24975 25065 25070
spec 9548 24967 9550
subst 25038 25040 24975 25071 25072
refl 25035
law 25074
subst 25037 25029 24975 25073 25075
+ 1 25032
= 25033 25077
= 25031 1
* 51 24967
+ 350 25080
* 51 24971
+ 350 25082
= 25083 1
+ 51 25080
+ 51 25082
= 25086 298
= 25082 1
* 51 24966
+ 55 25089
* 51 24970
+ 557 25091
= 25092 1
+ 1 25089
+ 5 25091
= 25095 8
= 25091 1
* 51 24766
+ 55 25098
* 51 365
+ 557 25100
= 25101 1
+ 1 25098
+ 5 25100
= 25104 8
spec 56 24766 2799
refl 25103
law 25107
subst 25105 25098 24766 25106 25108
+ 1 25100
= 25101 25110
refl 25099
law 25112
subst 25111 55 1 5740 25113
subst 25102 25103 24966 25109 25114
spec 9581 1 9582
spec 9580 24766 25116
subst 25097 25099 24966 25115 25117
refl 25094
law 25119
subst 25096 25089 24966 25118 25120
+ 1 25091
= 25092 25122
refl 25090
law 25124
subst 25123 55 1 5740 25125
subst 25093 25094 24967 25121 25126
spec 9580 24966 25116
subst 25088 25090 24967 25127 25128
refl 25085
law 25130
subst 25087 25080 24967 25129 25131
+ 1 25082
= 25083 25133
refl 25081
law 25135
subst 25134 350 51 9570 25136
subst 25084 25085 24968 25132 25137
spec 9577 24967 9583
subst 25079 25081 24968 25138 25139
refl 25030
law 25141
subst 25078 25028 24968 25140 25142
subst 25034 25035 24976 25076 25143
spec 6891 24968 7742
subst 24974 25030 24976 25144 25145
subst 24974 24976 24780 25027 25146
* 298 24782
* 6869 368
= 25149 6889
= 368 1
* 298 298
* 6869 6869
= 25153 1
+ 298 24966
spec 9521 24966 10593
* 1 298
+ 9575 25157
* 5 6869
+ 9527 25159
= 25160 1
+ 298 25157
+ 6869 25159
= 25163 9520
= 25159 1
+ 52 24766
+ 9539 365
+ 1 365
= 25167 25168
refl 25166
law 25170
subst 25169 52 1 9542 25171
spec 9548 1 9550
subst 25165 25166 24966 25172 25173
refl 25162
law 25175
subst 25164 25157 24966 25174 25176
+ 1 25159
= 25160 25178
= 9527 1
= 9559 1
+ 51 55
= 9562 298
refl 25182
law 25184
subst 25183 55 1 5740 25185
+ 1 557
= 9559 25187
refl 9576
law 25189
subst 25188 350 51 9570 25190
subst 25181 25182 298 25186 25191
spec 9577 1 9583
subst 25180 9576 298 25192 25193
refl 25158
law 25195
subst 25179 9575 298 25194 25196
subst 25161 25162 25155 25177 25197
spec 6891 298 7742
subst 25154 25158 25155 25198 25199
subst 25154 25155 24968 25156 25200
* 298 208
* 6869 6
= 25203 6889
refl 25202
law 25205
subst 25204 208 298 7767 25206
* 1 6
= 368 25208
refl 24782
law 25210
subst 25209 208 298 7767 25211
subst 25151 25202 25152 25207 25212
subst 25151 25152 24968 25201 25213
refl 25148
law 25215
subst 25150 24782 24968 25214 25216
* 1 368
= 24785 25218
refl 24783
law 25220
subst 25219 208 298 7767 25221
subst 24965 25148 24969 25217 25222
subst 24965 24969 24780 25147 25223
refl 24784
law 25225
subst 24964 24783 24780 25224 25226
subst 24788 24946 24789 24963 25227
subst 24788 24789 24781 24945 25228
subst 24787 24784 24781 25229 25226
+ 51 24966
* 10540 25231
+ 51 24970
* 10542 25233
= 25234 1
+ 1 24975
+ 51 25236
+ 25231 25237
+ 5 24977
+ 51 25239
+ 25233 25240
= 25241 1
+ 24966 25237
+ 51 25243
+ 24970 25240
+ 51 25245
= 25246 298
= 25245 1
+ 24766 25237
+ 1 25249
+ 365 25240
+ 5 25251
= 25252 8
= 25251 1
+ 24766 25236
+ 51 25255
+ 365 25239
+ 51 25257
= 25258 298
= 25257 1
spec 24999 24975 25000
subst 25260 24993 24778 25004 25261
refl 25256
law 25263
subst 25259 25255 24778 25262 25264
spec 24836 25236 24842
subst 25254 25256 24805 25265 25266
refl 25250
law 25268
subst 25253 25249 24805 25267 25269
spec 25006 25237 25007
subst 25248 25250 24806 25270 25271
subst 25248 24806 24780 24807 25272
refl 25244
law 25274
subst 25247 25243 24780 25273 25275
+ 25233 1
+ 51 25005
= 25277 25278
spec 9522 24966 9523
spec 25279 25237 25280
subst 25242 25244 24781 25276 25281
* 51 25231
* 298 25231
+ 25283 25284
* 51 25233
* 6869 25233
+ 25286 25287
= 25288 1
+ 25231 25284
+ 25233 25287
= 25291 25277
= 25287 1
+ 1 24774
+ 25231 25294
+ 5 24790
+ 25233 25296
= 25297 1
+ 24966 25294
+ 51 25299
+ 24970 25296
+ 51 25301
= 25302 298
= 25301 1
+ 24766 25294
+ 1 25305
+ 365 25296
+ 5 25307
= 25308 8
spec 24999 24774 25000
refl 25306
law 25311
subst 25309 25305 24975 25310 25312
spec 25006 25294 25007
subst 25304 25306 25236 25313 25314
refl 25300
law 25316
subst 25303 25299 25236 25315 25317
spec 25279 25294 25280
subst 25298 25300 25237 25318 25319
* 1 25231
+ 25283 25321
* 5 25233
+ 25286 25323
= 25324 1
+ 25231 25321
+ 25233 25323
= 25327 25277
= 25323 1
+ 52 25048
+ 9539 25050
= 25331 1
+ 1 25048
+ 5 25050
= 25334 8
refl 25333
law 25336
subst 25335 25048 24774 25057 25337
+ 1 25050
= 25331 25339
refl 25330
law 25341
subst 25340 52 1 9542 25342
subst 25332 25333 25294 25338 25343
spec 9548 24966 9550
subst 25329 25330 25294 25344 25345
refl 25326
law 25347
subst 25328 25321 25294 25346 25348
+ 1 25323
= 25324 25350
= 25286 1
+ 350 25089
+ 350 25091
= 25354 1
+ 51 25089
+ 51 25091
= 25357 298
refl 25356
law 25359
subst 25358 25089 24966 25118 25360
= 25354 25122
refl 25353
law 25363
subst 25362 350 51 9570 25364
subst 25355 25356 25231 25361 25365
spec 9577 24966 9583
subst 25352 25353 25231 25366 25367
refl 25322
law 25369
subst 25351 25283 25231 25368 25370
subst 25325 25326 25295 25349 25371
spec 6891 25231 7742
subst 25293 25322 25295 25372 25373
subst 25293 25295 25237 25320 25374
refl 25290
law 25376
subst 25292 25284 25237 25375 25377
+ 1 25287
= 25288 25379
refl 25285
law 25381
subst 25380 25283 25231 25368 25382
subst 25289 25290 25238 25378 25383
* 10542 1
+ 55 6889
= 25385 25386
spec 6892 298 6893
spec 25387 25231 25388
subst 25235 25285 25238 25384 25389
subst 25235 25238 24781 25282 25390
* 208 1
s 25392
* 10540 25393
* 10542 24771
= 25395 25385
= 24771 1
+ 24966 51
+ 24970 51
= 25399 1
+ 51 24766
+ 1 25401
spec 8855 24766 8857
+ 24766 51
+ 1 25404
+ 365 51
+ 5 25406
= 25407 8
= 374 25168
spec 15 24766 2799
spec 25409 51 25410
refl 25405
law 25412
subst 25408 25404 25401 25411 25413
spec 25006 51 25007
subst 25400 25405 25402 25414 25415
subst 25400 25402 25231 25403 25416
s 24966
= 1 25399
+ 24966 0
s 25420
+ 24970 0
s 25422
= 25423 208
add0 24966
law 25425
refl 25421
law 25427
subst 25424 25420 24966 25426 25428
addS 24966 0
law 25430
subst 25400 25421 25418 25429 25431
refl 25398
law 25433
subst 25419 25398 25418 25432 25434
= 24771 208
= 24770 1
* 298 1
* 6869 5
= 25439 1
+ 55 24766
+ 557 365
= 25442 25168
refl 25441
law 25444
subst 25443 55 1 5740 25445
spec 6891 1 7742
subst 25440 25441 24966 25446 25447
= 24770 64
refl 25392
law 25450
subst 25449 208 298 7767 25451
subst 25437 25438 24966 25448 25452
refl 25393
law 25454
subst 25436 25392 24966 25453 25455
subst 25397 25418 25398 25435 25456
subst 25397 25398 25231 25417 25457
refl 25394
law 25459
subst 25396 25393 25231 25458 25460
* 1 24771
= 24772 25462
* 10530 25393
refl 25464
law 25465
subst 25463 10530 10540 10619 25466
subst 24773 25394 25232 25461 25467
subst 24773 25232 24781 25391 25468
subst 24773 24781 24784 25230 25469
subst 24769 208 5 16561 25470
mp 24762 24763 25471
intro 25472
mp 24759 2799 25473
intro 25474
gen 25475
mp 211 16554 25476
intro 25477
dne 25478
intro 25479
gen 25480
mp 738 24753 25481
intro 25482
spec 213 1 2799
mp 207 25484 14736
intro 25485
gen 25486
mp 730 25483 25487
intro 25488
imp 717 89
all 25490
= 20396 17
imp 25492 89
all 25493
imp 25494 89
imp 25495 89
imp 993 25496
imp 25497 89
imp 25498 89
all 25499
imp 25500 89
spec 707 7813 2799
spec 25501 17 25502
imp 1001 89
all 25504
imp 25505 89
spec 25504 1 2799
imp 20403 1001
* 768 1
+ 25509 5
= 25510 591
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
imp 17941 25515
imp 25516 89
imp 25517 17950
all 25518
= 710 901
imp 25520 89
all 25521
imp 25522 89
imp 25523 89
imp 581 25524
imp 25525 89
= 901 583
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
imp 581 25531
imp 25532 89
imp 25526 25533
all 25534
all 25535
spec 721 127 2799
spec 25536 17 25537
spec 25519 5 25538
spec 25508 1 25539
mp 717 25540 2799
mp 590 25507 25541
intro 25542
mp 25506 2799 25543
intro 25544
gen 25545
mp 25491 25503 25546
intro 25547
dne 25548
gen 25549
gen 25550
gen 25551
mp 728 25489 25552
intro 25553
mp 716 2799 20542
intro 25555
dne 25556
mp 581 2799 25557
mp 714 2799 2799
intro 25559
intro 25560
mp 716 2799 25561
intro 25562
dne 25563
spec 847 1 2799
= 1 20555
subst 25566 710 142 2799 20563
subst 14452 710 583 20564 25567
mp 584 25565 25568
intro 25569
mp 849 2799 25570
intro 25571
gen 25572
mp 713 25564 25573
intro 25574
dne 25575
mp 587 25558 25576
intro 25577
intro 25578
gen 25579
gen 25580
gen 25581
gen 25582
mp 722 25554 25583
intro 25584
= 696 183
imp 25586 89
all 25587
imp 25588 89
imp 25589 89
imp 694 25590
imp 25591 89
imp 25592 89
all 25593
imp 25594 89
imp 706 25595
all 25596
= 16562 0
imp 25598 89
all 25599
imp 25600 89
imp 25601 89
imp 2797 25602
imp 25603 89
imp 25604 89
all 25605
imp 25606 89
ind 706
+ 58 0
= 25609 0
imp 25610 89
all 25611
imp 25612 89
imp 25613 89
imp 655 25614
imp 25615 89
spec 25605 0 2799
mp 655 2799 24049
* 208 0
+ 25619 0
= 25620 0
spec 25611 0 2799
* 6 0
+ 25623 0
= 25624 1
mul0 208
law 25626
add0 25619
law 25628
subst 25625 25619 0 25627 25629
mp 25621 25622 25630
intro 25631
mp 25613 25618 25632
intro 25633
mp 25616 25617 25634
intro 25635
mp 25607 25608 25636
+ 948 5
= 25638 394
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
imp 13546 25643
imp 25644 89
imp 25645 89
all 25646
imp 25647 89
mp 700 2799 2799
intro 25649
intro 25650
mp 702 2799 25651
intro 25652
dne 25653
+ 20595 5
= 25655 434
imp 25656 89
all 25657
imp 25658 89
imp 25659 89
imp 16588 25660
imp 25661 89
imp 25662 89
all 25663
imp 25664 89
= 6 394
imp 25666 89
= 10984 434
imp 25668 89
all 25669
imp 25670 89
+ 948 183
= 25672 394
imp 25673 89
all 25674
imp 25675 89
imp 25676 89
imp 25671 25677
imp 25678 89
spec 25663 6 2799
imp 6899 89
imp 25681 11009
imp 2826 25682
spec 225 6 2799
spec 25683 394 25684
mp 19747 25685 2799
mp 25667 25686 2799
mp 25671 2799 25687
+ 695 6
= 25689 183
spec 25674 1 2799
+ 945 183
= 25692 1
s 696
s 20585
= 25695 208
refl 25694
law 25697
subst 25696 696 17 2799 25698
addS 695 5
law 25700
subst 25693 25694 183 25699 25701
mp 25690 25691 25702
intro 25703
mp 25676 25688 25704
intro 25705
mp 25679 25680 25706
intro 25707
mp 25665 2799 25708
intro 25709
+ 948 0
= 25711 394
imp 25712 89
all 25713
imp 25714 89
imp 25715 89
imp 14400 25716
imp 25717 89
spec 25663 0 2799
spec 655 127 2799
mp 14400 2799 25720
* 394 208
+ 25722 0
= 25723 183
spec 25713 208 2799
+ 21005 0
= 25726 1
+ 695 394
= 20850 1
+ 64 1
+ 64 183
= 25730 25731
= 1 434
subst 6861 6 394 2799 6863
refl 394
law 25735
subst 25733 394 6 25734 25736
+ 58 6
refl 25738
law 25739
subst 25732 6 394 25737 25740
subst 25729 25689 183 25702 25741
mulS 394 1
law 25743
add0 25722
law 25745
subst 25727 25722 25728 25744 25746
subst 25727 25728 183 25742 25747
mp 25724 25725 25748
intro 25749
mp 25715 25721 25750
intro 25751
mp 25718 25719 25752
intro 25753
mp 25665 2799 25754
intro 25755
mp 25667 25710 25756
intro 25757
dne 25758
mp 25665 2799 25759
intro 25760
gen 25761
mp 699 25654 25762
intro 25763
dne 25764
intro 25765
mp 702 2799 20741
intro 25767
dne 25768
mp 694 25766 25769
mp 25648 2799 25770
intro 25771
gen 25772
mp 705 2799 25773
intro 25774
dne 25775
intro 25776
gen 25777
mp 25597 25637 25778
gen 25779
mp 708 25585 25780
intro 25781
= 8 394
imp 25783 89
all 25784
imp 25785 89
imp 25786 258
imp 302 25787
all 25788
imp 25789 680
imp 25790 89
imp 25791 89
imp 302 25792
imp 25793 89
imp 25794 89
all 25795
imp 25796 89
imp 688 25797
all 25798
imp 1444 258
imp 302 25800
all 25801
imp 25802 215
imp 25803 89
imp 25804 89
imp 302 25805
imp 25806 89
imp 25807 89
all 25808
imp 25809 89
ind 688
= 59 183
imp 25812 89
all 25813
imp 25814 89
imp 1444 25815
imp 302 25816
all 25817
imp 117 89
imp 25818 25819
imp 25820 89
imp 25821 89
imp 655 25822
imp 25823 89
spec 25808 208 2799
= 298 0
imp 25826 89
all 25827
imp 25828 89
spec 196 0 2799
spec 3165 1 3166
spec 3164 0 25831
mp 302 25832 2799
mp 1444 25833 2799
mp 25829 25830 25834
intro 25835
dne 25836
intro 25837
intro 25838
gen 25839
mp 25818 2799 25840
mp 117 25841 11117
intro 25842
mp 25821 25618 25843
intro 25844
mp 25824 25825 25845
intro 25846
mp 25810 25811 25847
= 8 434
imp 25849 89
all 25850
imp 25851 89
imp 25852 258
imp 302 25853
all 25854
imp 1012 89
imp 25855 25856
imp 25857 89
imp 25858 89
imp 302 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
* 5 183
= 298 25865
imp 25866 89
all 25867
imp 25868 89
* 17 394
= 59 25870
imp 25871 89
all 25872
imp 25873 89
imp 25786 25874
imp 302 25875
all 25876
= 128 25865
imp 25878 89
all 25879
imp 25880 89
imp 25881 89
imp 25877 25882
imp 25883 89
imp 25884 89
imp 25869 25885
imp 25886 89
spec 25862 25208 2799
spec 663 1 2799
spec 662 6 25889
mp 302 25890 2799
spec 655 5 2799
mp 14755 25891 25892
mp 25869 2799 25893
imp 6861 89
spec 12778 183 12780
imp 754 510
imp 302 25897
spec 25898 1 2799
mp 302 25899 2799
spec 246 17 13547
spec 224 183 23433
mp 25786 25902 2799
mp 25895 25903 2799
mp 694 25901 25904
mp 676 25900 25905
mp 258 25896 25906
mp 25874 2799 25907
intro 25908
= 64 25865
spec 25872 5 2799
= 4800 25870
subst 261 1 183 2799 5653
* 1 394
= 695 25914
spec 66 183 2799
spec 25915 5 25916
subst 25912 183 1 25913 25917
mp 25910 25911 25918
intro 25919
mp 25874 2799 25920
intro 25921
mp 25895 25909 25922
intro 25923
dne 25924
intro 25925
intro 25926
gen 25927
mp 25877 2799 25928
= 8 25865
imp 25930 89
all 25931
imp 25932 89
spec 19557 1 19558
spec 21233 25208 25934
mp 136 25935 2799
spec 308 1 2799
spec 307 6 25937
mp 14755 25938 25892
mp 25933 25936 25939
mp 25881 25929 25940
intro 25941
mp 25884 25894 25942
intro 25943
mp 25887 25888 25944
intro 25945
intro 25946
mp 136 2799 2799
intro 25948
intro 25949
mp 681 2799 25950
intro 25951
dne 25952
mp 136 25947 25953
intro 25954
mp 679 2799 2799
intro 25956
intro 25957
mp 681 2799 25958
intro 25959
dne 25960
mp 679 25955 25961
intro 25962
mp 682 2799 2799
intro 25964
intro 25965
mp 684 2799 25966
intro 25967
dne 25968
mp 682 25963 25969
intro 25970
mp 684 2799 19713
intro 25972
dne 25973
mp 302 25971 25974
intro 25975
mp 685 25976 2799
mp 25864 2799 25977
intro 25978
gen 25979
mp 687 2799 25980
intro 25981
dne 25982
intro 25983
gen 25984
mp 25799 25848 25985
gen 25986
mp 690 25782 25987
intro 25988
= 1592 739
imp 25990 89
all 25991
imp 25992 89
* 127 64
= 25994 69
spec 25991 64 2799
* 142 3454
= 25997 1
* 330 5
* 1590 17
= 26000 4800
refl 25999
law 26002
subst 26001 330 17 2799 26003
= 1 26000
spec 13358 5 13359
subst 26005 25999 25994 26006 26003
subst 25998 25999 69 26004 26007
mp 25995 25996 26008
intro 26009
mp 25993 2799 26010
intro 26011
gen 26012
mp 333 2799 26013
intro 26014
dne 26015
intro 26016
gen 26017
gen 26018
gen 26019
mp 672 25989 26020
intro 26021
+ 350 1
= 26023 69
imp 26024 89
all 26025
imp 26026 89
= 26023 5
imp 26028 89
all 26029
imp 26030 89
imp 26031 302
imp 354 26032
spec 3165 350 3166
spec 26033 59 26034
= 51 350
imp 4280 302
spec 125 51 2799
spec 26037 350 26038
= 1 350
refl 350
law 26041
subst 26040 350 51 9570 26042
mp 26036 26039 26043
mp 354 26035 26044
= 26023 163
imp 26046 89
all 26047
imp 26048 89
imp 302 26049
imp 876 26050
= 21293 1590
imp 26052 89
all 26053
imp 26054 89
imp 123 26055
imp 750 26056
all 26057
spec 21308 5 21309
spec 26058 51 26059
spec 26051 1 26060
mp 443 26061 2799
mp 302 26062 2799
mp 26027 26045 26063
intro 26064
intro 26065
gen 26066
gen 26067
mp 664 26022 26068
intro 26069
gen 14761
mp 656 26070 26071
intro 26072
= 0 564
imp 26074 89
all 26075
imp 26076 89
imp 26077 89
imp 562 26078
imp 26079 89
= 0 609
imp 26081 89
all 26082
imp 26083 89
imp 26084 89
imp 607 26085
imp 26086 89
imp 2071 26087
imp 2071 89
= 0 623
imp 26090 89
all 26091
imp 26092 89
imp 26093 89
imp 622 26094
imp 26095 89
imp 26089 26096
imp 26097 89
imp 26088 26098
imp 26099 89
imp 19775 26100
imp 575 26101
all 26102
all 26103
imp 26080 89
imp 26104 26105
imp 26106 89
imp 26107 89
imp 26080 26108
imp 26109 89
imp 26110 89
all 26111
imp 26112 89
spec 648 0 2799
* 51 0
s 26115
= 298 26116
imp 26117 89
all 26118
imp 26119 89
* 1 26116
+ 26121 0
= 0 26122
imp 26123 89
all 26124
imp 26125 89
imp 26126 89
imp 26120 26127
imp 26128 89
* 183 0
s 26130
= 7 26131
imp 26132 89
all 26133
imp 26134 89
* 1 26131
+ 26136 5
= 0 26137
imp 26138 89
all 26139
imp 26140 89
imp 26141 89
imp 26135 26142
imp 26143 89
* 601 0
s 26145
= 600 26146
imp 26147 89
all 26148
imp 26149 89
* 1 26146
+ 26151 6
= 0 26152
imp 26153 89
all 26154
imp 26155 89
imp 26156 89
imp 26150 26157
imp 26158 89
imp 1163 26159
= 7 26146
imp 26161 89
all 26162
imp 26163 89
+ 26151 5
= 0 26165
imp 26166 89
all 26167
imp 26168 89
imp 26169 89
imp 26164 26170
imp 26171 89
imp 1164 26172
imp 26173 89
imp 26160 26174
imp 26175 89
imp 26144 26176
imp 575 26177
all 26178
all 26179
imp 26129 89
imp 26180 26181
imp 26182 89
imp 26183 89
imp 26129 26184
imp 26185 89
spec 26111 0 2799
+ 51 0
= 26188 26116
spec 26118 0 2799
= 26188 1
= 1 26116
= 26116 208
mul0 51
law 26194
refl 26116
law 26196
subst 26193 26115 0 26195 26197
subst 26192 26116 51 26198 26197
add0 51
law 26200
subst 26191 51 26116 26199 26201
mp 26189 26190 26202
intro 26203
mp 26120 2799 26204
* 0 26116
+ 26206 0
= 0 26207
spec 26124 0 2799
= 1 26207
= 26207 1
+ 0 0
add0 0
law 26213
= 26207 7753
= 26206 1
* 0 51
spec 49 51 2799
= 26206 48
refl 26206
law 26220
subst 26219 26116 51 26198 26221
subst 26216 26217 0 26218 26222
refl 26207
law 26224
subst 26215 26206 0 26223 26225
subst 26211 26212 0 26214 26226
subst 26210 26207 0 26227 26225
mp 26208 26209 26228
intro 26229
mp 26126 26205 26230
intro 26231
mp 26129 2799 26232
mp 26180 2799 19803
mp 26129 26234 26232
intro 26235
mp 26183 26233 26236
intro 26237
mp 26186 26187 26238
intro 26239
mp 26113 26114 26240
intro 26241
gen 26242
mp 651 26073 26243
intro 26244
+ 558 1
= 26246 69
imp 26247 89
all 26248
imp 26249 89
= 7 558
imp 26251 89
all 26252
imp 26253 89
= 184 17212
imp 26255 89
all 26256
imp 26257 89
+ 17212 1
= 26259 5
imp 26260 89
all 26261
imp 26262 89
imp 26263 201
imp 26258 26264
s 55
spec 2829 26266 2830
spec 26265 59 26267
= 208 26266
spec 10016 26266 10017
= 1 558
= 558 1
= 558 208
refl 26266
law 26274
subst 26273 55 1 5740 26275
subst 26272 208 7748 7766 26276
subst 26272 7748 298 7750 26277
subst 26271 26266 298 26278 26275
subst 7747 298 26266 26279 7767
mp 26269 26270 26280
mp 26254 26268 26281
= 1457 69
imp 26283 89
all 26284
imp 26285 89
= 26259 739
imp 26287 89
all 26288
imp 26289 89
= 1655 5
imp 26291 89
all 26292
imp 26293 89
imp 26294 26263
imp 26290 26295
+ 17699 1
= 26297 17
imp 26298 89
all 26299
imp 26300 89
= 26297 5
imp 26302 89
all 26303
imp 26304 89
imp 123 26305
imp 26301 26306
all 26307
spec 140 26266 2799
spec 26308 59 26309
spec 26296 59 26310
= 26259 163
imp 26312 89
all 26313
imp 26314 89
imp 123 26315
imp 443 26316
imp 1903 26317
= 26259 1590
imp 26319 89
all 26320
imp 26321 89
imp 123 26322
imp 443 26323
imp 2501 26324
all 26325
all 26318
all 26327
spec 455 51 2799
spec 26328 5 26329
spec 26326 1 26330
spec 26318 1 26331
mp 428 2799 2799
intro 26333
intro 26334
mp 520 2799 26335
intro 26336
dne 26337
mp 428 26332 26338
mp 302 26339 14674
mp 107 26340 23206
mp 26250 26311 26341
= 59 59
= 69 1
imp 26344 26294
spec 125 59 2799
spec 26345 59 26346
mp 26343 26347 5612
mp 26286 26342 26348
mp 26250 26282 26349
intro 26350
intro 26351
gen 26352
gen 26353
mp 556 26245 26354
intro 26355
imp 317 547
all 26357
all 26358
imp 2797 547
spec 26358 208 2799
spec 26360 1 26361
mp 2793 26362 2802
gen 26363
intro 26364
all 26360
imp 26358 26366
all 26367
imp 2812 547
all 26369
ind 26358
mp 26370 26371 2840
spec 328 1 2799
imp 4281 254
imp 302 26374
spec 225 51 2799
spec 26375 1 26376
mp 302 26377 14674
refl 51
law 26379
subst 259 51 1 2799 26380
mp 259 2799 26381
intro 26382
mp 4281 26378 26383
mp 254 26373 26384
mp 268 26385 2799
imp 267 511
imp 26387 89
imp 26388 89
all 26389
imp 26390 89
imp 806 547
spec 26392 1 2799
mp 317 26393 2799
spec 4282 1 4283
mp 254 26395 2799
mp 4280 26396 5654
intro 26397
mp 260 26394 26398
imp 880 89
imp 267 26400
imp 26401 89
imp 26402 89
all 26403
imp 26404 89
spec 26403 1 2799
imp 338 291
imp 12688 26407
spec 341 5 16682
spec 26408 17 26409
mp 258 26410 2799
mp 12688 26411 2799
mp 510 5635 26412
intro 26413
mp 26388 26406 26414
intro 26415
intro 26416
mp 258 26417 5632
intro 26418
mp 267 26419 5640
intro 26420
mp 543 26421 2799
mp 26405 2799 26422
intro 26423
gen 26424
mp 545 26399 26425
intro 26426
dne 26427
intro 26428
mp 317 2799 2799
intro 26430
intro 26431
mp 319 2799 26432
intro 26433
dne 26434
mp 317 26429 26435
intro 26436
mp 254 2799 2799
intro 26438
intro 26439
mp 319 2799 26440
intro 26441
dne 26442
mp 254 26437 26443
intro 26444
mp 320 2799 2799
intro 26446
intro 26447
mp 322 2799 26448
intro 26449
dne 26450
mp 320 26445 26451
intro 26452
mp 322 2799 5629
intro 26454
dne 26455
mp 258 26453 26456
intro 26457
mp 323 26458 2799
mp 26391 2799 26459
intro 26460
gen 26461
mp 325 26386 26462
intro 26463
dne 26464
mp 546 2799 26465
intro 26466
imp 92 89
imp 267 26468
imp 26469 89
spec 544 1 2799
mp 92 5635 16654
intro 26472
mp 26470 26471 26473
intro 26474
mp 546 2799 26475
intro 26476
mp 268 26467 26477
intro 26478
dne 26479
mp 546 2799 26480
intro 26481
* 249 1
= 26483 5
imp 26484 89
all 26485
imp 26486 89
imp 26487 89
imp 541 26488
imp 26489 89
spec 544 249 2799
mp 541 2799 2799
spec 102 249 2799
subst 26487 0 1 5759 26493
mp 26487 26492 26494
intro 26495
mp 26490 26491 26496
intro 26497
mp 546 2799 26498
intro 26499
mp 207 26482 26500
intro 26501
dne 26502
intro 26503
intro 26504
imp 1654 547
spec 26506 1 2799
mp 806 26507 5827
intro 26508
gen 26509
mp 26358 26505 26510
intro 26511
gen 26512
intro 26513
gen 26514
mp 26368 26372 26515
mp 26359 26365 26516
mp 548 26356 26517
intro 26518
= 8 51
imp 26520 89
all 26521
imp 26522 89
imp 534 89
imp 26523 26524
imp 254 26525
all 26526
s 249
+ 26528 1
* 249 249
= 26529 26530
imp 26531 89
all 26532
imp 26533 89
= 26529 368
imp 26535 89
all 26536
imp 26537 89
imp 219 26524
imp 254 26539
all 26540
imp 26541 541
imp 26538 26542
imp 530 26543
spec 525 249 2799
spec 26544 51 26545
+ 249 0
= 26547 249
spec 528 0 2799
= 26547 1
+ 51 51
= 1 26551
= 26551 1
s 26188
= 26554 208
refl 26554
law 26556
subst 26555 26188 51 26201 26557
addS 51 0
law 26559
subst 26553 26554 249 26558 26560
refl 26551
law 26562
subst 26552 26551 249 26561 26563
refl 249
law 26565
subst 535 249 26551 26564 26566
+ 26551 0
add0 26551
law 26569
= 26547 7753
refl 26547
law 26572
subst 26571 249 26551 26564 26573
subst 26550 26568 26551 26570 26574
subst 26550 26551 249 26567 26575
mp 26548 26549 26576
intro 26577
mp 530 26546 26578
+ 26528 51
= 26580 26530
spec 26532 51 2799
= 26580 1
+ 51 26551
+ 51 26584
= 1 26530
= 26530 1
* 26551 26551
= 26588 1
+ 26551 26551
+ 26551 1
= 26591 10540
spec 9522 51 9523
spec 26592 26551 26593
* 51 26551
+ 26595 26595
= 26596 1
+ 26551 26595
= 26598 26591
= 26595 1
+ 350 350
= 26601 1
+ 51 350
= 26603 298
refl 26603
law 26605
subst 26604 350 51 9570 26606
+ 1 350
= 26601 26608
refl 26601
law 26610
subst 26609 350 51 9570 26611
subst 26602 26603 26551 26607 26612
spec 9577 51 9583
subst 26600 26601 26551 26613 26614
refl 26598
law 26616
subst 26599 26595 26551 26615 26617
+ 1 26595
= 26596 26619
refl 26596
law 26621
subst 26620 26595 26551 26615 26622
subst 26597 26598 26590 26618 26623
* 26551 1
+ 55 55
= 26625 26626
spec 6892 51 6893
spec 26627 26551 26628
subst 26589 26596 26590 26624 26629
subst 26589 26590 26585 26594 26630
* 26551 249
= 26632 26625
refl 26632
law 26634
subst 26633 249 26551 26564 26635
* 1 249
= 26530 26637
refl 26530
law 26639
subst 26638 249 26551 26564 26640
subst 26587 26632 26588 26636 26641
subst 26587 26588 26585 26631 26642
subst 26586 26530 26585 26643 26640
+ 26584 51
= 26645 1
+ 26551 51
+ 51 26647
= 26648 298
spec 26592 51 26593
refl 26648
law 26651
subst 26649 26647 26584 26650 26652
+ 26584 1
+ 51 26591
= 26654 26655
spec 9522 26551 9523
spec 26656 51 26657
subst 26646 26648 26585 26653 26658
= 26580 7748
= 26528 1
s 26551
= 1 26647
= 26647 1
s 26568
= 26665 208
refl 26665
law 26667
subst 26666 26568 26551 26570 26668
addS 26551 0
law 26670
subst 26664 26665 26662 26669 26671
refl 26647
law 26673
subst 26663 26647 26662 26672 26674
= 26528 208
refl 26528
law 26677
subst 26676 249 26551 26564 26678
subst 26661 26662 26647 26675 26679
subst 26661 26647 26584 26650 26680
refl 26580
law 26682
subst 26660 26528 26584 26681 26683
subst 26583 26645 26585 26659 26684
subst 26583 26585 26530 26644 26685
mp 26581 26582 26686
intro 26687
mp 26534 26579 26688
= 250 51
imp 26690 89
all 26691
imp 26692 89
spec 196 51 2799
imp 123 254
imp 428 26695
all 26696
spec 140 249 2799
spec 26697 1 26698
spec 26696 51 26699
mp 254 26700 2799
mp 26523 26701 2799
mp 26693 26694 26702
intro 26703
intro 26704
intro 26705
gen 26706
mp 26527 26689 26707
mp 541 26519 26708
intro 26709
= 374 142
imp 26711 89
all 26712
imp 26713 89
= 435 368
imp 26715 89
all 26716
imp 26717 89
imp 26718 89
imp 26714 26719
imp 26720 89
imp 26721 123
all 26722
imp 26723 511
imp 254 26724
all 26725
imp 26726 89
imp 428 26727
imp 26728 89
imp 521 26729
imp 26729 521
imp 26731 89
imp 26730 26732
spec 505 5 2799
mp 26731 2799 2799
intro 26735
intro 26736
mp 26733 26734 26737
intro 26738
dne 26739
imp 676 26400
imp 254 26741
spec 26742 1 2799
mp 254 26743 2799
imp 2826 89
imp 26745 676
spec 363 5 2799
spec 26746 1 26747
imp 26721 89
all 26749
spec 416 17 2799
= 435 142
imp 26752 89
all 26753
imp 26754 89
spec 196 127 2799
* 394 394
+ 26757 1
= 26758 142
imp 26759 89
all 26760
imp 26761 89
= 435 26757
imp 26763 89
all 26764
imp 26765 89
* 434 434
= 3790 26767
imp 26768 89
all 26769
imp 26770 89
+ 26767 1
= 26772 5
imp 26773 89
all 26774
imp 26775 89
imp 26776 14632
imp 26771 26777
= 3508 17
imp 26779 89
all 26780
imp 26781 89
= 3508 5
imp 26783 89
all 26784
imp 26785 89
imp 123 26786
imp 26782 26787
all 26788
* 183 183
spec 140 394 2799
spec 26789 26790 26791
spec 26778 127 26792
mp 26766 26793 2799
= 26758 365
imp 26795 89
all 26796
imp 26797 89
= 26772 470
imp 26799 89
all 26800
imp 26801 89
= 471 5
imp 26803 89
all 26804
imp 26805 89
imp 26806 26776
imp 26802 26807
* 940 940
+ 26809 1
= 26810 17
imp 26811 89
all 26812
imp 26813 89
= 26810 5
imp 26815 89
all 26816
imp 26817 89
imp 123 26818
imp 26814 26819
all 26820
spec 140 26790 2799
spec 26821 24766 26822
spec 26808 127 26823
= 26772 69
imp 26825 89
all 26826
imp 26827 89
imp 14404 26828
imp 17370 26829
= 3790 127
imp 26831 89
all 26832
imp 26833 89
= 20891 163
imp 26835 89
all 26836
imp 26837 89
imp 123 26838
imp 26834 26839
all 26840
= 3508 127
imp 26842 89
all 26843
imp 26844 89
= 20960 163
imp 26846 89
all 26847
imp 26848 89
imp 123 26849
imp 26845 26850
all 26851
all 26852
spec 172 183 2799
spec 26853 1 26854
spec 26841 183 26855
spec 26830 1 26856
imp 136 14404
imp 439 26858
= 3790 17
imp 26860 89
all 26861
imp 26862 89
imp 123 14632
imp 26863 26864
all 26865
spec 140 183 2799
spec 26866 5 26867
spec 26859 1 26868
mp 2822 26869 2799
= 374 755
imp 26871 89
all 26872
imp 26873 89
= 3790 368
imp 26875 89
all 26876
imp 26877 89
imp 26878 89
imp 26874 26879
imp 26880 89
imp 26881 136
spec 26882 1 2799
mp 26721 26883 2799
mp 123 26870 26884
mp 2826 26857 26885
mp 2826 26886 26885
mp 26798 26824 26887
mp 26714 2799 2799
intro 26889
intro 26890
mp 26720 2799 26891
intro 26892
dne 26893
mp 26714 26888 26894
mp 26762 26794 26895
mp 26755 26756 26896
mp 89 2799 26897
intro 26898
gen 26899
mp 26750 26751 26900
intro 26901
dne 26902
intro 26903
mp 361 26748 26904
mp 219 26744 26905
mp 510 26906 2799
intro 26907
intro 26908
intro 26909
gen 26910
mp 26726 26333 26911
intro 26912
mp 26729 26740 26913
intro 26914
intro 26915
intro 26916
gen 26917
gen 26918
mp 526 26710 26919
intro 26920
mp 266 2799 26440
intro 26922
dne 26923
mp 254 2799 26924
imp 487 89
all 26926
spec 416 5 2799
imp 2826 268
imp 1903 26929
imp 338 26930
spec 432 5 2799
spec 26931 17 26932
mp 12688 26933 2799
mp 428 26934 2799
imp 201 2826
imp 14460 26936
spec 17373 208 17374
spec 26937 17 26938
spec 21219 1 21220
imp 26721 136
spec 26941 1 2799
mp 487 26942 2799
mp 123 26940 26943
mp 188 26939 26944
imp 26721 1654
spec 468 17 2799
mp 1903 26947 9368
spec 26946 1 26948
mp 487 26949 2799
mp 806 26945 26950
mp 1116 26935 26951
mp 1909 26952 2799
mp 89 2799 26953
intro 26954
gen 26955
mp 26927 26928 26956
intro 26957
dne 26958
intro 26959
intro 26960
intro 26961
gen 26962
mp 497 26925 26963
intro 26964
intro 26965
mp 501 2799 26966
mp 254 26373 2799
mp 268 26968 2799
imp 26881 123
all 26970
imp 26971 26400
imp 254 26972
spec 26973 1 2799
mp 1903 9362 2799
mp 876 9360 26975
mp 9359 26976 9371
intro 26977
mp 1790 5617 26978
mp 206 26979 14671
intro 26980
mp 3149 14670 26981
mp 302 26377 26982
imp 2826 1703
spec 204 5 2799
spec 26984 17 26985
mp 1116 26986 2799
subst 13485 51 1 5654 21770
subst 5607 59 5 26988 5612
subst 1702 59 17 2799 26989
mp 1740 26987 26990
intro 26991
mp 259 26992 26381
intro 26993
mp 4281 26983 26994
mp 254 26974 26995
= 471 142
imp 26997 89
all 26998
imp 26999 89
+ 22315 1
= 27001 755
imp 27002 89
all 27003
imp 27004 89
imp 27005 26882
= 471 591
imp 27007 89
all 27008
imp 27009 89
= 374 591
imp 27011 89
all 27012
imp 27013 89
= 3508 368
imp 27015 89
all 27016
imp 27017 89
imp 27018 89
imp 27014 27019
imp 27020 89
imp 27021 123
imp 27010 27022
all 27023
spec 491 127 2799
spec 27024 5 27025
spec 27006 1 27026
all 1657
imp 27028 89
= 471 739
imp 27030 89
all 27031
imp 27032 89
= 27001 1686
imp 27034 89
all 27035
imp 27036 89
= 14094 5
imp 27038 89
all 27039
imp 27040 89
= 27001 5
imp 27042 89
all 27043
imp 27044 89
imp 27041 27045
imp 27037 27046
+ 22336 1
= 27048 17
imp 27049 89
all 27050
imp 27051 89
= 27048 5
imp 27053 89
all 27054
imp 27055 89
imp 123 27056
imp 27052 27057
all 27058
spec 140 365 2799
spec 27059 69 27060
spec 27047 127 27061
= 27001 1590
imp 27063 89
all 27064
imp 27065 89
imp 136 27066
imp 24054 27067
= 143 755
imp 27069 89
all 27070
imp 27071 89
= 162 1557
imp 27073 89
all 27074
imp 27075 89
imp 123 27076
imp 27072 27077
all 27078
= 13999 163
imp 27080 89
all 27081
imp 27082 89
imp 123 27083
imp 14447 27084
all 27085
all 27086
spec 172 5 2799
spec 27087 17 27088
spec 27079 5 27089
spec 27068 5 27090
imp 132 89
imp 25856 754
spec 221 17 2799
spec 27093 5 27094
mp 27092 27095 2799
mp 766 27091 27096
mp 13427 27097 13453
mp 27033 27062 27098
= 69 127
imp 14145 27041
spec 125 69 2799
spec 27101 127 27102
mp 27100 27103 2799
mp 27029 27099 27104
mp 27000 27027 27105
mp 26721 27106 2799
intro 27107
gen 27108
mp 26723 26996 27109
mp 510 27110 5616
mp 89 2799 27111
intro 27112
all 26941
spec 26973 5 2799
mp 428 27115 2799
= 27001 142
imp 27117 89
all 27118
imp 27119 89
= 27048 755
imp 27121 89
all 27122
imp 27123 89
imp 26881 1012
imp 27124 27125
spec 27024 17 27025
spec 27126 1 27127
= 27001 739
imp 27129 89
all 27130
imp 27131 89
= 27048 1686
imp 27133 89
all 27134
imp 27135 89
imp 27041 27056
imp 27136 27137
+ 22405 1
= 27139 17
imp 27140 89
all 27141
imp 27142 89
= 27139 5
imp 27144 89
all 27145
imp 27146 89
imp 123 27147
imp 27143 27148
all 27149
spec 140 470 2799
spec 27150 69 27151
spec 27138 127 27152
= 27048 1590
imp 27154 89
all 27155
imp 27156 89
imp 1012 27157
imp 21282 27158
= 13999 1557
imp 27160 89
all 27161
imp 27162 89
imp 123 27163
imp 16277 27164
all 27165
= 8537 127
imp 27167 89
all 27168
imp 27169 89
= 16219 163
imp 27171 89
all 27172
imp 27173 89
imp 123 27174
imp 27170 27175
all 27176
all 27177
spec 172 17 2799
spec 27178 17 27179
spec 27166 17 27180
spec 27159 5 27181
mp 13431 27182 23314
mp 132 27183 2799
mp 27132 27153 27184
mp 27029 27185 27104
mp 27120 27128 27186
mp 26721 27187 2799
intro 27188
gen 27189
mp 27114 27116 27190
mp 12688 27191 2799
mp 89 2799 27192
intro 27193
mp 215 27113 27194
intro 27195
dne 27196
mp 89 2799 27197
intro 27198
gen 27199
mp 257 2799 27200
intro 27201
dne 27202
intro 27203
mp 317 27204 26435
intro 27205
mp 254 27206 26443
intro 27207
mp 320 27208 26451
intro 27209
mp 258 27210 26456
intro 27211
mp 323 27212 2799
mp 89 2799 27213
intro 27214
gen 27215
mp 325 26969 27216
intro 27217
dne 27218
intro 27219
dne 27220
intro 27221
mp 497 2799 2799
intro 27223
intro 27224
mp 499 2799 27225
intro 27226
dne 27227
mp 497 27222 27228
intro 27229
mp 499 2799 26440
intro 27231
dne 27232
mp 254 27230 27233
intro 27234
mp 500 27235 2799
intro 27236
mp 502 26967 27237
intro 27238
gen 27239
mp 506 26921 27240
intro 27241
spec 363 1 2799
spec 362 5 27243
= 480 127
imp 27245 89
all 27246
imp 27247 89
spec 196 17 2799
+ 368 1
= 27250 127
imp 27251 89
all 27252
imp 27253 89
= 435 26790
imp 27255 89
all 27256
imp 27257 89
+ 26790 1
= 27259 5
imp 27260 89
all 27261
imp 27262 89
imp 27263 14404
imp 27258 27264
spec 26866 24782 26867
spec 27265 17 27266
mp 484 2799 2799
intro 27268
intro 27269
mp 486 2799 27270
intro 27271
dne 27272
mp 484 27267 27273
= 27250 470
imp 27275 89
all 27276
imp 27277 89
= 27259 22315
imp 27279 89
all 27280
imp 27281 89
imp 27045 27263
imp 27282 27283
= 26758 17
imp 27285 89
all 27286
imp 27287 89
= 26758 5
imp 27289 89
all 27290
imp 27291 89
imp 123 27292
imp 27288 27293
all 27294
spec 140 24782 2799
spec 27295 365 27296
spec 27284 17 27297
= 27259 163
imp 27299 89
all 27300
imp 27301 89
imp 201 27302
imp 1116 27303
+ 24276 1
= 27305 1590
imp 27306 89
all 27307
imp 27308 89
imp 123 27309
imp 19228 27310
all 27311
+ 24121 1
= 27313 163
imp 27314 89
all 27315
imp 27316 89
imp 123 27317
imp 439 27318
all 27319
all 27320
spec 172 208 2799
spec 27321 5 27322
spec 27312 208 27323
spec 27304 5 27324
mp 317 27325 2799
mp 317 27326 2799
mp 27278 27298 27327
mp 475 27328 2799
mp 27254 27274 27329
mp 27248 27249 27330
intro 27331
mp 318 27244 27332
intro 27333
intro 27334
gen 27335
gen 27336
gen 27337
mp 492 27242 27338
intro 27339
imp 487 806
imp 1903 27341
spec 465 5 2799
spec 27342 1 27343
mp 428 27344 2799
mp 393 27345 2799
intro 27346
gen 27347
intro 27348
gen 27349
mp 469 27340 27350
intro 27351
imp 680 806
spec 359 5 2799
spec 27353 1 27354
= 471 17
imp 27356 89
all 27357
imp 27358 89
= 184 470
imp 27360 89
all 27361
imp 27362 89
= 480 22315
imp 27364 89
all 27365
imp 27366 89
imp 27045 2826
imp 27367 27368
spec 17373 365 17374
spec 27369 5 27370
spec 461 5 2799
mp 428 27372 2799
mp 27363 27371 27373
= 471 365
imp 27375 89
all 27376
imp 27377 89
= 27001 470
imp 27379 89
all 27380
imp 27381 89
imp 26806 27045
imp 27382 27383
spec 27059 24766 27060
spec 27384 5 27385
= 27001 69
imp 27387 89
all 27388
imp 27389 89
imp 136 27390
imp 132 27391
spec 27087 1 27088
spec 170 5 27393
spec 27392 1 27394
mp 123 27395 2799
mp 123 27396 2799
mp 27378 27386 27397
mp 386 2799 2799
intro 27399
intro 27400
mp 392 2799 27401
intro 27402
dne 27403
mp 386 27398 27404
mp 27359 27374 27405
mp 19784 19785 27406
intro 27407
mp 215 27355 27408
intro 27409
intro 27410
gen 27411
gen 27412
mp 466 27352 27413
intro 27414
= 26246 365
imp 27416 89
all 27417
imp 27418 89
spec 26265 24766 26267
mp 26254 27420 26281
= 26259 470
imp 27422 89
all 27423
imp 27424 89
imp 26806 26263
imp 27425 27426
spec 26308 24766 26309
spec 27427 24766 27428
= 26259 69
imp 27430 89
all 27431
imp 27432 89
imp 123 27433
imp 443 27434
imp 428 27435
spec 26328 1 26329
spec 26327 1 27437
spec 27436 1 27438
mp 254 27439 2799
spec 3162 1 3167
mp 3160 27441 3169
mp 254 27442 2799
mp 302 27440 27443
mp 107 27444 23206
mp 27419 27429 27445
= 24766 24766
= 365 1
imp 27448 26806
spec 125 24766 2799
spec 27449 24766 27450
refl 24766
law 27452
mp 27447 27451 27453
mp 378 27446 27454
mp 27419 27421 27455
intro 27456
gen 27457
mp 462 27415 27458
intro 27459
= 445 24121
imp 27461 89
all 27462
imp 27463 89
= 4400 19413
imp 27465 89
all 27466
imp 27467 89
+ 19413 1
= 27469 5
imp 27470 89
all 27471
imp 27472 89
= 4400 5
imp 27474 89
all 27475
imp 27476 89
imp 27473 27477
imp 27468 27478
= 7068 17
imp 27480 89
all 27481
imp 27482 89
= 7068 5
imp 27484 89
all 27485
imp 27486 89
imp 123 27487
imp 27483 27488
all 27489
spec 140 10212 2799
spec 27490 3250 27491
spec 27479 70 27492
+ 161 51
+ 27494 1
= 27495 24121
imp 27496 89
all 27497
imp 27498 89
= 445 27494
imp 27500 89
all 27501
imp 27502 89
+ 4398 51
= 4400 27504
imp 27505 89
all 27506
imp 27507 89
+ 27504 1
= 27509 5
imp 27510 89
all 27511
imp 27512 89
imp 27513 27477
imp 27508 27514
spec 27490 10215 27491
spec 27515 3250 27516
= 10212 10215
= 444 1
imp 27519 27477
spec 125 10212 2799
spec 27520 10215 27521
= 1 27494
= 27494 1
= 27494 7748
refl 10215
law 27526
subst 27525 163 7724 10627 27527
subst 27524 10233 10645 10652 27528
subst 27523 10215 10645 27529 27527
s 7724
= 1 10649
= 10649 1
+ 1818 0
s 27534
= 27535 208
add0 7724
law 27537
refl 10239
law 27539
subst 27536 10238 7724 27538 27540
addS 7724 0
law 27542
subst 27533 10239 27531 27541 27543
refl 10233
law 27545
subst 27532 10233 27531 27544 27546
= 444 208
refl 10212
law 27549
subst 27548 163 7724 10627 27550
subst 27519 27531 10233 27547 27551
subst 27519 10233 10645 10652 27552
subst 27519 10645 10215 27530 27553
mp 27518 27522 27554
mp 27503 27517 27555
+ 161 17
+ 27557 1
= 27558 24121
imp 27559 89
all 27560
imp 27561 89
= 27495 27557
imp 27563 89
all 27564
imp 27565 89
+ 4398 127
= 27509 27567
imp 27568 89
all 27569
imp 27570 89
+ 27567 1
= 27572 5
imp 27573 89
all 27574
imp 27575 89
imp 27576 27513
imp 27571 27577
+ 3333 51
+ 27579 1
= 27580 17
imp 27581 89
all 27582
imp 27583 89
= 27580 5
imp 27585 89
all 27586
imp 27587 89
imp 123 27588
imp 27584 27589
all 27590
+ 163 5
spec 140 10215 2799
spec 27591 27592 27593
spec 27578 3250 27594
= 162 161
imp 27596 89
all 27597
imp 27598 89
+ 4398 1
= 27600 4398
imp 27601 89
all 27602
imp 27603 89
+ 4398 5
= 27509 27605
imp 27606 89
all 27607
imp 27608 89
imp 302 27609
imp 27604 27610
+ 3333 1
= 27612 3333
imp 27613 89
all 27614
imp 27615 89
+ 3333 17
+ 27617 1
= 27618 11050
imp 27619 89
all 27620
imp 27621 89
imp 123 27622
imp 27616 27623
all 27624
+ 1934 1
= 27626 127
imp 27627 89
all 27628
imp 27629 89
+ 1934 17
+ 27631 1
= 27632 150
imp 27633 89
all 27634
imp 27635 89
imp 123 27636
imp 27630 27637
all 27638
all 27639
spec 159 163 2799
spec 27640 163 27641
spec 27625 51 27642
spec 27611 5 27643
spec 107 163 2799
mp 27599 27644 27645
mp 443 27646 2799
mp 27566 27595 27647
= 27592 3250
= 27557 1
imp 27650 27576
spec 125 27592 2799
spec 27651 3250 27652
= 1 24121
subst 27654 3250 24430 24574 24572
+ 7724 5
spec 10557 5 10558
= 27557 42
refl 27592
law 27659
subst 27658 163 7724 10627 27660
subst 27650 27656 24430 27657 27661
subst 27650 24430 3250 27655 27662
mp 27649 27653 27663
mp 27562 27648 27664
mp 27499 27556 27665
mp 27464 27493 27666
= 3790 142
imp 27668 89
all 27669
imp 27670 89
= 27469 1590
imp 27672 89
all 27673
imp 27674 89
imp 136 27675
imp 27671 27676
= 3508 755
imp 27678 89
all 27679
imp 27680 89
= 20960 1557
imp 27682 89
all 27683
imp 27684 89
imp 123 27685
imp 27681 27686
all 27687
= 3554 127
imp 27689 89
all 27690
imp 27691 89
= 21032 163
imp 27693 89
all 27694
imp 27695 89
imp 123 27696
imp 27692 27697
all 27698
all 27699
spec 172 394 2799
spec 27700 17 27701
spec 27688 5 27702
spec 27677 1 27703
mp 439 27704 2799
mp 123 27705 2799
mp 27317 27667 27706
intro 27707
intro 27708
intro 27709
gen 27710
gen 27711
gen 27712
gen 27713
mp 456 27460 27714
intro 27715
= 17 51
imp 27717 89
imp 1703 268
imp 27718 27719
imp 338 27720
spec 423 5 2799
spec 27721 1 27722
mp 291 27723 2799
= 51 5
spec 4282 5 4283
mp 428 27726 2799
subst 515 5 51 2799 5738
mp 27725 27727 27728
intro 27729
mp 419 27724 27730
spec 26984 1 26985
mp 201 27732 2799
mp 202 27731 27733
intro 27734
intro 27735
intro 27736
gen 27737
gen 27738
mp 433 27716 27739
intro 27740
mp 264 2799 2799
intro 27742
intro 27743
mp 266 2799 27744
intro 27745
dne 27746
spec 263 5 27747
mp 291 27748 2799
mp 419 27749 2799
mp 119 2799 27750
intro 27751
intro 27752
intro 27753
intro 27754
gen 27755
gen 27756
mp 424 27741 27757
intro 27758
= 374 183
imp 27760 89
all 27761
imp 27762 89
= 10984 368
imp 27764 89
all 27765
imp 27766 89
imp 27767 89
imp 27763 27768
imp 27769 89
imp 27770 89
all 27771
imp 27772 89
imp 416 27773
all 27774
= 374 0
imp 27776 89
all 27777
imp 27778 89
= 298 368
imp 27780 89
all 27781
imp 27782 89
imp 27783 89
imp 27779 27784
imp 27785 89
imp 27786 89
all 27787
imp 27788 89
ind 416
spec 27787 0 2799
mp 357 27791 2799
intro 27792
mp 27789 27790 27793
= 374 434
imp 27795 89
all 27796
imp 27797 89
= 11012 368
imp 27799 89
all 27800
imp 27801 89
imp 27802 89
imp 27798 27803
imp 27804 89
imp 27805 89
all 27806
imp 27807 89
imp 487 27808
spec 412 5 2799
spec 27809 1 27810
mp 393 27811 2799
mp 410 2799 27812
intro 27813
gen 27814
mp 415 2799 27815
intro 27816
dne 27817
intro 27818
gen 27819
mp 27775 27794 27820
mp 417 27759 27821
intro 27822
= 27250 183
imp 27824 89
all 27825
imp 27826 89
* 599 599
= 10984 27828
imp 27829 89
all 27830
imp 27831 89
imp 27832 89
imp 27827 27833
imp 27834 89
spec 408 208 2799
* 601 601
= 7 27837
imp 27838 89
all 27839
imp 27840 89
imp 27841 89
imp 27263 27842
imp 27843 89
= 8 26790
imp 27845 89
all 27846
imp 27847 89
imp 27848 25151
imp 27263 27849
spec 229 24782 2799
spec 27850 6 27851
imp 11009 89
imp 27853 25786
spec 363 6 2799
spec 27854 24782 27855
mp 27768 27856 2799
mp 27827 27852 27857
mp 390 2799 2799
intro 27859
intro 27860
mp 392 2799 27861
intro 27862
dne 27863
mp 390 27858 27864
spec 381 208 2799
subst 27844 24782 6 27865 27866
mp 27835 27836 27867
intro 27868
mp 410 2799 27869
intro 27870
spec 408 1 2799
imp 136 26806
imp 475 27873
= 27001 17
imp 27875 89
all 27876
imp 27877 89
imp 123 27045
imp 27878 27879
all 27880
spec 140 24766 2799
spec 27881 5 27882
spec 27874 6 27883
mp 386 27884 27404
spec 117 5 2799
mp 20374 27885 27886
mp 27763 2799 27887
mp 27767 27888 2799
intro 27889
mp 27770 27872 27890
intro 27891
mp 410 2799 27892
intro 27893
mp 27768 27871 27894
intro 27895
dne 27896
intro 27897
gen 27898
gen 27899
mp 413 27823 27900
intro 27901
spec 107 24766 2799
mp 378 2799 27903
spec 372 1 2799
mp 372 27904 27905
intro 27906
gen 27907
mp 382 27902 27908
intro 27909
s 24766
+ 1 1
+ 27911 27912
= 27913 24782
spec 370 27912 2799
+ 5 5
+ 366 27916
= 27917 1
= 1 368
subst 27919 24782 24968 25214 25211
+ 25401 27912
+ 51 365
+ 27922 27916
= 27923 1
+ 24766 27912
+ 51 27925
+ 365 27916
+ 51 27927
= 27928 298
= 27927 1
+ 24766 1
+ 1 27931
+ 365 5
+ 5 27933
= 27934 8
spec 25409 1 25410
refl 27932
law 27937
subst 27935 27931 24966 27936 27938
spec 24999 1 25000
subst 27930 27932 24967 27939 27940
refl 27926
law 27942
subst 27929 27925 24967 27941 27943
+ 27922 1
= 27945 24835
spec 9522 24766 9523
spec 27946 27912 27947
subst 27924 27926 24968 27944 27948
+ 1 27916
= 27917 27950
= 366 1
= 1 25406
= 25406 1
+ 24766 0
s 27955
+ 365 0
s 27957
= 27958 208
add0 24766
law 27960
refl 27956
law 27962
subst 27959 27955 24766 27961 27963
addS 24766 0
law 27965
subst 27954 27956 27911 27964 27966
refl 25404
law 27968
subst 27953 25404 27911 27967 27969
subst 27952 25404 25401 25411 27970
refl 27913
law 27972
subst 27951 27911 25401 27971 27973
subst 27918 27921 24968 27949 27974
subst 27918 24968 24782 27920 27975
mp 27914 27915 27976
intro 27977
gen 27978
mp 373 27910 27979
intro 27980
mp 201 2799 21086
intro 27982
dne 27983
intro 27984
gen 27985
gen 27986
mp 364 27981 27987
intro 27988
spec 224 5 23433
mp 219 27990 16322
imp 1702 136
spec 125 5 2799
spec 27992 1 27993
subst 261 1 5 2799 5653
mp 119 27994 27995
mp 123 2799 27996
intro 27997
mp 269 27991 27998
intro 27999
gen 28000
gen 28001
mp 360 27989 28002
intro 28003
+ 344 0
= 28005 0
spec 347 0 2799
= 28005 1
= 28005 7753
mul0 0
law 28010
refl 28005
law 28012
subst 28009 344 0 28011 28013
subst 28008 26212 0 26214 28014
mp 28006 28007 28015
intro 28016
mp 349 2799 28017
= 26188 350
spec 352 0 2799
subst 26191 51 350 26043 26201
mp 28019 28020 28021
intro 28022
mp 354 28018 28023
intro 28024
mp 357 28004 28025
intro 28026
= 13357 17
spec 16061 59 2799
* 755 69
= 28030 1
* 9080 5
= 28032 1
= 28032 64
refl 13127
law 28035
subst 28034 1590 127 2799 28036
subst 28033 330 17 2799 28037
= 1 28032
* 755 70
= 13082 28040
spec 3303 5 3304
spec 28041 1 28042
subst 28039 13127 13357 28043 28036
subst 28031 13127 17 28038 28044
mp 28028 28029 28045
intro 28046
mp 16063 2799 28047
intro 28048
gen 28049
mp 333 2799 28050
intro 28051
dne 28052
mp 12638 2799 28053
intro 28054
gen 28055
mp 333 2799 28056
intro 28057
dne 28058
intro 28059
intro 28060
gen 28061
gen 28062
gen 28063
mp 343 28027 28064
intro 28065
spec 280 1 2799
mp 254 28067 2799
mp 268 28068 2799
imp 806 89
imp 254 28070
imp 28071 89
imp 28072 89
imp 510 28073
imp 28074 89
imp 28075 89
all 28076
imp 28077 89
spec 28076 1 2799
spec 295 5 5602
mp 258 28080 2799
= 0 5
spec 3150 5 3151
spec 3162 5 3167
mp 3160 28084 3169
mp 428 28085 2799
mp 443 28083 28086
mp 28082 28087 6102
intro 28088
mp 293 28081 28089
mp 206 28090 14671
intro 28091
mp 3149 14670 28092
mp 302 26377 28093
mp 4281 28094 26383
mp 254 2799 28095
mp 293 6097 28089
mp 219 27990 28097
mp 269 28098 2799
mp 317 28096 28099
intro 28100
mp 320 5627 28101
intro 28102
mp 323 28079 28103
intro 28104
intro 28105
mp 269 2799 2799
intro 28107
intro 28108
mp 271 2799 28109
intro 28110
dne 28111
mp 269 28106 28112
intro 28113
mp 260 2799 2799
intro 28115
intro 28116
mp 271 2799 28117
intro 28118
dne 28119
mp 260 28114 28120
intro 28121
mp 272 2799 2799
intro 28123
intro 28124
mp 274 2799 28125
intro 28126
dne 28127
mp 272 28122 28128
intro 28129
mp 274 2799 5629
intro 28131
dne 28132
mp 258 28130 28133
intro 28134
mp 275 28135 2799
mp 28078 2799 28136
intro 28137
gen 28138
mp 277 28069 28139
intro 28140
dne 28141
intro 28142
intro 28143
gen 28144
mp 329 28066 28145
intro 28146
= 13897 17
imp 28148 89
all 28149
imp 28150 89
= 128 163
imp 28152 89
all 28153
imp 28154 89
= 143 161
imp 28156 89
all 28157
imp 28158 89
= 162 5
imp 28160 89
all 28161
imp 28162 89
imp 28163 1012
imp 28159 28164
spec 19557 70 19558
spec 28165 5 28166
= 143 1590
imp 28168 89
all 28169
imp 28170 89
imp 302 28171
spec 308 17 2799
spec 28172 1 28173
mp 302 28174 14674
mp 28155 28167 28175
imp 15143 28163
spec 125 70 2799
spec 28177 5 28178
mp 288 28179 2799
mp 28151 28176 28180
intro 28181
= 163 330
subst 28183 1 0 2799 12877
subst 15143 9304 0 13951 28184
subst 1702 70 0 28185 15156
mp 292 2799 28186
intro 28187
mp 207 28182 28188
mp 132 2799 28189
intro 28190
gen 28191
mp 290 2799 28192
intro 28193
dne 28194
intro 28195
intro 28196
gen 28197
gen 28198
mp 313 28147 28199
intro 28200
+ 12793 1
= 28202 69
imp 28203 89
all 28204
imp 28205 89
= 25 12793
imp 28207 89
all 28208
imp 28209 89
= 128 22506
imp 28211 89
all 28212
imp 28213 89
+ 22506 1
= 28215 5
imp 28216 89
all 28217
imp 28218 89
imp 28219 136
imp 28214 28220
spec 21234 9539 21235
spec 28221 59 28222
= 5 9539
spec 27992 9539 27993
= 1 12793
refl 9539
law 28227
subst 28226 9539 5 21770 28228
mp 28224 28225 28229
mp 28210 28223 28230
= 28215 163
imp 28232 89
all 28233
imp 28234 89
imp 302 28235
imp 13431 28236
= 162 1590
imp 28238 89
all 28239
imp 28240 89
imp 123 28241
imp 21282 28242
all 28243
spec 27087 5 27088
spec 28244 51 28245
spec 28237 1 28246
mp 13427 28247 13453
mp 302 28248 2799
mp 28206 28231 28249
intro 28250
gen 28251
gen 28252
mp 309 28201 28253
intro 28254
mp 206 2799 6125
intro 28256
intro 28257
intro 28258
gen 28259
gen 28260
mp 297 28255 28261
intro 28262
subst 7685 48 5 2799 7687
subst 1702 48 0 5795 28264
mp 292 2799 28265
intro 28266
gen 28267
mp 284 2799 28268
intro 28269
dne 28270
intro 28271
gen 28272
mp 287 28263 28273
intro 28274
imp 515 89
imp 28276 89
imp 260 28277
imp 28278 89
imp 28279 89
imp 510 28280
imp 28281 89
imp 28282 89
all 28283
imp 28284 89
spec 28283 1 2799
mp 269 28115 2799
intro 28287
mp 272 5627 28288
intro 28289
mp 275 28286 28290
intro 28291
mp 28285 2799 28292
intro 28293
dne 28294
intro 28295
intro 28296
gen 28297
mp 264 26438 28298
intro 28299
mp 267 2799 28300
intro 28301
dne 28302
intro 28303
intro 28304
gen 28305
mp 281 28275 28306
intro 28307
+ 6904 1
= 28309 6900
imp 28310 89
all 28311
imp 28312 89
= 8597 18
imp 28314 89
all 28315
imp 28316 89
imp 28317 21231
all 28318
spec 181 5 2799
spec 28319 1 28320
spec 179 51 28321
= 184 6900
imp 28323 89
all 28324
imp 28325 89
= 28309 183
imp 28327 89
all 28328
imp 28329 89
+ 8548 1
= 28331 394
imp 28332 89
all 28333
imp 28334 89
= 28331 5
imp 28336 89
all 28337
imp 28338 89
imp 2826 28339
imp 28335 28340
+ 8584 1
= 28342 17
imp 28343 89
all 28344
imp 28345 89
= 28342 5
imp 28347 89
all 28348
imp 28349 89
imp 123 28350
imp 28346 28351
all 28352
spec 140 6900 2799
spec 28353 6 28354
spec 28341 7748 28355
= 6900 6
imp 6906 28339
spec 125 6900 2799
spec 28358 6 28359
subst 6861 6 6869 6923 6863
subst 6906 6869 6 28361 6903
mp 28357 28360 28362
mp 28330 28356 28363
= 7 6900
imp 28365 89
all 28366
imp 28367 89
spec 26937 7748 26938
mp 188 28369 2799
= 208 7748
spec 10016 7748 10017
subst 7751 7748 298 7750 7765
subst 7747 298 7748 28373 7767
mp 28371 28372 28374
mp 28368 28370 28375
mp 28326 28364 28376
mp 28313 28322 28377
intro 28378
gen 28379
gen 28380
mp 248 28308 28381
intro 28382
= 236 235
= 235 13222
imp 28385 13603
imp 24054 28386
= 13222 236
imp 28388 1701
imp 21231 28389
all 28390
spec 241 5 2799
spec 28391 17 28392
spec 28387 1 28393
mp 766 28394 27096
= 1 9473
refl 235
law 28397
subst 28396 235 236 2799 28398
mp 28384 28395 28399
subst 515 5 17 28400 5738
mp 37 2799 28401
intro 28402
= 13222 235
imp 28404 16965
imp 147 28405
* 142 208
= 28407 236
imp 28408 14213
imp 16101 28409
all 28410
spec 241 17 2799
spec 28411 5 28412
spec 28406 1 28413
mp 132 28414 2799
mp 237 28415 2799
mp 37 2799 28416
intro 28417
mp 27092 28403 28418
intro 28419
dne 28420
intro 28421
gen 28422
gen 28423
gen 28424
mp 245 28383 28425
intro 28426
= 25208 0
= 142 143
= 1 21908
refl 8201
law 28431
subst 28430 8201 127 13948 28432
subst 28429 0 1 5759 28433
subst 3607 128 17 2799 28434
intro 28435
= 25730 0
= 9620 0
imp 28438 206
spec 233 64 2799
spec 28439 1 28440
+ 3454 5
= 28442 1
= 1 25865
mulS 1 5
law 28445
refl 25208
law 28447
subst 28444 25208 25730 28446 28448
subst 28443 25208 0 2799 28449
mp 28437 28441 28450
mp 206 28436 28451
intro 28452
+ 9473 25208
+ 9473 0
= 28454 28455
+ 1 25865
= 28457 7753
= 25865 0
imp 28458 28459
+ 1 25870
= 28461 13
= 25870 5
imp 28462 28463
all 28464
spec 46 25208 2799
spec 28465 0 28466
spec 28460 9473 28467
* 142 183
+ 28469 25865
= 28470 1
* 128 6
* 8596 183
= 28473 1
* 17 6
* 127 183
= 28476 1
+ 28469 0
= 1 28478
add0 9473
law 28480
refl 28455
law 28482
subst 28479 28455 9473 28481 28483
= 1 28469
refl 9473
law 28486
subst 28485 9473 28475 2799 28487
subst 28477 9473 28455 28484 28488
= 28473 9475
refl 28472
law 28491
subst 28490 128 17 2799 28492
subst 28474 28475 28455 28489 28493
+ 7724 127
+ 64 28495
+ 1 28496
= 1 28473
* 6875 6869
* 8849 6871
= 28500 1
+ 9489 28495
+ 9491 1
= 28503 9621
spec 22 64 8868
spec 28504 28495 28505
* 127 6869
+ 9528 28507
* 142 6871
+ 9531 28509
= 28510 1
+ 9489 28507
+ 9491 28509
= 28513 28503
= 28509 1
spec 8825 7724 8826
+ 22506 163
+ 12821 161
= 28518 1
+ 127 163
+ 142 161
= 28521 143
refl 28520
law 28523
subst 28522 163 7724 10627 28524
= 28518 24562
spec 53 127 2799
refl 28517
law 28528
subst 28526 22506 127 28527 28529
subst 28519 28520 7725 28525 28530
* 142 298
+ 12821 1592
= 28532 28533
spec 24353 51 24354
spec 28534 5 28535
subst 28515 28517 7725 28531 28536
subst 28515 7725 28495 28516 28537
refl 28512
law 28539
subst 28514 28507 28495 28538 28540
+ 1 28509
= 28510 28542
refl 28508
law 28544
subst 28543 9528 9489 9552 28545
subst 28511 28512 28502 28541 28546
* 8849 1
+ 59 1592
= 28548 28549
spec 79 127 21818
spec 28550 6869 28551
subst 28501 28508 28502 28547 28552
subst 28501 28502 28497 28506 28553
* 6875 6
* 8849 183
= 28556 28548
refl 28555
law 28558
subst 28557 6 6869 6923 28559
subst 28490 128 6875 8827 28492
subst 28474 28555 28499 28560 28561
subst 28474 28499 28497 28554 28562
subst 28498 28472 28497 28563 28492
+ 28495 9489
+ 1818 142
+ 28566 9491
= 28567 1
+ 64 127
+ 1 28569
+ 7724 28570
+ 3454 142
+ 5 28572
+ 1818 28573
= 28574 1
+ 7724 28569
+ 1 28576
+ 1818 28572
+ 5 28578
= 28579 8
+ 1818 9620
+ 3454 10555
= 28581 28582
spec 10570 64 10571
spec 28583 127 28584
refl 28577
law 28586
subst 28580 28576 28496 28585 28587
spec 10570 1 10571
spec 23581 28569 28589
subst 28575 28577 28497 28588 28590
+ 127 9489
+ 7724 28592
+ 142 9491
+ 1818 28594
= 28595 10555
= 28594 1
+ 127 64
+ 1 28598
+ 142 3454
+ 5 28600
= 28601 8
spec 8825 64 8826
refl 28599
law 28604
subst 28602 28598 28569 28603 28605
spec 8579 64 22131
subst 28597 28599 28570 28606 28607
refl 28593
law 28609
subst 28596 28592 28570 28608 28610
+ 28566 1
+ 1818 143
= 28612 28613
+ 2465 5
+ 28615 1
= 28616 10566
all 28617
spec 23 7724 2799
spec 28618 127 28619
spec 28614 9489 28620
subst 28568 28593 28571 28611 28621
subst 28568 28571 28497 28591 28622
+ 28495 25208
+ 28566 25865
= 28625 28612
= 25865 1
= 25865 59
subst 28628 6 6869 6923 28448
subst 28627 9528 9489 9552 28629
refl 28624
law 28631
subst 28626 25208 9489 28630 28632
= 28470 28457
= 28469 1
= 28469 1592
subst 28636 6 6869 6923 28487
subst 28635 28507 28495 28538 28637
refl 28454
law 28639
subst 28634 9473 28495 28638 28640
subst 28471 28624 28565 28633 28641
subst 28471 28565 28497 28623 28642
subst 28471 28497 28472 28564 28643
subst 28471 28472 28455 28494 28644
mp 28456 28468 28645
mp 28428 28453 28646
mp 16965 2799 28647
intro 28648
gen 28649
mp 131 2799 28650
intro 28651
dne 28652
intro 28653
intro 28654
gen 28655
gen 28656
gen 28657
mp 242 28427 28658
intro 28659
= 12394 0
= 208 0
imp 28661 28662
imp 232 28663
all 28664
= 7753 0
imp 28666 14716
ind 232
mp 28667 28668 14731
= 9 0
nz 8
law 28671
addS 5 1
law 28673
subst 12396 12394 9 28674 12400
subst 12393 12394 0 2799 28675
mp 28670 28672 28676
intro 28677
dne 28678
intro 28679
intro 28680
gen 28681
mp 28665 28669 28682
gen 28683
mp 234 28660 28684
intro 28685
spec 17373 1 17374
spec 2828 5 28687
spec 18516 1 18517
mp 123 28689 2799
mp 202 28690 2799
mp 201 28688 28691
mp 219 28692 2799
mp 19784 19785 28693
intro 28694
dne 28695
intro 28696
intro 28697
gen 28698
gen 28699
mp 230 28686 28700
intro 28701
mp 207 25484 2799
spec 437 1 2799
+ 434 5
= 28705 1
= 1 148
refl 150
law 28708
subst 28707 150 17 2799 28709
subst 1472 17 150 28710 5087
= 28705 143
+ 8519 1
+ 8572 5
= 28714 1
+ 8572 1
= 28716 8832
spec 9522 127 9523
spec 28717 1 28718
subst 28715 8575 8816 8830 28719
= 28705 13
refl 480
law 28722
subst 28721 394 8519 22663 28723
subst 28706 28713 8816 28720 28724
subst 28706 8816 8813 8847 28725
subst 28712 208 5 16561 28726
subst 28706 150 17 28711 28727
mp 2819 28704 28728
intro 28729
mp 439 2799 28730
intro 28731
gen 28732
mp 211 28703 28733
intro 28734
dne 28735
mp 2822 2799 28736
intro 28737
= 127 128
subst 28739 0 1 5759 8207
subst 4878 25 5 2799 28740
mp 37 2799 28741
intro 28742
dne 28743
mp 2822 2799 28744
intro 28745
mp 207 28738 28746
intro 28747
dne 28748
mp 2822 2799 28749
intro 28750
gen 28751
mp 122 2799 28752
intro 28753
dne 28754
intro 28755
intro 28756
gen 28757
gen 28758
mp 226 28702 28759
intro 28760
= 8 183
imp 28762 89
all 28763
imp 28764 89
imp 361 28765
all 28766
imp 221 28767
all 28768
imp 112 89
imp 28770 1444
all 28771
ind 221
mp 112 2799 2834
intro 28774
dne 28775
intro 28776
gen 28777
mp 28772 28773 28778
spec 189 17 11115
spec 27093 1 2799
imp 1012 14428
spec 190 17 2799
spec 28782 1 28783
mp 136 28784 2799
subst 14404 208 5 16561 28785
mp 2822 2799 28786
intro 28787
mp 680 28781 28788
mp 676 28780 28789
subst 25852 208 5 16561 28790
mp 13462 2799 28791
intro 28792
gen 28793
mp 211 28703 28794
intro 28795
dne 28796
mp 28765 2799 28797
intro 28798
spec 112 6 2799
subst 25786 0 1 5759 28800
mp 28765 2799 28801
intro 28802
mp 207 28799 28803
intro 28804
dne 28805
intro 28806
gen 28807
intro 28808
gen 28809
mp 28769 28779 28810
mp 222 28761 28811
intro 28812
imp 28662 89
= 6 208
imp 28815 89
all 28816
imp 28817 89
imp 28814 28818
imp 213 28819
all 28820
imp 14716 89
= 0 208
imp 28823 89
all 28824
imp 28825 89
imp 28822 28826
ind 213
mp 14716 2799 13575
intro 28829
dne 28830
intro 28831
mp 28827 28828 28832
= 208 208
spec 28816 1 2799
refl 208
law 28836
mp 28834 28835 28837
intro 28838
intro 28839
intro 28840
gen 28841
mp 28821 28833 28842
mp 214 28813 28843
intro 28844
mp 201 28688 2799
spec 125 1 2799
spec 124 5 28847
subst 515 5 1 2799 5738
mp 261 28848 28849
mp 219 28846 28850
mp 19784 19785 28851
intro 28852
intro 28853
gen 28854
gen 28855
mp 205 28845 28856
intro 28857
nz 1
law 28859
= 12394 6907
= 9676 7753
imp 28862 11028
+ 1 183
= 28864 13
= 183 5
imp 28865 28866
all 28867
spec 46 208 2799
spec 28868 0 28869
spec 28863 5 28870
subst 24060 5 6907 8211 2799
subst 12397 9609 7 24070 12402
subst 12397 7 6907 28872 28873
mp 28861 28871 28874
mp 28662 28860 28875
mp 89 2799 28876
intro 28877
gen 28878
mp 194 2799 28879
intro 28880
dne 28881
intro 28882
gen 28883
mp 197 28858 28884
intro 28885
spec 14458 1 2799
+ 394 5
= 28888 208
= 1 150
refl 25
law 28891
subst 28890 25 5 2799 28892
subst 515 5 25 28893 5738
= 28888 1
+ 51 42
s 25
s 150
= 1 28898
= 28898 1
+ 42 51
+ 6856 51
= 28902 1
+ 1 6871
spec 8855 17 8857
+ 1 6904
+ 5 8548
= 28907 8
refl 28906
law 28909
subst 28908 6904 6871 8547 28910
+ 6856 1
= 28912 9507
spec 22 17 8868
spec 28913 51 28914
subst 28903 28906 28904 28911 28915
subst 28903 28904 28896 28905 28916
s 42
= 1 28902
+ 42 0
s 28920
+ 6856 0
s 28922
= 28923 208
add0 42
law 28925
refl 28921
law 28927
subst 28924 28920 42 28926 28928
addS 42 0
law 28930
subst 28903 28921 28918 28929 28931
refl 28901
law 28933
subst 28919 28901 28918 28932 28934
= 28898 208
refl 28897
law 28937
subst 28936 25 42 15625 28938
subst 28900 28918 28901 28935 28939
subst 28900 28901 28896 28917 28940
subst 28899 28897 28896 28941 28938
+ 8519 5
= 28943 1
+ 51 150
= 28945 298
refl 9518
law 28947
subst 28946 25 42 15625 28948
= 28713 8575
spec 9522 17 9523
spec 28950 1 28951
subst 28944 9518 28896 28949 28952
= 28888 13
refl 184
law 28955
subst 28954 183 6871 8562 28956
subst 28895 9517 28896 28953 28957
subst 28895 28896 28897 28942 28958
subst 28889 25 5 28894 28959
mp 185 28887 28960
intro 28961
mp 14460 2799 28962
intro 28963
gen 28964
mp 122 2799 28965
intro 28966
dne 28967
intro 28968
gen 28969
gen 28970
mp 191 28886 28971
intro 28972
spec 145 1 2799
+ 128 5
= 28975 18
= 8597 128
= 8596 127
imp 28977 28978
= 19266 8
= 19265 5
imp 28980 28981
all 28982
spec 40 128 2799
spec 28983 17 28984
spec 28979 5 28985
+ 8596 17
= 28987 1
+ 1 6856
+ 148 5
= 1 28990
= 28990 1
+ 8513 5
= 28993 1
+ 5 6875
spec 32 127 9511
+ 17 8596
= 28997 25
refl 9507
law 28999
subst 28998 128 6875 8827 29000
+ 8513 1
+ 17 143
= 29002 29003
spec 21655 127 21656
spec 29004 1 29005
subst 28994 9507 28995 29001 29006
subst 28994 28995 28989 28996 29007
= 28990 13
refl 174
law 29010
subst 29009 150 6856 15911 29011
subst 28992 28912 28989 29008 29012
subst 28991 174 28989 29013 29011
+ 6875 5
+ 8849 17
= 29016 1
+ 1 150
+ 5 148
= 29019 8
refl 29018
law 29021
subst 29020 150 6856 15911 29022
spec 8867 5 8869
subst 29017 29018 28989 29023 29024
= 28987 42
refl 28975
law 29027
subst 29026 128 6875 8827 29028
subst 28988 29015 28989 29025 29029
subst 28988 28989 174 29014 29030
subst 28988 174 18 2799 29031
mp 28976 28986 29032
mp 129 28974 29033
intro 29034
mp 147 2799 29035
intro 29036
gen 29037
mp 177 2799 29038
intro 29039
dne 29040
intro 29041
gen 29042
gen 29043
gen 29044
mp 182 28973 29045
intro 29046
= 27600 161
imp 29048 89
all 29049
imp 29050 89
= 27612 4398
imp 29052 89
all 29053
imp 29054 89
+ 7724 1592
+ 4398 29056
= 29057 161
spec 29053 29056 2799
+ 1818 64
+ 3333 29060
= 29061 3457
= 1 21550
refl 858
law 29064
subst 29063 858 142 2799 29065
subst 6860 142 858 29066 6866
* 21550 5
+ 1818 29068
+ 3333 29069
* 21550 1
= 29070 29071
= 1 8596
subst 29073 128 17 2799 8669
subst 1472 17 128 29074 5087
= 29070 1
+ 7724 2465
+ 3351 29077
+ 64 29078
* 858 128
* 21550 8596
= 1 29081
= 29081 1
+ 5 755
* 29084 6875
+ 17 591
* 29086 8849
= 29087 1
+ 64 7724
+ 3351 2465
+ 29089 29090
+ 3454 1818
+ 5104 3290
+ 29092 29093
= 29094 1
+ 7724 29090
+ 64 29096
+ 1818 29093
+ 3454 29098
= 29099 9620
+ 1818 21627
+ 5104 10555
= 29101 29102
spec 10570 3351 10571
spec 29103 2465 29104
refl 29097
law 29106
subst 29100 29096 29078 29105 29107
+ 29092 1
= 29109 28582
spec 9664 7724 9665
spec 29110 29090 29111
subst 29095 29097 29079 29108 29112
* 5 6875
* 755 6875
+ 29114 29115
* 17 8849
* 591 8849
+ 29117 29118
= 29119 1
+ 29089 29115
+ 29092 29118
= 29122 29109
= 29118 1
+ 1559 4398
+ 3299 3333
= 29126 1
+ 3351 4398
+ 5104 3333
= 29129 21627
refl 29128
law 29131
subst 29130 4398 2465 4701 29132
+ 1 3333
= 29126 29134
refl 29125
law 29136
subst 29135 1559 3351 5112 29137
subst 29127 29128 29090 29133 29138
spec 16371 1 16372
spec 9098 127 29140
subst 29124 29125 29090 29139 29141
refl 29121
law 29143
subst 29123 29115 29090 29142 29144
+ 1 29118
= 29119 29146
= 29117 1
+ 59 7724
+ 69 1818
= 29150 10556
refl 29149
law 29152
subst 29151 59 64 5610 29153
spec 21761 1 21762
spec 72 127 29155
subst 29148 29149 29089 29154 29156
refl 29116
law 29158
subst 29147 29114 29089 29157 29159
subst 29120 29121 29091 29145 29160
* 29086 1
+ 70 3131
= 29162 29163
* 150 1
+ 330 59
= 29165 29166
all 29167
spec 80 5 2799
spec 29168 755 29169
spec 29164 6875 29170
subst 29088 29116 29091 29161 29171
subst 29088 29091 29079 29113 29172
* 29084 128
* 29086 8596
= 29175 29162
refl 29174
law 29177
subst 29176 128 6875 8827 29178
* 1 8596
= 29081 29180
spec 15694 5 15695
refl 29080
law 29183
subst 29181 858 29084 29182 29184
subst 29083 29174 29085 29179 29185
subst 29083 29085 29079 29173 29186
subst 29082 29080 29079 29187 29184
+ 3351 7724
+ 64 29189
+ 2465 29190
+ 5104 1818
+ 3454 29192
+ 3290 29193
= 29194 1
+ 2465 29189
+ 64 29196
+ 3290 29192
+ 3454 29198
= 29199 9620
= 29198 1
+ 2465 7724
+ 3351 29202
+ 3290 1818
+ 5104 29204
= 29205 21627
+ 3290 1
+ 1 3290
= 29207 29208
spec 15 2465 2799
spec 29209 7724 29210
refl 29203
law 29212
subst 29206 29202 29077 29211 29213
+ 3290 21627
+ 5104 29207
= 29215 29216
+ 2454 8
+ 2454 1
+ 5 29219
= 29218 29220
all 29221
spec 34 2465 2799
spec 29222 3351 29223
spec 29217 7724 29224
subst 29201 29203 29078 29214 29225
refl 29197
law 29227
subst 29200 29196 29078 29226 29228
+ 3290 9620
+ 3454 29207
= 29230 29231
spec 29222 64 29223
spec 29232 29189 29233
subst 29195 29197 29079 29229 29234
* 858 1
+ 7724 29236
+ 2465 29237
+ 3290 29069
= 29239 29207
= 29069 1
+ 64 3351
+ 7724 29242
+ 3454 5104
+ 1818 29244
= 29245 1
+ 7724 3351
+ 64 29247
+ 1818 5104
+ 3454 29249
= 29250 9620
spec 10557 3351 10558
refl 29248
law 29253
subst 29251 29247 29189 29252 29254
spec 28583 3351 28584
subst 29246 29248 29190 29255 29256
= 29069 10555
= 29068 1
* 29084 1
* 29086 5
= 29261 1
+ 59 1559
+ 69 3299
= 29264 1
+ 64 1559
+ 3454 3299
= 29267 9620
refl 29266
law 29269
subst 29268 1559 3351 5112 29270
= 29264 16342
refl 29263
law 29273
subst 29272 59 64 5610 29274
subst 29265 29266 29242 29271 29275
spec 29164 1 29170
subst 29262 29263 29242 29276 29277
= 29068 64
refl 29236
law 29280
subst 29279 858 29084 29182 29281
subst 29259 29260 29242 29278 29282
refl 29237
law 29284
subst 29258 29236 29242 29283 29285
subst 29241 29243 29190 29257 29286
refl 29238
law 29288
subst 29240 29237 29190 29287 29289
+ 1 29069
= 29070 29291
+ 4398 29237
refl 29293
law 29294
subst 29292 4398 2465 4701 29295
subst 29076 29238 29191 29290 29296
subst 29076 29191 29079 29235 29297
subst 29076 29079 29080 29188 29298
subst 29072 128 17 29075 29299
subst 29062 858 142 29067 29300
mp 29058 29059 29301
intro 29302
mp 29055 2799 29303
intro 29304
gen 29305
mp 131 2799 29306
intro 29307
dne 29308
mp 29051 2799 29309
intro 29310
gen 29311
mp 146 2799 29312
intro 29313
dne 29314
intro 29315
intro 29316
gen 29317
gen 29318
gen 29319
gen 29320
mp 173 29047 29321
intro 29322
+ 2416 1
= 29324 148
imp 29325 89
all 29326
imp 29327 89
+ 2419 1
= 29329 2416
imp 29330 89
all 29331
imp 29332 89
+ 2416 8
= 29334 148
spec 29331 8 2799
+ 2419 18
= 29337 6875
+ 21550 1
= 29337 29339
= 29337 1
+ 5 8569
+ 1 29342
+ 858 128
+ 21550 8596
= 1 29345
= 29345 1
+ 29084 6875
+ 29086 8849
= 29349 1
+ 1 8569
+ 5 29351
spec 32 8569 9511
+ 755 6875
+ 5 29354
+ 591 8849
+ 17 29356
= 29357 25
= 29356 1
+ 1 2416
+ 5 2419
= 29361 8
spec 15694 127 15695
refl 29360
law 29364
subst 29362 2416 8569 29363 29365
+ 901 8
+ 5 15821
= 29367 29368
all 29369
spec 34 755 2799
spec 29370 1 29371
spec 8539 127 29372
subst 29359 29360 29351 29366 29373
refl 29355
law 29375
subst 29358 29354 29351 29374 29376
+ 29086 1
+ 17 8537
= 29378 29379
spec 21655 755 21656
spec 29380 6875 29381
subst 29350 29355 29352 29377 29382
subst 29350 29352 29343 29353 29383
+ 29084 128
+ 29086 8596
= 29386 29378
refl 29385
law 29388
subst 29387 128 6875 8827 29389
+ 1 8596
= 29345 29391
refl 29344
law 29393
subst 29392 858 29084 29182 29394
subst 29347 29385 29348 29390 29395
subst 29347 29348 29343 29384 29396
subst 29346 29344 29343 29397 29394
+ 8569 13
+ 142 591
+ 29400 7161
= 29401 1
+ 1 29084
+ 127 29403
+ 5 29086
+ 142 29405
= 29406 1
+ 127 29084
+ 1 29408
+ 142 29086
+ 5 29410
= 29411 8
+ 142 25
= 29413 29003
spec 8837 5 8838
spec 29414 755 29415
refl 29409
law 29417
subst 29412 29408 29342 29416 29418
spec 8579 29084 22131
subst 29407 29409 29343 29419 29420
+ 755 13
+ 127 29422
+ 591 7161
+ 142 29424
= 29425 143
= 29424 1
+ 1 858
+ 5 21550
= 29429 8
refl 29428
law 29431
subst 29430 858 29084 29182 29432
spec 8539 5 29372
subst 29427 29428 29403 29433 29434
refl 29423
law 29436
subst 29426 29422 29403 29435 29437
+ 29400 1
+ 142 8537
= 29439 29440
= 16093 8834
all 29442
spec 23 127 2799
spec 29443 755 29444
spec 29441 13 29445
subst 29402 29423 29404 29438 29446
subst 29402 29404 29343 29421 29447
+ 8569 8
+ 29400 18
= 29450 29439
refl 29449
law 29452
subst 29451 8 13 9646 29453
+ 1 18
= 29337 29455
refl 29334
law 29457
subst 29456 2416 8569 29363 29458
subst 29341 29449 29399 29454 29459
subst 29341 29399 29343 29448 29460
subst 29341 29343 29344 29398 29461
subst 29340 128 17 29075 29462
subst 29338 858 142 29067 29463
mp 29335 29336 29464
intro 29465
mp 29333 2799 29466
intro 29467
gen 29468
mp 131 2799 29469
intro 29470
dne 29471
mp 29328 2799 29472
intro 29473
gen 29474
mp 146 2799 29475
intro 29476
dne 29477
intro 29478
intro 29479
gen 29480
gen 29481
gen 29482
gen 29483
mp 160 29323 29484
intro 29485
= 8577 17
spec 14445 8 2799
+ 755 18
= 29489 1
= 29489 13
= 1 19265
subst 29492 8596 127 2799 19394
subst 2502 127 8596 29493 4032
+ 1 8849
+ 19265 5
= 1 29496
= 29496 1
+ 19561 5
= 29499 1
+ 5 8824
spec 32 142 9511
+ 17 858
= 29503 25
spec 8527 1 8528
refl 8578
law 29506
subst 29504 143 8824 29505 29507
+ 19561 1
+ 17 8525
= 29509 29510
spec 21655 142 21656
spec 29511 1 29512
subst 29500 8578 29501 29508 29513
subst 29500 29501 29495 29502 29514
= 29496 13
spec 8527 5 8528
refl 8597
law 29518
subst 29516 8596 8849 29517 29519
subst 29498 8866 29495 29515 29520
subst 29497 8597 29495 29521 29519
+ 142 13
+ 755 7161
= 29524 1
+ 5 19265
= 29526 8
refl 29391
law 29528
subst 29527 8596 8849 29517 29529
spec 8540 1 8541
spec 8836 5 29531
subst 29525 29391 29495 29530 29532
= 29489 8525
refl 8577
law 29535
subst 29534 8 13 9646 29536
subst 29490 29523 29495 29533 29537
subst 29490 29495 8597 29522 29538
subst 29491 8596 127 29494 29539
subst 29490 128 17 29075 29540
mp 29487 29488 29541
intro 29542
mp 14447 2799 29543
intro 29544
gen 29545
mp 131 2799 29546
intro 29547
dne 29548
mp 21231 2799 29549
intro 29550
gen 29551
mp 131 2799 29552
intro 29553
dne 29554
intro 29555
intro 29556
gen 29557
gen 29558
gen 29559
mp 141 29486 29560
intro 29561
= 6907 1
spec 121 0 2799
= 6909 1
subst 29565 5 1 2799 6913
mp 29563 29564 29566
intro 29567
intro 29568
gen 29569
gen 29570
mp 126 29562 29571
intro 29572
= 7748 208
spec 115 51 2799
subst 1415 208 298 7767 28837
subst 7752 298 208 29576 7750
mp 29574 29575 29577
intro 29578
gen 29579
mp 118 29573 29580
intro 29581
spec 110 1 2799
mp 3 29583 9343
intro 29584
gen 29585
mp 113 29582 29586
intro 29587
= 7753 1
spec 105 0 2799
mp 29589 29590 7757
intro 29591
gen 29592
mp 108 29588 29593
intro 29594
* 1 0
= 29596 0
spec 100 0 2799
mul0 1
law 29599
mp 29597 29598 29600
intro 29601
gen 29602
mp 103 29595 29603
intro 29604
spec 95 1 2799
mp 56 29606 5740
intro 29607
gen 29608
mp 98 29605 29609
intro 29610
spec 90 51 2799
mp 53 29612 9542
intro 29613
gen 29614
mp 93 29611 29615
intro 29616
* 69 208
* 17 236
= 29618 29619
imp 84 29620
all 29621
* 59 0
* 5 29596
= 29623 29624
ind 84
* 69 0
= 29627 1
= 9304 70
= 1 9303
refl 29596
law 29631
subst 29630 29596 0 29600 29632
subst 29629 0 29596 29633 9309
subst 3148 9303 29624 29634 9310
mul0 59
law 29636
subst 29628 0 29624 29635 29637
mp 29625 29626 29638
* 739 6
= 29640 1
+ 82 69
* 739 5
+ 29643 739
= 29644 1
+ 83 69
+ 24695 739
= 29647 1
+ 59 5
* 17 29649
+ 69 17
* 127 29651
= 29652 330
= 1 28475
mulS 5 1
law 29655
refl 236
law 29657
subst 29654 236 29649 29656 29658
refl 29650
law 29660
subst 29653 29649 236 29659 29661
= 1 29652
* 127 1457
+ 24695 330
= 29664 29665
spec 22516 59 22517
spec 29666 5 29667
subst 29663 29650 29646 29668 29661
subst 29648 29650 29619 29662 29669
= 29644 23874
refl 29642
law 29672
subst 29671 82 83 2799 29673
subst 29645 29646 29619 29670 29674
mulS 69 1
law 29676
subst 29641 29642 29619 29675 29677
intro 29678
gen 29679
mp 29622 29639 29680
gen 29681
gen 29682
mp 87 29617 29683
intro 29684
* 2365 5
= 29686 1
* 1 18
* 5 2365
= 29689 1
+ 4800 64
+ 7724 3454
= 29692 1
+ 70 64
+ 163 3454
= 29695 13897
spec 66 1 2799
spec 65 5 29697
refl 29694
law 29699
subst 29696 64 59 29698 29700
= 29692 7822
spec 65 17 29697
refl 29691
law 29704
subst 29702 4800 70 29703 29705
subst 29693 29694 77 29701 29706
* 5 128
+ 7724 59
= 29708 29709
spec 73 17 9549
spec 29710 5 29711
subst 29690 29691 77 29707 29712
* 2365 1
* 1 2365
= 29714 29715
spec 66 18 2799
spec 29716 1 29717
subst 29687 29688 77 29713 29718
gen 29719
gen 29720
gen 29721
mp 81 29685 29722
intro 29723
* 17 12394
+ 69 235
= 29725 29726
imp 72 29727
all 29728
* 5 7753
+ 59 9303
= 29730 29731
ind 72
* 17 6907
= 29734 1
+ 59 0
+ 69 0
= 29737 1457
refl 29736
law 29739
subst 29738 0 9303 9310 29740
= 1 29737
add0 59
law 29743
subst 29742 29736 59 29744 29740
subst 26344 29736 29731 29741 29745
= 29734 70
refl 29730
law 29748
subst 29747 7753 1 7757 29749
subst 29735 59 29731 29746 29750
mp 29732 29733 29751
* 127 12395
= 29753 1
* 17 9
* 127 12382
= 29756 1
+ 68 17
* 127 18
+ 29759 127
= 29760 1
+ 71 17
+ 739 163
+ 29763 127
= 29764 1
+ 70 17
+ 69 29766
+ 163 127
+ 739 29768
= 29769 1655
mulS 17 1
law 29771
subst 28396 235 29766 29772 28398
refl 29767
law 29774
subst 29770 29766 235 29773 29775
+ 29763 1
+ 739 13897
= 29777 29778
+ 14194 1
+ 1686 8
= 29780 29781
all 29782
spec 23 69 2799
spec 29783 70 29784
spec 29779 17 29785
subst 29765 29767 29726 29776 29786
= 29760 6875
refl 29758
law 29789
subst 29788 68 71 2799 29790
subst 29761 29762 29726 29787 29791
mulS 17 8
law 29793
subst 29757 29758 29726 29792 29794
= 29753 330
refl 29725
law 29797
subst 29796 12394 9 28674 29798
subst 29754 29755 29726 29795 29799
intro 29800
gen 29801
mp 29729 29752 29802
gen 29803
gen 29804
mp 75 29724 29805
intro 29806
= 236 7813
imp 65 29808
all 29809
= 29596 48
ind 65
= 9303 1
subst 29813 0 48 7688 29600
mp 29811 29812 29814
= 28475 1
= 29651 1
spec 62 1 2799
spec 61 5 29818
subst 7816 7813 7815 29819 7833
= 29651 42
refl 29649
law 29822
subst 29821 59 64 2799 29823
subst 29817 7815 7813 29820 29824
subst 29816 29649 7813 29825 29656
intro 29826
gen 29827
mp 29810 29815 29828
gen 29829
mp 67 29807 29830
intro 29831
* 6 208
+ 236 208
= 29833 29834
imp 61 29835
all 29836
+ 29596 0
= 25619 29838
ind 61
= 25623 1
+ 9303 0
= 1 29842
add0 29596
law 29844
refl 29838
law 29846
subst 29843 29838 29596 29845 29847
subst 3148 29596 29838 29848 29633
subst 29841 0 29838 29849 25627
mp 29839 29840 29850
* 183 6
= 29852 1
+ 14472 183
= 29854 1
+ 60 6
+ 69 5
+ 29857 183
= 29858 1
+ 60 5
s 29860
+ 29857 17
s 29862
= 29863 1
+ 29649 1
s 29865
+ 29651 5
s 29867
= 29868 1
+ 29649 208
+ 29651 6
= 29871 9676
refl 29870
law 29873
subst 29872 29649 236 29659 29874
= 1 29871
addS 29649 1
law 29877
subst 29876 29870 29866 29878 29874
subst 29869 29870 29834 29875 29879
= 29863 208
+ 29857 1
+ 1457 5
= 29882 29883
+ 828 1
+ 1655 5
= 29885 29886
all 29887
spec 29 59 2799
spec 29888 1 29889
spec 29884 5 29890
refl 29861
law 29892
subst 29881 29860 29865 29891 29893
subst 29864 29866 29834 29880 29894
addS 60 5
law 29896
subst 29859 29861 29834 29895 29897
= 29854 28864
subst 29899 58 60 2799 25740
subst 29855 29856 29834 29898 29900
mulS 6 1
law 29902
subst 29853 25738 29834 29901 29903
intro 29904
gen 29905
mp 29837 29851 29906
gen 29907
mp 63 29832 29908
intro 29909
* 51 208
= 29911 208
imp 56 29912
all 29913
= 26115 0
ind 56
mp 29915 29916 26195
* 51 6
= 29918 1
+ 55 51
+ 557 51
= 29921 1
+ 55 0
s 29923
+ 557 0
s 29925
= 29926 1
subst 26273 55 1 2799 26275
= 29926 208
add0 55
law 29930
refl 29924
law 29932
subst 29929 29923 55 29931 29933
subst 29927 26266 208 29928 29934
addS 55 0
law 29936
subst 29922 29924 208 29935 29937
mulS 51 1
law 29939
subst 29919 29920 208 29938 29940
intro 29941
gen 29942
mp 29914 29917 29943
mp 57 29910 29944
intro 29945
= 9539 1
+ 29596 1
+ 9303 5
= 29949 1
= 29949 13
refl 29948
law 29952
subst 29951 29596 0 29600 29953
subst 29950 2 1 9343 29954
mulS 1 0
law 29956
subst 29947 29948 1 29955 29957
gen 29958
mp 54 29946 29959
intro 29960
* 0 208
= 29962 0
imp 49 29963
all 29964
= 344 0
ind 49
mp 29966 29967 28011
* 0 6
= 29969 1
+ 48 0
+ 7679 0
= 29972 1
add0 48
law 29974
subst 29973 48 0 2799 29975
mulS 0 1
law 29977
subst 29970 29971 0 29976 29978
intro 29979
gen 29980
mp 29965 29968 29981
mp 50 29961 29982
intro 29983
= 128 25
imp 29985 16965
= 143 8
imp 29987 14213
all 29988
spec 40 17 2799
spec 29989 5 29990
spec 29986 1 29991
= 150 1
spec 14 5 7749
subst 6857 13 8 29994 2799
subst 29993 42 8 29995 15625
mp 36 29992 29996
intro 29997
gen 29998
gen 29999
gen 30000
mp 47 29984 30001
intro 30002
+ 17 208
= 30004 12394
imp 30005 37
imp 38 30006
all 30007
= 6907 7753
imp 30009 119
ind 38
subst 29565 7753 1 7757 2799
subst 1702 6907 1 30012 8211
intro 30013
mp 30010 30011 30014
= 28897 9
inj 25 8
law 30017
+ 127 6
= 30019 1
subst 30020 12394 9 28674 2799
= 1 30019
addS 17 1
law 30023
refl 30004
law 30025
subst 30022 30004 28897 30024 30026
subst 28900 30004 9 30021 30027
mp 30016 30018 30028
mp 36 2799 30029
intro 30030
intro 30031
gen 30032
mp 30008 30015 30033
gen 30034
gen 30035
mp 41 30003 30036
intro 30037
+ 127 18
= 30039 1
+ 2365 5
= 30041 1
+ 16145 1
= 30043 22376
spec 21655 17 21656
spec 30044 1 30045
= 30041 13
spec 6876 5 6877
refl 19
law 30049
subst 30047 18 7161 30048 30050
subst 30042 11553 31 30046 30051
= 1 30041
+ 2365 1
= 30054 22375
spec 8599 5 8600
spec 30055 1 30056
subst 30053 19 20 30057 30050
subst 30040 19 31 30052 30058
gen 30059
gen 30060
gen 30061
mp 35 30038 30062
intro 30063
+ 17 13
+ 150 17
= 1 30066
spec 8599 1 8600
spec 21654 5 30068
refl 26
law 30070
subst 30067 26 30065 30069 30071
= 30039 128
refl 20
law 30074
subst 30073 8 13 9646 30075
subst 30040 30065 26 30072 30076
subst 30042 20 26 30077 30057
gen 30078
gen 30079
gen 30080
mp 30 30064 30081
intro 30082
+ 18 208
+ 17 12394
= 30084 30085
imp 21 30086
all 30087
+ 8 0
+ 5 7753
= 30089 30090
ind 21
+ 18 0
= 30093 1
= 1 6907
refl 7753
law 30096
subst 30095 7753 1 7757 30097
subst 12178 1 7753 30098 9346
add0 8
law 30100
subst 30094 8 30090 30099 30101
mp 30091 30092 30102
+ 2365 6
= 30104 1
s 19
s 30041
= 30107 1
s 20
s 30039
= 30110 1
+ 17 9
+ 127 12382
= 30113 128
refl 30112
law 30115
subst 30114 9 12394 28675 30116
= 1 30113
addS 17 8
law 30119
subst 30118 30112 30109 30120 30116
subst 30111 30112 30085 30117 30121
= 30107 208
refl 30106
law 30124
subst 30123 19 20 2799 30125
subst 30108 30109 30085 30122 30126
addS 18 1
law 30128
subst 30105 30106 30085 30127 30129
intro 30130
gen 30131
mp 30088 30103 30132
gen 30133
gen 30134
mp 24 30083 30135
intro 30136
= 12394 11530
imp 14 30138
all 30139
= 7753 2
ind 14
= 1 16083
refl 2
law 30144
subst 30143 2 1 9343 30145
subst 29563 1 2 30146 7757
mp 30141 30142 30147
spec 11 1 2799
spec 10 5 30149
subst 11532 11530 11476 30150 11538
subst 12404 8 13 2799 12406
subst 12393 11476 11530 30151 30152
subst 12397 9 11530 30153 28674
intro 30154
gen 30155
mp 30140 30148 30156
gen 30157
mp 16 30137 30158
intro 30159
+ 6 208
s 12394
= 30161 30162
imp 10 30163
all 30164
+ 208 0
= 30166 7754
ind 10
+ 6 0
= 30169 1
subst 28815 1 7753 30098 28837
add0 208
law 30172
subst 30170 208 7754 30171 30173
mp 30167 30168 30174
+ 183 6
= 30176 1
s 7
s 24058
= 30179 1
s 9
s 12382
= 30182 208
refl 30181
law 30184
subst 30183 9 12394 28675 30185
= 30179 208
refl 30178
law 30188
subst 30187 7 9 2799 30189
subst 30180 30181 30162 30186 30190
addS 6 1
law 30192
subst 30177 30178 30162 30191 30193
intro 30194
gen 30195
mp 30165 30175 30196
gen 30197
mp 12 30160 30198
intro 30199
+ 0 208
= 30201 208
imp 3 30202
all 30203
= 26212 0
ind 3
mp 30205 30206 26214
+ 0 6
= 30208 1
s 2
s 16083
= 30211 208
refl 30210
law 30213
subst 30212 2 1 2799 30214
addS 0 1
law 30216
subst 30209 30210 208 30215 30217
intro 30218
gen 30219
mp 30204 30207 30220
mp 4 30200 30221"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 8
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 8 result18
    (link Peanis.Theory.pa target part18.rest 4 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 * n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n2 * n3)) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + (n2 * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 * n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n2 * n3)) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + (n2 * n3)))))))))))))))) :=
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
