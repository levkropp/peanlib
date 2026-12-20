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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 4 2
v n2
= 10 11
imp 12 6
all 13
imp 14 6
= 4 0
= 2 0
imp 16 17
= 3 11
imp 19 6
all 20
imp 21 6
s 4
+ 23 2
v n3
= 24 25
imp 26 6
all 27
imp 28 6
* 11 4
+ 30 2
= 31 25
imp 32 6
imp 29 33
imp 34 6
imp 35 6
all 36
imp 37 6
imp 22 38
imp 39 6
imp 18 40
imp 41 6
s 25
+ 43 2
s 1
* 45 11
* 46 4
= 44 47
imp 48 6
all 49
imp 50 6
imp 42 51
all 52
imp 15 53
imp 9 54
all 55
all 56"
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
+ 116 17
+ 122 1
+ 101 5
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
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 7 5
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 5
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 1 0
imp 171 83
s 1
= 5 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 8 17
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
s 116
+ 196 1
= 197 101
imp 198 83
all 199
imp 200 83
s 122
+ 202 1
= 203 124
imp 204 83
all 205
imp 206 83
imp 97 207
imp 201 208
all 209
all 210
all 211
all 212
+ 51 1
= 214 17
imp 215 83
all 216
imp 217 83
= 5 0
imp 219 171
= 7 101
imp 221 83
all 222
imp 223 83
+ 69 1
= 225 101
imp 226 83
imp 224 227
imp 228 83
imp 229 83
all 230
imp 231 83
imp 218 232
imp 233 83
imp 220 234
imp 235 83
s 101
+ 237 1
* 17 6
= 238 239
imp 240 83
all 241
imp 242 83
imp 236 243
imp 218 244
all 245
all 246
all 247
= 214 5
imp 249 83
all 250
imp 251 83
imp 252 177
all 253
= 214 6
imp 255 83
all 256
imp 257 83
all 258
= 7 237
imp 260 83
all 261
imp 262 83
* 237 1
+ 264 5
= 265 17
imp 266 83
all 267
imp 268 83
imp 269 83
imp 263 270
imp 271 83
imp 272 83
all 273
imp 274 83
all 275
all 276
imp 232 83
all 278
imp 279 83
imp 252 280
all 281
all 282
= 17 0
= 1 101
imp 284 285
= 214 101
imp 287 83
all 288
imp 289 83
* 101 1
+ 291 5
= 292 116
imp 293 83
all 294
imp 295 83
imp 296 83
imp 224 297
imp 298 83
imp 290 299
imp 300 83
imp 286 301
imp 302 83
imp 229 303
all 304
all 305
all 306
all 307
= 1 17
imp 219 309
= 7 17
imp 311 83
all 312
imp 313 83
+ 70 5
= 315 101
imp 316 83
all 317
imp 318 83
imp 319 83
imp 314 320
imp 321 83
imp 218 322
imp 323 83
imp 310 324
imp 325 83
imp 326 83
all 327
imp 328 83
all 329
all 330
imp 180 314
all 332
all 333
v n5
s 335
= 197 336
imp 337 83
all 338
imp 339 83
* 196 5
+ 341 101
= 342 335
* 196 1
+ 344 17
= 345 335
imp 346 184
imp 343 347
imp 340 348
all 349
all 350
all 351
all 352
all 353
all 354
= 238 335
imp 356 83
all 357
imp 358 83
* 116 101
+ 360 17
= 361 335
imp 362 83
imp 359 363
imp 364 83
= 7 335
imp 366 83
all 367
imp 368 83
* 116 5
+ 370 1
= 371 335
imp 372 83
imp 369 373
imp 374 83
= 101 5
= 17 1
imp 377 83
imp 376 378
imp 379 83
imp 375 380
imp 365 381
all 382
all 383
all 384
all 385
all 386
all 387
imp 284 219
= 7 116
imp 390 83
all 391
imp 392 83
* 101 17
+ 394 1
= 395 116
imp 396 83
imp 393 397
imp 398 83
imp 399 83
all 400
imp 401 83
imp 290 402
imp 403 83
imp 389 404
imp 405 83
imp 303 229
imp 406 407
imp 290 408
all 409
all 410
all 411
all 412
imp 303 226
imp 406 414
all 415
all 416
all 417
all 418
all 227
imp 420 83
imp 236 421
all 422
all 423
all 424
+ 137 1
= 426 116
imp 427 83
all 428
imp 429 83
imp 184 430
imp 430 184
imp 432 83
imp 431 433
imp 434 83
imp 406 435
imp 290 436
all 437
all 438
all 439
all 440
+ 239 1
s 51
* 443 17
* 444 5
= 442 445
imp 446 83
all 447
imp 448 83
* 101 148
= 197 450
imp 451 83
all 452
imp 453 83
+ 450 1
= 455 5
imp 456 83
all 457
imp 458 83
= 197 5
imp 460 83
all 461
imp 462 83
imp 459 463
imp 454 464
* 443 5
* 466 1
+ 336 1
= 468 17
imp 469 83
all 470
imp 471 83
= 468 5
imp 473 83
all 474
imp 475 83
imp 97 476
imp 472 477
all 478
* 5 173
hyp
spec 114 148 481
spec 479 480 482
spec 465 467 483
imp 284 171
imp 393 428
imp 486 83
imp 487 83
all 488
imp 489 83
imp 290 490
imp 491 83
imp 485 492
imp 493 83
* 101 6
= 197 495
imp 496 83
all 497
imp 498 83
imp 494 499
imp 290 500
= 225 335
imp 502 83
imp 224 503
imp 504 83
imp 505 83
all 506
imp 507 83
imp 218 508
imp 509 83
imp 220 510
imp 511 83
= 468 239
imp 513 83
all 514
imp 515 83
imp 512 516
imp 218 517
all 518
spec 247 17 481
spec 519 5 520
spec 501 1 521
mp 218 522 481
mp 236 523 481
mp 243 484 524
+ 5 51
* 17 526
+ 527 1
= 528 445
imp 529 83
all 530
imp 531 83
= 442 527
imp 533 83
all 534
imp 535 83
+ 17 51
* 101 537
= 455 538
imp 539 83
all 540
imp 541 83
+ 538 1
= 543 5
imp 544 83
all 545
imp 546 83
imp 547 459
imp 542 548
* 116 237
+ 550 1
= 551 17
imp 552 83
all 553
imp 554 83
= 551 5
imp 556 83
all 557
imp 558 83
imp 97 559
imp 555 560
all 561
+ 1 51
* 5 563
spec 114 480 481
spec 562 564 565
spec 549 467 566
= 480 564
= 239 1
imp 569 459
spec 99 480 481
spec 570 564 571
+ 64 5
= 1 527
= 527 1
* 5 214
+ 51 5
* 17 577
= 578 1
+ 5 64
= 25 42
spec 15 5 481
spec 581 64 582
* 5 51
+ 584 59
* 17 51
+ 586 69
= 587 1
+ 5 59
+ 17 69
= 590 25
* 1 17
= 70 592
spec 66 5 481
spec 593 1 594
refl 589
law 596
subst 591 59 64 595 597
+ 1 69
= 587 599
spec 53 5 481
refl 585
law 602
subst 600 584 5 601 603
subst 588 589 580 598 604
* 17 214
+ 586 70
= 606 607
* 101 8
+ 137 291
= 609 610
all 611
spec 74 5 481
spec 612 51 613
spec 608 1 614
subst 579 585 580 605 615
subst 579 580 573 583 616
= 527 70
spec 15 1 481
spec 14 51 619
refl 564
law 621
subst 618 563 214 620 622
subst 575 576 573 617 623
subst 574 564 573 624 622
= 239 70
= 6 1
= 1 526
= 526 1
+ 1 0
s 630
+ 5 0
s 632
= 633 173
add0 1
law 635
refl 631
law 637
subst 634 630 1 636 638
addS 1 0
law 640
subst 629 631 173 639 641
refl 563
law 643
subst 628 563 173 642 644
subst 627 563 214 620 645
refl 480
law 647
subst 626 173 214 646 648
subst 569 576 573 617 649
subst 569 573 564 625 650
mp 568 572 651
mp 536 567 652
+ 5 5
* 17 654
+ 655 1
= 656 445
imp 657 83
all 658
imp 659 83
= 528 655
imp 661 83
all 662
imp 663 83
+ 17 17
* 101 665
= 543 666
imp 667 83
all 668
imp 669 83
+ 666 1
= 671 5
imp 672 83
all 673
imp 674 83
imp 675 547
imp 670 676
+ 101 51
* 116 678
+ 679 1
= 680 17
imp 681 83
all 682
imp 683 83
= 680 5
imp 685 83
all 686
imp 687 83
imp 97 688
imp 684 689
all 690
+ 1 1
* 5 692
spec 114 564 481
spec 691 693 694
spec 677 467 695
+ 526 1
= 697 654
imp 698 83
all 699
imp 700 83
= 25 17
imp 702 83
all 703
imp 704 83
= 102 101
imp 706 83
all 707
imp 708 83
+ 537 1
= 710 5
imp 711 83
all 712
imp 713 83
= 543 137
imp 715 83
all 716
imp 717 83
imp 714 718
imp 709 719
= 117 116
imp 721 83
all 722
imp 723 83
= 136 370
imp 725 83
all 726
imp 727 83
imp 97 728
imp 724 729
all 730
+ 335 1
= 732 101
imp 733 83
all 734
imp 735 83
* 335 17
+ 737 1
= 738 137
imp 739 83
all 740
imp 741 83
imp 97 742
imp 736 743
all 744
all 745
spec 146 5 481
spec 746 5 747
spec 731 563 748
spec 720 692 749
spec 86 5 481
mp 705 750 751
= 710 18
imp 753 83
all 754
imp 755 83
imp 252 756
imp 705 757
+ 101 17
+ 759 1
= 760 124
imp 761 83
all 762
imp 763 83
imp 97 764
imp 709 765
all 766
spec 133 1 481
spec 132 1 768
spec 767 51 769
spec 758 1 770
spec 86 1 481
mp 86 771 772
+ 586 1
= 774 101
imp 775 83
all 776
imp 777 83
imp 252 778
imp 778 252
imp 780 83
imp 779 781
= 214 116
imp 783 83
all 784
imp 785 83
= 101 0
imp 787 219
= 136 335
imp 789 83
imp 369 790
imp 791 83
imp 792 83
all 793
imp 794 83
imp 786 795
imp 796 83
imp 788 797
imp 798 83
all 373
imp 800 83
imp 184 801
imp 801 184
imp 803 83
imp 802 804
imp 805 83
imp 799 806
imp 786 807
all 808
v n6
= 395 810
imp 811 83
imp 393 812
imp 813 83
imp 814 83
all 815
imp 816 83
imp 290 817
imp 818 83
imp 389 819
imp 820 83
= 426 810
imp 822 83
all 823
imp 824 83
imp 184 825
imp 825 184
imp 827 83
imp 826 828
imp 829 83
imp 821 830
imp 290 831
all 832
all 833
spec 440 17 481
spec 834 5 835
spec 809 1 836
spec 437 51 837
mp 218 838 481
mp 236 839 481
mp 780 481 481
intro 841
intro 842
mp 782 840 843
intro 844
dne 845
= 25 101
imp 847 83
all 848
imp 849 83
= 774 17
imp 851 83
all 852
imp 853 83
* 101 51
+ 855 1
= 856 101
imp 857 83
all 858
imp 859 83
= 856 5
imp 861 83
all 862
imp 863 83
imp 110 864
imp 860 865
* 116 51
+ 867 1
= 868 17
imp 869 83
all 870
imp 871 83
= 868 5
imp 873 83
all 874
imp 875 83
imp 97 876
imp 872 877
all 878
spec 114 584 481
spec 879 5 880
spec 866 17 881
= 584 5
= 586 1
imp 884 864
spec 99 584 481
spec 885 5 886
mp 883 887 601
mp 854 882 888
= 102 116
imp 890 83
all 891
imp 892 83
= 117 5
imp 894 83
all 895
imp 896 83
imp 897 110
imp 893 898
= 117 17
imp 900 83
all 901
imp 902 83
imp 97 897
imp 903 904
all 905
spec 114 5 481
spec 906 17 907
spec 899 17 908
mp 850 909 481
= 17 17
= 101 1
imp 912 897
spec 99 17 481
spec 913 17 914
refl 17
law 916
mp 911 915 917
mp 709 910 918
mp 850 889 919
mp 778 846 920
mp 252 773 921
mp 701 752 922
mp 664 696 923
= 693 467
= 655 1
imp 926 675
spec 99 693 481
spec 927 467 928
+ 64 64
= 1 445
= 445 1
* 654 1
* 665 5
= 934 1
+ 59 59
+ 69 69
= 937 1
+ 64 59
* 5 17
+ 940 69
+ 940 1
= 941 942
refl 939
law 944
subst 943 59 64 595 945
= 937 599
refl 936
law 948
subst 947 59 64 595 949
subst 938 939 930 946 950
* 665 1
+ 70 70
= 952 953
* 124 1
+ 291 59
= 955 956
all 957
spec 80 5 481
spec 958 5 959
spec 954 1 960
subst 935 936 930 951 961
= 445 64
= 444 1
+ 51 51
* 965 5
* 965 17
= 967 1
* 51 5
+ 969 969
* 51 17
+ 971 971
= 972 1
+ 5 969
+ 17 971
= 975 25
spec 56 5 481
refl 974
law 978
subst 976 969 5 977 979
+ 1 971
= 972 981
refl 970
law 983
subst 982 969 5 977 984
subst 973 974 654 980 985
* 965 1
+ 55 55
= 987 988
* 577 1
+ 55 59
= 990 991
all 992
spec 80 51 481
spec 993 51 994
spec 989 5 995
subst 968 970 654 986 996
= 444 592
= 1 965
= 965 1
+ 51 0
s 1001
= 1002 173
add0 51
law 1004
refl 1002
law 1006
subst 1003 1001 51 1005 1007
addS 51 0
law 1009
subst 1000 1002 443 1008 1010
refl 965
law 1012
subst 999 965 443 1011 1013
refl 466
law 1015
subst 998 443 965 1014 1016
subst 964 966 654 997 1017
refl 467
law 1019
subst 963 466 654 1018 1020
subst 932 933 930 962 1021
subst 931 467 930 1022 1020
spec 612 1 613
spec 72 1 1024
subst 926 936 930 951 1025
subst 926 930 467 1023 1026
mp 925 929 1027
mp 660 924 1028
mp 532 653 1029
mp 449 525 1030
intro 1031
gen 1032
intro 1033
intro 1034
gen 1035
gen 1036
intro 1037
all 397
imp 1039 83
= 426 394
imp 1041 83
all 1042
imp 1043 83
= 136 360
imp 1045 83
all 1046
imp 1047 83
+ 360 1
= 1049 5
imp 1050 83
all 1051
imp 1052 83
= 136 5
imp 1054 83
all 1055
imp 1056 83
imp 1053 1057
imp 1048 1058
* 335 101
+ 1060 1
= 1061 17
imp 1062 83
all 1063
imp 1064 83
= 1061 5
imp 1066 83
all 1067
imp 1068 83
imp 97 1069
imp 1065 1070
all 1071
spec 114 70 481
spec 1072 69 1073
spec 1059 101 1074
= 732 335
imp 1076 83
all 1077
imp 1078 83
* 335 5
= 738 1080
imp 1081 83
all 1082
imp 1083 83
imp 97 1084
imp 1079 1085
all 1086
+ 810 1
= 1088 101
imp 1089 83
all 1090
imp 1091 83
* 810 17
+ 1093 1
= 1094 137
imp 1095 83
all 1096
imp 1097 83
imp 97 1098
imp 1092 1099
all 1100
all 1101
spec 146 17 481
spec 1102 17 1103
spec 1087 1 1104
spec 730 5 1105
spec 86 17 481
mp 709 1106 1107
mp 184 1108 481
mp 1044 1075 1109
imp 787 171
imp 375 83
all 1112
imp 1113 83
imp 786 1114
imp 1115 83
imp 1111 1116
imp 1117 83
imp 1118 801
= 225 810
imp 1120 83
imp 224 1121
imp 1122 83
imp 1123 83
all 1124
imp 1125 83
imp 218 1126
imp 1127 83
imp 220 1128
imp 1129 83
all 1121
imp 1131 83
imp 1130 1132
all 1133
spec 424 101 481
spec 1134 17 1135
spec 1119 5 1136
mp 406 1137 481
mp 1040 1110 1138
intro 1139
mp 431 481 1140
= 197 116
imp 1142 83
all 1143
imp 1144 83
spec 161 101 481
= 197 137
imp 1147 83
all 1148
imp 1149 83
= 468 135
imp 1151 83
all 1152
imp 1153 83
imp 1057 476
imp 1154 1155
s 810
+ 1157 1
= 1158 17
imp 1159 83
all 1160
imp 1161 83
= 1158 5
imp 1163 83
all 1164
imp 1165 83
imp 97 1166
imp 1162 1167
all 1168
spec 114 237 481
spec 1169 70 1170
spec 1156 101 1171
= 455 137
imp 1173 83
all 1174
imp 1175 83
= 468 550
imp 1177 83
all 1178
imp 1179 83
imp 559 476
imp 1180 1181
spec 1169 239 1170
spec 1182 70 1183
* 116 6
= 468 1185
imp 1186 83
all 1187
imp 1188 83
imp 1118 1189
imp 786 1190
= 1158 239
imp 1192 83
all 1193
imp 1194 83
imp 1130 1195
imp 218 1196
all 1197
spec 247 101 481
spec 1198 17 1199
spec 1191 5 1200
mp 290 1201 481
mp 406 1202 481
mp 454 1184 1203
= 238 5
imp 1205 83
all 1206
imp 1207 83
= 551 370
imp 1209 83
all 1210
imp 1211 83
imp 1208 1212
imp 724 1213
spec 1087 6 1104
spec 1214 1 1215
mp 709 1216 1107
imp 184 83
spec 333 1 481
spec 332 5 1219
mp 1218 1220 481
mp 166 1217 1221
mp 1176 1204 1222
mp 1150 1172 1223
mp 430 1224 481
mp 1145 1146 1225
intro 1226
dne 1227
intro 1228
mp 432 1141 1229
intro 1230
intro 1231
intro 1232
gen 1233
gen 1234
gen 1235
gen 1236
mp 441 1038 1237
intro 1238
imp 303 83
all 1240
= 1 116
imp 219 1242
= 315 335
imp 1244 83
all 1245
imp 1246 83
imp 1247 83
imp 314 1248
imp 1249 83
imp 218 1250
imp 1251 83
imp 1243 1252
imp 1253 83
imp 1254 83
all 1255
imp 1256 83
spec 330 17 481
spec 1257 5 1258
spec 397 1 481
imp 787 284
= 1049 335
imp 1262 83
imp 369 1263
imp 1264 83
imp 1265 83
all 1266
imp 1267 83
imp 786 1268
imp 1269 83
imp 1261 1270
imp 1271 83
imp 787 1242
* 116 1
+ 1274 5
= 1275 335
imp 1276 83
all 1277
imp 1278 83
imp 1279 83
imp 393 1280
imp 1281 83
imp 786 1282
imp 1283 83
imp 1273 1284
imp 1285 83
imp 1286 396
imp 1272 1287
= 116 0
imp 1289 219
= 214 335
imp 1291 83
all 1292
imp 1293 83
= 7 810
imp 1295 83
all 1296
imp 1297 83
= 738 810
imp 1299 83
imp 1298 1300
imp 1301 83
imp 1302 83
all 1303
imp 1304 83
imp 1294 1305
imp 1306 83
imp 1290 1307
imp 1308 83
= 1 335
imp 1289 1310
* 335 1
+ 1312 5
= 1313 810
imp 1314 83
all 1315
imp 1316 83
imp 1317 83
imp 369 1318
imp 1319 83
imp 1294 1320
imp 1321 83
imp 1311 1322
imp 1323 83
imp 1324 372
imp 1309 1325
all 1326
v n7
= 395 1328
imp 1329 83
imp 393 1330
imp 1331 83
imp 1332 83
all 1333
imp 1334 83
imp 290 1335
imp 1336 83
imp 389 1337
imp 1338 83
= 1 810
imp 284 1340
= 292 1328
imp 1342 83
all 1343
imp 1344 83
imp 1345 83
imp 224 1346
imp 1347 83
imp 290 1348
imp 1349 83
imp 1341 1350
imp 1351 83
imp 1352 1120
imp 1339 1353
all 1354
all 1355
spec 418 101 481
spec 1356 17 1357
spec 1327 5 1358
spec 1288 1 1359
mp 406 1360 481
mp 303 1361 481
mp 226 1260 1362
intro 1363
mp 1040 481 1364
intro 1365
gen 1366
mp 1241 1259 1367
intro 1368
dne 1369
intro 1370
gen 1371
gen 1372
gen 1373
mp 425 1239 1374
intro 1375
imp 284 83
imp 1286 399
imp 1272 1378
imp 786 1379
imp 1324 375
imp 1309 1381
imp 1294 1382
all 1383
imp 1352 1123
imp 1339 1385
imp 290 1386
all 1387
all 1388
spec 412 101 481
spec 1389 17 1390
spec 1384 5 1391
spec 1380 1 1392
= 0 17
imp 1394 83
= 2 101
imp 1396 83
all 1397
imp 1398 83
= 0 1
imp 1400 83
imp 1401 252
imp 91 1402
spec 190 0 481
spec 1403 17 1404
spec 91 17 481
mp 1399 1405 1406
refl 0
law 1408
subst 171 0 17 481 1409
mp 284 481 1410
intro 1411
mp 1395 1407 1412
mp 290 1393 1413
mp 406 1414 481
mp 303 1415 481
mp 226 481 481
intro 1417
intro 1418
mp 228 1416 1419
intro 1420
dne 1421
mp 226 481 1422
intro 1423
+ 394 5
= 1425 1
mp 286 481 481
intro 1427
intro 1428
mp 302 481 1429
intro 1430
dne 1431
mp 284 1432 481
spec 3 1 481
= 1425 13
= 394 1
* 0 5
spec 49 5 481
= 394 592
refl 69
law 1440
subst 1439 17 0 481 1441
subst 1436 1437 0 1438 1442
refl 225
law 1444
subst 1435 69 0 1443 1445
subst 1426 2 1 1434 1446
subst 1426 1 101 1433 1447
mp 226 481 1448
intro 1449
mp 1377 1424 1450
intro 1451
dne 1452
intro 1453
intro 1454
gen 1455
gen 1456
gen 1457
gen 1458
mp 419 1376 1459
intro 1460
mp 403 481 481
intro 1462
intro 1463
mp 405 481 1464
intro 1465
dne 1466
mp 290 1467 481
= 149 116
imp 1469 83
all 1470
imp 1471 83
= 1425 116
imp 1473 83
imp 1472 1474
imp 1475 83
+ 1274 17
= 1477 335
imp 1478 83
all 1479
imp 1480 83
imp 1481 83
imp 1472 1482
imp 1483 83
imp 359 1479
imp 1485 83
* 335 116
+ 1487 1
= 1488 810
imp 1489 83
imp 1298 1490
imp 1491 83
= 5 17
imp 1493 83
imp 912 1494
= 149 335
imp 1496 83
all 1497
imp 1498 83
+ 360 5
= 1500 335
imp 1501 83
imp 1499 1502
imp 1503 83
= 238 810
imp 1505 83
all 1506
imp 1507 83
+ 1487 17
= 1509 810
imp 1510 83
imp 1508 1511
imp 1512 83
+ 1080 1
= 1514 810
imp 1515 83
imp 1298 1516
imp 1517 83
= 116 5
imp 1519 378
imp 1520 83
imp 1518 1521
imp 1513 1522
= 197 1328
imp 1524 83
all 1525
imp 1526 83
* 810 335
+ 1528 101
= 1529 1328
imp 1530 83
imp 1527 1531
imp 1532 83
= 7 1328
imp 1534 83
all 1535
imp 1536 83
* 810 5
+ 1538 1
= 1539 1328
imp 1540 83
imp 1537 1541
imp 1542 83
= 335 5
imp 912 83
imp 1544 1545
imp 1546 83
imp 1543 1547
imp 1533 1548
all 1549
v n8
= 238 1551
imp 1552 83
all 1553
imp 1554 83
* 1328 810
+ 1556 17
= 1557 1551
imp 1558 83
imp 1555 1559
imp 1560 83
= 7 1551
imp 1562 83
all 1563
imp 1564 83
* 1328 5
+ 1566 1
= 1567 1551
imp 1568 83
imp 1565 1569
imp 1570 83
= 810 5
imp 1572 378
imp 1573 83
imp 1571 1574
imp 1561 1575
all 1576
all 1577
v n9
= 238 1579
imp 1580 83
all 1581
imp 1582 83
* 1551 101
+ 1584 17
= 1585 1579
imp 1586 83
imp 1583 1587
imp 1588 83
= 7 1579
imp 1590 83
all 1591
imp 1592 83
* 1551 5
+ 1594 1
= 1595 1579
imp 1596 83
imp 1593 1597
imp 1598 83
imp 1599 380
imp 1589 1600
all 1601
all 1602
all 1603
v n10
= 361 1605
imp 1606 83
imp 359 1607
imp 1608 83
= 371 1605
imp 1610 83
imp 369 1611
imp 1612 83
imp 1613 380
imp 1609 1614
all 1615
all 1616
all 1617
all 1618
spec 387 335 481
spec 1619 116 1620
spec 1604 101 1621
spec 1578 5 1622
spec 1550 1 1623
spec 1523 17 1624
mp 1504 1625 481
mp 1486 1626 481
mp 1493 481 481
intro 1628
intro 1629
mp 1495 1627 1630
intro 1631
dne 1632
subst 1492 5 17 1633 481
intro 1634
mp 359 481 481
mp 1478 1636 481
intro 1637
mp 1486 1635 1638
mp 365 481 1639
intro 1640
gen 1641
mp 1480 481 1642
intro 1643
dne 1644
intro 1645
mp 1481 481 481
intro 1647
intro 1648
mp 1483 481 1649
intro 1650
dne 1651
mp 1481 1646 1652
intro 1653
mp 1472 481 481
intro 1655
intro 1656
mp 1483 481 1657
intro 1658
dne 1659
mp 1472 1654 1660
intro 1661
= 5 116
imp 787 1663
imp 786 1484
imp 1665 83
imp 1664 1666
mp 1665 481 481
intro 1668
intro 1669
mp 1667 481 1670
intro 1671
dne 1672
mp 786 1673 481
mp 1484 1662 1674
intro 1675
mp 396 481 481
intro 1677
intro 1678
mp 398 481 1679
intro 1680
dne 1681
mp 396 1676 1682
intro 1683
mp 393 481 481
intro 1685
intro 1686
mp 398 481 1687
intro 1688
dne 1689
mp 393 1684 1690
intro 1691
mp 399 1692 481
mp 1476 481 1693
intro 1694
gen 1695
mp 401 1468 1696
intro 1697
dne 1698
intro 1699
intro 1700
intro 1701
gen 1702
gen 1703
gen 1704
gen 1705
mp 413 1461 1706
intro 1707
= 335 173
imp 1709 83
all 1710
spec 253 116 481
= 214 237
imp 1713 83
all 1714
imp 1715 83
= 214 196
imp 1717 83
all 1718
imp 1719 83
imp 463 252
imp 1720 1721
imp 97 252
imp 218 1723
all 1724
spec 114 51 481
spec 1725 148 1726
spec 1722 116 1727
imp 91 258
spec 155 0 481
spec 1729 17 1730
mp 1399 1731 1406
mp 1716 1728 1732
intro 1636
intro 1734
mp 364 481 1735
intro 1736
dne 1737
mp 359 1733 1738
mp 1294 1712 1739
= 116 17
imp 376 83
imp 1741 1742
imp 1743 83
= 197 6
imp 1745 83
all 1746
imp 1747 83
* 173 116
+ 1749 101
= 1750 810
imp 1751 83
imp 1748 1752
imp 1753 83
* 173 17
+ 1755 5
= 1756 810
imp 1757 83
imp 153 1758
imp 1759 83
= 102 335
imp 1761 83
all 1762
imp 1763 83
= 1088 5
imp 1765 83
all 1766
imp 1767 83
= 8 810
imp 1769 83
all 1770
imp 1771 83
= 335 1
imp 1772 1773
imp 1768 1774
spec 194 116 481
spec 1775 17 1776
= 238 148
imp 1778 83
all 1779
imp 1780 83
* 6 101
+ 1782 17
= 1783 1328
+ 58 116
= 1785 1328
= 8 116
imp 1787 83
all 1788
imp 1789 83
imp 1786 1790
imp 1784 1791
imp 1781 1792
= 197 237
imp 1794 83
all 1795
imp 1796 83
* 148 5
+ 1798 101
= 1799 1551
* 148 1
+ 1801 335
= 1802 1551
imp 1803 184
imp 1800 1804
imp 1797 1805
all 1806
= 468 196
imp 1808 83
all 1809
imp 1810 83
* 237 5
+ 1812 116
= 1813 1579
+ 264 17
= 1815 1579
imp 1816 184
imp 1814 1817
imp 1811 1818
all 1819
all 1820
= 342 1605
= 345 1605
imp 1823 184
imp 1822 1824
imp 340 1825
all 1826
all 1827
all 1828
v n11
= 342 1830
= 345 1830
imp 1832 184
imp 1831 1833
imp 340 1834
all 1835
all 1836
all 1837
all 1838
spec 354 810 481
spec 1839 1 1840
spec 1829 5 1841
spec 1821 101 1842
spec 1807 17 1843
spec 1793 116 1844
mp 153 1845 481
mp 1757 1846 481
mp 1751 1847 481
mp 736 1777 1848
= 468 148
imp 1850 83
all 1851
imp 1852 83
* 6 335
+ 1854 116
= 1855 1328
+ 58 17
= 1857 1328
imp 1858 1772
imp 1856 1859
imp 1853 1860
= 1158 237
imp 1862 83
all 1863
imp 1864 83
+ 1798 335
= 1866 1551
+ 1801 101
= 1868 1551
imp 1869 184
imp 1867 1870
imp 1865 1871
all 1872
s 1328
+ 1874 1
= 1875 196
imp 1876 83
all 1877
imp 1878 83
+ 1812 810
= 1880 1579
imp 1881 1817
imp 1879 1882
all 1883
all 1884
spec 1829 101 1841
spec 1885 5 1886
spec 1873 116 1887
spec 1861 17 1888
mp 1748 1889 481
mp 1751 1890 481
mp 1757 1891 481
mp 1764 1849 1892
mp 1741 481 1893
+ 1749 5
= 1750 1895
+ 1 116
= 1897 42
imp 1898 1741
+ 1 335
= 1900 13
imp 1901 1544
all 1902
spec 46 101 481
spec 1903 5 1904
spec 1899 1749 1905
= 1855 1
= 1328 1
= 1783 1857
refl 116
law 1910
subst 1310 116 17 1893 1911
refl 1756
law 1913
subst 1909 17 116 1912 1914
= 1 1783
subst 1916 1756 810 481 1914
subst 1908 1756 1895 1915 1917
subst 1907 810 1895 1918 481
mp 1896 1906 1919
mp 376 1894 1920
intro 1921
intro 1922
mp 1757 481 481
intro 1924
intro 1925
mp 1759 481 1926
intro 1927
dne 1928
mp 1757 1923 1929
intro 1930
mp 153 481 481
intro 1932
intro 1933
mp 1759 481 1934
intro 1935
dne 1936
mp 153 1931 1937
intro 1938
* 1 101
+ 1940 17
= 1941 1328
imp 1942 83
imp 1208 1943
imp 1944 83
subst 1945 335 173 481 481
mp 1760 1939 1946
intro 1947
mp 1751 481 481
intro 1949
intro 1950
mp 1753 481 1951
intro 1952
dne 1953
mp 1751 1948 1954
intro 1955
mp 1748 481 481
intro 1957
intro 1958
mp 1753 481 1959
intro 1960
dne 1961
mp 1748 1956 1962
intro 1963
* 1 335
+ 1965 116
= 1966 1328
imp 1967 83
imp 476 1968
imp 1969 83
subst 1970 335 173 481 481
mp 1754 1964 1971
mp 1744 481 1972
intro 1973
gen 1974
mp 1711 1740 1975
intro 1976
dne 1977
intro 1978
intro 1979
gen 1980
gen 1981
gen 1982
gen 1983
gen 1984
gen 1985
mp 388 1708 1986
intro 1987
* 336 17
+ 1989 116
s 1990
+ 1991 1
= 1992 1990
imp 1993 83
all 1994
imp 1995 83
spec 161 342 481
* 336 5
+ 1998 101
+ 1999 1
= 2000 1990
imp 2001 83
all 2002
imp 2003 83
= 1992 1999
imp 2005 83
all 2006
imp 2007 83
* 1157 101
+ 2009 335
s 2010
+ 2011 1
* 1157 17
+ 2013 116
= 2012 2014
imp 2015 83
all 2016
imp 2017 83
+ 2014 1
= 2019 5
imp 2020 83
all 2021
imp 2022 83
= 2012 5
imp 2024 83
all 2025
imp 2026 83
imp 2023 2027
imp 2018 2028
* 1874 116
+ 2030 810
s 2031
+ 2032 1
= 2033 17
imp 2034 83
all 2035
imp 2036 83
= 2033 5
imp 2038 83
all 2039
imp 2040 83
imp 97 2041
imp 2037 2042
all 2043
s 342
spec 114 2045 481
spec 2044 345 2046
spec 2029 342 2047
+ 1989 336
+ 2049 1
= 2050 1999
imp 2051 83
all 2052
imp 2053 83
= 1992 2049
imp 2055 83
all 2056
imp 2057 83
+ 2009 1157
= 2012 2059
imp 2060 83
all 2061
imp 2062 83
+ 2059 1
= 2064 5
imp 2065 83
all 2066
imp 2067 83
imp 2068 2027
imp 2063 2069
+ 341 196
spec 2044 2071 2046
spec 2070 345 2072
+ 1989 196
+ 2074 1
= 2075 2049
imp 2076 83
all 2077
imp 2078 83
= 1992 2074
imp 2080 83
all 2081
imp 2082 83
+ 2009 336
= 2012 2084
imp 2085 83
all 2086
imp 2087 83
+ 2084 1
= 2089 5
imp 2090 83
all 2091
imp 2092 83
imp 2093 2027
imp 2088 2094
+ 341 237
spec 2044 2096 2046
spec 2095 2071 2097
= 2045 2096
= 1991 1
imp 2100 2027
spec 99 2045 481
spec 2101 2096 2102
= 1 2074
addS 341 101
law 2105
refl 2096
law 2107
subst 2104 2096 2045 2106 2108
mp 2099 2103 2109
mp 2083 2098 2110
+ 1989 1
= 2112 1989
imp 2113 83
all 2114
imp 2115 83
+ 2009 1
= 2117 2009
imp 2118 83
all 2119
imp 2120 83
+ 2009 5
= 2089 2122
imp 2123 83
all 2124
imp 2125 83
imp 476 2126
imp 2121 2127
+ 2030 1
= 2129 2030
imp 2130 83
all 2131
imp 2132 83
+ 2030 17
+ 2134 1
+ 2030 5
= 2135 2136
imp 2137 83
all 2138
imp 2139 83
imp 97 2140
imp 2133 2141
all 2142
s 1551
* 2144 335
+ 2145 1
= 2146 101
imp 2147 83
all 2148
imp 2149 83
+ 2145 17
+ 2151 1
= 2152 124
imp 2153 83
all 2154
imp 2155 83
imp 97 2156
imp 2150 2157
all 2158
all 2159
spec 133 341 481
spec 2160 341 2161
spec 2143 237 2162
spec 2128 196 2163
spec 86 341 481
mp 2116 2164 2165
mp 340 2166 481
mp 2079 2111 2167
mp 2058 2073 2168
+ 1998 1
= 2170 1999
imp 2171 83
all 2172
imp 2173 83
= 2050 1998
imp 2175 83
all 2176
imp 2177 83
= 2064 2013
imp 2179 83
all 2180
imp 2181 83
+ 2013 1
= 2183 5
imp 2184 83
all 2185
imp 2186 83
imp 2187 2068
imp 2182 2188
+ 2030 1874
+ 2190 1
= 2191 17
imp 2192 83
all 2193
imp 2194 83
= 2191 5
imp 2196 83
all 2197
imp 2198 83
imp 97 2199
imp 2195 2200
all 2201
spec 114 2071 481
spec 2202 344 2203
spec 2189 345 2204
* 336 148
+ 2206 1
= 2207 1998
imp 2208 83
all 2209
imp 2210 83
= 2050 2206
imp 2212 83
all 2213
imp 2214 83
* 1157 237
= 2064 2216
imp 2217 83
all 2218
imp 2219 83
+ 2216 1
= 2221 5
imp 2222 83
all 2223
imp 2224 83
imp 2225 2068
imp 2220 2226
* 196 6
spec 2202 2228 2203
spec 2227 344 2229
= 2071 2228
= 2049 1
imp 2232 2068
spec 99 2071 481
spec 2233 2228 2234
= 1 2206
mulS 196 5
law 2237
refl 2228
law 2239
subst 2236 2228 2071 2238 2240
mp 2231 2235 2241
mp 2215 2230 2242
= 468 336
imp 2244 83
all 2245
imp 2246 83
= 1158 1157
imp 2248 83
all 2249
imp 2250 83
* 1157 5
= 2221 2252
imp 2253 83
all 2254
imp 2255 83
imp 1208 2256
imp 2251 2257
= 1875 1874
imp 2259 83
all 2260
imp 2261 83
* 1874 17
+ 2263 1
* 1874 5
= 2264 2265
imp 2266 83
all 2267
imp 2268 83
imp 97 2269
imp 2262 2270
all 2271
+ 2144 1
= 2273 101
imp 2274 83
all 2275
imp 2276 83
* 2144 17
+ 2278 1
= 2279 137
imp 2280 83
all 2281
imp 2282 83
imp 97 2283
imp 2277 2284
all 2285
all 2286
spec 146 196 481
spec 2287 196 2288
spec 2272 6 2289
spec 2258 1 2290
spec 86 196 481
mp 2247 2291 2292
mp 166 2293 481
mp 2211 2243 2294
mp 2178 2205 2295
= 345 345
spec 2172 17 481
refl 345
law 2299
mp 2297 2298 2300
intro 2301
mp 2174 2296 2302
mp 2054 2169 2303
mp 2008 2048 2304
= 345 342
= 1999 1
imp 2307 2023
spec 99 345 481
spec 2308 342 2309
= 1 1990
refl 342
law 2312
subst 2311 342 335 481 2313
subst 2307 335 342 2314 481
mp 2306 2310 2315
mp 2004 2305 2316
mp 1996 1997 2317
intro 2318
mp 166 2319 1221
intro 2320
dne 2321
intro 2322
intro 2323
intro 2324
gen 2325
gen 2326
gen 2327
gen 2328
gen 2329
gen 2330
mp 355 1988 2331
intro 2332
= 1 5
imp 2334 83
spec 190 1 481
spec 189 5 2336
imp 110 83
= 8 101
imp 2339 83
all 2340
imp 2341 83
imp 2338 2342
spec 186 5 481
spec 2343 1 2344
mp 180 2345 481
mp 184 2337 2346
imp 377 110
spec 99 5 481
spec 2348 1 2349
refl 1
law 2351
subst 2334 1 5 481 2352
mp 93 2350 2353
mp 97 481 2354
intro 2355
mp 2335 2347 2356
intro 2357
gen 2358
gen 2359
mp 334 2333 2360
intro 2361
= 225 116
imp 2363 83
imp 224 2364
imp 2365 83
imp 2366 83
all 2367
imp 2368 83
imp 2369 83
all 2370
imp 2371 83
imp 252 2372
spec 282 5 481
spec 2373 1 2374
spec 1403 1 1404
spec 91 1 481
mp 91 2376 2377
subst 171 0 1 481 1409
mp 171 481 2379
intro 2380
mp 1401 2378 2381
mp 252 2375 2382
imp 1241 83
imp 1286 83
all 2385
imp 2386 83
spec 2385 1 481
imp 399 1286
imp 375 1324
all 2390
imp 1123 1352
all 2392
all 2393
spec 307 101 481
spec 2394 17 2395
spec 2391 5 2396
spec 2389 1 2397
mp 229 2398 481
mp 303 2388 2399
intro 2400
mp 2387 481 2401
intro 2402
gen 2403
mp 231 481 2404
intro 2405
dne 2406
mp 2384 481 2407
intro 2408
gen 2409
mp 279 2383 2410
intro 2411
dne 2412
mp 329 481 2413
intro 2414
= 5 5
imp 171 2416
+ 59 17
= 2418 17
imp 2419 83
all 2420
imp 2421 83
imp 2422 83
imp 166 2423
imp 2424 83
imp 252 2425
imp 2426 83
imp 2417 2427
imp 2428 83
spec 327 5 481
refl 5
law 2431
intro 2432
mp 2417 481 2433
imp 252 1401
spec 169 0 481
spec 2435 1 2436
mp 252 2437 481
subst 2334 1 0 481 2352
mp 1400 2438 2439
intro 2440
dne 2441
intro 2442
mp 2426 2434 2443
intro 2444
mp 2429 2430 2445
intro 2446
mp 329 481 2447
intro 2448
mp 172 2415 2449
intro 2450
dne 2451
gen 2452
gen 2453
mp 331 2362 2454
intro 2455
spec 2435 17 2436
= 214 148
imp 2458 83
all 2459
imp 2460 83
imp 166 252
imp 2461 2462
spec 1725 173 1726
spec 2463 17 2464
spec 1729 1 1730
mp 91 2466 2377
mp 258 2465 2467
mp 224 481 481
intro 2469
intro 2470
mp 228 481 2471
intro 2472
dne 2473
mp 224 2468 2474
mp 290 2457 2475
subst 285 17 0 481 917
mp 1394 2476 2477
intro 2478
dne 2479
intro 2480
mp 286 481 2481
mp 224 481 2474
spec 294 5 481
mp 228 481 1419
intro 2485
dne 2486
mp 226 2484 2487
intro 2488
mp 296 2483 2489
intro 2490
intro 2491
mp 300 2482 2492
intro 2493
intro 2494
gen 2495
gen 2496
gen 2497
gen 2498
mp 308 2456 2499
intro 2500
spec 253 1 481
mp 252 2502 481
imp 490 83
all 2504
imp 2505 83
imp 508 83
all 2507
imp 2508 83
subst 309 5 173 481 2432
= 7 148
imp 2511 83
all 2512
imp 2513 83
+ 1801 5
= 2515 116
imp 2516 83
all 2517
imp 2518 83
imp 2519 83
imp 2514 2520
imp 2521 83
imp 2522 83
all 2523
spec 276 1 481
spec 275 17 2525
= 7 196
imp 2527 83
all 2528
imp 2529 83
+ 1812 1
= 2531 335
imp 2532 83
imp 2530 2533
imp 2534 83
imp 2535 83
all 2536
imp 2537 83
imp 2538 83
all 2539
imp 2540 83
= 7 336
imp 2542 83
all 2543
imp 2544 83
+ 341 1
= 2546 810
imp 2547 83
imp 2545 2548
imp 2549 83
imp 2550 83
all 2551
imp 2552 83
imp 2553 83
all 2554
imp 2555 83
spec 2554 1 481
= 149 237
imp 2558 83
all 2559
imp 2560 83
imp 2561 2517
imp 2562 83
spec 2536 5 481
mp 2561 481 481
mp 2516 2565 481
intro 2566
mp 2563 2564 2567
intro 2568
mp 2538 2557 2569
intro 2570
mp 2556 481 2571
intro 2572
gen 2573
mp 2518 481 2574
intro 2575
dne 2576
intro 2577
mp 2519 481 481
intro 2579
intro 2580
mp 2521 481 2581
intro 2582
dne 2583
mp 2519 2578 2584
intro 2585
mp 2514 481 481
intro 2587
intro 2588
mp 2521 481 2589
intro 2590
dne 2591
mp 2514 2586 2592
intro 2593
mp 2522 2594 481
mp 2541 481 2595
intro 2596
gen 2597
mp 2524 2526 2598
intro 2599
dne 2600
subst 2509 173 5 2510 2601
mp 2506 481 2602
intro 2603
gen 2604
mp 176 2503 2605
intro 2606
dne 2607
intro 2608
gen 2609
gen 2610
mp 283 2501 2611
intro 2612
= 265 148
imp 2614 83
all 2615
imp 2616 83
imp 2617 83
imp 263 2618
imp 2619 83
imp 2620 83
all 2621
imp 2622 83
imp 275 2623
all 2624
= 2515 0
imp 2626 83
all 2627
imp 2628 83
imp 2629 83
imp 2514 2630
imp 2631 83
imp 2632 83
all 2633
imp 2634 83
ind 275
+ 58 0
= 2637 0
imp 2638 83
all 2639
imp 2640 83
imp 2641 83
imp 258 2642
imp 2643 83
spec 2633 0 481
spec 258 1 481
mp 258 481 2646
* 173 0
+ 2648 0
= 2649 0
spec 2639 0 481
* 6 0
+ 2652 0
= 2653 1
mul0 173
law 2655
add0 2648
law 2657
subst 2654 2648 0 2656 2658
mp 2650 2651 2659
intro 2660
mp 2641 2647 2661
intro 2662
mp 2644 2645 2663
intro 2664
mp 2635 2636 2665
+ 344 5
= 2667 237
imp 2668 83
all 2669
imp 2670 83
imp 2671 83
imp 2530 2672
imp 2673 83
imp 2674 83
all 2675
imp 2676 83
mp 269 481 481
intro 2678
intro 2679
mp 271 481 2680
intro 2681
dne 2682
* 336 1
+ 2684 5
= 2685 196
imp 2686 83
all 2687
imp 2688 83
imp 2689 83
imp 2545 2690
imp 2691 83
imp 2692 83
all 2693
imp 2694 83
= 6 237
imp 2696 83
s 148
+ 2698 1
= 2699 196
imp 2700 83
all 2701
imp 2702 83
+ 344 148
= 2704 237
imp 2705 83
all 2706
imp 2707 83
imp 2708 83
imp 2703 2709
imp 2710 83
spec 2693 6 481
= 149 196
imp 2713 83
all 2714
imp 2715 83
= 148 1
imp 2717 83
s 237
+ 2719 1
= 2720 5
imp 2721 83
all 2722
imp 2723 83
imp 2718 2724
imp 1208 2725
spec 190 6 481
spec 2726 237 2727
mp 2716 2728 481
mp 2697 2729 481
mp 2703 481 2730
+ 264 6
= 2732 148
spec 2706 1 481
+ 341 148
= 2735 1
s 265
+ 341 17
s 2738
= 2739 173
refl 2737
law 2741
subst 2740 265 17 481 2742
addS 264 5
law 2744
subst 2736 2737 148 2743 2745
mp 2733 2734 2746
intro 2747
mp 2708 2731 2748
intro 2749
mp 2711 2712 2750
intro 2751
mp 2695 481 2752
intro 2753
+ 344 0
= 2755 237
imp 2756 83
all 2757
imp 2758 83
imp 2759 83
imp 1720 2760
imp 2761 83
spec 2693 0 481
spec 258 101 481
mp 1720 481 2764
* 237 173
+ 2766 0
= 2767 148
spec 2757 173 481
+ 2228 0
= 2770 1
+ 264 237
= 2071 1
+ 64 1
+ 64 148
= 2774 2775
= 1 196
= 1 148
refl 6
law 2779
subst 2778 6 237 481 2780
refl 237
law 2782
subst 2777 237 6 2781 2783
+ 58 6
refl 2785
law 2786
subst 2776 6 237 2784 2787
subst 2773 2732 148 2746 2788
mulS 237 1
law 2790
add0 2766
law 2792
subst 2771 2766 2772 2791 2793
subst 2771 2772 148 2789 2794
mp 2768 2769 2795
intro 2796
mp 2759 2765 2797
intro 2798
mp 2762 2763 2799
intro 2800
mp 2695 481 2801
intro 2802
mp 2697 2754 2803
intro 2804
dne 2805
mp 2695 481 2806
intro 2807
gen 2808
mp 268 2683 2809
intro 2810
dne 2811
intro 2812
mp 263 481 481
intro 2814
intro 2815
mp 271 481 2816
intro 2817
dne 2818
mp 263 2813 2819
mp 2677 481 2820
intro 2821
gen 2822
mp 274 481 2823
intro 2824
dne 2825
intro 2826
gen 2827
mp 2625 2666 2828
gen 2829
mp 277 2613 2830
intro 2831
gen 2467
mp 259 2832 2833
intro 2834
spec 178 1 481
mp 172 2836 2441
intro 2837
gen 2838
mp 254 2835 2839
intro 2840
mp 233 481 481
intro 2842
intro 2843
mp 235 481 2844
intro 2845
dne 2846
mp 218 2847 481
+ 5 394
s 2849
+ 2850 1
= 2851 450
imp 2852 83
all 2853
imp 2854 83
= 197 2850
imp 2856 83
all 2857
imp 2858 83
+ 17 360
s 2860
= 468 2861
imp 2862 83
all 2863
imp 2864 83
+ 2861 1
= 2866 5
imp 2867 83
all 2868
imp 2869 83
imp 2870 476
imp 2865 2871
s 599
spec 1169 2873 1170
spec 2872 239 2874
= 237 2873
= 196 1
imp 2877 476
spec 99 237 481
spec 2878 2873 2879
= 196 173
= 116 1
+ 1 940
= 1 2849
= 2849 8
= 291 1940
spec 66 17 481
spec 2886 5 2887
refl 599
law 2889
subst 2885 69 940 2888 2890
subst 2884 599 2883 2891 2890
* 17 101
+ 2893 1
+ 1 2893
= 2894 2895
spec 15 940 481
spec 2896 1 2897
subst 1435 69 940 2888 1445
subst 1426 942 2883 2898 2899
subst 1426 2883 599 2892 2900
= 1 1425
subst 2902 225 101 481 1445
subst 2882 225 599 2901 2903
subst 2881 101 599 2904 2783
mp 2876 2880 2905
mp 2859 2875 2906
+ 101 394
+ 2908 1
= 2909 450
imp 2910 83
all 2911
imp 2912 83
= 2851 2908
imp 2914 83
all 2915
imp 2916 83
+ 116 360
= 2866 2918
imp 2919 83
all 2920
imp 2921 83
+ 2918 1
= 2923 5
imp 2924 83
all 2925
imp 2926 83
imp 2927 2870
imp 2922 2928
+ 101 1487
s 2930
+ 2931 1
= 2932 17
imp 2933 83
all 2934
imp 2935 83
= 2932 5
imp 2937 83
all 2938
imp 2939 83
imp 97 2940
imp 2936 2941
all 2942
spec 114 2873 481
spec 2943 590 2944
spec 2929 239 2945
= 395 394
imp 2947 83
all 2948
imp 2949 83
+ 116 5
= 2866 2951
imp 2952 83
all 2953
imp 2954 83
imp 1053 2955
imp 1472 2956
s 759
+ 2958 1
+ 335 5
= 2959 2960
imp 2961 83
all 2962
imp 2963 83
imp 97 2964
imp 359 2965
all 2966
spec 212 1 481
spec 211 17 2968
spec 2967 69 2969
spec 2957 69 2970
mp 224 2971 481
spec 86 69 481
mp 2950 2972 2973
mp 2917 2946 2974
= 590 239
= 2908 1
imp 2977 2927
spec 99 590 481
spec 2978 239 2979
+ 940 17
= 1 450
= 450 1
+ 51 17
* 101 2984
= 2985 1
+ 17 940
+ 1 101
= 102 2988
spec 15 17 481
spec 2989 940 2990
+ 855 394
= 2992 1
= 2908 102
refl 590
law 2995
subst 2994 69 940 2888 2996
+ 1 394
= 2992 2998
spec 53 17 481
refl 587
law 3001
subst 2999 586 17 3000 3002
subst 2993 590 2987 2997 3003
* 101 214
+ 855 291
= 3005 3006
* 116 8
+ 370 1274
= 3008 3009
all 3010
spec 74 17 481
spec 3011 51 3012
spec 3007 5 3013
subst 2986 587 2987 3004 3014
subst 2986 2987 2981 2991 3015
= 450 291
spec 581 51 582
= 1 537
= 537 1
+ 17 0
s 3021
= 3022 173
add0 5
law 3024
refl 633
law 3026
subst 3023 632 5 3025 3027
addS 5 0
law 3029
subst 3020 633 6 3028 3030
refl 526
law 3032
subst 3019 526 6 3031 3033
subst 2717 526 577 3018 3034
refl 239
law 3036
subst 3017 6 577 3035 3037
subst 2983 578 2981 3016 3038
subst 2982 239 2981 3039 3037
subst 2977 2987 2981 2991 2997
subst 2977 2981 239 3040 3041
mp 2976 2980 3042
mp 2913 2975 3043
mp 2855 2907 3044
intro 3045
mp 226 3046 2487
intro 3047
mp 224 3048 2474
intro 3049
mp 229 3050 481
mp 454 481 3051
intro 3052
gen 3053
mp 231 2848 3054
intro 3055
dne 3056
intro 3057
intro 3058
gen 3059
gen 3060
gen 3061
mp 248 2841 3062
intro 3063
+ 196 17
+ 3065 1
= 3066 124
imp 3067 83
all 3068
imp 3069 83
= 203 3065
imp 3071 83
all 3072
imp 3073 83
+ 335 101
s 3075
+ 3076 1
+ 336 101
= 3077 3078
imp 3079 83
all 3080
imp 3081 83
+ 3078 1
= 3083 5
imp 3084 83
all 3085
imp 3086 83
= 3077 5
imp 3088 83
all 3089
imp 3090 83
imp 3087 3091
imp 3082 3092
+ 810 116
s 3094
+ 3095 1
= 3096 17
imp 3097 83
all 3098
imp 3099 83
= 3096 5
imp 3101 83
all 3102
imp 3103 83
imp 97 3104
imp 3100 3105
all 3106
+ 237 5
s 124
spec 114 3109 481
spec 3107 3108 3110
spec 3093 25 3111
= 3109 3108
= 202 1
imp 3114 3091
spec 99 3109 481
spec 3115 3108 3116
= 1 3065
s 117
= 197 3119
spec 11 101 481
spec 3120 5 3121
refl 3108
law 3123
subst 3118 3108 3109 3122 3124
mp 3113 3117 3125
mp 3074 3112 3126
= 468 116
imp 3128 83
all 3129
imp 3130 83
= 3083 2951
imp 3132 83
all 3133
imp 3134 83
imp 110 3135
imp 3131 3136
= 1158 335
imp 3138 83
all 3139
imp 3140 83
+ 1157 17
+ 3142 1
= 3143 2960
imp 3144 83
all 3145
imp 3146 83
imp 97 3147
imp 3141 3148
all 3149
= 1875 101
imp 3151 83
all 3152
imp 3153 83
+ 1874 17
+ 3155 1
= 3156 124
imp 3157 83
all 3158
imp 3159 83
imp 97 3160
imp 3154 3161
all 3162
all 3163
spec 133 237 481
spec 3164 17 3165
spec 3150 5 3166
spec 3137 1 3167
mp 201 3168 481
mp 97 3169 481
mp 3070 3127 3170
intro 3171
intro 3172
gen 3173
gen 3174
gen 3175
gen 3176
mp 213 3064 3177
intro 3178
= 149 17
imp 3180 83
all 3181
imp 3182 83
spec 161 5 481
= 238 17
imp 3185 83
all 3186
imp 3187 83
imp 97 1208
imp 3188 3189
= 197 17
imp 3191 83
all 3192
imp 3193 83
imp 97 463
imp 3194 3195
all 3196
spec 114 6 481
spec 3197 1 3198
spec 3190 5 3199
imp 378 1208
imp 110 3201
spec 190 5 481
spec 3202 1 3203
mp 97 3204 481
mp 167 3205 481
mp 166 3200 3206
mp 184 3207 481
mp 3183 3184 3208
intro 3209
dne 3210
intro 3211
intro 3212
gen 3213
gen 3214
mp 195 3179 3215
intro 3216
mp 172 2836 481
spec 199 1 481
+ 196 5
= 3220 1
= 1 122
refl 124
law 3223
subst 3222 124 17 481 3224
subst 285 17 124 3225 917
= 3220 117
+ 51 2988
+ 101 173
+ 116 6
= 1 3230
= 3230 1
+ 101 214
+ 116 577
= 3234 1
+ 51 102
+ 51 2951
= 3237 214
= 117 1897
spec 15 101 481
spec 3239 1 3240
refl 3236
law 3242
subst 3238 102 2988 3241 3243
+ 116 214
+ 51 117
= 3245 3246
+ 335 8
+ 5 732
= 3248 3249
all 3250
spec 34 101 481
spec 3251 51 3252
spec 3247 1 3253
subst 3235 3236 3228 3244 3254
= 3230 117
refl 3229
law 3257
subst 3256 173 214 646 3258
subst 3232 3233 3228 3255 3259
subst 3231 3229 3228 3260 3258
+ 51 101
+ 3262 1
+ 51 116
+ 3264 5
= 3265 1
+ 3264 1
= 3267 3246
+ 577 1
+ 51 8
= 3269 3270
all 3271
spec 23 51 481
spec 3272 101 3273
spec 3268 1 3274
subst 3266 3236 3228 3244 3275
= 3220 13
spec 3239 51 3240
+ 116 51
= 1 3279
= 3279 1
+ 101 0
s 3282
+ 116 0
s 3284
= 3285 173
add0 101
law 3287
refl 3283
law 3289
subst 3286 3282 101 3288 3290
addS 101 0
law 3292
subst 3281 3283 237 3291 3293
refl 678
law 3295
subst 3280 678 237 3294 3296
subst 2877 678 3262 3278 3297
refl 238
law 3299
subst 3277 237 3262 3298 3300
subst 3221 3263 3228 3276 3301
subst 3221 3228 3229 3261 3302
subst 3227 173 5 2510 3303
subst 3221 124 17 3226 3304
mp 3185 3219 3305
intro 3306
mp 201 481 3307
intro 3308
gen 3309
mp 176 3218 3310
intro 3311
dne 3312
mp 3188 481 3313
intro 3314
= 101 102
= 1 3282
add0 17
law 3318
refl 3021
law 3320
subst 3317 3021 17 3319 3321
subst 3316 0 1 2439 3322
subst 912 25 5 481 3323
mp 37 481 3324
intro 3325
dne 3326
mp 3188 481 3327
intro 3328
mp 172 3315 3329
intro 3330
dne 3331
mp 3188 481 3332
intro 3333
gen 3334
mp 96 481 3335
intro 3336
dne 3337
intro 3338
intro 3339
gen 3340
gen 3341
mp 191 3217 3342
intro 3343
imp 166 83
= 8 148
imp 3346 83
all 3347
imp 3348 83
imp 3345 3349
all 3350
imp 186 3351
all 3352
imp 91 83
= 8 0
imp 3355 83
all 3356
imp 3357 83
imp 3354 3358
all 3359
ind 186
mp 91 481 2377
intro 3362
dne 3363
intro 3364
gen 3365
mp 3360 3361 3366
= 25 237
imp 3368 83
all 3369
imp 3370 83
= 8 196
imp 3372 83
all 3373
imp 3374 83
spec 155 1 481
spec 154 17 3376
imp 897 83
imp 3378 1790
spec 3379 1 481
imp 897 1748
spec 155 17 481
spec 3381 1 3382
mp 110 3383 481
subst 463 173 5 2510 3384
mp 3188 481 3385
intro 3386
mp 2338 3380 3387
mp 2342 3377 3388
subst 3375 173 5 2510 3389
mp 3371 481 3390
intro 3391
gen 3392
mp 176 3218 3393
intro 3394
dne 3395
mp 3349 481 3396
intro 3397
= 8 237
imp 3399 83
all 3400
imp 3401 83
spec 91 6 481
subst 3402 0 1 2439 3403
mp 3349 481 3404
intro 3405
mp 172 3398 3406
intro 3407
dne 3408
intro 3409
gen 3410
intro 3411
gen 3412
mp 3353 3367 3413
mp 187 3344 3414
intro 3415
= 173 0
imp 3417 83
= 6 173
imp 3419 83
all 3420
imp 3421 83
imp 3418 3422
imp 178 3423
all 3424
= 0 0
imp 3426 83
= 0 173
imp 3428 83
all 3429
imp 3430 83
imp 3427 3431
ind 178
mp 3426 481 1409
intro 3434
dne 3435
intro 3436
mp 3432 3433 3437
= 173 173
spec 3420 1 481
refl 173
law 3441
mp 3439 3440 3442
intro 3443
intro 3444
intro 3445
gen 3446
mp 3425 3438 3447
mp 179 3416 3448
intro 3449
mp 166 3200 481
spec 99 1 481
spec 98 5 3452
subst 309 5 1 481 2432
mp 2334 3453 3454
mp 184 3451 3455
mp 3183 3184 3456
intro 3457
intro 3458
gen 3459
gen 3460
mp 170 3450 3461
intro 3462
nz 1
law 3464
+ 5 173
= 3466 632
+ 1 6
= 3468 630
= 6 0
imp 3469 3470
+ 1 148
= 3472 13
= 148 5
imp 3473 3474
all 3475
spec 46 173 481
spec 3476 0 3477
spec 3471 5 3478
+ 17 6
= 3480 1
+ 148 5
= 3482 1
= 1 3021
refl 632
law 3485
subst 3484 632 5 3025 3486
subst 3483 5 632 3487 481
+ 51 13
= 1 3482
+ 2984 5
= 3491 1
+ 51 18
= 3493 214
spec 581 1 582
refl 3270
law 3496
subst 3494 8 13 3495 3497
+ 2984 1
+ 51 25
= 3499 3500
spec 3272 5 3273
spec 3501 1 3502
subst 3492 3270 3489 3498 3503
= 3482 13
refl 7
law 3506
subst 3505 6 577 3035 3507
subst 3483 3269 3489 3504 3508
subst 3490 7 3489 3509 3507
+ 5 214
+ 17 577
= 3512 1
+ 17 214
= 3514 3500
+ 101 8
+ 5 102
= 3516 3517
all 3518
spec 34 5 481
spec 3519 51 3520
spec 3515 1 3521
subst 3513 3270 3489 3498 3522
= 3480 25
refl 3466
law 3525
subst 3524 173 214 646 3526
subst 3481 3511 3489 3523 3527
subst 3481 3489 7 3510 3528
subst 3481 7 632 3488 3529
mp 3467 3479 3530
mp 3417 3465 3531
mp 83 481 3532
intro 3533
gen 3534
mp 159 481 3535
intro 3536
dne 3537
intro 3538
gen 3539
mp 162 3463 3540
intro 3541
spec 1779 1 481
= 3108 173
= 1 124
refl 25
law 3546
subst 3545 25 5 481 3547
subst 309 5 25 3548 2432
= 3108 1
+ 51 42
s 25
= 1 3109
= 3109 1
+ 42 51
+ 5 101
+ 3556 51
= 3557 1
+ 1 2984
= 3511 3270
spec 34 1 481
spec 33 51 3561
spec 3560 17 3562
+ 1 537
+ 5 678
= 3565 8
spec 2989 51 2990
refl 3564
law 3568
subst 3566 537 2984 3567 3569
+ 3556 1
= 3571 3517
spec 23 1 481
spec 22 17 3573
spec 3572 51 3574
subst 3558 3564 3559 3570 3575
subst 3558 3559 3551 3563 3576
s 42
= 1 3557
+ 42 0
s 3580
+ 3556 0
s 3582
= 3583 173
add0 42
law 3585
refl 3581
law 3587
subst 3584 3580 42 3586 3588
addS 42 0
law 3590
subst 3558 3581 3578 3589 3591
refl 3555
law 3593
subst 3579 3555 3578 3592 3594
= 3109 173
spec 2989 1 2990
refl 3552
law 3598
subst 3596 25 42 3597 3599
subst 3554 3578 3555 3595 3600
subst 3554 3555 3551 3577 3601
subst 3553 3552 3551 3602 3599
+ 3262 5
= 3604 1
+ 51 124
= 3606 214
refl 3500
law 3608
subst 3607 25 42 3597 3609
= 3263 3236
spec 3272 17 3273
spec 3611 1 3612
subst 3605 3500 3551 3610 3613
= 3108 13
= 237 1
= 1 678
= 678 1
= 3283 173
refl 3022
law 3620
subst 3619 3021 17 3319 3621
addS 17 0
law 3623
subst 3618 3022 148 3622 3624
refl 537
law 3626
subst 3617 537 148 3625 3627
subst 3616 537 2984 3567 3628
refl 149
law 3630
subst 3615 148 2984 3629 3631
subst 3550 3499 3551 3614 3632
subst 3550 3551 3552 3603 3633
subst 3544 25 5 3549 3634
mp 150 3543 3635
intro 3636
mp 1781 481 3637
intro 3638
gen 3639
mp 96 481 3640
intro 3641
dne 3642
intro 3643
gen 3644
gen 3645
mp 156 3542 3646
intro 3647
= 1061 135
imp 3649 83
all 3650
imp 3651 83
* 810 116
+ 3653 1
= 3654 1060
imp 3655 83
all 3656
imp 3657 83
* 5 101
+ 3659 1274
+ 1060 3660
= 3661 135
spec 3656 3660 481
* 17 116
+ 3664 64
+ 3653 3665
= 3666 1940
+ 810 17
= 1 3668
refl 2960
law 3670
subst 3669 2960 116 481 3671
subst 1310 116 2960 3672 1911
* 3668 5
+ 3664 3674
+ 3653 3675
* 3668 1
= 3676 3677
= 1 2951
refl 102
law 3680
subst 3679 102 17 481 3681
subst 285 17 102 3682 917
= 3676 1
* 101 335
+ 3659 3685
+ 1965 3686
+ 64 3687
* 2960 102
* 3668 2951
= 1 3690
= 3690 1
+ 5 335
* 3693 2988
+ 17 810
+ 5 116
* 3695 3696
= 3697 1
+ 64 3659
+ 1965 3685
+ 3699 3700
+ 940 3664
* 5 810
* 116 810
+ 3703 3704
+ 3702 3705
= 3706 1
+ 3659 3700
+ 64 3708
+ 3664 3705
+ 940 3710
= 3711 942
+ 3703 1
+ 3664 3713
+ 3664 1
+ 3703 3715
= 3714 3716
+ 3685 8
+ 3685 1
+ 5 3719
= 3718 3720
all 3721
spec 34 3659 481
spec 3722 1965 3723
spec 3717 3685 3724
refl 3709
law 3726
subst 3712 3708 3687 3725 3727
+ 3702 1
+ 940 3715
= 3729 3730
+ 2893 5
+ 3732 1
+ 2893 8
= 3733 3734
all 3735
spec 23 64 481
spec 3736 3659 3737
spec 3731 3700 3738
subst 3707 3709 3688 3728 3739
* 5 2988
* 335 2988
+ 3741 3742
* 17 3696
* 810 3696
+ 3744 3745
= 3746 1
+ 3699 3742
+ 3702 3745
= 3749 3729
= 3745 1
+ 1312 1060
+ 1538 3653
= 3753 1
+ 1965 1060
+ 3703 3653
= 3756 3713
* 810 1
* 1 810
= 3758 3759
spec 66 335 481
spec 3760 101 3761
refl 3755
law 3763
subst 3757 1060 3685 3762 3764
+ 1 3653
= 3753 3766
spec 3760 1 3761
refl 3752
law 3769
subst 3767 1312 1965 3768 3770
subst 3754 3755 3700 3765 3771
* 810 8
+ 1538 3758
= 3773 3774
* 1328 8
* 1328 1
+ 1566 3777
= 3776 3778
all 3779
spec 74 335 481
spec 3780 1 3781
spec 3775 101 3782
subst 3751 3752 3700 3772 3783
refl 3748
law 3785
subst 3750 3742 3700 3784 3786
+ 1 3745
= 3746 3788
= 3744 1
+ 59 3659
+ 69 3664
+ 1 3664
= 3792 3793
refl 3791
law 3795
subst 3794 59 64 595 3796
spec 72 101 1024
subst 3790 3791 3699 3797 3798
refl 3743
law 3800
subst 3789 3741 3699 3799 3801
subst 3747 3748 3701 3787 3802
* 3695 1
+ 70 3758
= 3804 3805
spec 958 335 959
spec 3806 2988 3807
subst 3698 3743 3701 3803 3808
subst 3698 3701 3688 3740 3809
* 3693 102
* 3695 2951
= 3812 3804
refl 3811
law 3814
subst 3813 102 2988 3241 3815
* 1 2951
= 3690 3817
+ 1 810
= 1088 3819
spec 15 335 481
spec 3820 5 3821
refl 3689
law 3823
subst 3818 2960 3693 3822 3824
subst 3692 3811 3694 3816 3825
subst 3692 3694 3688 3810 3826
subst 3691 3689 3688 3827 3824
+ 1965 3659
+ 64 3829
+ 3685 3830
+ 3703 3664
+ 940 3832
+ 3704 3833
= 3834 1
+ 3685 3829
+ 64 3836
+ 3704 3832
+ 940 3838
= 3839 942
= 3838 1
+ 3685 3659
+ 1965 3842
+ 3704 3664
+ 3703 3844
= 3845 3713
+ 3704 1
+ 1 3704
= 3847 3848
spec 15 3685 481
spec 3849 3659 3850
refl 3843
law 3852
subst 3846 3842 3686 3851 3853
+ 3704 3713
+ 3703 3847
= 3855 3856
* 335 1328
+ 3858 8
+ 3858 1
+ 5 3860
= 3859 3861
all 3862
spec 34 3685 481
spec 3863 1965 3864
spec 3857 3659 3865
subst 3841 3843 3687 3854 3866
refl 3837
law 3868
subst 3840 3836 3687 3867 3869
+ 3704 942
+ 940 3847
= 3871 3872
spec 3863 64 3864
spec 3873 3829 3874
subst 3835 3837 3688 3870 3875
* 2960 1
+ 3659 3877
+ 3685 3878
+ 3704 3675
= 3880 3847
= 3675 1
+ 64 1965
+ 3659 3883
+ 940 3703
+ 3664 3885
= 3886 1
+ 3659 1965
+ 64 3888
+ 3664 3703
+ 940 3890
= 3891 942
= 3715 3793
spec 15 3659 481
spec 3893 1965 3894
refl 3889
law 3896
subst 3892 3888 3829 3895 3897
+ 3664 942
= 3899 3730
spec 3722 64 3723
spec 3900 1965 3901
subst 3887 3889 3830 3898 3902
= 3675 3715
= 3674 1
* 3693 1
* 3695 5
= 3907 1
+ 59 1312
+ 69 1538
= 3910 1
+ 64 1312
+ 940 1538
= 3913 942
refl 3912
law 3915
subst 3914 1312 1965 3768 3916
+ 1 1538
= 3910 3918
refl 3909
law 3920
subst 3919 59 64 595 3921
subst 3911 3912 3883 3917 3922
spec 3806 1 3807
subst 3908 3909 3883 3923 3924
= 3674 64
refl 3877
law 3927
subst 3926 2960 3693 3822 3928
subst 3905 3906 3883 3925 3929
refl 3878
law 3931
subst 3904 3877 3883 3930 3932
subst 3882 3884 3830 3903 3933
refl 3879
law 3935
subst 3881 3878 3830 3934 3936
+ 1 3675
= 3676 3938
+ 1060 3878
refl 3940
law 3941
subst 3939 1060 3685 3762 3942
subst 3684 3879 3831 3937 3943
subst 3684 3831 3688 3876 3944
subst 3684 3688 3689 3828 3945
subst 3678 102 17 3683 3946
subst 3667 2960 116 3673 3947
mp 3662 3663 3948
intro 3949
mp 3658 481 3950
intro 3951
gen 3952
mp 105 481 3953
intro 3954
dne 3955
mp 3652 481 3956
intro 3957
gen 3958
mp 120 481 3959
intro 3960
dne 3961
intro 3962
intro 3963
gen 3964
gen 3965
gen 3966
gen 3967
mp 147 3648 3968
intro 3969
+ 3075 1
= 3971 122
imp 3972 83
all 3973
imp 3974 83
+ 3094 1
= 3976 3075
imp 3977 83
all 3978
imp 3979 83
+ 3075 8
= 3981 122
spec 3978 8 481
+ 3094 18
= 3984 2988
+ 3668 1
= 3984 3986
= 3984 1
+ 101 335
+ 5 3989
+ 1 3990
+ 2960 102
+ 3668 2951
= 1 3993
= 3993 1
+ 3693 2988
+ 3695 3696
= 3997 1
+ 1 3989
+ 5 3999
spec 3519 1 3520
spec 32 3989 4001
+ 335 2988
+ 5 4003
+ 810 3696
+ 17 4005
= 4006 25
= 4005 1
+ 1 3075
+ 5 3094
= 4010 8
spec 3820 101 3821
refl 4009
law 4013
subst 4011 3075 3989 4012 4014
+ 810 8
+ 5 1088
= 4016 4017
+ 1328 8
+ 1328 1
+ 5 4020
= 4019 4021
all 4022
spec 34 335 481
spec 4023 1 4024
spec 4018 101 4025
subst 4008 4009 3999 4015 4026
refl 4004
law 4028
subst 4007 4003 3999 4027 4029
+ 3695 1
+ 17 1088
= 4031 4032
+ 124 1
= 4034 3516
all 4035
spec 23 5 481
spec 4036 335 4037
spec 4033 2988 4038
subst 3998 4004 4000 4030 4039
subst 3998 4000 3991 4002 4040
+ 3693 102
+ 3695 2951
= 4043 4031
refl 4042
law 4045
subst 4044 102 2988 3241 4046
+ 1 2951
= 3993 4048
refl 3992
law 4050
subst 4049 2960 3693 3822 4051
subst 3995 4042 3996 4047 4052
subst 3995 3996 3991 4041 4053
subst 3994 3992 3991 4054 4051
+ 3989 13
+ 116 810
+ 5 17
+ 4057 4058
= 4059 1
+ 1 3693
+ 101 4061
+ 5 3695
+ 116 4063
= 4064 1
+ 101 3693
+ 1 4066
+ 116 3695
+ 5 4068
= 4069 8
+ 116 25
+ 17 117
= 4071 4072
spec 3251 5 3252
spec 4073 335 4074
refl 4067
law 4076
subst 4070 4066 3990 4075 4077
+ 116 8
+ 5 117
= 4079 4080
spec 3251 1 3252
spec 4081 3693 4082
subst 4065 4067 3991 4078 4083
+ 335 13
+ 101 4085
+ 810 4058
+ 116 4087
= 4088 117
= 4087 1
+ 1 2960
+ 5 3668
= 4092 8
refl 4091
law 4094
subst 4093 2960 3693 3822 4095
spec 4018 5 4025
subst 4090 4091 4061 4096 4097
refl 4086
law 4099
subst 4089 4085 4061 4098 4100
+ 4057 1
+ 116 1088
= 4102 4103
+ 2960 1
= 4105 3248
all 4106
spec 23 101 481
spec 4107 335 4108
spec 4104 13 4109
subst 4060 4086 4062 4101 4110
subst 4060 4062 3991 4084 4111
+ 3989 8
+ 4057 18
= 4114 4102
refl 4113
law 4116
subst 4115 8 13 3495 4117
+ 1 18
= 3984 4119
refl 3981
law 4121
subst 4120 3075 3989 4012 4122
subst 3988 4113 4056 4118 4123
subst 3988 4056 3991 4112 4124
subst 3988 3991 3992 4055 4125
subst 3987 102 17 3683 4126
subst 3985 2960 116 3673 4127
mp 3982 3983 4128
intro 4129
mp 3980 481 4130
intro 4131
gen 4132
mp 105 481 4133
intro 4134
dne 4135
mp 3975 481 4136
intro 4137
gen 4138
mp 120 481 4139
intro 4140
dne 4141
intro 4142
intro 4143
gen 4144
gen 4145
gen 4146
gen 4147
mp 134 3970 4148
intro 4149
= 4079 17
spec 734 8 481
+ 335 18
= 4153 1
= 4153 13
+ 335 17
= 1 4156
refl 2951
law 4158
subst 4157 2951 101 481 4159
refl 101
law 4161
subst 1242 101 2951 4160 4162
+ 1 3696
+ 2951 1
+ 4156 5
= 1 4166
= 4166 1
+ 3696 1
+ 17 335
+ 4170 5
= 4171 1
+ 5 1897
spec 32 116 4001
+ 17 2960
= 4175 25
= 732 1900
spec 15 116 481
spec 4177 1 4178
refl 4080
law 4180
subst 4176 117 1897 4179 4181
+ 4170 1
+ 17 732
= 4183 4184
spec 4036 116 4037
spec 4185 1 4186
subst 4172 4080 4173 4182 4187
subst 4172 4173 4164 4174 4188
= 4166 13
spec 4177 5 4178
refl 4165
law 4192
subst 4190 2951 3696 4191 4193
subst 4168 4169 4164 4189 4194
subst 4167 4165 4164 4195 4193
+ 116 13
+ 335 4058
= 4198 1
+ 5 4156
= 4200 8
refl 4048
law 4202
subst 4201 2951 3696 4191 4203
all 4018
spec 34 116 481
spec 4205 1 4206
spec 3250 5 4207
subst 4199 4048 4164 4204 4208
= 4153 732
refl 4079
law 4211
subst 4210 8 13 3495 4212
subst 4154 4197 4164 4209 4213
subst 4154 4164 4165 4196 4214
subst 4155 2951 101 4163 4215
subst 4154 102 17 3683 4216
mp 4151 4152 4217
intro 4218
mp 736 481 4219
intro 4220
gen 4221
mp 105 481 4222
intro 4223
dne 4224
mp 903 481 4225
intro 4226
gen 4227
mp 105 481 4228
intro 4229
dne 4230
intro 4231
intro 4232
gen 4233
gen 4234
gen 4235
mp 115 4150 4236
intro 4237
= 632 1
spec 95 0 481
= 3021 1
subst 4241 5 1 481 3025
mp 4239 4240 4242
intro 4243
intro 4244
gen 4245
gen 4246
mp 100 4238 4247
intro 4248
spec 89 1 481
mp 3 4250 1434
intro 4251
gen 4252
mp 92 4249 4253
intro 4254
= 630 1
spec 84 0 481
mp 4256 4257 636
intro 4258
gen 4259
mp 87 4255 4260
intro 4261
* 759 5
= 4263 1
* 1 18
* 5 759
= 4266 1
+ 592 64
+ 3659 940
= 4269 1
+ 70 64
+ 137 940
= 4272 426
spec 66 1 481
spec 65 5 4274
refl 4271
law 4276
subst 4273 64 59 4275 4277
= 4269 2883
spec 65 17 4274
refl 4268
law 4281
subst 4279 592 70 4280 4282
subst 4270 4271 77 4278 4283
* 5 102
+ 3659 59
= 4285 4286
spec 74 1 481
spec 73 17 4288
spec 4287 5 4289
subst 4267 4268 77 4284 4290
* 759 1
* 1 759
= 4292 4293
spec 66 18 481
spec 4294 1 4295
subst 4264 4265 77 4291 4296
gen 4297
gen 4298
gen 4299
mp 81 4262 4300
intro 4301
* 17 3466
* 17 173
+ 69 4304
= 4303 4305
imp 72 4306
all 4307
* 5 630
* 5 0
+ 59 4310
= 4309 4311
ind 72
* 17 632
= 4314 1
= 69 1
+ 59 0
+ 69 0
= 4318 225
* 17 0
= 1 4320
mul0 5
law 4322
refl 4310
law 4324
subst 4321 4310 0 4323 4325
refl 4317
law 4327
subst 4319 0 4310 4326 4328
= 1 4318
add0 59
law 4331
subst 4330 4317 59 4332 4328
subst 4316 4317 4311 4329 4333
= 4314 70
refl 4309
law 4336
subst 4335 630 1 636 4337
subst 4315 59 4311 4334 4338
mp 4312 4313 4339
* 101 3480
= 4341 1
* 17 9
s 18
* 101 4344
= 4345 1
+ 68 17
* 101 18
+ 4348 101
= 4349 1
+ 71 17
+ 394 137
+ 4352 101
= 4353 1
+ 70 17
+ 69 4355
+ 137 101
+ 394 4357
= 4358 395
= 1 495
mulS 17 1
law 4361
refl 4304
law 4363
subst 4360 4304 4355 4362 4364
refl 4356
law 4366
subst 4359 4355 4304 4365 4367
+ 4352 1
+ 394 426
= 4369 4370
+ 1500 1
+ 360 8
= 4372 4373
all 4374
spec 23 69 481
spec 4375 70 4376
spec 4371 17 4377
subst 4354 4356 4305 4368 4378
= 4349 2988
refl 4347
law 4381
subst 4380 68 71 481 4382
subst 4350 4351 4305 4379 4383
mulS 17 8
law 4385
subst 4346 4347 4305 4384 4386
= 4341 291
addS 5 1
law 4389
refl 4303
law 4391
subst 4388 3466 9 4390 4392
subst 4342 4343 4305 4387 4393
intro 4394
gen 4395
mp 4308 4340 4396
gen 4397
gen 4398
mp 75 4302 4399
intro 4400
* 173 5
= 480 4402
imp 65 4403
all 4404
* 1 0
= 4406 48
ind 65
= 4310 1
= 1 1437
spec 49 1 481
refl 48
law 4412
subst 4410 48 0 4411 4413
mul0 1
law 4415
subst 4409 0 48 4414 4416
mp 4407 4408 4417
+ 59 5
+ 69 17
= 4420 1
* 6 17
= 1 4422
spec 62 1 481
spec 61 5 4424
refl 4402
law 4426
subst 4423 4402 573 4425 4427
= 4420 42
refl 4419
law 4430
subst 4429 59 64 481 4431
subst 4421 573 4402 4428 4432
mulS 5 1
law 4434
subst 569 4419 4402 4433 4435
intro 4436
gen 4437
mp 4405 4418 4438
gen 4439
mp 67 4401 4440
intro 4441
* 6 173
+ 480 173
= 4443 4444
imp 61 4445
all 4446
+ 4406 0
= 2648 4448
ind 61
= 2652 1
+ 4310 0
= 1 4452
add0 4406
law 4454
refl 4448
law 4456
subst 4453 4448 4406 4455 4457
= 1 4310
refl 4406
law 4460
subst 4459 4406 0 4416 4461
subst 1400 4406 4448 4458 4462
subst 4451 0 4448 4463 2656
mp 4449 4450 4464
* 148 6
= 4466 1
+ 1798 148
= 4468 1
+ 60 6
+ 69 5
+ 4471 148
= 4472 1
+ 60 5
s 4474
+ 4471 17
s 4476
= 4477 1
+ 4419 1
s 4479
+ 4420 5
s 4481
= 4482 1
+ 4419 173
+ 4420 6
= 4485 3468
= 1 239
subst 4487 480 4419 4435 648
refl 4484
law 4489
subst 4486 4419 480 4488 4490
= 1 4485
addS 4419 1
law 4493
subst 4492 4484 4480 4494 4490
subst 4483 4484 4444 4491 4495
= 4477 173
+ 4471 1
+ 225 5
= 4498 4499
+ 1425 1
+ 395 5
= 4501 4502
all 4503
spec 29 59 481
spec 4504 1 4505
spec 4500 5 4506
refl 4475
law 4508
subst 4497 4474 4479 4507 4509
subst 4478 4480 4444 4496 4510
addS 60 5
law 4512
subst 4473 4475 4444 4511 4513
= 4468 3472
subst 4515 58 60 481 2787
subst 4469 4470 4444 4514 4516
mulS 6 1
law 4518
subst 4467 2785 4444 4517 4519
intro 4520
gen 4521
mp 4447 4465 4522
gen 4523
mp 63 4442 4524
intro 4525
* 51 173
= 4527 173
imp 56 4528
all 4529
* 51 0
= 4531 0
ind 56
mul0 51
law 4534
mp 4532 4533 4535
* 51 6
= 4537 1
+ 55 51
+ 969 51
= 4540 1
+ 55 0
s 4542
+ 969 0
s 4544
= 4545 1
s 55
s 969
= 4548 173
refl 4547
law 4550
subst 4549 55 1 481 4551
= 4545 173
add0 55
law 4554
refl 4543
law 4556
subst 4553 4542 55 4555 4557
subst 4546 4547 173 4552 4558
addS 55 0
law 4560
subst 4541 4543 173 4559 4561
mulS 51 1
law 4563
subst 4538 4539 173 4562 4564
intro 4565
gen 4566
mp 4530 4536 4567
mp 57 4526 4568
intro 4569
= 584 1
+ 4406 1
+ 4310 5
= 4573 1
= 4573 13
refl 4572
law 4576
subst 4575 4406 0 4416 4577
subst 4574 2 1 1434 4578
mulS 1 0
law 4580
subst 4571 4572 1 4579 4581
gen 4582
mp 54 4570 4583
intro 4584
* 0 173
= 4586 0
imp 49 4587
all 4588
* 0 0
= 4590 0
ind 49
mul0 0
law 4593
mp 4591 4592 4594
* 0 6
= 4596 1
+ 48 0
+ 1437 0
= 4599 1
add0 48
law 4601
subst 4600 48 0 481 4602
mulS 0 1
law 4604
subst 4597 4598 0 4603 4605
intro 4606
gen 4607
mp 4589 4595 4608
mp 50 4585 4609
intro 4610
= 102 25
= 101 17
imp 4612 4613
= 117 8
imp 4615 1519
all 4616
spec 40 17 481
spec 4617 5 4618
spec 4614 1 4619
= 124 1
= 3556 1
spec 14 5 619
subst 4622 13 8 4623 481
subst 4621 42 8 4624 3597
mp 36 4620 4625
intro 4626
gen 4627
gen 4628
gen 4629
mp 47 4611 4630
intro 4631
+ 17 173
= 4633 3466
imp 4634 37
imp 38 4635
all 4636
= 632 630
imp 4638 93
ind 38
subst 4241 630 1 636 481
subst 377 632 1 4641 3487
intro 4642
mp 4639 4640 4643
= 3552 9
inj 25 8
law 4646
+ 101 6
= 4648 1
subst 4649 3466 9 4390 481
= 1 4648
addS 17 1
law 4652
refl 4633
law 4654
subst 4651 4633 3552 4653 4655
subst 3554 4633 9 4650 4656
mp 4645 4647 4657
mp 36 481 4658
intro 4659
intro 4660
gen 4661
mp 4637 4644 4662
gen 4663
gen 4664
mp 41 4632 4665
intro 4666
+ 101 18
= 4668 1
+ 759 5
= 4670 1
+ 4058 1
+ 17 101
+ 4673 1
+ 17 102
= 4674 4675
spec 4036 17 4037
spec 4676 1 4677
= 4670 13
spec 2989 5 2990
refl 19
law 4681
subst 4679 18 4058 4680 4682
subst 4671 4672 31 4678 4683
= 1 4670
+ 101 25
= 760 4686
= 4165 4079
all 4688
spec 23 17 481
spec 4689 5 4690
spec 4687 1 4691
subst 4685 19 20 4692 4682
subst 4669 19 31 4684 4693
gen 4694
gen 4695
gen 4696
mp 35 4667 4697
intro 4698
+ 17 13
+ 124 17
= 1 4701
spec 4689 1 4690
spec 4035 5 4703
refl 26
law 4705
subst 4702 26 4700 4704 4706
= 4668 102
refl 20
law 4709
subst 4708 8 13 3495 4710
subst 4669 4700 26 4707 4711
subst 4671 20 26 4712 4692
gen 4713
gen 4714
gen 4715
mp 30 4699 4716
intro 4717
+ 18 173
+ 17 3466
= 4719 4720
imp 21 4721
all 4722
+ 8 0
+ 5 630
= 4724 4725
ind 21
+ 18 0
= 4728 1
= 18 25
= 1 632
refl 630
law 4732
subst 4731 630 1 636 4733
refl 8
law 4735
subst 4730 1 630 4734 4736
add0 8
law 4738
subst 4729 8 4725 4737 4739
mp 4726 4727 4740
+ 759 6
= 4742 1
s 19
s 4670
= 4745 1
s 20
s 4668
= 4748 1
+ 17 9
+ 101 4344
= 4751 102
= 1 3480
subst 4753 3466 9 4390 3526
refl 4750
law 4755
subst 4752 9 3466 4754 4756
= 1 4751
addS 17 8
law 4759
subst 4758 4750 4747 4760 4756
subst 4749 4750 4720 4757 4761
= 4745 173
refl 4744
law 4764
subst 4763 19 20 481 4765
subst 4746 4747 4720 4762 4766
addS 18 1
law 4768
subst 4743 4744 4720 4767 4769
intro 4770
gen 4771
mp 4723 4741 4772
gen 4773
gen 4774
mp 24 4718 4775
intro 4776
+ 173 5
= 3466 4778
imp 14 4779
all 4780
= 630 2
ind 14
+ 0 5
= 1 4784
refl 2
law 4786
subst 4785 2 1 1434 4787
subst 4239 1 2 4788 636
mp 4782 4783 4789
= 4344 1
s 13
+ 6 17
= 1 4793
spec 11 1 481
spec 10 5 4795
refl 4778
law 4797
subst 4794 4778 4792 4796 4798
= 4344 173
refl 9
law 4801
subst 4800 8 13 481 4802
subst 4791 4792 4778 4799 4803
subst 3481 9 4778 4804 4390
intro 4805
gen 4806
mp 4781 4790 4807
gen 4808
mp 16 4777 4809
intro 4810
+ 6 173
s 3466
= 4812 4813
imp 10 4814
all 4815
+ 173 0
= 4817 631
ind 10
+ 6 0
= 4820 1
subst 3419 1 630 4734 3442
add0 173
law 4823
subst 4821 173 631 4822 4824
mp 4818 4819 4825
+ 148 6
= 4827 1
s 7
s 3482
= 4830 1
s 9
s 4344
= 4833 173
refl 4832
law 4835
subst 4834 9 3466 4754 4836
= 4830 173
refl 4829
law 4839
subst 4838 7 9 481 4840
subst 4831 4832 4813 4837 4841
addS 6 1
law 4843
subst 4828 4829 4813 4842 4844
intro 4845
gen 4846
mp 4816 4826 4847
gen 4848
mp 12 4811 4849
intro 4850
+ 0 173
= 4852 173
imp 3 4853
all 4854
+ 0 0
= 4856 0
ind 3
add0 0
law 4859
mp 4857 4858 4860
+ 0 6
= 4862 1
s 2
s 4784
= 4865 173
refl 4864
law 4867
subst 4866 2 1 481 4868
addS 0 1
law 4870
subst 4863 4864 173 4869 4871
intro 4872
gen 4873
mp 4855 4861 4874
mp 4 4851 4875"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ 0)) * n1) * n2)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ 0)) * n1) * n2))))))))) :=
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
