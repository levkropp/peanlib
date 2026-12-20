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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
v n3
s 23
+ 24 3
v n4
s 26
* 27 5
s 28
= 25 29
imp 30 9
all 31
imp 32 9
* 3 29
+ 34 23
= 13 35
imp 36 9
all 37
imp 38 9
imp 39 9
imp 33 40
imp 41 9
s 5
+ 43 3
v n5
= 44 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 3
* 24 26
s 52
= 51 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 13
= 45 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
s 45
* 67 5
s 68
= 25 69
imp 70 9
all 71
imp 72 9
* 3 69
+ 74 23
= 13 75
imp 76 9
all 77
imp 78 9
imp 79 9
imp 73 80
imp 81 9
v n6
= 44 83
imp 84 9
all 85
imp 86 9
v n15
* 67 88
s 89
= 51 90
imp 91 9
all 92
imp 93 9
v n16
* 3 90
+ 96 13
= 95 97
imp 98 9
all 99
imp 100 9
imp 101 9
imp 94 102
imp 103 9
v n10
s 105
* 106 88
s 107
= 44 108
imp 109 9
all 110
imp 111 9
* 3 108
+ 113 5
= 95 114
imp 115 9
all 116
imp 117 9
imp 118 9
imp 112 119
imp 120 9
+ 5 13
= 122 3
imp 123 9
+ 3 13
= 125 5
imp 124 126
imp 127 9
imp 121 128
imp 129 9
imp 130 9
imp 104 131
imp 132 9
imp 133 9
all 134
imp 135 9
imp 136 9
all 137
imp 138 9
* 13 5
s 140
+ 141 3
s 24
* 143 26
s 144
= 142 145
imp 146 9
all 147
imp 148 9
* 3 145
+ 150 140
= 45 151
imp 152 9
all 153
imp 154 9
imp 155 9
imp 149 156
imp 157 9
imp 158 9
imp 139 159
imp 160 9
imp 161 9
imp 66 162
imp 163 9
imp 164 9
all 165
imp 166 9
imp 167 9
all 168
imp 169 9
imp 87 170
all 171
imp 172 9
imp 82 173
imp 174 9
imp 175 9
imp 22 176
imp 177 9
imp 178 9
all 179
imp 180 9
imp 181 9
all 182
imp 183 9
imp 184 159
imp 185 9
imp 186 9
imp 66 187
imp 188 9
imp 189 9
all 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 49 195
all 196
imp 197 9
imp 42 198
imp 199 9
imp 200 9
imp 22 201
imp 202 9
imp 203 9
all 204
imp 205 9
imp 206 9
all 207
imp 208 9
= 3 0
imp 210 9
= 44 23
imp 212 9
all 213
imp 214 9
+ 1 3
* 24 5
s 217
= 216 218
imp 219 9
all 220
imp 221 9
* 3 218
+ 223 0
= 13 224
imp 225 9
all 226
imp 227 9
imp 228 9
imp 222 229
imp 230 9
= 44 26
imp 232 9
all 233
imp 234 9
v n11
* 67 236
s 237
= 51 238
imp 239 9
all 240
imp 241 9
v n12
* 3 238
+ 244 13
= 243 245
imp 246 9
all 247
imp 248 9
imp 249 9
imp 242 250
imp 251 9
v n8
s 253
* 254 236
s 255
= 44 256
imp 257 9
all 258
imp 259 9
* 3 256
+ 261 5
= 243 262
imp 263 9
all 264
imp 265 9
imp 266 9
imp 260 267
imp 268 9
imp 269 128
imp 270 9
imp 271 9
imp 252 272
imp 273 9
imp 274 9
all 275
imp 276 9
imp 277 9
all 278
imp 279 9
imp 280 159
imp 281 9
imp 282 9
imp 66 283
imp 284 9
imp 285 9
all 286
imp 287 9
imp 288 9
all 289
imp 290 9
imp 235 291
all 292
imp 293 9
imp 231 294
imp 295 9
imp 296 9
imp 22 297
imp 298 9
imp 299 9
all 300
imp 301 9
imp 302 9
all 303
imp 304 9
imp 305 9
imp 215 306
all 307
imp 211 308
imp 308 211
imp 310 9
imp 309 311
imp 312 9
imp 209 313
all 314
all 315
all 316
all 317"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
= 7 17
imp 207 80
all 208
imp 209 80
imp 191 210
all 211
all 212
s 118
+ 214 1
v n5
s 216
= 215 217
imp 218 80
all 219
imp 220 80
* 214 5
+ 222 103
= 223 216
* 214 1
+ 225 17
= 226 216
imp 227 195
imp 224 228
imp 221 229
all 230
all 231
all 232
all 233
all 234
all 235
s 103
= 160 237
imp 238 80
all 239
imp 240 80
* 237 1
+ 242 17
= 243 118
imp 244 80
all 245
imp 246 80
imp 247 80
imp 241 248
imp 249 80
= 7 237
imp 251 80
all 252
imp 253 80
+ 242 5
= 255 118
imp 256 80
all 257
imp 258 80
imp 259 80
imp 254 260
imp 261 80
imp 262 95
imp 250 263
all 264
all 265
all 266
all 267
* 159 103
s 269
= 7 270
imp 271 80
all 272
imp 273 80
* 1 270
+ 275 5
= 118 276
imp 277 80
all 278
imp 279 80
imp 280 80
imp 274 281
imp 282 80
* 270 1
+ 284 5
= 285 118
imp 286 80
all 287
imp 288 80
imp 289 80
imp 274 290
imp 291 80
imp 283 292
all 293
all 294
all 295
all 296
* 237 118
s 298
= 160 299
imp 300 80
all 301
imp 302 80
* 1 299
+ 304 17
= 216 305
imp 306 80
all 307
imp 308 80
imp 309 80
imp 303 310
imp 311 80
= 7 299
imp 313 80
all 314
imp 315 80
+ 304 5
= 216 317
imp 318 80
all 319
imp 320 80
imp 321 80
imp 316 322
imp 323 80
imp 324 95
imp 312 325
all 326
all 327
all 328
all 329
all 330
s 51
+ 332 1
* 51 5
s 334
= 333 335
imp 336 80
all 337
imp 338 80
* 1 335
+ 340 51
= 17 341
imp 342 80
all 343
imp 344 80
imp 345 80
imp 339 346
imp 347 80
+ 237 1
= 349 335
imp 350 80
all 351
imp 352 80
+ 340 103
= 17 354
imp 355 80
all 356
imp 357 80
imp 358 80
imp 353 359
imp 360 80
= 7 0
imp 362 80
all 363
imp 364 80
* 217 5
s 366
= 349 367
imp 368 80
all 369
imp 370 80
* 1 367
+ 372 103
= 17 373
imp 374 80
all 375
imp 376 80
imp 377 80
imp 371 378
imp 379 80
v n6
= 7 381
imp 382 80
all 383
imp 384 80
v n14
* 217 386
s 387
= 160 388
imp 389 80
all 390
imp 391 80
v n15
* 1 388
+ 394 17
= 393 395
imp 396 80
all 397
imp 398 80
imp 399 80
imp 392 400
imp 401 80
v n10
s 403
* 404 386
s 405
= 7 406
imp 407 80
all 408
imp 409 80
* 1 406
+ 411 5
= 393 412
imp 413 80
all 414
imp 415 80
imp 416 80
imp 410 417
imp 418 80
+ 5 17
= 420 1
imp 421 80
= 42 5
imp 422 423
imp 424 80
imp 419 425
imp 426 80
imp 427 80
imp 402 428
imp 429 80
imp 430 80
all 431
imp 432 80
imp 433 80
all 434
imp 435 80
s 66
+ 437 1
s 237
* 439 118
s 440
= 438 441
imp 442 80
all 443
imp 444 80
* 1 441
+ 446 66
= 216 447
imp 448 80
all 449
imp 450 80
imp 451 80
imp 445 452
imp 453 80
imp 454 80
imp 436 455
imp 456 80
imp 457 80
imp 312 458
imp 459 80
imp 460 80
all 461
imp 462 80
imp 463 80
all 464
imp 465 80
imp 385 466
all 467
imp 468 80
imp 380 469
imp 470 80
imp 471 80
imp 348 472
imp 473 80
imp 474 80
all 475
imp 476 80
imp 477 80
all 478
imp 479 80
imp 480 455
imp 481 80
imp 482 80
imp 312 483
imp 484 80
imp 485 80
all 486
imp 487 80
imp 488 80
all 489
imp 490 80
imp 365 491
all 492
imp 493 80
imp 361 494
imp 495 80
imp 496 80
imp 348 497
imp 498 80
imp 499 80
all 500
imp 501 80
imp 502 80
all 503
imp 504 80
= 1 51
imp 505 506
all 507
all 508
all 509
s 214
* 511 5
s 512
= 349 513
imp 514 80
all 515
imp 516 80
* 1 513
+ 518 103
= 17 519
imp 520 80
all 521
imp 522 80
imp 523 80
imp 517 524
imp 525 80
= 7 217
imp 527 80
all 528
imp 529 80
* 217 393
s 531
= 160 532
imp 533 80
all 534
imp 535 80
v n16
* 1 532
+ 538 17
= 537 539
imp 540 80
all 541
imp 542 80
imp 543 80
imp 536 544
imp 545 80
* 404 393
s 547
= 7 548
imp 549 80
all 550
imp 551 80
* 1 548
+ 553 5
= 537 554
imp 555 80
all 556
imp 557 80
imp 558 80
imp 552 559
imp 560 80
imp 561 425
imp 562 80
imp 563 80
imp 546 564
imp 565 80
imp 566 80
all 567
imp 568 80
imp 569 80
all 570
imp 571 80
imp 572 455
imp 573 80
imp 574 80
imp 312 575
imp 576 80
imp 577 80
all 578
imp 579 80
imp 580 80
all 581
imp 582 80
imp 385 583
all 584
imp 585 80
imp 380 586
imp 587 80
imp 588 80
imp 348 589
imp 590 80
imp 591 80
all 592
imp 593 80
imp 594 80
all 595
imp 596 80
imp 597 455
imp 598 80
imp 599 80
imp 312 600
imp 601 80
imp 602 80
all 603
imp 604 80
imp 605 80
all 606
imp 607 80
imp 530 608
all 609
imp 610 80
imp 526 611
imp 612 80
imp 613 80
imp 348 614
imp 615 80
imp 616 80
all 617
imp 618 80
imp 619 80
all 620
imp 621 80
s 381
* 623 5
s 624
= 215 625
imp 626 80
all 627
imp 628 80
* 1 625
+ 630 118
= 17 631
imp 632 80
all 633
imp 634 80
imp 635 80
imp 629 636
imp 637 80
v n7
= 7 639
imp 640 80
all 641
imp 642 80
v n17
* 217 644
s 645
= 160 646
imp 647 80
all 648
imp 649 80
v n18
* 1 646
+ 652 17
= 651 653
imp 654 80
all 655
imp 656 80
imp 657 80
imp 650 658
imp 659 80
* 404 644
s 661
= 7 662
imp 663 80
all 664
imp 665 80
* 1 662
+ 667 5
= 651 668
imp 669 80
all 670
imp 671 80
imp 672 80
imp 666 673
imp 674 80
imp 675 425
imp 676 80
imp 677 80
imp 660 678
imp 679 80
imp 680 80
all 681
imp 682 80
imp 683 80
all 684
imp 685 80
imp 686 455
imp 687 80
imp 688 80
imp 312 689
imp 690 80
imp 691 80
all 692
imp 693 80
imp 694 80
all 695
imp 696 80
imp 385 697
all 698
imp 699 80
imp 380 700
imp 701 80
imp 702 80
imp 348 703
imp 704 80
imp 705 80
all 706
imp 707 80
imp 708 80
all 709
imp 710 80
imp 711 455
imp 712 80
imp 713 80
imp 312 714
imp 715 80
imp 716 80
all 717
imp 718 80
imp 719 80
all 720
imp 721 80
imp 643 722
all 723
imp 724 80
imp 638 725
imp 726 80
imp 727 80
imp 348 728
imp 729 80
imp 730 80
all 731
imp 732 80
imp 733 80
all 734
imp 735 80
= 349 625
imp 737 80
all 738
imp 739 80
+ 630 103
= 17 741
imp 742 80
all 743
imp 744 80
imp 745 80
imp 740 746
imp 747 80
v n12
* 217 749
s 750
= 160 751
imp 752 80
all 753
imp 754 80
v n13
* 1 751
+ 757 17
= 756 758
imp 759 80
all 760
imp 761 80
imp 762 80
imp 755 763
imp 764 80
v n11
s 766
* 767 749
s 768
= 7 769
imp 770 80
all 771
imp 772 80
* 1 769
+ 774 5
= 756 775
imp 776 80
all 777
imp 778 80
imp 779 80
imp 773 780
imp 781 80
imp 782 425
imp 783 80
imp 784 80
imp 765 785
imp 786 80
imp 787 80
all 788
imp 789 80
imp 790 80
all 791
imp 792 80
imp 793 455
imp 794 80
imp 795 80
imp 312 796
imp 797 80
imp 798 80
all 799
imp 800 80
imp 801 80
all 802
imp 803 80
imp 643 804
all 805
imp 806 80
imp 748 807
imp 808 80
imp 809 80
imp 348 810
imp 811 80
imp 812 80
all 813
imp 814 80
imp 815 80
all 816
imp 817 80
= 17 56
imp 819 80
imp 818 820
imp 821 80
imp 822 80
imp 736 823
imp 824 80
imp 825 80
all 826
imp 827 80
imp 828 80
all 829
imp 830 80
imp 622 831
all 832
all 833
all 834
all 835
= 56 0
imp 837 80
= 5 0
imp 839 80
imp 838 840
all 841
all 842
imp 164 99
all 844
all 845
imp 838 183
all 847
all 848
* 217 403
s 850
= 160 851
imp 852 80
all 853
imp 854 80
* 1 851
+ 856 17
= 766 857
imp 858 80
all 859
imp 860 80
imp 861 80
imp 855 862
imp 863 80
v n9
s 865
* 866 403
s 867
= 7 868
imp 869 80
all 870
imp 871 80
* 1 868
+ 873 5
= 766 874
imp 875 80
all 876
imp 877 80
imp 878 80
imp 872 879
imp 880 80
imp 881 425
imp 882 80
imp 883 80
imp 864 884
imp 885 80
imp 886 80
all 887
imp 888 80
imp 889 80
all 890
imp 891 80
imp 892 455
imp 893 80
imp 894 80
imp 312 895
imp 896 80
imp 897 80
all 898
imp 899 80
imp 900 80
all 901
imp 902 80
imp 365 903
all 904
imp 905 80
imp 361 906
imp 907 80
imp 908 80
imp 348 909
imp 910 80
imp 911 80
all 912
imp 913 80
imp 914 80
all 915
imp 916 80
imp 917 506
all 918
all 919
all 920
all 921
* 217 766
s 923
= 160 924
imp 925 80
all 926
imp 927 80
* 1 924
+ 929 17
= 749 930
imp 931 80
all 932
imp 933 80
imp 934 80
imp 928 935
imp 936 80
* 404 766
s 938
= 7 939
imp 940 80
all 941
imp 942 80
* 1 939
+ 944 5
= 749 945
imp 946 80
all 947
imp 948 80
imp 949 80
imp 943 950
imp 951 80
imp 952 425
imp 953 80
imp 954 80
imp 937 955
imp 956 80
imp 957 80
all 958
imp 959 80
imp 960 80
all 961
imp 962 80
imp 963 455
imp 964 80
imp 965 80
imp 312 966
imp 967 80
imp 968 80
all 969
imp 970 80
imp 971 80
all 972
imp 973 80
imp 530 974
all 975
imp 976 80
imp 526 977
imp 978 80
imp 979 80
imp 348 980
imp 981 80
imp 982 80
all 983
imp 984 80
imp 985 80
all 986
imp 987 80
* 217 756
s 989
= 160 990
imp 991 80
all 992
imp 993 80
* 1 990
+ 995 17
= 386 996
imp 997 80
all 998
imp 999 80
imp 1000 80
imp 994 1001
imp 1002 80
s 749
* 1004 756
s 1005
= 7 1006
imp 1007 80
all 1008
imp 1009 80
* 1 1006
+ 1011 5
= 386 1012
imp 1013 80
all 1014
imp 1015 80
imp 1016 80
imp 1010 1017
imp 1018 80
imp 1019 425
imp 1020 80
imp 1021 80
imp 1003 1022
imp 1023 80
imp 1024 80
all 1025
imp 1026 80
imp 1027 80
all 1028
imp 1029 80
imp 1030 455
imp 1031 80
imp 1032 80
imp 312 1033
imp 1034 80
imp 1035 80
all 1036
imp 1037 80
imp 1038 80
all 1039
imp 1040 80
imp 643 1041
all 1042
imp 1043 80
imp 638 1044
imp 1045 80
imp 1046 80
imp 348 1047
imp 1048 80
imp 1049 80
all 1050
imp 1051 80
imp 1052 80
all 1053
imp 1054 80
v n8
* 623 1056
s 1057
= 160 1058
imp 1059 80
all 1060
imp 1061 80
* 1 1058
+ 1063 17
= 865 1064
imp 1065 80
all 1066
imp 1067 80
imp 1068 80
imp 1062 1069
imp 1070 80
s 639
* 1072 1056
s 1073
= 7 1074
imp 1075 80
all 1076
imp 1077 80
* 1 1074
+ 1079 5
= 865 1080
imp 1081 80
all 1082
imp 1083 80
imp 1084 80
imp 1078 1085
imp 1086 80
imp 1087 425
imp 1088 80
imp 1089 80
imp 1071 1090
imp 1091 80
imp 1092 80
all 1093
imp 1094 80
imp 1095 80
all 1096
imp 1097 80
imp 1098 820
imp 1099 80
imp 1100 80
imp 1055 1101
imp 1102 80
imp 1103 80
all 1104
imp 1105 80
imp 1106 80
all 1107
imp 1108 80
imp 988 1109
all 1110
all 1111
all 1112
all 1113
all 1114
= 126 17
imp 1116 80
= 18 103
imp 1117 1118
= 25 103
imp 106 1120
imp 1121 95
imp 1119 1122
all 1123
all 1124
all 1125
all 1126
* 217 639
s 1128
= 160 1129
imp 1130 80
all 1131
imp 1132 80
* 1 1129
+ 1134 17
= 1056 1135
imp 1136 80
all 1137
imp 1138 80
imp 1139 80
imp 1133 1140
imp 1141 80
* 623 639
s 1143
= 7 1144
imp 1145 80
all 1146
imp 1147 80
* 1 1144
+ 1149 5
= 1056 1150
imp 1151 80
all 1152
imp 1153 80
imp 1154 80
imp 1148 1155
imp 1156 80
+ 5 103
= 1158 1
imp 1159 80
+ 1 103
= 1161 5
imp 1160 1162
imp 1163 80
imp 1157 1164
imp 1165 80
imp 1166 80
imp 1142 1167
imp 1168 80
imp 1169 80
all 1170
imp 1171 80
imp 1172 80
all 1173
imp 1174 80
imp 1157 425
imp 1176 80
imp 1177 80
imp 1142 1178
imp 1179 80
imp 1180 80
all 1181
imp 1182 80
imp 1183 80
all 1184
imp 1185 80
imp 1186 95
imp 1175 1187
all 1188
all 1189
all 1190
all 1191
all 1192
all 1193
= 215 367
imp 1195 80
all 1196
imp 1197 80
+ 372 118
= 17 1199
imp 1200 80
all 1201
imp 1202 80
imp 1203 80
imp 1198 1204
imp 1205 80
imp 385 804
all 1207
imp 1208 80
imp 1206 1209
imp 1210 80
imp 1211 80
imp 348 1212
imp 1213 80
imp 1214 80
all 1215
imp 1216 80
imp 1217 80
all 1218
imp 1219 80
imp 380 1209
imp 1221 80
imp 1222 80
imp 348 1223
imp 1224 80
imp 1225 80
all 1226
imp 1227 80
imp 1228 80
all 1229
imp 1230 80
imp 1231 95
imp 1220 1232
all 1233
all 1234
all 1235
all 1236
all 1237
all 1238
+ 51 1
= 1240 17
imp 1241 80
all 1242
imp 1243 80
= 1240 5
imp 1245 80
all 1246
imp 1247 80
= 1240 66
imp 1249 80
all 1250
imp 1251 80
imp 1248 1252
imp 1244 1253
all 1254
all 1255
imp 183 838
imp 840 1257
all 1258
all 1259
s 222
= 349 1261
imp 1262 80
all 1263
imp 1264 80
* 1 1261
+ 1266 103
= 17 1267
imp 1268 80
all 1269
imp 1270 80
imp 1271 80
imp 1265 1272
imp 1273 80
= 7 216
imp 1275 80
all 1276
imp 1277 80
imp 1278 608
all 1279
imp 1280 80
imp 1274 1281
imp 1282 80
imp 1283 80
imp 348 1284
imp 1285 80
imp 1286 80
all 1287
imp 1288 80
imp 1289 80
all 1290
imp 1291 80
= 7 103
imp 1293 80
all 1294
imp 1295 80
* 237 5
s 1297
= 1240 1298
imp 1299 80
all 1300
imp 1301 80
* 1 1298
+ 1303 0
= 17 1304
imp 1305 80
all 1306
imp 1307 80
imp 1308 80
imp 1302 1309
imp 1310 80
= 7 118
imp 1312 80
all 1313
imp 1314 80
s 1056
* 1316 766
s 1317
= 7 1318
imp 1319 80
all 1320
imp 1321 80
* 1 1318
+ 1323 5
= 749 1324
imp 1325 80
all 1326
imp 1327 80
imp 1328 80
imp 1322 1329
imp 1330 80
imp 1331 425
imp 1332 80
imp 1333 80
imp 937 1334
imp 1335 80
imp 1336 80
all 1337
imp 1338 80
imp 1339 80
all 1340
imp 1341 80
imp 1342 455
imp 1343 80
imp 1344 80
imp 312 1345
imp 1346 80
imp 1347 80
all 1348
imp 1349 80
imp 1350 80
all 1351
imp 1352 80
imp 1315 1353
all 1354
imp 1355 80
imp 1311 1356
imp 1357 80
imp 1358 80
imp 348 1359
imp 1360 80
imp 1361 80
all 1362
imp 1363 80
imp 1364 80
all 1365
imp 1366 80
imp 1367 80
imp 1296 1368
all 1369
imp 183 1370
imp 1370 183
imp 1372 80
imp 1371 1373
imp 1374 80
imp 1292 1375
all 1376
imp 254 1368
all 1378
imp 183 1379
imp 1379 183
imp 1381 80
imp 1380 1382
imp 1383 80
imp 622 1384
all 1385
imp 1377 1386
all 1387
* 1316 403
s 1389
= 7 1390
imp 1391 80
all 1392
imp 1393 80
* 1 1390
+ 1395 5
= 766 1396
imp 1397 80
all 1398
imp 1399 80
imp 1400 80
imp 1394 1401
imp 1402 80
imp 1403 425
imp 1404 80
imp 1405 80
imp 864 1406
imp 1407 80
imp 1408 80
all 1409
imp 1410 80
imp 1411 80
all 1412
imp 1413 80
imp 1414 455
imp 1415 80
imp 1416 80
imp 312 1417
imp 1418 80
imp 1419 80
all 1420
imp 1421 80
imp 1422 80
all 1423
imp 1424 80
imp 1315 1425
all 1426
imp 1427 80
imp 1311 1428
imp 1429 80
imp 1430 80
imp 348 1431
imp 1432 80
imp 1433 80
all 1434
imp 1435 80
imp 1436 80
all 1437
imp 1438 80
imp 1439 80
imp 365 1440
all 1441
imp 183 1442
imp 1442 183
imp 1444 80
imp 1443 1445
imp 1446 80
imp 505 1447
all 1448
ind 1377
hyp
spec 172 1 1451
= 160 0
imp 1453 80
all 1454
imp 1455 80
imp 88 177
imp 1456 1457
= 349 17
imp 1459 80
all 1460
imp 1461 80
= 349 5
imp 1463 80
all 1464
imp 1465 80
imp 99 1466
imp 1462 1467
all 1468
spec 116 184 1451
spec 1469 0 1470
spec 1458 1 1471
mp 365 1472 1451
spec 88 1 1451
mp 88 1473 1474
mp 171 1452 1475
intro 1476
dne 1477
intro 1478
gen 1479
intro 1480
mp 1443 1451 1481
= 1 5
imp 365 608
all 1484
imp 1485 80
imp 361 1486
imp 1487 80
imp 1488 80
imp 348 1489
imp 1490 80
imp 1491 80
all 1492
imp 1493 80
imp 1494 80
all 1495
imp 1496 80
imp 1497 506
= 644 395
imp 1499 80
all 1500
imp 1501 80
imp 1502 80
imp 392 1503
imp 1504 80
= 644 412
imp 1506 80
all 1507
imp 1508 80
imp 1509 80
imp 410 1510
imp 1511 80
imp 1512 425
imp 1513 80
imp 1514 80
imp 1505 1515
imp 1516 80
imp 1517 80
all 1518
imp 1519 80
imp 1520 80
all 1521
imp 1522 80
imp 1523 455
imp 1524 80
imp 1525 80
imp 312 1526
imp 1527 80
imp 1528 80
all 1529
imp 1530 80
imp 1531 80
all 1532
imp 1533 80
imp 385 1534
all 1535
imp 1536 80
imp 380 1537
imp 1538 80
imp 1539 80
imp 348 1540
imp 1541 80
imp 1542 80
all 1543
imp 1544 80
imp 1545 80
all 1546
imp 1547 80
imp 1548 455
imp 1549 80
imp 1550 80
imp 312 1551
imp 1552 80
imp 1553 80
all 1554
imp 1555 80
imp 1556 80
all 1557
imp 1558 80
imp 365 1559
all 1560
imp 1561 80
imp 361 1562
imp 1563 80
imp 1564 80
imp 348 1565
imp 1566 80
imp 1567 80
all 1568
imp 1569 80
imp 1570 80
all 1571
imp 1572 80
imp 1573 506
all 1574
spec 509 17 1451
spec 1575 5 1576
spec 1498 1 1577
mp 505 1578 1451
refl 1
law 1580
subst 1483 1 51 1579 1581
nz 0
law 1583
subst 183 51 1 1582 1584
intro 1585
mp 1444 1482 1586
intro 1587
intro 1588
gen 1589
mp 1449 1450 1590
s 217
* 1592 5
s 1593
= 349 1594
imp 1595 80
all 1596
imp 1597 80
* 1 1594
+ 1599 103
= 17 1600
imp 1601 80
all 1602
imp 1603 80
imp 1604 80
imp 1598 1605
imp 1606 80
= 7 623
imp 1608 80
all 1609
imp 1610 80
* 217 537
s 1612
= 160 1613
imp 1614 80
all 1615
imp 1616 80
* 1 1613
+ 1618 17
= 644 1619
imp 1620 80
all 1621
imp 1622 80
imp 1623 80
imp 1617 1624
imp 1625 80
* 404 537
s 1627
= 7 1628
imp 1629 80
all 1630
imp 1631 80
* 1 1628
+ 1633 5
= 644 1634
imp 1635 80
all 1636
imp 1637 80
imp 1638 80
imp 1632 1639
imp 1640 80
imp 1641 425
imp 1642 80
imp 1643 80
imp 1626 1644
imp 1645 80
imp 1646 80
all 1647
imp 1648 80
imp 1649 80
all 1650
imp 1651 80
imp 1652 455
imp 1653 80
imp 1654 80
imp 312 1655
imp 1656 80
imp 1657 80
all 1658
imp 1659 80
imp 1660 80
all 1661
imp 1662 80
imp 385 1663
all 1664
imp 1665 80
imp 380 1666
imp 1667 80
imp 1668 80
imp 348 1669
imp 1670 80
imp 1671 80
all 1672
imp 1673 80
imp 1674 80
all 1675
imp 1676 80
imp 1677 455
imp 1678 80
imp 1679 80
imp 312 1680
imp 1681 80
imp 1682 80
all 1683
imp 1684 80
imp 1685 80
all 1686
imp 1687 80
imp 1611 1688
all 1689
imp 1690 80
imp 1607 1691
imp 1692 80
imp 1693 80
imp 348 1694
imp 1695 80
imp 1696 80
all 1697
imp 1698 80
imp 1699 80
all 1700
imp 1701 80
* 1072 5
s 1703
= 215 1704
imp 1705 80
all 1706
imp 1707 80
* 1 1704
+ 1709 118
= 17 1710
imp 1711 80
all 1712
imp 1713 80
imp 1714 80
imp 1708 1715
imp 1716 80
= 7 1056
imp 1718 80
all 1719
imp 1720 80
* 217 651
s 1722
= 160 1723
imp 1724 80
all 1725
imp 1726 80
v n19
* 1 1723
+ 1729 17
= 1728 1730
imp 1731 80
all 1732
imp 1733 80
imp 1734 80
imp 1727 1735
imp 1736 80
* 404 651
s 1738
= 7 1739
imp 1740 80
all 1741
imp 1742 80
* 1 1739
+ 1744 5
= 1728 1745
imp 1746 80
all 1747
imp 1748 80
imp 1749 80
imp 1743 1750
imp 1751 80
imp 1752 425
imp 1753 80
imp 1754 80
imp 1737 1755
imp 1756 80
imp 1757 80
all 1758
imp 1759 80
imp 1760 80
all 1761
imp 1762 80
imp 1763 455
imp 1764 80
imp 1765 80
imp 312 1766
imp 1767 80
imp 1768 80
all 1769
imp 1770 80
imp 1771 80
all 1772
imp 1773 80
imp 385 1774
all 1775
imp 1776 80
imp 380 1777
imp 1778 80
imp 1779 80
imp 348 1780
imp 1781 80
imp 1782 80
all 1783
imp 1784 80
imp 1785 80
all 1786
imp 1787 80
imp 1788 455
imp 1789 80
imp 1790 80
imp 312 1791
imp 1792 80
imp 1793 80
all 1794
imp 1795 80
imp 1796 80
all 1797
imp 1798 80
imp 1721 1799
all 1800
imp 1801 80
imp 1717 1802
imp 1803 80
imp 1804 80
imp 348 1805
imp 1806 80
imp 1807 80
all 1808
imp 1809 80
imp 1810 80
all 1811
imp 1812 80
= 349 1704
imp 1814 80
all 1815
imp 1816 80
+ 1709 103
= 17 1818
imp 1819 80
all 1820
imp 1821 80
imp 1822 80
imp 1817 1823
imp 1824 80
imp 1721 1041
all 1826
imp 1827 80
imp 1825 1828
imp 1829 80
imp 1830 80
imp 348 1831
imp 1832 80
imp 1833 80
all 1834
imp 1835 80
imp 1836 80
all 1837
imp 1838 80
imp 1839 820
imp 1840 80
imp 1841 80
imp 1813 1842
imp 1843 80
imp 1844 80
all 1845
imp 1846 80
imp 1847 80
all 1848
imp 1849 80
imp 1702 1850
imp 530 722
all 1852
imp 1853 80
imp 526 1854
imp 1855 80
imp 1856 80
imp 348 1857
imp 1858 80
imp 1859 80
all 1860
imp 1861 80
imp 1862 80
all 1863
imp 1864 80
* 217 1728
s 1866
= 160 1867
imp 1868 80
all 1869
imp 1870 80
v n20
* 1 1867
+ 1873 17
= 1872 1874
imp 1875 80
all 1876
imp 1877 80
imp 1878 80
imp 1871 1879
imp 1880 80
* 404 1728
s 1882
= 7 1883
imp 1884 80
all 1885
imp 1886 80
* 1 1883
+ 1888 5
= 1872 1889
imp 1890 80
all 1891
imp 1892 80
imp 1893 80
imp 1887 1894
imp 1895 80
imp 1896 425
imp 1897 80
imp 1898 80
imp 1881 1899
imp 1900 80
imp 1901 80
all 1902
imp 1903 80
imp 1904 80
all 1905
imp 1906 80
imp 1907 455
imp 1908 80
imp 1909 80
imp 312 1910
imp 1911 80
imp 1912 80
all 1913
imp 1914 80
imp 1915 80
all 1916
imp 1917 80
imp 385 1918
all 1919
imp 1920 80
imp 380 1921
imp 1922 80
imp 1923 80
imp 348 1924
imp 1925 80
imp 1926 80
all 1927
imp 1928 80
imp 1929 80
all 1930
imp 1931 80
imp 1932 455
imp 1933 80
imp 1934 80
imp 312 1935
imp 1936 80
imp 1937 80
all 1938
imp 1939 80
imp 1940 80
all 1941
imp 1942 80
imp 643 1943
all 1944
imp 1945 80
imp 638 1946
imp 1947 80
imp 1948 80
imp 348 1949
imp 1950 80
imp 1951 80
all 1952
imp 1953 80
imp 1954 80
all 1955
imp 1956 80
* 767 386
s 1958
= 7 1959
imp 1960 80
all 1961
imp 1962 80
* 1 1959
+ 1964 5
= 393 1965
imp 1966 80
all 1967
imp 1968 80
imp 1969 80
imp 1963 1970
imp 1971 80
imp 1972 425
imp 1973 80
imp 1974 80
imp 402 1975
imp 1976 80
imp 1977 80
all 1978
imp 1979 80
imp 1980 80
all 1981
imp 1982 80
imp 1983 455
imp 1984 80
imp 1985 80
imp 312 1986
imp 1987 80
imp 1988 80
all 1989
imp 1990 80
imp 1991 80
all 1992
imp 1993 80
imp 643 1994
all 1995
imp 1996 80
imp 748 1997
imp 1998 80
imp 1999 80
imp 348 2000
imp 2001 80
imp 2002 80
all 2003
imp 2004 80
imp 2005 80
all 2006
imp 2007 80
imp 2008 820
imp 2009 80
imp 2010 80
imp 1957 2011
imp 2012 80
imp 2013 80
all 2014
imp 2015 80
imp 2016 80
all 2017
imp 2018 80
imp 1865 2019
all 2020
= 1728 539
imp 2022 80
all 2023
imp 2024 80
imp 2025 80
imp 536 2026
imp 2027 80
= 1728 554
imp 2029 80
all 2030
imp 2031 80
imp 2032 80
imp 552 2033
imp 2034 80
imp 2035 425
imp 2036 80
imp 2037 80
imp 2028 2038
imp 2039 80
imp 2040 80
all 2041
imp 2042 80
imp 2043 80
all 2044
imp 2045 80
imp 2046 455
imp 2047 80
imp 2048 80
imp 312 2049
imp 2050 80
imp 2051 80
all 2052
imp 2053 80
imp 2054 80
all 2055
imp 2056 80
imp 385 2057
all 2058
imp 2059 80
imp 380 2060
imp 2061 80
imp 2062 80
imp 348 2063
imp 2064 80
imp 2065 80
all 2066
imp 2067 80
imp 2068 80
all 2069
imp 2070 80
imp 2071 455
imp 2072 80
imp 2073 80
imp 312 2074
imp 2075 80
imp 2076 80
all 2077
imp 2078 80
imp 2079 80
all 2080
imp 2081 80
imp 530 2082
all 2083
imp 2084 80
imp 526 2085
imp 2086 80
imp 2087 80
imp 348 2088
imp 2089 80
imp 2090 80
all 2091
imp 2092 80
imp 2093 80
all 2094
imp 2095 80
v n21
= 2097 653
imp 2098 80
all 2099
imp 2100 80
imp 2101 80
imp 650 2102
imp 2103 80
= 2097 668
imp 2105 80
all 2106
imp 2107 80
imp 2108 80
imp 666 2109
imp 2110 80
imp 2111 425
imp 2112 80
imp 2113 80
imp 2104 2114
imp 2115 80
imp 2116 80
all 2117
imp 2118 80
imp 2119 80
all 2120
imp 2121 80
imp 2122 455
imp 2123 80
imp 2124 80
imp 312 2125
imp 2126 80
imp 2127 80
all 2128
imp 2129 80
imp 2130 80
all 2131
imp 2132 80
imp 385 2133
all 2134
imp 2135 80
imp 380 2136
imp 2137 80
imp 2138 80
imp 348 2139
imp 2140 80
imp 2141 80
all 2142
imp 2143 80
imp 2144 80
all 2145
imp 2146 80
imp 2147 455
imp 2148 80
imp 2149 80
imp 312 2150
imp 2151 80
imp 2152 80
all 2153
imp 2154 80
imp 2155 80
all 2156
imp 2157 80
imp 643 2158
all 2159
imp 2160 80
imp 638 2161
imp 2162 80
imp 2163 80
imp 348 2164
imp 2165 80
imp 2166 80
all 2167
imp 2168 80
imp 2169 80
all 2170
imp 2171 80
= 537 758
imp 2173 80
all 2174
imp 2175 80
imp 2176 80
imp 755 2177
imp 2178 80
= 537 775
imp 2180 80
all 2181
imp 2182 80
imp 2183 80
imp 773 2184
imp 2185 80
imp 2186 425
imp 2187 80
imp 2188 80
imp 2179 2189
imp 2190 80
imp 2191 80
all 2192
imp 2193 80
imp 2194 80
all 2195
imp 2196 80
imp 2197 455
imp 2198 80
imp 2199 80
imp 312 2200
imp 2201 80
imp 2202 80
all 2203
imp 2204 80
imp 2205 80
all 2206
imp 2207 80
imp 643 2208
all 2209
imp 2210 80
imp 748 2211
imp 2212 80
imp 2213 80
imp 348 2214
imp 2215 80
imp 2216 80
all 2217
imp 2218 80
imp 2219 80
all 2220
imp 2221 80
imp 2222 820
imp 2223 80
imp 2224 80
imp 2172 2225
imp 2226 80
imp 2227 80
all 2228
imp 2229 80
imp 2230 80
all 2231
imp 2232 80
imp 2096 2233
all 2234
all 2235
spec 835 103 1451
spec 2236 17 2237
spec 2021 5 2238
spec 1851 1 2239
mp 622 2240 1451
= 7 214
imp 2242 80
all 2243
imp 2244 80
* 1316 749
s 2246
= 7 2247
imp 2248 80
all 2249
imp 2250 80
* 1 2247
+ 2252 5
= 756 2253
imp 2254 80
all 2255
imp 2256 80
imp 2257 80
imp 2251 2258
imp 2259 80
imp 2260 425
imp 2261 80
imp 2262 80
imp 765 2263
imp 2264 80
imp 2265 80
all 2266
imp 2267 80
imp 2268 80
all 2269
imp 2270 80
imp 2271 455
imp 2272 80
imp 2273 80
imp 312 2274
imp 2275 80
imp 2276 80
all 2277
imp 2278 80
imp 2279 80
all 2280
imp 2281 80
imp 1315 2282
all 2283
imp 2284 80
imp 1311 2285
imp 2286 80
imp 2287 80
imp 348 2288
imp 2289 80
imp 2290 80
all 2291
imp 2292 80
imp 2293 80
all 2294
imp 2295 80
imp 2296 80
imp 2245 2297
all 2298
imp 840 2299
imp 2299 840
imp 2301 80
imp 2300 2302
imp 2303 80
= 17 0
imp 2305 80
* 1316 756
s 2307
= 7 2308
imp 2309 80
all 2310
imp 2311 80
* 1 2308
+ 2313 5
= 386 2314
imp 2315 80
all 2316
imp 2317 80
imp 2318 80
imp 2312 2319
imp 2320 80
imp 2321 425
imp 2322 80
imp 2323 80
imp 1003 2324
imp 2325 80
imp 2326 80
all 2327
imp 2328 80
imp 2329 80
all 2330
imp 2331 80
imp 2332 455
imp 2333 80
imp 2334 80
imp 312 2335
imp 2336 80
imp 2337 80
all 2338
imp 2339 80
imp 2340 80
all 2341
imp 2342 80
imp 1315 2343
all 2344
imp 2345 80
imp 1311 2346
imp 2347 80
imp 2348 80
imp 348 2349
imp 2350 80
imp 2351 80
all 2352
imp 2353 80
imp 2354 80
all 2355
imp 2356 80
imp 2357 80
imp 530 2358
all 2359
imp 2306 2360
imp 2360 2306
imp 2362 80
imp 2361 2363
imp 2364 80
= 1 118
imp 2366 80
* 1316 386
s 2368
= 7 2369
imp 2370 80
all 2371
imp 2372 80
* 1 2369
+ 2374 5
= 393 2375
imp 2376 80
all 2377
imp 2378 80
imp 2379 80
imp 2373 2380
imp 2381 80
imp 2382 425
imp 2383 80
imp 2384 80
imp 402 2385
imp 2386 80
imp 2387 80
all 2388
imp 2389 80
imp 2390 80
all 2391
imp 2392 80
imp 2393 455
imp 2394 80
imp 2395 80
imp 312 2396
imp 2397 80
imp 2398 80
all 2399
imp 2400 80
imp 2401 80
all 2402
imp 2403 80
imp 1315 2404
all 2405
imp 2406 80
imp 1311 2407
imp 2408 80
imp 2409 80
imp 348 2410
imp 2411 80
imp 2412 80
all 2413
imp 2414 80
imp 2415 80
all 2416
imp 2417 80
imp 2418 80
imp 385 2419
all 2420
imp 2306 2421
imp 2421 2306
imp 2423 80
imp 2422 2424
+ 217 1
= 2426 1704
imp 2427 80
all 2428
imp 2429 80
+ 1709 216
= 17 2431
imp 2432 80
all 2433
imp 2434 80
imp 2435 80
imp 2430 2436
imp 2437 80
imp 2438 1802
imp 2439 80
imp 2440 80
imp 348 2441
imp 2442 80
imp 2443 80
all 2444
imp 2445 80
imp 2446 80
all 2447
imp 2448 80
* 1316 5
s 2450
= 349 2451
imp 2452 80
all 2453
imp 2454 80
* 1 2451
+ 2456 103
= 17 2457
imp 2458 80
all 2459
imp 2460 80
imp 2461 80
imp 2455 2462
imp 2463 80
= 7 865
imp 2465 80
all 2466
imp 2467 80
imp 2468 1943
all 2469
imp 2470 80
imp 2464 2471
imp 2472 80
imp 2473 80
imp 348 2474
imp 2475 80
imp 2476 80
all 2477
imp 2478 80
imp 2479 80
all 2480
imp 2481 80
* 1316 393
s 2483
= 7 2484
imp 2485 80
all 2486
imp 2487 80
* 1 2484
+ 2489 5
= 537 2490
imp 2491 80
all 2492
imp 2493 80
imp 2494 80
imp 2488 2495
imp 2496 80
imp 2497 425
imp 2498 80
imp 2499 80
imp 546 2500
imp 2501 80
imp 2502 80
all 2503
imp 2504 80
imp 2505 80
all 2506
imp 2507 80
imp 2508 455
imp 2509 80
imp 2510 80
imp 312 2511
imp 2512 80
imp 2513 80
all 2514
imp 2515 80
imp 2516 80
all 2517
imp 2518 80
imp 1315 2519
all 2520
imp 2521 80
imp 1311 2522
imp 2523 80
imp 2524 80
imp 348 2525
imp 2526 80
imp 2527 80
all 2528
imp 2529 80
imp 2530 80
all 2531
imp 2532 80
imp 2533 80
imp 643 2534
all 2535
imp 183 2536
imp 2536 183
imp 2538 80
imp 2537 2539
imp 2540 80
imp 2482 2541
spec 2542 17 1451
mp 2449 2543 1451
mp 2422 1451 1451
intro 2545
intro 2546
mp 2425 2544 2547
intro 2548
dne 2549
= 66 0
imp 2551 80
* 103 1
= 2553 0
imp 2554 80
= 103 0
imp 2556 80
imp 2555 2557
spec 842 17 1451
spec 2558 5 2559
subst 183 103 66 1451 1451
mp 2552 2560 2561
mp 2306 2550 2562
spec 2420 1 2563
= 8 216
imp 2565 80
all 2566
imp 2567 80
spec 201 1 1451
spec 200 118 2569
spec 845 1 1451
spec 844 118 2571
mp 530 2572 1451
mp 2568 2570 2573
mp 2367 2574 1451
mp 1278 2564 2575
mp 2358 1451 2576
intro 2577
imp 2555 183
spec 848 17 1451
spec 2579 5 2580
mp 2552 2581 2561
= 1240 1704
imp 2583 80
all 2584
imp 2585 80
+ 1709 0
= 17 2587
imp 2588 80
all 2589
imp 2590 80
imp 2591 80
imp 2586 2592
imp 2593 80
imp 2594 1828
imp 2595 80
imp 2596 80
imp 348 2597
imp 2598 80
imp 2599 80
all 2600
imp 2601 80
imp 2602 80
all 2603
imp 2604 80
imp 1717 1828
imp 2606 80
imp 2607 80
imp 348 2608
imp 2609 80
imp 2610 80
all 2611
imp 2612 80
imp 2613 80
all 2614
imp 2615 80
= 2426 2451
imp 2617 80
all 2618
imp 2619 80
+ 2456 216
= 17 2621
imp 2622 80
all 2623
imp 2624 80
imp 2625 80
imp 2620 2626
imp 2627 80
s 756
* 2629 386
s 2630
= 7 2631
imp 2632 80
all 2633
imp 2634 80
* 1 2631
+ 2636 5
= 393 2637
imp 2638 80
all 2639
imp 2640 80
imp 2641 80
imp 2635 2642
imp 2643 80
imp 2644 425
imp 2645 80
imp 2646 80
imp 402 2647
imp 2648 80
imp 2649 80
all 2650
imp 2651 80
imp 2652 80
all 2653
imp 2654 80
imp 2655 455
imp 2656 80
imp 2657 80
imp 312 2658
imp 2659 80
imp 2660 80
all 2661
imp 2662 80
imp 2663 80
all 2664
imp 2665 80
imp 2468 2666
all 2667
imp 2668 80
imp 2628 2669
imp 2670 80
imp 2671 80
imp 348 2672
imp 2673 80
imp 2674 80
all 2675
imp 2676 80
imp 2677 80
all 2678
imp 2679 80
imp 2464 2669
imp 2681 80
imp 2682 80
imp 348 2683
imp 2684 80
imp 2685 80
all 2686
imp 2687 80
imp 2688 80
all 2689
imp 2690 80
= 17 1
imp 2691 2692
imp 2680 2693
* 866 5
s 2695
= 215 2696
imp 2697 80
all 2698
imp 2699 80
* 1 2696
+ 2701 118
= 17 2702
imp 2703 80
all 2704
imp 2705 80
imp 2706 80
imp 2700 2707
imp 2708 80
= 7 403
imp 2710 80
all 2711
imp 2712 80
s 386
* 2714 393
s 2715
= 7 2716
imp 2717 80
all 2718
imp 2719 80
* 1 2716
+ 2721 5
= 537 2722
imp 2723 80
all 2724
imp 2725 80
imp 2726 80
imp 2720 2727
imp 2728 80
imp 2729 425
imp 2730 80
imp 2731 80
imp 546 2732
imp 2733 80
imp 2734 80
all 2735
imp 2736 80
imp 2737 80
all 2738
imp 2739 80
imp 2740 455
imp 2741 80
imp 2742 80
imp 312 2743
imp 2744 80
imp 2745 80
all 2746
imp 2747 80
imp 2748 80
all 2749
imp 2750 80
imp 2713 2751
all 2752
imp 2753 80
imp 2709 2754
imp 2755 80
imp 2756 80
imp 348 2757
imp 2758 80
imp 2759 80
all 2760
imp 2761 80
imp 2762 80
all 2763
imp 2764 80
= 349 2696
imp 2766 80
all 2767
imp 2768 80
+ 2701 103
= 17 2770
imp 2771 80
all 2772
imp 2773 80
imp 2774 80
imp 2769 2775
imp 2776 80
imp 2777 2754
imp 2778 80
imp 2779 80
imp 348 2780
imp 2781 80
imp 2782 80
all 2783
imp 2784 80
imp 2785 80
all 2786
imp 2787 80
imp 2788 95
imp 2765 2789
all 2790
s 393
* 2792 537
s 2793
= 7 2794
imp 2795 80
all 2796
imp 2797 80
* 1 2794
+ 2799 5
= 644 2800
imp 2801 80
all 2802
imp 2803 80
imp 2804 80
imp 2798 2805
imp 2806 80
imp 2807 425
imp 2808 80
imp 2809 80
imp 1626 2810
imp 2811 80
imp 2812 80
all 2813
imp 2814 80
imp 2815 80
all 2816
imp 2817 80
imp 2818 455
imp 2819 80
imp 2820 80
imp 312 2821
imp 2822 80
imp 2823 80
all 2824
imp 2825 80
imp 2826 80
all 2827
imp 2828 80
imp 385 2829
all 2830
imp 2831 80
imp 1206 2832
imp 2833 80
imp 2834 80
imp 348 2835
imp 2836 80
imp 2837 80
all 2838
imp 2839 80
imp 2840 80
all 2841
imp 2842 80
imp 380 2832
imp 2844 80
imp 2845 80
imp 348 2846
imp 2847 80
imp 2848 80
all 2849
imp 2850 80
imp 2851 80
all 2852
imp 2853 80
imp 2854 95
imp 2843 2855
all 2856
all 2857
* 767 644
s 2859
= 7 2860
imp 2861 80
all 2862
imp 2863 80
* 1 2860
+ 2865 5
= 651 2866
imp 2867 80
all 2868
imp 2869 80
imp 2870 80
imp 2864 2871
imp 2872 80
imp 2873 425
imp 2874 80
imp 2875 80
imp 660 2876
imp 2877 80
imp 2878 80
all 2879
imp 2880 80
imp 2881 80
all 2882
imp 2883 80
imp 2884 455
imp 2885 80
imp 2886 80
imp 312 2887
imp 2888 80
imp 2889 80
all 2890
imp 2891 80
imp 2892 80
all 2893
imp 2894 80
imp 385 2895
all 2896
imp 2897 80
imp 1206 2898
imp 2899 80
imp 2900 80
imp 348 2901
imp 2902 80
imp 2903 80
all 2904
imp 2905 80
imp 2906 80
all 2907
imp 2908 80
imp 380 2898
imp 2910 80
imp 2911 80
imp 348 2912
imp 2913 80
imp 2914 80
all 2915
imp 2916 80
imp 2917 80
all 2918
imp 2919 80
imp 2920 95
imp 2909 2921
all 2922
all 2923
all 2924
= 1728 758
imp 2926 80
all 2927
imp 2928 80
imp 2929 80
imp 755 2930
imp 2931 80
= 1728 775
imp 2933 80
all 2934
imp 2935 80
imp 2936 80
imp 773 2937
imp 2938 80
imp 2939 425
imp 2940 80
imp 2941 80
imp 2932 2942
imp 2943 80
imp 2944 80
all 2945
imp 2946 80
imp 2947 80
all 2948
imp 2949 80
imp 2950 455
imp 2951 80
imp 2952 80
imp 312 2953
imp 2954 80
imp 2955 80
all 2956
imp 2957 80
imp 2958 80
all 2959
imp 2960 80
imp 385 2961
all 2962
imp 2963 80
imp 1206 2964
imp 2965 80
imp 2966 80
imp 348 2967
imp 2968 80
imp 2969 80
all 2970
imp 2971 80
imp 2972 80
all 2973
imp 2974 80
imp 380 2964
imp 2976 80
imp 2977 80
imp 348 2978
imp 2979 80
imp 2980 80
all 2981
imp 2982 80
imp 2983 80
all 2984
imp 2985 80
imp 2986 95
imp 2975 2987
all 2988
all 2989
all 2990
all 2991
spec 1238 381 1451
spec 2992 216 2993
spec 2925 118 2994
spec 2858 118 2995
spec 2791 5 2996
spec 2694 0 2997
mp 2616 2998 1451
mp 2605 2999 1451
intro 3000
subst 2418 1 118 1451 1451
mp 2605 3001 3002
mp 839 2582 3003
intro 3004
mp 2358 1451 3005
intro 3006
mp 2367 2578 3007
intro 3008
dne 3009
intro 3010
gen 3011
intro 3012
mp 2361 1451 3013
= 1 103
refl 17
law 3016
subst 3015 17 56 1451 3017
= 67 0
imp 3019 80
imp 183 3020
imp 2306 3021
spec 1259 5 1451
spec 3022 1 3023
imp 1278 2358
all 3025
imp 840 3026
imp 3026 840
imp 3028 80
imp 3027 3029
imp 1825 1802
imp 3031 80
imp 3032 80
imp 348 3033
imp 3034 80
imp 3035 80
all 3036
imp 3037 80
imp 3038 80
all 3039
imp 3040 80
imp 183 2421
imp 2421 183
imp 3043 80
imp 3042 3044
imp 3045 80
imp 3041 3046
spec 3047 5 1451
mp 736 3048 1451
mp 3028 1451 1451
intro 3050
intro 3051
mp 3030 3049 3052
intro 3053
dne 3054
imp 1611 2419
spec 3056 1 1451
+ 216 1
= 3058 217
imp 3059 80
all 3060
imp 3061 80
= 160 381
imp 3063 80
all 3064
imp 3065 80
+ 381 1
= 3067 5
imp 3068 80
all 3069
imp 3070 80
imp 3071 177
imp 3066 3072
spec 1469 118 1470
spec 3073 214 3074
mp 1278 3075 1451
spec 93 118 1451
mp 3062 3076 3077
mp 530 3057 3078
intro 3079
gen 3080
mp 3026 3055 3081
mp 840 3024 3082
= 1240 625
imp 3084 80
all 3085
imp 3086 80
+ 630 0
= 17 3088
imp 3089 80
all 3090
imp 3091 80
imp 3092 80
imp 3087 3093
imp 3094 80
imp 3095 807
imp 3096 80
imp 3097 80
imp 348 3098
imp 3099 80
imp 3100 80
all 3101
imp 3102 80
imp 3103 80
all 3104
imp 3105 80
= 215 214
imp 3107 80
all 3108
imp 3109 80
spec 2359 103 1451
spec 83 237 1451
mp 3110 3111 3112
subst 1839 1 0 1451 1451
mp 3106 3113 3114
intro 3115
mp 183 3083 3116
subst 183 56 17 3018 3117
intro 3118
mp 2362 3014 3119
intro 3120
intro 3121
mp 819 1451 1451
intro 3123
intro 3124
mp 821 1451 3125
intro 3126
dne 3127
mp 819 3122 3128
intro 3129
mp 818 1451 1451
intro 3131
intro 3132
mp 821 1451 3133
intro 3134
dne 3135
mp 818 3130 3136
intro 3137
mp 822 1451 1451
intro 3139
intro 3140
mp 824 1451 3141
intro 3142
dne 3143
mp 822 3138 3144
intro 3145
mp 736 1451 1451
intro 3147
intro 3148
mp 824 1451 3149
intro 3150
dne 3151
mp 736 3146 3152
intro 3153
mp 825 3154 1451
mp 2365 1451 3155
intro 3156
gen 3157
mp 827 1451 3158
intro 3159
dne 3160
mp 2304 1451 3161
intro 3162
gen 3163
mp 830 2241 3164
intro 3165
dne 3166
intro 3167
gen 3168
intro 3169
gen 3170
mp 1388 1591 3171
gen 3172
gen 3173
intro 3174
= 0 56
= 0 1
imp 3177 80
imp 1248 3178
spec 180 0 1451
spec 3179 56 3180
= 1240 103
imp 3182 80
all 3183
imp 3184 80
= 1240 139
imp 3186 80
all 3187
imp 3188 80
imp 1248 3189
imp 3185 3190
spec 1255 5 1451
spec 3191 1 3192
= 0 5
imp 3194 80
= 2 17
imp 3196 80
all 3197
imp 3198 80
imp 3178 1248
imp 88 3200
spec 201 0 1451
spec 3201 5 3202
spec 88 5 1451
mp 3199 3203 3204
refl 0
law 3206
subst 182 0 5 1451 3207
mp 839 1451 3208
intro 3209
mp 3195 3205 3210
mp 1244 3193 3211
spec 3201 1 3202
mp 88 3213 1474
subst 182 0 1 1451 3207
mp 182 1451 3215
intro 3216
mp 3178 3214 3217
mp 1248 3212 3218
mp 1252 3181 3219
= 1 66
refl 56
law 3222
subst 3221 56 0 1451 3223
mp 3176 3220 3224
intro 3225
intro 3226
intro 3227
gen 3228
gen 3229
mp 1260 3175 3230
intro 3231
* 51 51
+ 3233 1
= 3234 66
imp 3235 80
all 3236
imp 3237 80
= 1240 3233
imp 3239 80
all 3240
imp 3241 80
= 3234 5
imp 3243 80
all 3244
imp 3245 80
imp 3246 1248
imp 3242 3247
imp 99 1248
imp 1244 3249
all 3250
spec 116 51 1451
spec 3251 3233 3252
spec 3248 56 3253
= 51 3233
= 51 1
imp 3256 1248
spec 101 51 1451
spec 3257 3233 3258
= 1 3233
spec 53 51 1451
refl 3233
law 3262
subst 3260 3233 51 3261 3263
mp 3255 3259 3264
mp 3242 3254 3265
= 3234 139
imp 3267 80
all 3268
imp 3269 80
imp 1248 3270
imp 3185 3271
= 1240 118
imp 3273 80
all 3274
imp 3275 80
* 51 17
+ 3277 1
* 118 5
= 3278 3279
imp 3280 80
all 3281
imp 3282 80
imp 99 3283
imp 3276 3284
all 3285
= 3278 139
imp 3287 80
all 3288
imp 3289 80
imp 99 3290
imp 3185 3291
all 3292
all 3293
spec 148 51 1451
spec 3294 5 3295
spec 3286 51 3296
spec 3272 1 3297
mp 1244 3298 1451
mp 1248 3299 1451
mp 3238 3266 3300
intro 3301
intro 3302
gen 3303
gen 3304
mp 1256 3232 3305
intro 3306
= 215 1594
imp 3308 80
all 3309
imp 3310 80
+ 1599 118
= 17 3312
imp 3313 80
all 3314
imp 3315 80
imp 3316 80
imp 3311 3317
imp 3318 80
imp 1611 804
all 3320
imp 3321 80
imp 3319 3322
imp 3323 80
imp 3324 80
imp 348 3325
imp 3326 80
imp 3327 80
all 3328
imp 3329 80
imp 3330 80
all 3331
imp 3332 80
imp 1607 3322
imp 3334 80
imp 3335 80
imp 348 3336
imp 3337 80
imp 3338 80
all 3339
imp 3340 80
imp 3341 80
all 3342
imp 3343 80
imp 3344 95
imp 3333 3345
all 3346
all 3347
imp 1235 3348
all 3349
= 215 335
imp 3351 80
all 3352
imp 3353 80
+ 340 118
= 17 3355
imp 3356 80
all 3357
imp 3358 80
imp 3359 80
imp 3354 3360
imp 3361 80
imp 365 974
all 3363
imp 3364 80
imp 3362 3365
imp 3366 80
imp 3367 80
imp 348 3368
imp 3369 80
imp 3370 80
all 3371
imp 3372 80
imp 3373 80
all 3374
imp 3375 80
imp 361 3365
imp 3377 80
imp 3378 80
imp 348 3379
imp 3380 80
imp 3381 80
all 3382
imp 3383 80
imp 3384 80
all 3385
imp 3386 80
imp 3387 95
imp 3376 3388
all 3389
all 3390
ind 1235
imp 365 804
all 3393
imp 3394 80
imp 361 3395
imp 3396 80
imp 3397 80
imp 348 3398
imp 3399 80
imp 3400 80
all 3401
imp 3402 80
imp 3403 80
all 3404
imp 3405 80
imp 3406 506
* 866 756
s 3408
= 7 3409
imp 3410 80
all 3411
imp 3412 80
* 1 3409
+ 3414 5
= 386 3415
imp 3416 80
all 3417
imp 3418 80
imp 3419 80
imp 3413 3420
imp 3421 80
imp 3422 425
imp 3423 80
imp 3424 80
imp 1003 3425
imp 3426 80
imp 3427 80
all 3428
imp 3429 80
imp 3430 80
all 3431
imp 3432 80
imp 3433 455
imp 3434 80
imp 3435 80
imp 312 3436
imp 3437 80
imp 3438 80
all 3439
imp 3440 80
imp 3441 80
all 3442
imp 3443 80
imp 365 3444
all 3445
imp 3446 80
imp 361 3447
imp 3448 80
imp 3449 80
imp 348 3450
imp 3451 80
imp 3452 80
all 3453
imp 3454 80
imp 3455 80
all 3456
imp 3457 80
imp 3458 506
all 3459
= 393 857
imp 3461 80
all 3462
imp 3463 80
imp 3464 80
imp 855 3465
imp 3466 80
= 393 874
imp 3468 80
all 3469
imp 3470 80
imp 3471 80
imp 872 3472
imp 3473 80
imp 3474 425
imp 3475 80
imp 3476 80
imp 3467 3477
imp 3478 80
imp 3479 80
all 3480
imp 3481 80
imp 3482 80
all 3483
imp 3484 80
imp 3485 455
imp 3486 80
imp 3487 80
imp 312 3488
imp 3489 80
imp 3490 80
all 3491
imp 3492 80
imp 3493 80
all 3494
imp 3495 80
imp 365 3496
all 3497
imp 3498 80
imp 361 3499
imp 3500 80
imp 3501 80
imp 348 3502
imp 3503 80
imp 3504 80
all 3505
imp 3506 80
imp 3507 80
all 3508
imp 3509 80
imp 3510 506
all 3511
all 3512
spec 921 118 1451
spec 3513 103 3514
spec 3460 17 3515
spec 3407 1 3516
mp 3387 3517 1451
subst 1483 1 51 3518 1581
spec 3407 5 3516
mp 3376 3520 1451
subst 2692 51 1 3519 3521
intro 3522
intro 3523
gen 3524
gen 3525
mp 3391 3392 3526
imp 1721 2666
all 3528
imp 3529 80
imp 1717 3530
imp 3531 80
imp 3532 80
imp 348 3533
imp 3534 80
imp 3535 80
all 3536
imp 3537 80
imp 3538 80
all 3539
imp 3540 80
* 1072 865
s 3542
= 160 3543
imp 3544 80
all 3545
imp 3546 80
* 1 3543
+ 3548 17
= 403 3549
imp 3550 80
all 3551
imp 3552 80
imp 3553 80
imp 3547 3554
imp 3555 80
* 1316 865
s 3557
= 7 3558
imp 3559 80
all 3560
imp 3561 80
* 1 3558
+ 3563 5
= 403 3564
imp 3565 80
all 3566
imp 3567 80
imp 3568 80
imp 3562 3569
imp 3570 80
imp 3571 425
imp 3572 80
imp 3573 80
imp 3556 3574
imp 3575 80
imp 3576 80
all 3577
imp 3578 80
imp 3579 80
all 3580
imp 3581 80
= 103 56
imp 3583 80
imp 3582 3584
imp 3585 80
imp 3586 80
imp 3541 3587
imp 3588 80
imp 3589 80
all 3590
imp 3591 80
imp 3592 80
all 3593
s 623
* 3595 5
s 3596
= 349 3597
imp 3598 80
all 3599
imp 3600 80
* 1 3597
+ 3602 103
= 17 3603
imp 3604 80
all 3605
imp 3606 80
imp 3607 80
imp 3601 3608
imp 3609 80
= 7 1072
imp 3611 80
all 3612
imp 3613 80
imp 3614 1041
all 3615
imp 3616 80
imp 3610 3617
imp 3618 80
imp 3619 80
imp 348 3620
imp 3621 80
imp 3622 80
all 3623
imp 3624 80
imp 3625 80
all 3626
imp 3627 80
= 215 2451
imp 3629 80
all 3630
imp 3631 80
+ 2456 118
= 17 3633
imp 3634 80
all 3635
imp 3636 80
imp 3637 80
imp 3632 3638
imp 3639 80
imp 2468 2751
all 3641
imp 3642 80
imp 3640 3643
imp 3644 80
imp 3645 80
imp 348 3646
imp 3647 80
imp 3648 80
all 3649
imp 3650 80
imp 3651 80
all 3652
imp 3653 80
= 160 1390
imp 3655 80
all 3656
imp 3657 80
+ 1395 17
= 766 3659
imp 3660 80
all 3661
imp 3662 80
imp 3663 80
imp 3658 3664
imp 3665 80
imp 3666 884
imp 3667 80
imp 3668 80
all 3669
imp 3670 80
imp 3671 80
all 3672
imp 3673 80
imp 3674 820
imp 3675 80
imp 3676 80
imp 3654 3677
imp 3678 80
imp 3679 80
all 3680
imp 3681 80
imp 3682 80
all 3683
imp 3684 80
imp 3628 3685
imp 530 2666
all 3687
imp 3688 80
imp 526 3689
imp 3690 80
imp 3691 80
imp 348 3692
imp 3693 80
imp 3694 80
all 3695
imp 3696 80
imp 3697 80
all 3698
imp 3699 80
imp 643 2829
all 3701
imp 3702 80
imp 638 3703
imp 3704 80
imp 3705 80
imp 348 3706
imp 3707 80
imp 3708 80
all 3709
imp 3710 80
imp 3711 80
all 3712
imp 3713 80
* 623 766
s 3715
= 160 3716
imp 3717 80
all 3718
imp 3719 80
* 1 3716
+ 3721 17
= 749 3722
imp 3723 80
all 3724
imp 3725 80
imp 3726 80
imp 3720 3727
imp 3728 80
imp 3729 955
imp 3730 80
imp 3731 80
all 3732
imp 3733 80
imp 3734 80
all 3735
imp 3736 80
imp 3737 820
imp 3738 80
imp 3739 80
imp 3714 3740
imp 3741 80
imp 3742 80
all 3743
imp 3744 80
imp 3745 80
all 3746
imp 3747 80
imp 3700 3748
all 3749
imp 530 583
all 3751
imp 3752 80
imp 526 3753
imp 3754 80
imp 3755 80
imp 348 3756
imp 3757 80
imp 3758 80
all 3759
imp 3760 80
imp 3761 80
all 3762
imp 3763 80
* 1004 644
s 3765
= 7 3766
imp 3767 80
all 3768
imp 3769 80
* 1 3766
+ 3771 5
= 651 3772
imp 3773 80
all 3774
imp 3775 80
imp 3776 80
imp 3770 3777
imp 3778 80
imp 3779 425
imp 3780 80
imp 3781 80
imp 660 3782
imp 3783 80
imp 3784 80
all 3785
imp 3786 80
imp 3787 80
all 3788
imp 3789 80
imp 3790 455
imp 3791 80
imp 3792 80
imp 312 3793
imp 3794 80
imp 3795 80
all 3796
imp 3797 80
imp 3798 80
all 3799
imp 3800 80
imp 643 3801
all 3802
imp 3803 80
imp 638 3804
imp 3805 80
imp 3806 80
imp 348 3807
imp 3808 80
imp 3809 80
all 3810
imp 3811 80
imp 3812 80
all 3813
imp 3814 80
* 623 749
s 3816
= 160 3817
imp 3818 80
all 3819
imp 3820 80
* 1 3817
+ 3822 17
= 756 3823
imp 3824 80
all 3825
imp 3826 80
imp 3827 80
imp 3821 3828
imp 3829 80
* 1072 749
s 3831
= 7 3832
imp 3833 80
all 3834
imp 3835 80
* 1 3832
+ 3837 5
= 756 3838
imp 3839 80
all 3840
imp 3841 80
imp 3842 80
imp 3836 3843
imp 3844 80
imp 3845 425
imp 3846 80
imp 3847 80
imp 3830 3848
imp 3849 80
imp 3850 80
all 3851
imp 3852 80
imp 3853 80
all 3854
imp 3855 80
imp 3856 820
imp 3857 80
imp 3858 80
imp 3815 3859
imp 3860 80
imp 3861 80
all 3862
imp 3863 80
imp 3864 80
all 3865
imp 3866 80
imp 3764 3867
all 3868
all 3869
= 644 930
imp 3871 80
all 3872
imp 3873 80
imp 3874 80
imp 928 3875
imp 3876 80
= 644 945
imp 3878 80
all 3879
imp 3880 80
imp 3881 80
imp 943 3882
imp 3883 80
imp 3884 425
imp 3885 80
imp 3886 80
imp 3877 3887
imp 3888 80
imp 3889 80
all 3890
imp 3891 80
imp 3892 80
all 3893
imp 3894 80
imp 3895 455
imp 3896 80
imp 3897 80
imp 312 3898
imp 3899 80
imp 3900 80
all 3901
imp 3902 80
imp 3903 80
all 3904
imp 3905 80
imp 530 3906
all 3907
imp 3908 80
imp 526 3909
imp 3910 80
imp 3911 80
imp 348 3912
imp 3913 80
imp 3914 80
all 3915
imp 3916 80
imp 3917 80
all 3918
imp 3919 80
= 1728 996
imp 3921 80
all 3922
imp 3923 80
imp 3924 80
imp 994 3925
imp 3926 80
= 1728 1012
imp 3928 80
all 3929
imp 3930 80
imp 3931 80
imp 1010 3932
imp 3933 80
imp 3934 425
imp 3935 80
imp 3936 80
imp 3927 3937
imp 3938 80
imp 3939 80
all 3940
imp 3941 80
imp 3942 80
all 3943
imp 3944 80
imp 3945 455
imp 3946 80
imp 3947 80
imp 312 3948
imp 3949 80
imp 3950 80
all 3951
imp 3952 80
imp 3953 80
all 3954
imp 3955 80
imp 643 3956
all 3957
imp 3958 80
imp 638 3959
imp 3960 80
imp 3961 80
imp 348 3962
imp 3963 80
imp 3964 80
all 3965
imp 3966 80
imp 3967 80
all 3968
imp 3969 80
= 386 1064
imp 3971 80
all 3972
imp 3973 80
imp 3974 80
imp 1062 3975
imp 3976 80
= 386 1080
imp 3978 80
all 3979
imp 3980 80
imp 3981 80
imp 1078 3982
imp 3983 80
imp 3984 425
imp 3985 80
imp 3986 80
imp 3977 3987
imp 3988 80
imp 3989 80
all 3990
imp 3991 80
imp 3992 80
all 3993
imp 3994 80
imp 3995 820
imp 3996 80
imp 3997 80
imp 3970 3998
imp 3999 80
imp 4000 80
all 4001
imp 4002 80
imp 4003 80
all 4004
imp 4005 80
imp 3920 4006
all 4007
all 4008
all 4009
spec 1114 216 1451
spec 4010 118 4011
spec 3870 103 4012
spec 3750 17 4013
spec 3686 5 4014
mp 3333 4015 1451
= 103 17
imp 2713 2829
all 4018
imp 4019 80
imp 2709 4020
imp 4021 80
imp 4022 80
imp 348 4023
imp 4024 80
imp 4025 80
all 4026
imp 4027 80
imp 4028 80
all 4029
imp 4030 80
* 866 766
s 4032
= 160 4033
imp 4034 80
all 4035
imp 4036 80
* 1 4033
+ 4038 17
= 749 4039
imp 4040 80
all 4041
imp 4042 80
imp 4043 80
imp 4037 4044
imp 4045 80
imp 4046 955
imp 4047 80
imp 4048 80
all 4049
imp 4050 80
imp 4051 80
all 4052
imp 4053 80
= 118 56
imp 4055 80
imp 4054 4056
imp 4057 80
imp 4058 80
imp 4031 4059
imp 4060 80
imp 4061 80
all 4062
imp 4063 80
imp 4064 80
all 4065
s 1072
* 4067 5
s 4068
= 2426 4069
imp 4070 80
all 4071
imp 4072 80
* 1 4069
+ 4074 216
= 17 4075
imp 4076 80
all 4077
imp 4078 80
imp 4079 80
imp 4073 4080
imp 4081 80
= 7 1316
imp 4083 80
all 4084
imp 4085 80
imp 4086 2666
all 4087
imp 4088 80
imp 4082 4089
imp 4090 80
imp 4091 80
imp 348 4092
imp 4093 80
imp 4094 80
all 4095
imp 4096 80
imp 4097 80
all 4098
imp 4099 80
s 1316
* 4101 5
s 4102
= 349 4103
imp 4104 80
all 4105
imp 4106 80
* 1 4103
+ 4108 103
= 17 4109
imp 4110 80
all 4111
imp 4112 80
imp 4113 80
imp 4107 4114
imp 4115 80
= 7 866
imp 4117 80
all 4118
imp 4119 80
imp 4120 2751
all 4121
imp 4122 80
imp 4116 4123
imp 4124 80
imp 4125 80
imp 348 4126
imp 4127 80
imp 4128 80
all 4129
imp 4130 80
imp 4131 80
all 4132
imp 4133 80
* 404 5
s 4135
= 215 4136
imp 4137 80
all 4138
imp 4139 80
* 1 4136
+ 4141 118
= 17 4142
imp 4143 80
all 4144
imp 4145 80
imp 4146 80
imp 4140 4147
imp 4148 80
= 7 766
imp 4150 80
all 4151
imp 4152 80
s 537
* 4154 644
s 4155
= 7 4156
imp 4157 80
all 4158
imp 4159 80
* 1 4156
+ 4161 5
= 651 4162
imp 4163 80
all 4164
imp 4165 80
imp 4166 80
imp 4160 4167
imp 4168 80
imp 4169 425
imp 4170 80
imp 4171 80
imp 660 4172
imp 4173 80
imp 4174 80
all 4175
imp 4176 80
imp 4177 80
all 4178
imp 4179 80
imp 4180 455
imp 4181 80
imp 4182 80
imp 312 4183
imp 4184 80
imp 4185 80
all 4186
imp 4187 80
imp 4188 80
all 4189
imp 4190 80
imp 4153 4191
all 4192
imp 4193 80
imp 4149 4194
imp 4195 80
imp 4196 80
imp 348 4197
imp 4198 80
imp 4199 80
all 4200
imp 4201 80
imp 4202 80
all 4203
imp 4204 80
* 404 749
s 4206
= 160 4207
imp 4208 80
all 4209
imp 4210 80
* 1 4207
+ 4212 17
= 756 4213
imp 4214 80
all 4215
imp 4216 80
imp 4217 80
imp 4211 4218
imp 4219 80
imp 4220 785
imp 4221 80
imp 4222 80
all 4223
imp 4224 80
imp 4225 80
all 4226
imp 4227 80
imp 4228 820
imp 4229 80
imp 4230 80
imp 4205 4231
imp 4232 80
imp 4233 80
all 4234
imp 4235 80
imp 4236 80
all 4237
imp 4238 80
imp 4134 4239
imp 530 2829
all 4241
imp 4242 80
imp 526 4243
imp 4244 80
imp 4245 80
imp 348 4246
imp 4247 80
imp 4248 80
all 4249
imp 4250 80
imp 4251 80
all 4252
imp 4253 80
s 644
* 4255 651
s 4256
= 7 4257
imp 4258 80
all 4259
imp 4260 80
* 1 4257
+ 4262 5
= 1728 4263
imp 4264 80
all 4265
imp 4266 80
imp 4267 80
imp 4261 4268
imp 4269 80
imp 4270 425
imp 4271 80
imp 4272 80
imp 1737 4273
imp 4274 80
imp 4275 80
all 4276
imp 4277 80
imp 4278 80
all 4279
imp 4280 80
imp 4281 455
imp 4282 80
imp 4283 80
imp 312 4284
imp 4285 80
imp 4286 80
all 4287
imp 4288 80
imp 4289 80
all 4290
imp 4291 80
imp 643 4292
all 4293
imp 4294 80
imp 638 4295
imp 4296 80
imp 4297 80
imp 348 4298
imp 4299 80
imp 4300 80
all 4301
imp 4302 80
imp 4303 80
all 4304
imp 4305 80
* 623 756
s 4307
= 160 4308
imp 4309 80
all 4310
imp 4311 80
* 1 4308
+ 4313 17
= 386 4314
imp 4315 80
all 4316
imp 4317 80
imp 4318 80
imp 4312 4319
imp 4320 80
imp 4321 1022
imp 4322 80
imp 4323 80
all 4324
imp 4325 80
imp 4326 80
all 4327
imp 4328 80
imp 4329 820
imp 4330 80
imp 4331 80
imp 4306 4332
imp 4333 80
imp 4334 80
all 4335
imp 4336 80
imp 4337 80
all 4338
imp 4339 80
imp 4254 4340
all 4341
imp 530 697
all 4343
imp 4344 80
imp 526 4345
imp 4346 80
imp 4347 80
imp 348 4348
imp 4349 80
imp 4350 80
all 4351
imp 4352 80
imp 4353 80
all 4354
imp 4355 80
* 1004 1728
s 4357
= 7 4358
imp 4359 80
all 4360
imp 4361 80
* 1 4358
+ 4363 5
= 1872 4364
imp 4365 80
all 4366
imp 4367 80
imp 4368 80
imp 4362 4369
imp 4370 80
imp 4371 425
imp 4372 80
imp 4373 80
imp 1881 4374
imp 4375 80
imp 4376 80
all 4377
imp 4378 80
imp 4379 80
all 4380
imp 4381 80
imp 4382 455
imp 4383 80
imp 4384 80
imp 312 4385
imp 4386 80
imp 4387 80
all 4388
imp 4389 80
imp 4390 80
all 4391
imp 4392 80
imp 643 4393
all 4394
imp 4395 80
imp 638 4396
imp 4397 80
imp 4398 80
imp 348 4399
imp 4400 80
imp 4401 80
all 4402
imp 4403 80
imp 4404 80
all 4405
imp 4406 80
* 623 386
s 4408
= 160 4409
imp 4410 80
all 4411
imp 4412 80
* 1 4409
+ 4414 17
= 393 4415
imp 4416 80
all 4417
imp 4418 80
imp 4419 80
imp 4413 4420
imp 4421 80
* 1072 386
s 4423
= 7 4424
imp 4425 80
all 4426
imp 4427 80
* 1 4424
+ 4429 5
= 393 4430
imp 4431 80
all 4432
imp 4433 80
imp 4434 80
imp 4428 4435
imp 4436 80
imp 4437 425
imp 4438 80
imp 4439 80
imp 4422 4440
imp 4441 80
imp 4442 80
all 4443
imp 4444 80
imp 4445 80
all 4446
imp 4447 80
imp 4448 820
imp 4449 80
imp 4450 80
imp 4407 4451
imp 4452 80
imp 4453 80
all 4454
imp 4455 80
imp 4456 80
all 4457
imp 4458 80
imp 4356 4459
all 4460
all 4461
= 1728 930
imp 4463 80
all 4464
imp 4465 80
imp 4466 80
imp 928 4467
imp 4468 80
= 1728 945
imp 4470 80
all 4471
imp 4472 80
imp 4473 80
imp 943 4474
imp 4475 80
imp 4476 425
imp 4477 80
imp 4478 80
imp 4469 4479
imp 4480 80
imp 4481 80
all 4482
imp 4483 80
imp 4484 80
all 4485
imp 4486 80
imp 4487 455
imp 4488 80
imp 4489 80
imp 312 4490
imp 4491 80
imp 4492 80
all 4493
imp 4494 80
imp 4495 80
all 4496
imp 4497 80
imp 530 4498
all 4499
imp 4500 80
imp 526 4501
imp 4502 80
imp 4503 80
imp 348 4504
imp 4505 80
imp 4506 80
all 4507
imp 4508 80
imp 4509 80
all 4510
imp 4511 80
= 2097 996
imp 4513 80
all 4514
imp 4515 80
imp 4516 80
imp 994 4517
imp 4518 80
= 2097 1012
imp 4520 80
all 4521
imp 4522 80
imp 4523 80
imp 1010 4524
imp 4525 80
imp 4526 425
imp 4527 80
imp 4528 80
imp 4519 4529
imp 4530 80
imp 4531 80
all 4532
imp 4533 80
imp 4534 80
all 4535
imp 4536 80
imp 4537 455
imp 4538 80
imp 4539 80
imp 312 4540
imp 4541 80
imp 4542 80
all 4543
imp 4544 80
imp 4545 80
all 4546
imp 4547 80
imp 643 4548
all 4549
imp 4550 80
imp 638 4551
imp 4552 80
imp 4553 80
imp 348 4554
imp 4555 80
imp 4556 80
all 4557
imp 4558 80
imp 4559 80
all 4560
imp 4561 80
= 537 1064
imp 4563 80
all 4564
imp 4565 80
imp 4566 80
imp 1062 4567
imp 4568 80
= 537 1080
imp 4570 80
all 4571
imp 4572 80
imp 4573 80
imp 1078 4574
imp 4575 80
imp 4576 425
imp 4577 80
imp 4578 80
imp 4569 4579
imp 4580 80
imp 4581 80
all 4582
imp 4583 80
imp 4584 80
all 4585
imp 4586 80
imp 4587 820
imp 4588 80
imp 4589 80
imp 4562 4590
imp 4591 80
imp 4592 80
all 4593
imp 4594 80
imp 4595 80
all 4596
imp 4597 80
imp 4512 4598
all 4599
all 4600
all 4601
spec 1114 639 1451
spec 4602 381 4603
spec 4462 216 4604
spec 4342 118 4605
spec 4240 17 4606
mp 4100 4607 1451
= 118 103
= 216 118
= 381 1
* 103 17
* 118 103
= 4613 1
= 1 216
refl 118
law 4616
subst 4615 118 56 1451 4617
* 1 103
= 4619 66
+ 623 1
= 4621 2696
imp 4622 80
all 4623
imp 4624 80
+ 2701 381
= 17 4626
imp 4627 80
all 4628
imp 4629 80
imp 4630 80
imp 4625 4631
imp 4632 80
imp 4633 4020
imp 4634 80
imp 4635 80
imp 348 4636
imp 4637 80
imp 4638 80
all 4639
imp 4640 80
imp 4641 80
all 4642
imp 4643 80
+ 1072 1
= 4645 4136
imp 4646 80
all 4647
imp 4648 80
+ 4141 639
= 17 4650
imp 4651 80
all 4652
imp 4653 80
imp 4654 80
imp 4649 4655
imp 4656 80
imp 4657 4194
imp 4658 80
imp 4659 80
imp 348 4660
imp 4661 80
imp 4662 80
all 4663
imp 4664 80
imp 4665 80
all 4666
imp 4667 80
= 349 4136
imp 4669 80
all 4670
imp 4671 80
+ 4141 103
= 17 4673
imp 4674 80
all 4675
imp 4676 80
imp 4677 80
imp 4672 4678
imp 4679 80
imp 4680 4194
imp 4681 80
imp 4682 80
imp 348 4683
imp 4684 80
imp 4685 80
all 4686
imp 4687 80
imp 4688 80
all 4689
imp 4690 80
= 118 1
imp 4691 4692
imp 4668 4693
* 767 5
s 4695
= 215 4696
imp 4697 80
all 4698
imp 4699 80
* 1 4696
+ 4701 118
= 17 4702
imp 4703 80
all 4704
imp 4705 80
imp 4706 80
imp 4700 4707
imp 4708 80
= 7 749
imp 4710 80
all 4711
imp 4712 80
imp 4713 4292
all 4714
imp 4715 80
imp 4709 4716
imp 4717 80
imp 4718 80
imp 348 4719
imp 4720 80
imp 4721 80
all 4722
imp 4723 80
imp 4724 80
all 4725
imp 4726 80
= 349 4696
imp 4728 80
all 4729
imp 4730 80
+ 4701 103
= 17 4732
imp 4733 80
all 4734
imp 4735 80
imp 4736 80
imp 4731 4737
imp 4738 80
imp 4739 4716
imp 4740 80
imp 4741 80
imp 348 4742
imp 4743 80
imp 4744 80
all 4745
imp 4746 80
imp 4747 80
all 4748
imp 4749 80
imp 4750 95
imp 4727 4751
all 4752
spec 4753 103 1451
spec 4694 5 4754
mp 4644 4755 1451
mp 4031 4756 1451
refl 103
law 4758
subst 2366 103 5 4757 4759
= 67 66
+ 5 118
= 4762 1
imp 4763 80
+ 1 118
= 4765 5
imp 4764 4766
imp 4767 80
imp 952 4768
imp 4769 80
imp 4770 80
imp 4046 4771
imp 4772 80
imp 4773 80
all 4774
imp 4775 80
imp 4776 80
all 4777
imp 4778 80
+ 5 216
= 4780 1
imp 4781 80
+ 1 216
= 4783 5
imp 4782 4784
imp 4785 80
imp 782 4786
imp 4787 80
imp 4788 80
imp 4220 4789
imp 4790 80
imp 4791 80
all 4792
imp 4793 80
imp 4794 80
all 4795
imp 4796 80
= 103 1
imp 4228 4798
imp 4797 4799
* 767 756
s 4801
= 160 4802
imp 4803 80
all 4804
imp 4805 80
* 1 4802
+ 4807 17
= 386 4808
imp 4809 80
all 4810
imp 4811 80
imp 4812 80
imp 4806 4813
imp 4814 80
imp 1019 1164
imp 4816 80
imp 4817 80
imp 4815 4818
imp 4819 80
imp 4820 80
all 4821
imp 4822 80
imp 4823 80
all 4824
imp 4825 80
imp 4815 1022
imp 4827 80
imp 4828 80
all 4829
imp 4830 80
imp 4831 80
all 4832
imp 4833 80
imp 4834 95
imp 4826 4835
all 4836
imp 2644 1164
imp 4838 80
imp 4839 80
imp 402 4840
imp 4841 80
imp 4842 80
all 4843
imp 4844 80
imp 4845 80
all 4846
imp 4847 80
imp 2655 95
imp 4848 4849
all 4850
all 4851
* 623 393
s 4853
= 7 4854
imp 4855 80
all 4856
imp 4857 80
* 1 4854
+ 4859 5
= 537 4860
imp 4861 80
all 4862
imp 4863 80
imp 4864 80
imp 4858 4865
imp 4866 80
imp 4867 1164
imp 4868 80
imp 4869 80
imp 546 4870
imp 4871 80
imp 4872 80
all 4873
imp 4874 80
imp 4875 80
all 4876
imp 4877 80
imp 4867 425
imp 4879 80
imp 4880 80
imp 546 4881
imp 4882 80
imp 4883 80
all 4884
imp 4885 80
imp 4886 80
all 4887
imp 4888 80
imp 4889 95
imp 4878 4890
all 4891
all 4892
all 4893
= 644 1135
imp 4895 80
all 4896
imp 4897 80
imp 4898 80
imp 1133 4899
imp 4900 80
= 644 1150
imp 4902 80
all 4903
imp 4904 80
imp 4905 80
imp 1148 4906
imp 4907 80
imp 4908 1164
imp 4909 80
imp 4910 80
imp 4901 4911
imp 4912 80
imp 4913 80
all 4914
imp 4915 80
imp 4916 80
all 4917
imp 4918 80
imp 4908 425
imp 4920 80
imp 4921 80
imp 4901 4922
imp 4923 80
imp 4924 80
all 4925
imp 4926 80
imp 4927 80
all 4928
imp 4929 80
imp 4930 95
imp 4919 4931
all 4932
all 4933
all 4934
all 4935
spec 1193 865 1451
spec 4936 1056 4937
spec 4894 639 4938
spec 4852 381 4939
spec 4837 17 4940
spec 4800 1 4941
mp 4779 4942 1451
mp 4054 4943 1451
subst 3015 17 1 4944 3017
subst 4761 1 17 4945 3223
subst 4620 5 103 4760 4946
subst 4614 56 118 4618 4947
subst 4611 4612 118 4948 1451
intro 4949
mp 4055 1451 1451
intro 4951
intro 4952
mp 4057 1451 4953
intro 4954
dne 4955
mp 4055 4950 4956
intro 4957
mp 4054 1451 1451
intro 4959
intro 4960
mp 4057 1451 4961
intro 4962
dne 4963
mp 4054 4958 4964
intro 4965
mp 4058 1451 1451
intro 4967
intro 4968
mp 4060 1451 4969
intro 4970
dne 4971
mp 4058 4966 4972
intro 4973
mp 4031 1451 1451
intro 4975
intro 4976
mp 4060 1451 4977
intro 4978
dne 4979
mp 4031 4974 4980
intro 4981
mp 4061 4982 1451
mp 4610 1451 4983
intro 4984
gen 4985
mp 4063 1451 4986
intro 4987
dne 4988
mp 4609 1451 4989
intro 4990
gen 4991
mp 4066 4608 4992
intro 4993
dne 4994
intro 4995
mp 3583 1451 1451
intro 4997
intro 4998
mp 3585 1451 4999
intro 5000
dne 5001
mp 3583 4996 5002
intro 5003
mp 3582 1451 1451
intro 5005
intro 5006
mp 3585 1451 5007
intro 5008
dne 5009
mp 3582 5004 5010
intro 5011
mp 3586 1451 1451
intro 5013
intro 5014
mp 3588 1451 5015
intro 5016
dne 5017
mp 3586 5012 5018
intro 5019
mp 3541 1451 1451
intro 5021
intro 5022
mp 3588 1451 5023
intro 5024
dne 5025
mp 3541 5020 5026
intro 5027
mp 3589 5028 1451
mp 4017 1451 5029
intro 5030
gen 5031
mp 3591 1451 5032
intro 5033
dne 5034
mp 37 1451 5035
intro 5036
gen 5037
mp 3594 4016 5038
intro 5039
dne 5040
intro 5041
intro 5042
gen 5043
gen 5044
intro 5045
gen 5046
mp 3350 3527 5047
gen 5048
gen 5049
gen 5050
mp 1239 3307 5051
intro 5052
imp 3571 4768
imp 5054 80
imp 5055 80
imp 3556 5056
imp 5057 80
imp 5058 80
all 5059
imp 5060 80
imp 5061 80
all 5062
+ 103 118
= 5064 17
imp 5065 80
+ 17 118
= 5067 103
imp 5066 5068
+ 103 216
= 5070 17
imp 5071 80
+ 17 216
= 5073 103
imp 5072 5074
+ 118 381
= 5076 103
imp 5077 80
+ 103 381
= 5079 118
imp 5078 5080
= 104 118
imp 121 5082
imp 5083 4611
imp 5081 5084
+ 216 5
= 5086 118
imp 5087 80
+ 118 5
= 5089 216
imp 5088 5090
= 3058 118
imp 5092 80
= 119 216
imp 5093 5094
imp 5095 95
imp 5091 5096
all 5097
+ 381 5
= 5099 17
imp 5100 80
= 18 381
imp 5101 5102
= 3067 17
imp 5104 80
= 25 381
imp 5105 5106
imp 5107 95
imp 5103 5108
all 5109
all 5110
spec 1126 103 1451
spec 5111 17 5112
spec 5098 216 5113
spec 5085 118 5114
mp 5075 5115 1451
+ 118 216
= 5117 1
imp 5118 80
= 4783 118
imp 5119 5120
= 349 3558
imp 5122 80
all 5123
imp 5124 80
+ 3563 103
= 403 5126
imp 5127 80
all 5128
imp 5129 80
imp 5130 80
imp 5125 5131
imp 5132 80
= 160 868
imp 5134 80
all 5135
imp 5136 80
+ 873 17
= 766 5138
imp 5139 80
all 5140
imp 5141 80
imp 5142 80
imp 5137 5143
imp 5144 80
imp 881 95
imp 5145 5146
= 160 939
imp 5148 80
all 5149
imp 5150 80
+ 944 17
= 749 5152
imp 5153 80
all 5154
imp 5155 80
imp 5156 80
imp 5151 5157
imp 5158 80
imp 952 95
imp 5159 5160
all 5161
* 237 749
s 5163
= 160 5164
imp 5165 80
all 5166
imp 5167 80
* 1 5164
+ 5169 17
= 756 5170
imp 5171 80
all 5172
imp 5173 80
imp 5174 80
imp 5168 5175
imp 5176 80
= 7 5164
imp 5178 80
all 5179
imp 5180 80
+ 5169 5
= 756 5182
imp 5183 80
all 5184
imp 5185 80
imp 5186 80
imp 5181 5187
imp 5188 80
imp 5189 95
imp 5177 5190
all 5191
all 5192
= 386 305
imp 5194 80
all 5195
imp 5196 80
imp 5197 80
imp 303 5198
imp 5199 80
= 386 317
imp 5201 80
all 5202
imp 5203 80
imp 5204 80
imp 316 5205
imp 5206 80
imp 5207 95
imp 5200 5208
all 5209
all 5210
all 5211
spec 330 865 1451
spec 5212 1056 5213
spec 5193 639 5214
spec 5162 1 5215
spec 5147 17 5216
mp 3571 5217 1451
mp 5133 5218 1451
imp 4784 80
imp 5220 4781
= 215 3543
imp 5222 80
all 5223
imp 5224 80
+ 3548 118
= 403 5226
imp 5227 80
all 5228
imp 5229 80
imp 5230 80
imp 5225 5231
imp 5232 80
= 349 1390
imp 5234 80
all 5235
imp 5236 80
+ 1395 103
= 766 5238
imp 5239 80
all 5240
imp 5241 80
imp 5242 80
imp 5237 5243
imp 5244 80
imp 1403 2692
imp 5245 5246
= 7 4033
imp 5248 80
all 5249
imp 5250 80
+ 4038 5
= 749 5252
imp 5253 80
all 5254
imp 5255 80
imp 5256 80
imp 5251 5257
imp 5258 80
imp 5259 95
imp 4046 5260
all 5261
spec 5193 381 5214
spec 5262 5 5263
spec 5247 103 5264
mp 3556 5265 1451
mp 5233 5266 1451
subst 5221 5 103 5267 1451
subst 5121 1 17 5219 5268
mp 5069 5116 5269
intro 5270
mp 4767 1451 1451
intro 5272
intro 5273
mp 5054 1451 5274
intro 5275
dne 5276
mp 4767 5271 5277
intro 5278
mp 3571 1451 1451
intro 5280
intro 5281
mp 5054 1451 5282
intro 5283
dne 5284
mp 3571 5279 5285
intro 5286
mp 5055 1451 1451
intro 5288
intro 5289
mp 5057 1451 5290
intro 5291
dne 5292
mp 5055 5287 5293
intro 5294
mp 3556 1451 1451
intro 5296
intro 5297
mp 5057 1451 5298
intro 5299
dne 5300
mp 3556 5295 5301
intro 5302
mp 5058 5303 1451
mp 4610 1451 5304
intro 5305
gen 5306
mp 5060 1451 5307
intro 5308
dne 5309
mp 4609 1451 5310
intro 5311
gen 5312
mp 5063 1451 5313
intro 5314
dne 5315
intro 5316
mp 1163 1451 1451
intro 5318
intro 5319
mp 1165 1451 5320
intro 5321
dne 5322
mp 1163 5317 5323
intro 5324
mp 1157 1451 1451
intro 5326
intro 5327
mp 1165 1451 5328
intro 5329
dne 5330
mp 1157 5325 5331
intro 5332
mp 1166 1451 1451
intro 5334
intro 5335
mp 1168 1451 5336
intro 5337
dne 5338
mp 1166 5333 5339
intro 5340
mp 1142 1451 1451
intro 5342
intro 5343
mp 1168 1451 5344
intro 5345
dne 5346
mp 1142 5341 5347
intro 5348
mp 1169 5349 1451
mp 4017 1451 5350
intro 5351
gen 5352
mp 1171 1451 5353
intro 5354
dne 5355
mp 37 1451 5356
intro 5357
gen 5358
mp 1174 1451 5359
intro 5360
dne 5361
intro 5362
intro 5363
gen 5364
gen 5365
gen 5366
gen 5367
gen 5368
gen 5369
mp 1194 5053 5370
intro 5371
= 18 25
= 1161 13
= 103 5
imp 5374 5375
all 5376
spec 46 5 1451
spec 5377 1 5378
spec 44 17 5379
+ 103 17
= 5381 1
= 1 126
refl 25
law 5384
subst 5383 25 103 1451 5385
subst 5382 103 25 5386 1451
mp 5373 5380 5387
intro 5388
mp 106 1451 1451
mp 1120 5389 5390
mp 95 1451 5391
intro 5392
= 17 103
= 126 1
= 5089 1
subst 5396 17 103 1451 1451
= 126 13
subst 5398 17 103 1451 5385
subst 5395 104 103 5397 5399
mp 1120 5389 5400
intro 5401
imp 5082 80
all 5403
imp 5404 80
= 119 5
imp 5406 80
all 5407
imp 5408 80
= 8 118
imp 5410 80
all 5411
imp 5412 80
imp 5413 4798
imp 5409 5414
spec 205 17 1451
spec 5415 103 5416
spec 5403 5 1451
mp 1118 5418 1451
intro 5419
mp 5405 5417 5420
spec 121 1 1451
mp 105 5422 1451
intro 5423
mp 123 5421 5424
mp 5394 5402 5425
mp 95 1451 5426
intro 5427
mp 106 5393 5428
intro 5429
dne 5430
intro 5431
mp 1117 1451 1451
mp 1118 5432 5433
mp 95 1451 5434
intro 5435
= 126 104
spec 44 103 5379
= 124 1
= 1 5089
refl 104
law 5441
subst 5440 104 17 1451 5442
subst 5439 17 104 5443 1451
mp 5437 5438 5444
intro 5445
subst 5395 103 17 1451 1451
= 5089 13
subst 5448 103 17 1451 5442
subst 5396 25 17 5447 5449
mp 105 5446 5450
intro 5451
= 3058 5
imp 5453 80
all 5454
imp 5455 80
imp 2568 4692
imp 5456 5457
spec 205 103 1451
spec 5458 17 5459
spec 121 5 1451
mp 1116 5461 1451
intro 5462
mp 123 5460 5463
spec 5403 1 1451
mp 1120 5465 1451
intro 5466
mp 5405 5464 5467
mp 4017 5452 5468
intro 5469
mp 1120 5470 5390
mp 95 1451 5471
intro 5472
mp 95 1451 5445
intro 5474
mp 106 5473 5475
intro 5476
dne 5477
mp 95 1451 5478
intro 5479
mp 1117 5436 5480
intro 5481
dne 5482
intro 5483
intro 5484
gen 5485
gen 5486
gen 5487
gen 5488
mp 1127 5372 5489
intro 5490
imp 3594 80
imp 3674 4056
imp 5493 80
imp 5494 80
imp 3654 5495
imp 5496 80
imp 5497 80
all 5498
imp 5499 80
imp 5500 80
all 5501
imp 5502 80
* 623 103
s 5504
= 160 5505
imp 5506 80
all 5507
imp 5508 80
* 1 5505
+ 5510 17
= 118 5511
imp 5512 80
all 5513
imp 5514 80
imp 5515 80
imp 5509 5516
imp 5517 80
* 3595 103
s 5519
= 438 5520
imp 5521 80
all 5522
imp 5523 80
* 1 5520
+ 5525 66
= 118 5526
imp 5527 80
all 5528
imp 5529 80
imp 5530 80
imp 5524 5531
imp 5532 80
imp 5533 80
imp 3674 5534
imp 5535 80
imp 5536 80
imp 5518 5537
imp 5538 80
imp 5539 80
all 5540
imp 5541 80
imp 5542 80
all 5543
spec 975 103 1451
mp 3110 5545 3112
= 216 56
imp 5547 80
imp 4054 5548
imp 5549 80
imp 5550 80
imp 4031 5551
imp 5552 80
imp 5553 80
all 5554
imp 5555 80
imp 5556 80
all 5557
imp 5558 80
= 381 56
imp 5560 80
imp 4228 5561
imp 5562 80
imp 5563 80
imp 4205 5564
imp 5565 80
imp 5566 80
all 5567
imp 5568 80
imp 5569 80
all 5570
imp 5571 80
= 2426 2696
imp 5573 80
all 5574
imp 5575 80
+ 2701 216
= 17 5577
imp 5578 80
all 5579
imp 5580 80
imp 5581 80
imp 5576 5582
imp 5583 80
imp 5584 4020
imp 5585 80
imp 5586 80
imp 348 5587
imp 5588 80
imp 5589 80
all 5590
imp 5591 80
imp 5592 80
all 5593
imp 5594 80
= 216 67
imp 5596 80
imp 4054 5597
imp 5598 80
imp 5599 80
imp 5595 5600
imp 5601 80
imp 5602 80
all 5603
imp 5604 80
spec 5570 5 1451
spec 5603 1 1451
= 216 341
imp 5608 80
all 5609
imp 5610 80
imp 5611 80
imp 339 5612
imp 5613 80
= 216 1818
imp 5615 80
all 5616
imp 5617 80
imp 5618 80
imp 1817 5619
imp 5620 80
= 1056 305
imp 5622 80
all 5623
imp 5624 80
imp 5625 80
imp 303 5626
imp 5627 80
= 1056 447
imp 5629 80
all 5630
imp 5631 80
imp 5632 80
imp 445 5633
imp 5634 80
imp 5635 80
imp 2655 5636
imp 5637 80
imp 5638 80
imp 5628 5639
imp 5640 80
imp 5641 80
all 5642
imp 5643 80
imp 5644 80
all 5645
imp 5646 80
imp 1721 5647
all 5648
imp 5649 80
imp 5621 5650
imp 5651 80
imp 5652 80
imp 5614 5653
imp 5654 80
imp 5655 80
all 5656
imp 5657 80
spec 3652 103 1451
* 51 103
s 5660
= 333 5661
imp 5662 80
all 5663
imp 5664 80
* 1 5661
+ 5666 51
= 118 5667
imp 5668 80
all 5669
imp 5670 80
imp 5671 80
imp 5665 5672
imp 5673 80
* 237 381
s 5675
= 160 5676
imp 5677 80
all 5678
imp 5679 80
* 1 5676
+ 5681 17
= 639 5682
imp 5683 80
all 5684
imp 5685 80
imp 5686 80
imp 5680 5687
imp 5688 80
* 439 381
s 5690
= 438 5691
imp 5692 80
all 5693
imp 5694 80
* 1 5691
+ 5696 66
= 639 5697
imp 5698 80
all 5699
imp 5700 80
imp 5701 80
imp 5695 5702
imp 5703 80
imp 5704 80
imp 1030 5705
imp 5706 80
imp 5707 80
imp 5689 5708
imp 5709 80
imp 5710 80
all 5711
imp 5712 80
imp 5713 80
all 5714
imp 5715 80
imp 643 5716
all 5717
imp 5718 80
imp 5518 5719
imp 5720 80
imp 5721 80
imp 5674 5722
imp 5723 80
spec 5656 17 1451
mp 5674 1451 1451
mp 5518 1451 1451
* 237 639
s 5728
= 160 5729
imp 5730 80
all 5731
imp 5732 80
* 1 5729
+ 5734 17
= 1056 5735
imp 5736 80
all 5737
imp 5738 80
imp 5739 80
imp 5733 5740
imp 5741 80
* 439 639
s 5743
= 438 5744
imp 5745 80
all 5746
imp 5747 80
* 1 5744
+ 5749 66
= 1056 5750
imp 5751 80
all 5752
imp 5753 80
imp 5754 80
imp 5748 5755
imp 5756 80
imp 5757 80
imp 2655 5758
imp 5759 80
imp 5760 80
imp 5742 5761
imp 5762 80
imp 5763 80
all 5764
imp 5765 80
imp 5766 80
all 5767
imp 5768 80
imp 4086 5769
spec 5770 1 1451
+ 639 1
= 5772 1072
imp 5773 80
all 5774
imp 5775 80
= 160 1056
imp 5777 80
all 5778
imp 5779 80
+ 1056 1
= 5781 5
imp 5782 80
all 5783
imp 5784 80
imp 5785 177
imp 5780 5786
spec 1469 381 1470
spec 5787 623 5788
mp 643 5789 1451
spec 93 381 1451
mp 5776 5790 5791
mp 3614 5771 5792
intro 5793
gen 5794
mp 5718 5727 5795
intro 5796
mp 5721 5726 5797
intro 5798
mp 5724 5725 5799
intro 5800
mp 5658 5659 5801
intro 5802
mp 3654 1451 5803
mp 3674 1451 1451
= 2426 5520
imp 5806 80
all 5807
imp 5808 80
+ 5525 216
= 118 5810
imp 5811 80
all 5812
imp 5813 80
imp 5814 80
imp 5809 5815
imp 5816 80
* 4067 118
s 5818
= 4621 5819
imp 5820 80
all 5821
imp 5822 80
* 1 5819
+ 5824 381
= 216 5825
imp 5826 80
all 5827
imp 5828 80
imp 5829 80
imp 5823 5830
imp 5831 80
= 7 5819
imp 5833 80
all 5834
imp 5835 80
+ 5824 5
= 216 5837
imp 5838 80
all 5839
imp 5840 80
imp 5841 80
imp 5836 5842
imp 5843 80
= 216 1
imp 5844 5845
imp 5832 5846
* 4101 216
s 5848
= 160 5849
imp 5850 80
all 5851
imp 5852 80
* 1 5849
+ 5854 17
= 381 5855
imp 5856 80
all 5857
imp 5858 80
imp 5859 80
imp 5853 5860
imp 5861 80
= 7 5849
imp 5863 80
all 5864
imp 5865 80
+ 5854 5
= 381 5867
imp 5868 80
all 5869
imp 5870 80
imp 5871 80
imp 5866 5872
imp 5873 80
imp 5874 95
imp 5862 5875
all 5876
= 7 5676
imp 5878 80
all 5879
imp 5880 80
+ 5681 5
= 639 5882
imp 5883 80
all 5884
imp 5885 80
imp 5886 80
imp 5881 5887
imp 5888 80
imp 5889 95
imp 5689 5890
all 5891
all 5892
= 1056 317
imp 5894 80
all 5895
imp 5896 80
imp 5897 80
imp 316 5898
imp 5899 80
imp 5900 95
imp 5628 5901
all 5902
all 5903
all 5904
spec 330 103 1451
spec 5905 17 5906
spec 5893 217 5907
spec 5877 118 5908
spec 5847 56 5909
mp 5817 5910 1451
mp 5533 5911 1451
mp 4055 5805 5912
intro 5913
mp 5494 5804 5914
intro 5915
mp 5497 5607 5916
intro 5917
mp 5605 5606 5918
intro 5919
intro 5920
mp 5533 1451 1451
intro 5922
intro 5923
mp 5535 1451 5924
intro 5925
dne 5926
mp 5533 5921 5927
intro 5928
intro 5805
intro 5930
mp 5535 1451 5931
intro 5932
dne 5933
mp 3674 5929 5934
intro 5935
mp 5536 1451 1451
intro 5937
intro 5938
mp 5538 1451 5939
intro 5940
dne 5941
mp 5536 5936 5942
intro 5943
intro 5727
intro 5945
mp 5538 1451 5946
intro 5947
dne 5948
mp 5518 5944 5949
intro 5950
mp 5539 5951 1451
mp 5572 1451 5952
intro 5953
gen 5954
mp 5541 1451 5955
intro 5956
dne 5957
mp 5559 1451 5958
intro 5959
gen 5960
mp 5544 5546 5961
intro 5962
dne 5963
intro 5964
mp 976 1451 1451
intro 5966
intro 5967
mp 978 1451 5968
intro 5969
dne 5970
mp 976 5965 5971
intro 5972
mp 526 1451 1451
intro 5974
intro 5975
mp 978 1451 5976
intro 5977
dne 5978
mp 526 5973 5979
intro 5980
mp 979 1451 1451
intro 5982
intro 5983
mp 981 1451 5984
intro 5985
dne 5986
mp 979 5981 5987
intro 5988
mp 348 1451 1451
intro 5990
intro 5991
mp 981 1451 5992
intro 5993
dne 5994
mp 348 5989 5995
intro 5996
mp 982 5997 1451
mp 5503 1451 5998
intro 5999
gen 6000
mp 984 1451 6001
intro 6002
dne 6003
mp 5492 1451 6004
intro 6005
gen 6006
mp 987 1451 6007
intro 6008
dne 6009
intro 6010
gen 6011
gen 6012
gen 6013
gen 6014
gen 6015
mp 1115 5491 6016
intro 6017
= 5 51
= 17 51
s 3277
= 215 6021
imp 6022 80
all 6023
imp 6024 80
* 1 6021
+ 6026 118
= 103 6027
imp 6028 80
all 6029
imp 6030 80
imp 6031 80
imp 6025 6032
imp 6033 80
= 7 6021
imp 6035 80
all 6036
imp 6037 80
+ 6026 5
= 103 6039
imp 6040 80
all 6041
imp 6042 80
imp 6043 80
imp 6038 6044
imp 6045 80
imp 6046 4798
imp 6034 6047
= 160 5661
imp 6049 80
all 6050
imp 6051 80
+ 5666 17
= 118 6053
imp 6054 80
all 6055
imp 6056 80
imp 6057 80
imp 6052 6058
imp 6059 80
= 7 5661
imp 6061 80
all 6062
imp 6063 80
+ 5666 5
= 118 6065
imp 6066 80
all 6067
imp 6068 80
imp 6069 80
imp 6064 6070
imp 6071 80
imp 6072 95
imp 6060 6073
all 6074
= 381 305
imp 6076 80
all 6077
imp 6078 80
imp 6079 80
imp 303 6080
imp 6081 80
= 381 317
imp 6083 80
all 6084
imp 6085 80
imp 6086 80
imp 316 6087
imp 6088 80
imp 6089 95
imp 6082 6090
all 6091
all 6092
all 6093
spec 330 5 1451
spec 6094 1 6095
spec 328 0 6096
spec 6075 17 6097
spec 6048 51 6098
mp 361 6099 1451
mp 348 6100 1451
intro 6101
mp 905 1451 1451
intro 6103
intro 6104
mp 907 1451 6105
intro 6106
dne 6107
mp 905 6102 6108
intro 6109
mp 361 1451 1451
intro 6111
intro 6112
mp 907 1451 6113
intro 6114
dne 6115
mp 361 6110 6116
intro 6117
mp 908 1451 1451
intro 6119
intro 6120
mp 910 1451 6121
intro 6122
dne 6123
mp 908 6118 6124
intro 6125
mp 910 1451 5992
intro 6127
dne 6128
mp 348 6126 6129
intro 6130
mp 911 6131 1451
mp 6020 1451 6132
intro 6133
gen 6134
mp 913 1451 6135
intro 6136
dne 6137
mp 6019 1451 6138
intro 6139
gen 6140
mp 916 1451 6141
intro 6142
dne 6143
intro 6144
gen 6145
gen 6146
gen 6147
gen 6148
mp 922 6018 6149
intro 6150
subst 1483 1 0 1451 1581
mul0 5
law 6153
subst 3019 0 1 6152 6154
mp 837 1451 6155
intro 6156
intro 6157
gen 6158
gen 6159
mp 849 6151 6160
intro 6161
+ 17 51
+ 6163 1
+ 5 51
= 6164 6165
imp 6166 80
all 6167
imp 6168 80
+ 5089 1
= 6170 18
imp 6171 80
all 6172
imp 6173 80
= 119 17
imp 6175 80
all 6176
imp 6177 80
imp 6174 6178
all 6179
spec 157 5 1451
spec 6180 1 6181
spec 155 51 6182
= 160 6165
imp 6184 80
all 6185
imp 6186 80
= 6164 159
imp 6188 80
all 6189
imp 6190 80
+ 103 51
+ 6192 1
= 6193 237
imp 6194 80
all 6195
imp 6196 80
= 6193 5
imp 6198 80
all 6199
imp 6200 80
imp 1466 6201
imp 6197 6202
+ 1 51
+ 118 51
+ 6205 1
= 6206 17
imp 6207 80
all 6208
imp 6209 80
= 6206 5
imp 6211 80
all 6212
imp 6213 80
imp 99 6214
imp 6210 6215
all 6216
spec 116 6165 1451
spec 6217 6 6218
spec 6203 6204 6219
= 6165 6
= 6163 1
imp 6222 6201
spec 101 6165 1451
spec 6223 6 6224
+ 51 5
= 1 159
= 159 1
= 25 42
spec 15 5 1451
spec 6229 51 6230
= 1 6163
+ 5 0
s 6233
+ 17 0
s 6235
= 6236 184
add0 5
law 6238
refl 6234
law 6240
subst 6237 6233 5 6239 6241
addS 5 0
law 6243
subst 6222 6234 6 6242 6244
refl 6165
law 6246
subst 6232 6165 6 6245 6247
subst 6228 6165 6226 6231 6248
refl 6
law 6250
subst 6227 6 6226 6249 6251
subst 6222 6226 6 6252 6231
mp 6221 6225 6253
mp 6191 6220 6254
= 7 6165
imp 6256 80
all 6257
imp 6258 80
= 349 159
imp 6260 80
all 6261
imp 6262 80
imp 177 1466
imp 6263 6264
= 215 17
imp 6266 80
all 6267
imp 6268 80
= 215 5
imp 6270 80
all 6271
imp 6272 80
imp 99 6273
imp 6269 6274
all 6275
spec 116 6 1451
spec 6276 184 6277
spec 6265 6204 6278
mp 164 6279 1451
= 184 6204
= 6 1
imp 6282 177
spec 101 184 1451
spec 6283 6204 6284
= 1 6165
spec 15 1 1451
spec 14 51 6287
refl 6204
law 6289
subst 6286 6204 1240 6288 6290
= 6165 1
+ 1 0
s 6293
= 6234 184
add0 1
law 6296
refl 6294
law 6298
subst 6295 6293 1 6297 6299
addS 1 0
law 6301
subst 6292 6294 184 6300 6302
subst 6286 6204 184 6303 6290
subst 6282 6204 1240 6288 6304
subst 6282 1240 6204 6291 6305
mp 6281 6285 6306
mp 6259 6280 6307
mp 6187 6255 6308
mp 6169 6183 6309
intro 6310
gen 6311
gen 6312
mp 846 6162 6313
intro 6314
= 61 0
= 1 17
refl 5
law 6318
subst 6317 5 0 1451 6319
spec 49 1 1451
subst 6316 0 5 6320 6321
mp 837 1451 6322
intro 6323
intro 6324
gen 6325
gen 6326
mp 843 6315 6327
intro 6328
imp 1839 3584
imp 6330 80
imp 6331 80
imp 1813 6332
imp 6333 80
imp 6334 80
all 6335
imp 6336 80
imp 6337 80
all 6338
imp 6339 80
imp 3640 2471
imp 6341 80
imp 6342 80
imp 348 6343
imp 6344 80
imp 6345 80
all 6346
imp 6347 80
imp 6348 80
all 6349
imp 6350 80
imp 2691 4056
imp 6352 80
imp 6353 80
imp 6351 6354
imp 6355 80
imp 6356 80
all 6357
imp 6358 80
imp 6359 80
all 6360
imp 6361 80
imp 2691 5534
imp 6363 80
imp 6364 80
imp 5518 6365
imp 6366 80
imp 6367 80
all 6368
imp 6369 80
imp 6370 80
all 6371
spec 609 103 1451
mp 3110 6373 3112
* 217 1872
s 6375
= 160 6376
imp 6377 80
all 6378
imp 6379 80
* 1 6376
+ 6381 17
= 2097 6382
imp 6383 80
all 6384
imp 6385 80
imp 6386 80
imp 6380 6387
imp 6388 80
* 404 1872
s 6390
= 7 6391
imp 6392 80
all 6393
imp 6394 80
* 1 6391
+ 6396 5
= 2097 6397
imp 6398 80
all 6399
imp 6400 80
imp 6401 80
imp 6395 6402
imp 6403 80
imp 6404 425
imp 6405 80
imp 6406 80
imp 6389 6407
imp 6408 80
imp 6409 80
all 6410
imp 6411 80
imp 6412 80
all 6413
imp 6414 80
imp 6415 455
imp 6416 80
imp 6417 80
imp 312 6418
imp 6419 80
imp 6420 80
all 6421
imp 6422 80
imp 6423 80
all 6424
imp 6425 80
imp 385 6426
all 6427
imp 6428 80
imp 380 6429
imp 6430 80
imp 6431 80
imp 348 6432
imp 6433 80
imp 6434 80
all 6435
imp 6436 80
imp 6437 80
all 6438
imp 6439 80
imp 6440 455
imp 6441 80
imp 6442 80
imp 312 6443
imp 6444 80
imp 6445 80
all 6446
imp 6447 80
imp 6448 80
all 6449
imp 6450 80
imp 2713 6451
all 6452
imp 6453 80
imp 2709 6454
imp 6455 80
imp 6456 80
imp 348 6457
imp 6458 80
imp 6459 80
all 6460
imp 6461 80
imp 6462 80
all 6463
imp 6464 80
imp 2788 5548
imp 6466 80
imp 6467 80
imp 6465 6468
imp 6469 80
imp 6470 80
all 6471
imp 6472 80
imp 6473 80
all 6474
imp 6475 80
* 217 2097
s 6477
= 160 6478
imp 6479 80
all 6480
imp 6481 80
v n22
* 1 6478
+ 6484 17
= 6483 6485
imp 6486 80
all 6487
imp 6488 80
imp 6489 80
imp 6482 6490
imp 6491 80
* 404 2097
s 6493
= 7 6494
imp 6495 80
all 6496
imp 6497 80
* 1 6494
+ 6499 5
= 6483 6500
imp 6501 80
all 6502
imp 6503 80
imp 6504 80
imp 6498 6505
imp 6506 80
imp 6507 425
imp 6508 80
imp 6509 80
imp 6492 6510
imp 6511 80
imp 6512 80
all 6513
imp 6514 80
imp 6515 80
all 6516
imp 6517 80
imp 6518 455
imp 6519 80
imp 6520 80
imp 312 6521
imp 6522 80
imp 6523 80
all 6524
imp 6525 80
imp 6526 80
all 6527
imp 6528 80
imp 385 6529
all 6530
imp 6531 80
imp 380 6532
imp 6533 80
imp 6534 80
imp 348 6535
imp 6536 80
imp 6537 80
all 6538
imp 6539 80
imp 6540 80
all 6541
imp 6542 80
imp 6543 455
imp 6544 80
imp 6545 80
imp 312 6546
imp 6547 80
imp 6548 80
all 6549
imp 6550 80
imp 6551 80
all 6552
imp 6553 80
imp 4153 6554
all 6555
imp 6556 80
imp 4149 6557
imp 6558 80
imp 6559 80
imp 348 6560
imp 6561 80
imp 6562 80
all 6563
imp 6564 80
imp 6565 80
all 6566
imp 6567 80
imp 4153 2829
all 6569
imp 6570 80
imp 4680 6571
imp 6572 80
imp 6573 80
imp 348 6574
imp 6575 80
imp 6576 80
all 6577
imp 6578 80
imp 6579 80
all 6580
imp 6581 80
imp 6582 5561
imp 6583 80
imp 6584 80
imp 6568 6585
imp 6586 80
imp 6587 80
all 6588
imp 6589 80
imp 6590 80
all 6591
imp 6592 80
imp 5584 6454
imp 6594 80
imp 6595 80
imp 348 6596
imp 6597 80
imp 6598 80
all 6599
imp 6600 80
imp 6601 80
all 6602
imp 6603 80
imp 2788 5597
imp 6605 80
imp 6606 80
imp 6604 6607
imp 6608 80
imp 6609 80
all 6610
imp 6611 80
spec 6591 5 1451
spec 6610 1 1451
imp 1788 5636
imp 6615 80
imp 6616 80
imp 5628 6617
imp 6618 80
imp 6619 80
all 6620
imp 6621 80
imp 6622 80
all 6623
imp 6624 80
imp 1721 6625
all 6626
imp 6627 80
imp 5621 6628
imp 6629 80
imp 6630 80
imp 5614 6631
imp 6632 80
imp 6633 80
all 6634
imp 6635 80
spec 6349 103 1451
imp 711 5705
imp 6638 80
imp 6639 80
imp 5689 6640
imp 6641 80
imp 6642 80
all 6643
imp 6644 80
imp 6645 80
all 6646
imp 6647 80
imp 643 6648
all 6649
imp 6650 80
imp 5518 6651
imp 6652 80
imp 6653 80
imp 5674 6654
imp 6655 80
spec 6634 17 1451
imp 1788 5758
imp 6658 80
imp 6659 80
imp 5742 6660
imp 6661 80
imp 6662 80
all 6663
imp 6664 80
imp 6665 80
all 6666
imp 6667 80
imp 4086 6668
spec 6669 1 1451
mp 3614 6670 5792
intro 6671
gen 6672
mp 6650 5727 6673
intro 6674
mp 6653 5726 6675
intro 6676
mp 6656 6657 6677
intro 6678
mp 6636 6637 6679
intro 6680
mp 6351 1451 6681
mp 2691 1451 1451
mp 4055 6683 5912
intro 6684
mp 6353 6682 6685
intro 6686
mp 6356 6614 6687
intro 6688
mp 6612 6613 6689
intro 6690
intro 6691
mp 6363 1451 5924
intro 6693
dne 6694
mp 5533 6692 6695
intro 6696
intro 6683
intro 6698
mp 6363 1451 6699
intro 6700
dne 6701
mp 2691 6697 6702
intro 6703
mp 6364 1451 1451
intro 6705
intro 6706
mp 6366 1451 6707
intro 6708
dne 6709
mp 6364 6704 6710
intro 6711
mp 6366 1451 5946
intro 6713
dne 6714
mp 5518 6712 6715
intro 6716
mp 6367 6717 1451
mp 6593 1451 6718
intro 6719
gen 6720
mp 6369 1451 6721
intro 6722
dne 6723
mp 6476 1451 6724
intro 6725
gen 6726
mp 6372 6374 6727
intro 6728
dne 6729
intro 6730
mp 610 1451 1451
intro 6732
intro 6733
mp 612 1451 6734
intro 6735
dne 6736
mp 610 6731 6737
intro 6738
mp 612 1451 5976
intro 6740
dne 6741
mp 526 6739 6742
intro 6743
mp 613 1451 1451
intro 6745
intro 6746
mp 615 1451 6747
intro 6748
dne 6749
mp 613 6744 6750
intro 6751
mp 615 1451 5992
intro 6753
dne 6754
mp 348 6752 6755
intro 6756
mp 616 6757 1451
mp 6362 1451 6758
intro 6759
gen 6760
mp 618 1451 6761
intro 6762
dne 6763
mp 6340 1451 6764
intro 6765
gen 6766
mp 621 1451 6767
intro 6768
dne 6769
intro 6770
gen 6771
gen 6772
gen 6773
gen 6774
mp 836 6329 6775
intro 6776
mp 493 1451 1451
intro 6778
intro 6779
mp 495 1451 6780
intro 6781
dne 6782
mp 493 6102 6783
intro 6784
mp 495 1451 6113
intro 6786
dne 6787
mp 361 6785 6788
intro 6789
mp 496 1451 1451
intro 6791
intro 6792
mp 498 1451 6793
intro 6794
dne 6795
mp 496 6790 6796
intro 6797
mp 498 1451 5992
intro 6799
dne 6800
mp 348 6798 6801
intro 6802
mp 499 6803 1451
mp 6020 1451 6804
intro 6805
gen 6806
mp 501 1451 6807
intro 6808
dne 6809
mp 6019 1451 6810
intro 6811
gen 6812
mp 504 1451 6813
intro 6814
dne 6815
intro 6816
gen 6817
gen 6818
gen 6819
mp 510 6777 6820
intro 6821
* 299 1
+ 6823 5
= 6824 216
imp 6825 80
all 6826
imp 6827 80
imp 6828 80
imp 316 6829
imp 6830 80
+ 6823 17
= 6832 216
imp 6833 80
all 6834
imp 6835 80
imp 6836 80
imp 303 6837
imp 6838 80
* 214 216
s 6840
= 349 6841
imp 6842 80
all 6843
imp 6844 80
* 6841 1
+ 6846 103
= 6847 381
imp 6848 80
all 6849
imp 6850 80
imp 6851 80
imp 6845 6852
imp 6853 80
= 7 6841
imp 6855 80
all 6856
imp 6857 80
+ 6846 5
= 6859 381
imp 6860 80
all 6861
imp 6862 80
imp 6863 80
imp 6858 6864
imp 6865 80
imp 6866 2692
imp 6854 6867
* 217 381
s 6869
= 160 6870
imp 6871 80
all 6872
imp 6873 80
* 6870 1
+ 6875 17
= 6876 639
imp 6877 80
all 6878
imp 6879 80
imp 6880 80
imp 6874 6881
imp 6882 80
= 7 6870
imp 6884 80
all 6885
imp 6886 80
+ 6875 5
= 6888 639
imp 6889 80
all 6890
imp 6891 80
imp 6892 80
imp 6887 6893
imp 6894 80
imp 6895 95
imp 6883 6896
all 6897
= 243 1056
imp 6899 80
all 6900
imp 6901 80
imp 6902 80
imp 241 6903
imp 6904 80
= 255 1056
imp 6906 80
all 6907
imp 6908 80
imp 6909 80
imp 254 6910
imp 6911 80
imp 6912 95
imp 6905 6913
all 6914
all 6915
spec 267 118 1451
spec 6916 269 6917
spec 6898 5 6918
spec 6868 1 6919
* 1 6841
+ 6921 5
= 381 6922
imp 6923 80
all 6924
imp 6925 80
imp 6926 80
imp 6858 6927
imp 6928 80
imp 6929 6866
* 159 381
s 6931
= 7 6932
imp 6933 80
all 6934
imp 6935 80
* 1 6932
+ 6937 5
= 639 6938
imp 6939 80
all 6940
imp 6941 80
imp 6942 80
imp 6936 6943
imp 6944 80
* 6932 1
+ 6946 5
= 6947 639
imp 6948 80
all 6949
imp 6950 80
imp 6951 80
imp 6936 6952
imp 6953 80
imp 6945 6954
all 6955
= 1056 276
imp 6957 80
all 6958
imp 6959 80
imp 6960 80
imp 274 6961
imp 6962 80
= 285 1056
imp 6964 80
all 6965
imp 6966 80
imp 6967 80
imp 274 6968
imp 6969 80
imp 6963 6970
all 6971
all 6972
spec 296 118 1451
spec 6973 103 6974
spec 6956 17 6975
spec 6930 5 6976
mp 312 6977 1451
mp 6839 6920 6978
spec 6930 1 6976
mp 324 6980 1451
mp 6831 6979 6981
intro 6982
intro 6983
gen 6984
gen 6985
gen 6986
gen 6987
gen 6988
mp 331 6822 6989
intro 6990
mp 274 1451 1451
intro 6992
intro 6993
mp 282 1451 6994
intro 6995
dne 6996
mp 274 1451 6997
mp 280 1451 1451
intro 6999
intro 7000
mp 282 1451 7001
intro 7002
dne 7003
spec 6834 1 1451
* 299 5
+ 7006 17
= 7007 1
subst 4615 118 276 1451 4617
= 7007 42
= 6823 304
spec 63 270 1451
spec 7011 1 7012
refl 285
law 7014
subst 7010 284 275 7013 7015
subst 7008 276 118 7009 7016
mp 286 7005 7017
intro 7018
mp 6836 1451 7019
intro 7020
gen 7021
mp 279 7004 7022
intro 7023
dne 7024
mp 289 6998 7025
intro 7026
intro 7027
gen 7028
gen 7029
gen 7030
gen 7031
mp 297 6991 7032
intro 7033
imp 227 80
all 7035
+ 222 17
= 223 7037
= 4765 1161
imp 7039 4609
= 4783 13
= 216 5
imp 7041 7042
all 7043
spec 46 103 1451
spec 7044 17 7045
spec 7040 222 7046
* 217 17
+ 7048 118
= 7049 1
* 217 1
+ 7051 103
+ 7048 103
= 7052 7053
= 8 103
imp 7055 80
all 7056
imp 7057 80
imp 7058 2692
imp 112 7059
spec 205 5 1451
spec 7060 1 7061
= 349 217
imp 7063 80
all 7064
imp 7065 80
= 215 623
imp 7067 80
all 7068
imp 7069 80
+ 366 103
= 7071 381
+ 7051 118
= 7073 381
imp 7074 195
imp 7072 7075
imp 7070 7076
= 2426 1072
imp 7078 80
all 7079
imp 7080 80
+ 624 118
= 7082 639
* 623 1
+ 7084 216
= 7085 639
imp 7086 195
imp 7083 7087
imp 7081 7088
all 7089
= 4621 1316
imp 7091 80
all 7092
imp 7093 80
+ 1703 216
= 7095 1056
* 1072 1
+ 7097 17
= 7098 1056
imp 7099 195
imp 7096 7100
imp 7094 7101
all 7102
all 7103
= 215 866
imp 7105 80
all 7106
imp 7107 80
+ 2450 103
= 7109 865
* 1316 1
+ 7111 17
= 7112 865
imp 7113 195
imp 7110 7114
imp 7108 7115
all 7116
all 7117
all 7118
= 223 403
= 226 403
imp 7121 195
imp 7120 7122
imp 221 7123
all 7124
all 7125
all 7126
all 7127
spec 235 216 1451
spec 7128 118 7129
spec 7119 17 7130
spec 7104 103 7131
spec 7090 1 7132
spec 7077 5 7133
mp 7066 7134 1451
mp 227 7135 1451
mp 224 7136 1451
mp 99 7062 7137
= 2426 623
imp 7139 80
all 7140
imp 7141 80
= 7049 381
= 7052 381
imp 7144 7058
imp 7143 7145
imp 7142 7146
= 4621 1072
imp 7148 80
all 7149
imp 7150 80
+ 624 216
= 7152 639
+ 7084 118
= 7154 639
imp 7155 195
imp 7153 7156
imp 7151 7157
all 7158
= 4645 1316
imp 7160 80
all 7161
imp 7162 80
+ 1703 381
= 7164 1056
imp 7165 7100
imp 7163 7166
all 7167
all 7168
spec 7119 103 7130
spec 7169 17 7170
spec 7159 5 7171
spec 7147 1 7172
mp 221 7173 1451
mp 224 7174 1451
mp 227 7175 1451
mp 195 7138 7176
subst 6317 5 1 7177 6319
subst 1483 1 5 7178 1581
refl 7037
law 7180
subst 7054 5 1 7179 7181
= 1 7071
refl 226
law 7184
subst 7183 226 216 1451 7185
subst 4611 226 7037 7182 7186
subst 7050 216 7037 7187 1451
mp 7038 7047 7188
mp 4017 1451 7189
intro 7190
gen 7191
mp 7036 1451 7192
intro 7193
dne 7194
mp 37 1451 7195
intro 7196
gen 7197
mp 246 1451 7198
intro 7199
dne 7200
intro 7201
mp 259 1451 1451
intro 7203
intro 7204
mp 261 1451 7205
intro 7206
dne 7207
mp 259 7202 7208
intro 7209
mp 254 1451 1451
intro 7211
intro 7212
mp 261 1451 7213
intro 7214
dne 7215
mp 254 7210 7216
intro 7217
mp 262 7218 1451
intro 7219
mp 247 1451 1451
intro 7221
intro 7222
mp 249 1451 7223
intro 7224
dne 7225
mp 247 7220 7226
intro 7227
mp 241 1451 1451
intro 7229
intro 7230
mp 249 1451 7231
intro 7232
dne 7233
mp 241 7228 7234
intro 7235
mp 250 7236 1451
intro 7237
intro 7238
gen 7239
gen 7240
gen 7241
gen 7242
mp 268 7034 7243
intro 7244
s 7049
+ 7246 1
= 7247 7049
imp 7248 80
all 7249
imp 7250 80
spec 172 223 1451
+ 7071 1
= 7253 7049
imp 7254 80
all 7255
imp 7256 80
= 7247 7071
imp 7258 80
all 7259
imp 7260 80
+ 5504 216
s 7262
+ 7263 1
* 623 17
+ 7265 118
= 7264 7266
imp 7267 80
all 7268
imp 7269 80
+ 7266 1
= 7271 5
imp 7272 80
all 7273
imp 7274 80
= 7264 5
imp 7276 80
all 7277
imp 7278 80
imp 7275 7279
imp 7270 7280
* 1072 118
+ 7282 381
s 7283
+ 7284 1
= 7285 17
imp 7286 80
all 7287
imp 7288 80
= 7285 5
imp 7290 80
all 7291
imp 7292 80
imp 99 7293
imp 7289 7294
all 7295
s 223
spec 116 7297 1451
spec 7296 226 7298
spec 7281 223 7299
+ 7048 217
+ 7301 1
= 7302 7071
imp 7303 80
all 7304
imp 7305 80
= 7247 7301
imp 7307 80
all 7308
imp 7309 80
+ 5504 623
= 7264 7311
imp 7312 80
all 7313
imp 7314 80
+ 7311 1
= 7316 5
imp 7317 80
all 7318
imp 7319 80
imp 7320 7279
imp 7315 7321
+ 222 214
spec 7296 7323 7298
spec 7322 226 7324
+ 7048 214
+ 7326 1
= 7327 7301
imp 7328 80
all 7329
imp 7330 80
= 7247 7326
imp 7332 80
all 7333
imp 7334 80
+ 5504 217
= 7264 7336
imp 7337 80
all 7338
imp 7339 80
+ 7336 1
= 7341 5
imp 7342 80
all 7343
imp 7344 80
imp 7345 7279
imp 7340 7346
+ 222 237
spec 7296 7348 7298
spec 7347 7323 7349
= 7297 7348
= 7246 1
imp 7352 7279
spec 101 7297 1451
spec 7353 7348 7354
= 1 7326
addS 222 103
law 7357
refl 7348
law 7359
subst 7356 7348 7297 7358 7360
mp 7351 7355 7361
mp 7335 7350 7362
+ 7048 1
= 7364 7048
imp 7365 80
all 7366
imp 7367 80
+ 5504 1
= 7369 5504
imp 7370 80
all 7371
imp 7372 80
= 2426 5
imp 7374 80
all 7375
imp 7376 80
+ 5504 5
= 7341 7378
imp 7379 80
all 7380
imp 7381 80
imp 7377 7382
imp 7373 7383
+ 7282 1
= 7385 7282
imp 7386 80
all 7387
imp 7388 80
+ 7282 17
+ 7390 1
+ 7282 5
= 7391 7392
imp 7393 80
all 7394
imp 7395 80
imp 99 7396
imp 7389 7397
all 7398
* 1316 216
+ 7400 1
= 7401 103
imp 7402 80
all 7403
imp 7404 80
+ 7400 17
+ 7406 1
= 7407 126
imp 7408 80
all 7409
imp 7410 80
imp 99 7411
imp 7405 7412
all 7413
all 7414
spec 135 222 1451
spec 7415 222 7416
spec 7399 237 7417
spec 7384 214 7418
spec 83 222 1451
mp 7368 7419 7420
mp 221 7421 1451
mp 7331 7363 7422
mp 7310 7325 7423
+ 366 1
= 7425 7071
imp 7426 80
all 7427
imp 7428 80
= 7302 366
imp 7430 80
all 7431
imp 7432 80
= 7316 7265
imp 7434 80
all 7435
imp 7436 80
+ 7265 1
= 7438 5
imp 7439 80
all 7440
imp 7441 80
imp 7442 7320
imp 7437 7443
+ 7282 1072
+ 7445 1
= 7446 17
imp 7447 80
all 7448
imp 7449 80
= 7446 5
imp 7451 80
all 7452
imp 7453 80
imp 99 7454
imp 7450 7455
all 7456
spec 116 7323 1451
spec 7457 225 7458
spec 7444 226 7459
* 217 159
+ 7461 1
= 7462 366
imp 7463 80
all 7464
imp 7465 80
= 7302 7461
imp 7467 80
all 7468
imp 7469 80
* 623 237
= 7316 7471
imp 7472 80
all 7473
imp 7474 80
+ 7471 1
= 7476 5
imp 7477 80
all 7478
imp 7479 80
imp 7480 7320
imp 7475 7481
* 214 6
spec 7457 7483 7458
spec 7482 225 7484
= 7323 7483
= 7301 1
imp 7487 7320
spec 101 7323 1451
spec 7488 7483 7489
= 1 7461
mulS 214 5
law 7492
refl 7483
law 7494
subst 7491 7483 7323 7493 7495
mp 7486 7490 7496
mp 7470 7485 7497
= 2426 217
imp 7499 80
all 7500
imp 7501 80
= 4621 623
imp 7503 80
all 7504
imp 7505 80
= 7476 624
imp 7507 80
all 7508
imp 7509 80
imp 1466 7510
imp 7506 7511
= 4645 1072
imp 7513 80
all 7514
imp 7515 80
* 1072 17
+ 7517 1
= 7518 1703
imp 7519 80
all 7520
imp 7521 80
imp 99 7522
imp 7516 7523
all 7524
+ 1316 1
= 7526 103
imp 7527 80
all 7528
imp 7529 80
* 1316 17
+ 7531 1
= 7532 139
imp 7533 80
all 7534
imp 7535 80
imp 99 7536
imp 7530 7537
all 7538
all 7539
spec 148 214 1451
spec 7540 214 7541
spec 7525 6 7542
spec 7512 1 7543
spec 83 214 1451
mp 7502 7544 7545
mp 177 7546 1451
mp 7466 7498 7547
mp 7433 7460 7548
= 226 226
spec 7427 17 1451
mp 7550 7551 7185
intro 7552
mp 7429 7549 7553
mp 7306 7424 7554
mp 7261 7300 7555
= 226 223
= 7071 1
imp 7558 7275
spec 101 226 1451
spec 7559 223 7560
= 1 7049
refl 223
law 7563
subst 7562 223 216 1451 7564
subst 7558 216 223 7565 1451
mp 7557 7561 7566
mp 7257 7556 7567
mp 7251 7252 7568
intro 7569
imp 195 80
spec 212 1 1451
spec 211 5 7572
mp 7571 7573 1451
mp 177 7570 7574
intro 7575
dne 7576
intro 7577
intro 7578
intro 7579
gen 7580
gen 7581
gen 7582
gen 7583
gen 7584
gen 7585
mp 236 7245 7586
intro 7587
imp 1483 80
spec 200 5 2569
imp 112 80
imp 7591 7058
spec 197 5 1451
spec 7592 1 7593
mp 191 7594 1451
mp 195 7590 7595
imp 2692 112
spec 101 5 1451
spec 7597 1 7598
subst 1483 1 5 1451 1581
mp 95 7599 7600
mp 99 1451 7601
intro 7602
mp 7589 7596 7603
intro 7604
gen 7605
gen 7606
mp 213 7588 7607
intro 7608
= 160 17
imp 7610 80
all 7611
imp 7612 80
spec 172 5 1451
spec 6276 1 6277
spec 1468 5 7615
imp 2692 80
imp 7617 1466
imp 112 7618
spec 201 5 1451
spec 7619 1 7620
mp 99 7621 1451
mp 178 7622 1451
mp 177 7616 7623
mp 195 7624 1451
mp 7613 7614 7625
intro 7626
dne 7627
intro 7628
intro 7629
gen 7630
gen 7631
mp 206 7609 7632
intro 7633
spec 189 1 1451
mp 183 7635 1451
= 215 103
imp 7637 80
all 7638
imp 7639 80
spec 7638 1 1451
+ 214 5
= 7642 1
= 1 124
refl 126
law 7645
subst 7644 126 17 1451 7646
subst 3015 17 126 7647 3017
= 7642 119
subst 6317 5 184 1451 6319
+ 51 1161
+ 103 184
+ 118 6
= 1 7653
= 7653 1
+ 103 1240
+ 118 6226
= 7657 1
+ 51 104
+ 51 5089
= 7660 1240
= 119 4765
spec 15 103 1451
spec 7662 1 7663
refl 7659
law 7665
subst 7661 104 1161 7664 7666
+ 118 1240
+ 51 119
= 7668 7669
+ 216 8
+ 5 3058
= 7671 7672
all 7673
spec 34 103 1451
spec 7674 51 7675
spec 7670 1 7676
subst 7658 7659 7651 7667 7677
= 7653 119
refl 7652
law 7680
subst 7679 184 1240 6305 7681
subst 7655 7656 7651 7678 7682
subst 7654 7652 7651 7683 7681
+ 51 103
+ 7685 1
+ 51 118
+ 7687 5
= 7688 1
+ 7687 1
= 7690 7669
+ 6226 1
+ 51 8
= 7692 7693
all 7694
spec 23 51 1451
spec 7695 103 7696
spec 7691 1 7697
subst 7689 7659 7651 7667 7698
= 7642 13
= 214 1
spec 7662 51 7663
= 1 6205
= 6205 1
+ 103 0
s 7705
+ 118 0
s 7707
= 7708 184
add0 103
law 7710
refl 7706
law 7712
subst 7709 7705 103 7711 7713
addS 103 0
law 7715
subst 7704 7706 237 7714 7716
refl 6192
law 7718
subst 7703 6192 237 7717 7719
subst 7701 6192 7685 7702 7720
refl 349
law 7722
subst 7700 237 7685 7721 7723
subst 7643 7686 7651 7699 7724
subst 7643 7651 7652 7684 7725
subst 7649 184 5 7650 7726
subst 7643 126 17 7648 7727
mp 1459 7641 7728
intro 7729
mp 7640 1451 7730
intro 7731
gen 7732
mp 187 7636 7733
intro 7734
dne 7735
mp 1462 1451 7736
intro 7737
= 103 104
= 1 7705
add0 17
law 7741
refl 6235
law 7743
subst 7740 6235 17 7742 7744
subst 7739 0 1 6152 7745
subst 4798 25 5 1451 7746
mp 37 1451 7747
intro 7748
dne 7749
mp 1462 1451 7750
intro 7751
mp 183 7738 7752
intro 7753
dne 7754
mp 1462 1451 7755
intro 7756
gen 7757
mp 98 1451 7758
intro 7759
dne 7760
intro 7761
intro 7762
gen 7763
gen 7764
mp 202 7634 7765
intro 7766
imp 177 80
= 8 159
imp 7769 80
all 7770
imp 7771 80
imp 7768 7772
all 7773
imp 197 7774
all 7775
imp 88 80
= 8 0
imp 7778 80
all 7779
imp 7780 80
imp 7777 7781
all 7782
ind 197
mp 88 1451 1474
intro 7785
dne 7786
intro 7787
gen 7788
mp 7783 7784 7789
= 25 237
imp 7791 80
all 7792
imp 7793 80
= 8 214
imp 7795 80
all 7796
imp 7797 80
spec 166 1 1451
spec 165 17 7799
imp 5409 80
imp 7801 5413
spec 7802 1 1451
= 215 6
imp 7804 80
all 7805
imp 7806 80
imp 5409 7807
spec 166 17 1451
spec 7808 1 7809
mp 112 7810 1451
subst 6273 184 5 7650 7811
mp 1462 1451 7812
intro 7813
mp 7591 7803 7814
mp 7058 7800 7815
subst 7798 184 5 7650 7816
mp 7794 1451 7817
intro 7818
gen 7819
mp 187 7636 7820
intro 7821
dne 7822
mp 7772 1451 7823
intro 7824
= 8 237
imp 7826 80
all 7827
imp 7828 80
spec 88 6 1451
subst 7829 0 1 6152 7830
mp 7772 1451 7831
intro 7832
mp 183 7825 7833
intro 7834
dne 7835
intro 7836
gen 7837
intro 7838
gen 7839
mp 7776 7790 7840
mp 198 7767 7841
intro 7842
= 184 0
imp 7844 80
= 6 184
imp 7846 80
all 7847
imp 7848 80
imp 7845 7849
imp 189 7850
all 7851
= 0 0
imp 7853 80
= 0 184
imp 7855 80
all 7856
imp 7857 80
imp 7854 7858
ind 189
mp 7853 1451 3207
intro 7861
dne 7862
intro 7863
mp 7859 7860 7864
= 184 184
spec 7847 1 1451
refl 184
law 7868
mp 7866 7867 7869
intro 7870
intro 7871
intro 7872
gen 7873
mp 7852 7865 7874
mp 190 7843 7875
intro 7876
mp 177 7616 1451
spec 101 1 1451
spec 100 5 7879
subst 6317 5 1 1451 6319
mp 1483 7880 7881
mp 195 7878 7882
mp 7613 7614 7883
intro 7884
intro 7885
gen 7886
gen 7887
mp 181 7877 7888
intro 7889
nz 1
law 7891
+ 5 184
= 7893 6233
+ 1 6
= 7895 6293
= 6 0
imp 7896 7897
+ 1 159
= 7899 13
= 159 5
imp 7900 7901
all 7902
spec 46 184 1451
spec 7903 0 7904
spec 7898 5 7905
+ 17 6
= 7907 1
+ 159 5
= 7909 1
= 1 6235
refl 6233
law 7912
subst 7911 6233 5 6239 7913
subst 7910 5 6233 7914 1451
+ 51 13
= 1 7909
+ 51 17
+ 7918 5
= 7919 1
+ 51 18
= 7921 1240
spec 6229 1 6230
refl 7693
law 7924
subst 7922 8 13 7923 7925
+ 7918 1
+ 51 25
= 7927 7928
spec 7695 5 7696
spec 7929 1 7930
subst 7920 7693 7916 7926 7931
= 7909 13
refl 7
law 7934
subst 7933 6 6226 6249 7935
subst 7910 7692 7916 7932 7936
subst 7917 7 7916 7937 7935
+ 5 1240
+ 17 6226
= 7940 1
+ 17 1240
= 7942 7928
+ 103 8
+ 5 104
= 7944 7945
all 7946
spec 34 5 1451
spec 7947 51 7948
spec 7943 1 7949
subst 7941 7693 7916 7926 7950
= 7907 25
refl 7893
law 7953
subst 7952 184 1240 6305 7954
subst 7908 7939 7916 7951 7955
subst 7908 7916 7 7938 7956
subst 7908 7 6233 7915 7957
mp 7894 7906 7958
mp 7844 7892 7959
mp 80 1451 7960
intro 7961
gen 7962
mp 170 1451 7963
intro 7964
dne 7965
intro 7966
gen 7967
mp 173 7890 7968
intro 7969
spec 6261 1 1451
+ 237 5
= 7972 184
subst 5383 25 5 1451 5385
subst 6317 5 25 7974 6319
= 7972 1
+ 51 42
s 25
s 126
= 1 7979
= 7979 1
+ 42 51
+ 1158 51
= 7983 1
+ 1 7918
= 7939 7693
spec 34 1 1451
spec 33 51 7987
spec 7986 17 7988
+ 1 6163
+ 5 6192
= 7991 8
= 104 1161
spec 15 17 1451
spec 7993 51 7994
refl 7990
law 7996
subst 7992 6163 7918 7995 7997
+ 1158 1
= 7999 7945
spec 23 1 1451
spec 22 17 8001
spec 8000 51 8002
subst 7984 7990 7985 7998 8003
subst 7984 7985 7977 7989 8004
s 42
= 1 7983
+ 42 0
s 8008
+ 1158 0
s 8010
= 8011 184
add0 42
law 8013
refl 8009
law 8015
subst 8012 8008 42 8014 8016
addS 42 0
law 8018
subst 7984 8009 8006 8017 8019
refl 7982
law 8021
subst 8007 7982 8006 8020 8022
= 7979 184
spec 7993 1 7994
refl 7978
law 8026
subst 8024 25 42 8025 8027
subst 7981 8006 7982 8023 8028
subst 7981 7982 7977 8005 8029
subst 7980 7978 7977 8030 8027
+ 7685 5
= 8032 1
+ 51 126
= 8034 1240
refl 7928
law 8036
subst 8035 25 42 8025 8037
= 7686 7659
spec 7695 17 7696
spec 8039 1 8040
subst 8033 7928 7977 8038 8041
= 7972 13
= 237 1
= 1 6192
= 6192 1
= 7706 184
refl 6236
law 8048
subst 8047 6235 17 7742 8049
addS 17 0
law 8051
subst 8046 6236 159 8050 8052
refl 6163
law 8054
subst 8045 6163 159 8053 8055
subst 8044 6163 7918 7995 8056
refl 160
law 8058
subst 8043 159 7918 8057 8059
subst 7976 7927 7977 8042 8060
subst 7976 7977 7978 8031 8061
subst 7973 25 5 7975 8062
mp 161 7971 8063
intro 8064
mp 6263 1451 8065
intro 8066
gen 8067
mp 98 1451 8068
intro 8069
dne 8070
intro 8071
gen 8072
gen 8073
mp 167 7970 8074
intro 8075
+ 104 5
= 8077 18
= 6170 104
= 5089 103
imp 8079 8080
+ 216 17
+ 8082 1
= 8083 8
= 8082 5
imp 8084 8085
all 8086
spec 40 104 1451
spec 8087 17 8088
spec 8081 5 8089
+ 5089 17
= 8091 1
+ 1 1158
+ 124 5
= 1 8094
= 8094 1
+ 5067 5
= 8097 1
+ 5 1161
spec 7947 1 7948
spec 32 103 8100
+ 17 5089
= 8102 25
refl 7945
law 8104
subst 8103 104 1161 7664 8105
+ 5067 1
+ 17 119
= 8107 8108
= 150 7944
all 8110
spec 23 5 1451
spec 8111 103 8112
spec 8109 1 8113
subst 8098 7945 8099 8106 8114
subst 8098 8099 8093 8101 8115
= 8094 13
spec 7662 5 7663
refl 150
law 8119
subst 8117 126 1158 8118 8120
subst 8096 7999 8093 8116 8121
subst 8095 150 8093 8122 8120
+ 1161 5
+ 4762 17
= 8125 1
+ 1 126
+ 5 124
= 8128 8
refl 8127
law 8130
subst 8129 126 1158 8118 8131
+ 4762 1
+ 5 119
= 8133 8134
spec 22 103 8001
spec 8135 5 8136
subst 8126 8127 8093 8132 8137
= 8091 42
refl 8077
law 8140
subst 8139 104 1161 7664 8141
subst 8092 8124 8093 8138 8142
subst 8092 8093 150 8123 8143
subst 8092 150 18 1451 8144
mp 8078 8090 8145
mp 105 5422 8146
intro 8147
mp 123 1451 8148
intro 8149
gen 8150
mp 153 1451 8151
intro 8152
dne 8153
intro 8154
gen 8155
gen 8156
gen 8157
mp 158 8076 8158
intro 8159
* 216 103
+ 8161 1
= 8162 137
imp 8163 80
all 8164
imp 8165 80
* 381 118
+ 8167 1
= 8168 8161
imp 8169 80
all 8170
imp 8171 80
* 5 103
* 118 1
+ 8173 8174
+ 8161 8175
= 8176 137
spec 8170 8175 1451
* 17 118
+ 8179 61
+ 8167 8180
= 8181 4619
+ 381 17
= 1 8183
refl 5086
law 8185
subst 8184 5086 118 1451 8186
subst 4615 118 5086 8187 4617
* 8183 5
+ 8179 8189
+ 8167 8190
* 8183 1
= 8191 8192
subst 3015 17 104 5443 3017
= 8191 1
* 1 216
* 103 216
+ 8173 8197
+ 8196 8198
+ 61 8199
* 5086 104
* 8183 5089
= 1 8202
= 8202 1
* 4780 1161
+ 17 381
* 8206 4762
= 8207 1
+ 61 8173
+ 8196 8197
+ 8209 8210
* 5 17
+ 8212 8179
* 5 381
* 118 381
+ 8214 8215
+ 8213 8216
= 8217 1
+ 8173 8210
+ 61 8219
+ 8179 8216
+ 8212 8221
+ 8212 1
= 8222 8223
+ 8214 1
+ 8179 8225
+ 8179 1
+ 8214 8227
= 8226 8228
+ 8197 8
+ 8197 1
+ 5 8231
= 8230 8232
all 8233
spec 34 8173 1451
spec 8234 8196 8235
spec 8229 8197 8236
refl 8220
law 8238
subst 8224 8219 8199 8237 8239
+ 8213 1
+ 8212 8227
= 8241 8242
* 17 103
+ 8244 5
+ 8245 1
+ 8244 8
= 8246 8247
all 8248
spec 23 61 1451
spec 8249 8173 8250
spec 8243 8210 8251
subst 8218 8220 8200 8240 8252
* 5 1161
* 216 1161
+ 8254 8255
* 17 4762
* 381 4762
+ 8257 8258
= 8259 1
+ 8209 8255
+ 8213 8258
= 8262 8241
= 8258 1
* 216 1
+ 8265 8161
* 381 5
+ 8267 8167
= 8268 1
+ 8196 8161
+ 8214 8167
= 8271 8225
* 381 1
* 1 381
= 8273 8274
spec 63 216 1451
spec 8275 103 8276
refl 8270
law 8278
subst 8272 8161 8197 8277 8279
+ 1 8167
= 8268 8281
spec 8275 1 8276
refl 8266
law 8284
subst 8282 8265 8196 8283 8285
subst 8269 8270 8210 8280 8286
* 381 8
+ 8267 8273
= 8288 8289
* 639 8
* 639 5
* 639 1
+ 8292 8293
= 8291 8294
all 8295
spec 71 216 1451
spec 8296 1 8297
spec 8290 103 8298
subst 8264 8266 8210 8287 8299
refl 8261
law 8301
subst 8263 8255 8210 8300 8302
+ 1 8258
= 8259 8304
= 8257 1
+ 56 8173
+ 66 8179
+ 1 8179
= 8308 8309
* 1 17
= 67 8311
spec 63 5 1451
spec 8312 1 8313
refl 8307
law 8315
subst 8310 56 61 8314 8316
* 103 8
+ 139 2553
= 8318 8319
all 8320
spec 71 5 1451
spec 8321 1 8322
spec 69 103 8323
subst 8306 8307 8209 8317 8324
refl 8256
law 8326
subst 8305 8254 8209 8325 8327
subst 8260 8261 8211 8303 8328
* 8206 1
+ 67 8273
= 8330 8331
* 126 1
+ 2553 56
= 8333 8334
all 8335
spec 77 5 1451
spec 8336 216 8337
spec 8332 1161 8338
subst 8208 8256 8211 8329 8339
subst 8208 8211 8200 8253 8340
* 4780 104
* 8206 5089
= 8343 8330
refl 8342
law 8345
subst 8344 104 1161 7664 8346
* 1 5089
= 8202 8348
+ 1 381
= 3067 8350
spec 15 216 1451
spec 8351 5 8352
refl 8201
law 8354
subst 8349 5086 4780 8353 8355
subst 8204 8342 8205 8347 8356
subst 8204 8205 8200 8341 8357
subst 8203 8201 8200 8358 8355
+ 8196 8173
+ 61 8360
+ 8197 8361
+ 8214 8179
+ 8212 8363
+ 8215 8364
= 8365 1
+ 8197 8360
+ 61 8367
+ 8215 8363
+ 8212 8369
= 8370 8223
= 8369 1
+ 8197 8173
+ 8196 8373
+ 8215 8179
+ 8214 8375
= 8376 8225
+ 8215 1
+ 1 8215
= 8378 8379
spec 15 8197 1451
spec 8380 8173 8381
refl 8374
law 8383
subst 8377 8373 8198 8382 8384
+ 8215 8225
+ 8214 8378
= 8386 8387
* 216 639
+ 8389 8
+ 8389 1
+ 5 8391
= 8390 8392
all 8393
spec 34 8197 1451
spec 8394 8196 8395
spec 8388 8173 8396
subst 8372 8374 8199 8385 8397
refl 8368
law 8399
subst 8371 8367 8199 8398 8400
+ 8215 8223
+ 8212 8378
= 8402 8403
spec 8394 61 8395
spec 8404 8360 8405
subst 8366 8368 8200 8401 8406
* 5086 1
+ 8173 8408
+ 8197 8409
+ 8215 8190
= 8411 8378
= 8190 1
+ 61 8196
+ 8173 8414
+ 8212 8214
+ 8179 8416
= 8417 1
+ 8173 8196
+ 61 8419
+ 8179 8214
+ 8212 8421
= 8422 8223
= 8227 8309
spec 15 8173 1451
spec 8424 8196 8425
refl 8420
law 8427
subst 8423 8419 8360 8426 8428
+ 8179 8223
= 8430 8242
spec 8234 61 8235
spec 8431 8196 8432
subst 8418 8420 8361 8429 8433
= 8190 8227
= 8189 1
* 4780 1
* 8206 5
= 8438 1
+ 56 8265
+ 66 8267
= 8441 1
+ 61 8265
+ 8212 8267
= 8444 8223
refl 8443
law 8446
subst 8445 8265 8196 8283 8447
+ 1 8267
= 8441 8449
refl 8440
law 8451
subst 8450 56 61 8314 8452
subst 8442 8443 8414 8448 8453
spec 8332 1 8338
subst 8439 8440 8414 8454 8455
= 8189 61
refl 8408
law 8458
subst 8457 5086 4780 8353 8459
subst 8436 8437 8414 8456 8460
refl 8409
law 8462
subst 8435 8408 8414 8461 8463
subst 8413 8415 8361 8434 8464
refl 8410
law 8466
subst 8412 8409 8361 8465 8467
+ 1 8190
= 8191 8469
+ 8161 8409
refl 8471
law 8472
subst 8470 8161 8197 8277 8473
subst 8195 8410 8362 8468 8474
subst 8195 8362 8200 8407 8475
subst 8195 8200 8201 8359 8476
subst 8193 104 17 8194 8477
subst 8182 5086 118 8188 8478
mp 8177 8178 8479
intro 8480
mp 8172 1451 8481
intro 8482
gen 8483
mp 107 1451 8484
intro 8485
dne 8486
mp 8166 1451 8487
intro 8488
gen 8489
mp 122 1451 8490
intro 8491
dne 8492
intro 8493
intro 8494
gen 8495
gen 8496
gen 8497
gen 8498
mp 149 8160 8499
intro 8500
+ 216 103
+ 8502 1
= 8503 124
imp 8504 80
all 8505
imp 8506 80
+ 381 118
+ 8508 1
= 8509 8502
imp 8510 80
all 8511
imp 8512 80
+ 8502 8
= 8514 124
spec 8511 8 1451
+ 8508 18
= 8517 1161
+ 8183 1
= 8517 8519
= 8517 1
+ 5 5070
+ 1 8522
+ 5086 104
+ 8183 5089
= 1 8525
= 8525 1
+ 4780 1161
+ 8206 4762
= 8529 1
+ 1 5070
+ 5 8531
spec 32 5070 8100
+ 216 1161
+ 5 8534
+ 381 4762
+ 17 8536
= 8537 25
= 8536 1
+ 1 8502
+ 5 8508
= 8541 8
spec 8351 103 8352
refl 8540
law 8544
subst 8542 8502 5070 8543 8545
+ 381 8
+ 5 3067
= 8547 8548
+ 639 8
+ 5 5772
= 8550 8551
all 8552
spec 34 216 1451
spec 8553 1 8554
spec 8549 103 8555
subst 8539 8540 8531 8546 8556
refl 8535
law 8558
subst 8538 8534 8531 8557 8559
+ 8206 1
+ 17 3067
= 8561 8562
spec 8111 216 8112
spec 8563 1161 8564
subst 8530 8535 8532 8560 8565
subst 8530 8532 8523 8533 8566
+ 4780 104
+ 8206 5089
= 8569 8561
refl 8568
law 8571
subst 8570 104 1161 7664 8572
+ 1 5089
= 8525 8574
refl 8524
law 8576
subst 8575 5086 4780 8353 8577
subst 8527 8568 8528 8573 8578
subst 8527 8528 8523 8567 8579
subst 8526 8524 8523 8580 8577
+ 5070 13
+ 5076 420
= 8583 1
+ 1 4780
+ 103 8585
+ 5 8206
+ 118 8587
= 8588 1
+ 103 4780
+ 1 8590
+ 118 8206
+ 5 8592
= 8593 8
+ 118 25
= 8595 8108
spec 7674 5 7675
spec 8596 216 8597
refl 8591
law 8599
subst 8594 8590 8522 8598 8600
+ 118 8
= 8602 8134
spec 7674 1 7675
spec 8603 4780 8604
subst 8589 8591 8523 8601 8605
+ 216 13
+ 103 8607
+ 381 420
+ 118 8609
= 8610 119
= 8609 1
+ 1 5086
+ 5 8183
= 8614 8
refl 8613
law 8616
subst 8615 5086 4780 8353 8617
spec 8549 5 8555
subst 8612 8613 8585 8618 8619
refl 8608
law 8621
subst 8611 8607 8585 8620 8622
+ 5076 1
+ 118 3067
= 8624 8625
+ 5086 1
= 8627 7671
all 8628
spec 23 103 1451
spec 8629 216 8630
spec 8626 13 8631
subst 8584 8608 8586 8623 8632
subst 8584 8586 8523 8606 8633
+ 5070 8
+ 5076 18
= 8636 8624
refl 8635
law 8638
subst 8637 8 13 7923 8639
+ 1 18
= 8517 8641
refl 8514
law 8643
subst 8642 8502 5070 8543 8644
subst 8521 8635 8582 8640 8645
subst 8521 8582 8523 8634 8646
subst 8521 8523 8524 8581 8647
subst 8520 104 17 8194 8648
subst 8518 5086 118 8188 8649
mp 8515 8516 8650
intro 8651
mp 8513 1451 8652
intro 8653
gen 8654
mp 107 1451 8655
intro 8656
dne 8657
mp 8507 1451 8658
intro 8659
gen 8660
mp 122 1451 8661
intro 8662
dne 8663
intro 8664
intro 8665
gen 8666
gen 8667
gen 8668
gen 8669
mp 136 8501 8670
intro 8671
= 3058 103
imp 8673 80
all 8674
imp 8675 80
= 8602 17
spec 8674 8 1451
+ 216 18
= 8679 1
= 8679 13
= 1 8082
refl 5089
law 8683
subst 8682 5089 103 1451 8684
subst 2366 103 5089 8685 4759
+ 1 4762
+ 8082 5
= 1 8688
= 8688 1
+ 5073 5
= 8691 1
+ 5 4765
spec 32 118 8100
+ 17 5086
= 8695 25
= 3058 4783
spec 15 118 1451
spec 8697 1 8698
refl 8134
law 8700
subst 8696 119 4765 8699 8701
+ 5073 1
+ 17 3058
= 8703 8704
spec 8111 118 8112
spec 8705 1 8706
subst 8692 8134 8693 8702 8707
subst 8692 8693 8687 8694 8708
= 8688 13
spec 8697 5 8698
refl 6170
law 8712
subst 8710 5089 4762 8711 8713
subst 8690 8133 8687 8709 8714
subst 8689 6170 8687 8715 8713
+ 118 13
+ 216 420
= 8718 1
+ 5 8082
= 8720 8
refl 8574
law 8722
subst 8721 5089 4762 8711 8723
all 8549
spec 34 118 1451
spec 8725 1 8726
spec 7673 5 8727
subst 8719 8574 8687 8724 8728
= 8679 3058
refl 8602
law 8731
subst 8730 8 13 7923 8732
subst 8680 8717 8687 8729 8733
subst 8680 8687 6170 8716 8734
subst 8681 5089 103 8686 8735
subst 8680 104 17 8194 8736
mp 8677 8678 8737
intro 8738
mp 8676 1451 8739
intro 8740
gen 8741
mp 107 1451 8742
intro 8743
dne 8744
mp 6178 1451 8745
intro 8746
gen 8747
mp 107 1451 8748
intro 8749
dne 8750
intro 8751
intro 8752
gen 8753
gen 8754
gen 8755
mp 117 8672 8756
intro 8757
= 6233 1
spec 97 0 1451
= 6235 1
subst 8761 5 1 1451 6239
mp 8759 8760 8762
intro 8763
intro 8764
gen 8765
gen 8766
mp 102 8758 8767
intro 8768
= 6204 184
spec 91 51 1451
= 1 6
subst 8772 184 1240 6305 7869
subst 6292 1240 184 8773 6288
mp 8770 8771 8774
intro 8775
gen 8776
mp 94 8769 8777
intro 8778
spec 86 1 1451
spec 3 1 1451
mp 3 8780 8781
intro 8782
gen 8783
mp 89 8779 8784
intro 8785
= 6293 1
spec 81 0 1451
mp 8787 8788 6297
intro 8789
gen 8790
mp 84 8786 8791
intro 8792
* 5381 5
= 8794 1
* 1 18
* 5 5381
= 8797 1
+ 8311 61
+ 8173 8212
= 8800 1
+ 67 61
+ 139 8212
+ 139 1
= 8803 8804
spec 63 1 1451
spec 62 5 8806
refl 8802
law 8808
subst 8805 61 56 8807 8809
+ 1 8212
= 8800 8811
spec 62 17 8806
refl 8799
law 8814
subst 8812 8311 67 8813 8815
subst 8801 8802 74 8810 8816
* 5 104
+ 8173 56
= 8818 8819
spec 71 1 1451
spec 70 17 8821
spec 8820 5 8822
subst 8798 8799 74 8817 8823
* 5381 1
* 1 5381
= 8825 8826
spec 63 18 1451
spec 8827 1 8828
subst 8795 8796 74 8824 8829
gen 8830
gen 8831
gen 8832
mp 78 8793 8833
intro 8834
* 17 7893
* 17 184
+ 66 8837
= 8836 8838
imp 69 8839
all 8840
* 5 6293
* 5 0
+ 56 8843
= 8842 8844
ind 69
* 17 6233
= 8847 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 8851 8852
* 17 0
= 1 8854
refl 8843
law 8856
subst 8855 8843 0 6154 8857
refl 8850
law 8859
subst 8853 0 8843 8858 8860
= 1 8851
add0 56
law 8863
subst 8862 8850 56 8864 8860
subst 8849 8850 8844 8861 8865
= 8847 67
refl 8842
law 8868
subst 8867 6293 1 6297 8869
subst 8848 56 8844 8866 8870
mp 8845 8846 8871
* 103 7907
= 8873 1
* 17 9
s 18
* 103 8876
= 8877 1
+ 65 17
* 103 18
+ 8880 103
= 8881 1
+ 68 17
+ 4612 139
+ 8884 103
= 8885 1
+ 67 17
+ 66 8887
+ 139 103
+ 4612 8889
+ 4612 1
= 8890 8891
* 103 6
= 1 8893
mulS 17 1
law 8895
refl 8837
law 8897
subst 8894 8837 8887 8896 8898
refl 8888
law 8900
subst 8892 8887 8837 8899 8901
+ 8884 1
+ 4612 8804
= 8903 8904
+ 4613 5
+ 8906 1
+ 4613 8
= 8907 8908
all 8909
spec 23 66 1451
spec 8910 67 8911
spec 8905 17 8912
subst 8886 8888 8838 8902 8913
= 8881 1161
refl 8879
law 8916
subst 8915 65 68 1451 8917
subst 8882 8883 8838 8914 8918
mulS 17 8
law 8920
subst 8878 8879 8838 8919 8921
= 8873 2553
addS 5 1
law 8924
refl 8836
law 8926
subst 8923 7893 9 8925 8927
subst 8874 8875 8838 8922 8928
intro 8929
gen 8930
mp 8841 8872 8931
gen 8932
gen 8933
mp 72 8835 8934
intro 8935
* 5 184
* 184 5
= 8937 8938
imp 62 8939
all 8940
* 1 0
= 8942 48
ind 62
= 8843 1
* 0 5
= 1 8946
refl 48
law 8948
subst 8947 48 0 6321 8949
mul0 1
law 8951
subst 8945 0 48 8950 8952
mp 8943 8944 8953
* 17 6
= 8955 1
+ 56 5
+ 66 17
= 8958 1
+ 61 5
* 6 17
= 1 8961
spec 59 1 1451
spec 58 5 8963
refl 8938
law 8965
subst 8962 8938 8960 8964 8966
= 8958 42
refl 8957
law 8969
subst 8968 56 61 1451 8970
subst 8959 8960 8938 8967 8971
mulS 5 1
law 8973
subst 8956 8957 8938 8972 8974
intro 8975
gen 8976
mp 8941 8954 8977
gen 8978
mp 64 8936 8979
intro 8980
* 6 184
+ 8937 184
= 8982 8983
imp 58 8984
all 8985
* 184 0
+ 8942 0
= 8987 8988
ind 58
* 6 0
= 8991 1
+ 8843 0
= 1 8993
add0 8942
law 8995
refl 8988
law 8997
subst 8994 8988 8942 8996 8998
= 1 8843
refl 8942
law 9001
subst 9000 8942 0 8952 9002
subst 3177 8942 8988 8999 9003
mul0 184
law 9005
subst 8992 0 8988 9004 9006
mp 8989 8990 9007
* 159 6
= 9009 1
+ 55 6
* 159 5
+ 9012 159
= 9013 1
+ 57 6
+ 66 5
+ 9016 159
= 9017 1
+ 57 5
s 9019
+ 9016 17
s 9021
= 9022 1
+ 8957 1
s 9024
+ 8958 5
s 9026
= 9027 1
+ 8957 184
+ 8958 6
= 9030 7895
= 1 8955
refl 8937
law 9033
subst 9032 8937 8957 8974 9034
refl 9029
law 9036
subst 9031 8957 8937 9035 9037
= 1 9030
addS 8957 1
law 9040
subst 9039 9029 9025 9041 9037
subst 9028 9029 8983 9038 9042
= 9022 184
+ 9016 1
+ 8852 5
= 9045 9046
+ 4612 5
+ 9048 1
+ 8891 5
= 9049 9050
all 9051
spec 29 56 1451
spec 9052 1 9053
spec 9047 5 9054
refl 9020
law 9056
subst 9044 9019 9024 9055 9057
subst 9023 9025 8983 9043 9058
addS 57 5
law 9060
subst 9018 9020 8983 9059 9061
= 9013 7899
refl 9011
law 9064
subst 9063 55 57 1451 9065
subst 9014 9015 8983 9062 9066
mulS 6 1
law 9068
subst 9010 9011 8983 9067 9069
intro 9070
gen 9071
mp 8986 9008 9072
gen 9073
mp 60 8981 9074
intro 9075
* 51 184
= 9077 184
imp 53 9078
all 9079
* 51 0
= 9081 0
ind 53
mul0 51
law 9084
mp 9082 9083 9085
* 51 6
= 9087 1
+ 52 51
+ 334 51
= 9090 1
+ 52 0
s 9092
+ 334 0
s 9094
= 9095 1
s 52
= 335 184
refl 9097
law 9099
subst 9098 52 1 1451 9100
= 9095 184
add0 52
law 9103
refl 9093
law 9105
subst 9102 9092 52 9104 9106
subst 9096 9097 184 9101 9107
addS 52 0
law 9109
subst 9091 9093 184 9108 9110
mulS 51 1
law 9112
subst 9088 9089 184 9111 9113
intro 9114
gen 9115
mp 9080 9086 9116
mp 54 9076 9117
intro 9118
* 0 184
= 9120 0
imp 49 9121
all 9122
* 0 0
= 9124 0
ind 49
mul0 0
law 9127
mp 9125 9126 9128
* 0 6
= 9130 1
+ 48 0
+ 8946 0
= 9133 1
add0 48
law 9135
subst 9134 48 0 1451 9136
mulS 0 1
law 9138
subst 9131 9132 0 9137 9139
intro 9140
gen 9141
mp 9123 9129 9142
mp 50 9119 9143
intro 9144
= 104 25
imp 9146 4017
= 119 8
= 118 5
imp 9148 9149
all 9150
spec 40 17 1451
spec 9151 5 9152
spec 9147 1 9153
spec 14 5 6287
subst 1159 13 8 9155 1451
subst 5395 42 8 9156 8025
mp 36 9154 9157
intro 9158
gen 9159
gen 9160
gen 9161
mp 47 9145 9162
intro 9163
+ 17 184
= 9165 7893
imp 9166 37
imp 38 9167
all 9168
= 6233 6293
imp 9170 95
ind 38
subst 8761 6293 1 6297 1451
subst 2692 6233 1 9173 7914
intro 9174
mp 9171 9172 9175
= 7978 9
inj 25 8
law 9178
+ 103 6
= 9180 1
subst 9181 7893 9 8925 1451
= 1 9180
addS 17 1
law 9184
refl 9165
law 9186
subst 9183 9165 7978 9185 9187
subst 7981 9165 9 9182 9188
mp 9177 9179 9189
mp 36 1451 9190
intro 9191
intro 9192
gen 9193
mp 9169 9176 9194
gen 9195
gen 9196
mp 41 9164 9197
intro 9198
+ 103 18
= 9200 1
+ 5381 5
= 9202 1
+ 420 1
+ 17 103
+ 9205 1
+ 17 104
= 9206 9207
spec 8111 17 8112
spec 9208 1 9209
= 9202 13
spec 7993 5 7994
refl 19
law 9213
subst 9211 18 420 9212 9214
subst 9203 9204 31 9210 9215
= 1 9202
+ 5381 1
+ 103 25
= 9218 9219
= 6170 8602
all 9221
spec 23 17 1451
spec 9222 5 9223
spec 9220 1 9224
subst 9217 19 20 9225 9214
subst 9201 19 31 9216 9226
gen 9227
gen 9228
gen 9229
mp 35 9199 9230
intro 9231
+ 17 13
+ 126 17
= 1 9234
spec 9222 1 9223
spec 8110 5 9236
refl 26
law 9238
subst 9235 26 9233 9237 9239
= 9200 104
refl 20
law 9242
subst 9241 8 13 7923 9243
subst 9201 9233 26 9240 9244
subst 9203 20 26 9245 9225
gen 9246
gen 9247
gen 9248
mp 30 9232 9249
intro 9250
+ 18 184
+ 17 7893
= 9252 9253
imp 21 9254
all 9255
+ 8 0
+ 5 6293
= 9257 9258
ind 21
+ 18 0
= 9261 1
= 1 6233
refl 6293
law 9264
subst 9263 6293 1 6297 9265
refl 8
law 9267
subst 5373 1 6293 9266 9268
add0 8
law 9270
subst 9262 8 9258 9269 9271
mp 9259 9260 9272
+ 5381 6
= 9274 1
s 19
s 9202
= 9277 1
s 20
s 9200
= 9280 1
+ 17 9
+ 103 8876
= 9283 104
= 1 7907
subst 9285 7893 9 8925 7954
refl 9282
law 9287
subst 9284 9 7893 9286 9288
= 1 9283
addS 17 8
law 9291
subst 9290 9282 9279 9292 9288
subst 9281 9282 9253 9289 9293
= 9277 184
refl 9276
law 9296
subst 9295 19 20 1451 9297
subst 9278 9279 9253 9294 9298
addS 18 1
law 9300
subst 9275 9276 9253 9299 9301
intro 9302
gen 9303
mp 9256 9273 9304
gen 9305
gen 9306
mp 24 9251 9307
intro 9308
+ 184 5
= 7893 9310
imp 14 9311
all 9312
= 6293 2
ind 14
+ 0 5
= 1 9316
refl 2
law 9318
subst 9317 2 1 8781 9319
subst 8759 1 2 9320 6297
mp 9314 9315 9321
= 8876 1
s 13
+ 6 17
= 1 9325
spec 11 1 1451
spec 10 5 9327
refl 9310
law 9329
subst 9326 9310 9324 9328 9330
= 8876 184
refl 9
law 9333
subst 9332 8 13 1451 9334
subst 9323 9324 9310 9331 9335
subst 7908 9 9310 9336 8925
intro 9337
gen 9338
mp 9313 9322 9339
gen 9340
mp 16 9309 9341
intro 9342
+ 6 184
s 7893
= 9344 9345
imp 10 9346
all 9347
+ 184 0
= 9349 6294
ind 10
+ 6 0
= 9352 1
subst 7846 1 6293 9266 7869
add0 184
law 9355
subst 9353 184 6294 9354 9356
mp 9350 9351 9357
+ 159 6
= 9359 1
s 7
s 7909
= 9362 1
s 9
s 8876
= 9365 184
refl 9364
law 9367
subst 9366 9 7893 9286 9368
= 9362 184
refl 9361
law 9371
subst 9370 7 9 1451 9372
subst 9363 9364 9345 9369 9373
addS 6 1
law 9375
subst 9360 9361 9345 9374 9376
intro 9377
gen 9378
mp 9348 9358 9379
gen 9380
mp 12 9343 9381
intro 9382
+ 0 184
= 9384 184
imp 3 9385
all 9386
+ 0 0
= 9388 0
ind 3
add0 0
law 9391
mp 9389 9390 9392
+ 0 6
= 9394 1
s 2
s 9316
= 9397 184
refl 9396
law 9399
subst 9398 2 1 1451 9400
addS 0 1
law 9402
subst 9395 9396 184 9401 9403
intro 9404
gen 9405
mp 9387 9393 9406
mp 4 9383 9407"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)) → False)) → False) → False)) → False) → (((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + 0)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n4) * n1))) + n11)) → False)) → False) → False)) → False) → (((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + 0)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n4) * n1))) + n11)) → False)) → False) → False)) → False) → (((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))) → ((n3 = 0) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)))) ∧ ((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))))))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))) → (((((n3 = 0) → False) → (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + 0)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n4) * n1))) + n11)))) ∧ ((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → False)))) → ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + 0)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n4) * n1))) + n11)))) ∧ ((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → False))) ∧ (n3 = 0))) → False)))))) :=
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
