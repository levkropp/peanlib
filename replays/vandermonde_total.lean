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
imp 209 9
all 210
imp 211 9
all 212
all 213
all 214"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 7 0
imp 233 89
all 234
imp 235 89
s 112
* 237 127
s 238
= 169 239
imp 240 89
all 241
imp 242 89
v n5
* 1 239
+ 245 17
= 244 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 243 251
imp 252 89
+ 237 1
s 244
* 255 5
s 256
= 254 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 112
= 17 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
v n6
= 7 271
imp 272 89
all 273
imp 274 89
v n13
* 255 276
s 277
= 169 278
imp 279 89
all 280
imp 281 89
v n14
* 1 278
+ 284 17
= 283 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 282 290
imp 291 89
v n10
s 293
* 294 276
s 295
= 7 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 5
= 283 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
+ 5 17
= 310 1
imp 311 89
= 42 5
imp 312 313
imp 314 89
imp 309 315
imp 316 89
imp 317 89
imp 292 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
s 69
+ 327 1
s 237
* 329 127
s 330
= 328 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 69
= 244 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
imp 344 89
imp 326 345
imp 346 89
imp 347 89
imp 253 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 275 356
all 357
imp 358 89
imp 270 359
imp 360 89
imp 361 89
imp 232 362
imp 363 89
imp 364 89
all 365
imp 366 89
imp 367 89
all 368
imp 369 89
imp 370 345
imp 371 89
imp 372 89
imp 253 373
imp 374 89
imp 375 89
all 376
imp 377 89
imp 378 89
all 379
imp 380 89
imp 236 381
all 382
imp 383 89
imp 232 384
imp 385 89
imp 386 89
imp 232 387
imp 388 89
imp 389 89
all 390
imp 391 89
imp 392 89
all 393
imp 394 89
all 395
all 396
v n9
* 255 398
s 399
= 169 400
imp 401 89
all 402
imp 403 89
* 1 400
+ 405 17
= 293 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 404 411
imp 412 89
v n8
s 414
* 415 398
s 416
= 7 417
imp 418 89
all 419
imp 420 89
* 1 417
+ 422 5
= 293 423
imp 424 89
all 425
imp 426 89
imp 427 89
imp 421 428
imp 429 89
imp 430 315
imp 431 89
imp 432 89
imp 413 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 89
all 439
imp 440 89
imp 441 345
imp 442 89
imp 443 89
imp 253 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 236 452
all 453
imp 454 89
imp 232 455
imp 456 89
imp 457 89
imp 232 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
all 468
+ 51 1
= 470 6
imp 471 89
all 472
imp 473 89
all 474
= 7 237
imp 476 89
all 477
imp 478 89
* 237 1
+ 480 5
= 481 17
imp 482 89
all 483
imp 484 89
imp 485 89
imp 479 486
imp 487 89
imp 488 89
all 489
imp 490 89
all 491
all 492
* 168 112
s 494
= 7 495
imp 496 89
all 497
imp 498 89
* 495 1
+ 500 5
= 501 127
imp 502 89
all 503
imp 504 89
imp 505 89
imp 499 506
imp 507 89
* 1 495
+ 509 5
= 127 510
imp 511 89
all 512
imp 513 89
imp 514 89
imp 499 515
imp 516 89
imp 508 517
all 518
all 519
all 520
all 521
imp 517 89
all 523
imp 524 89
all 525
all 526
all 527
imp 106 201
imp 529 89
all 530
imp 531 89
all 532
all 533
s 127
* 535 271
s 536
= 169 537
imp 538 89
all 539
imp 540 89
v n7
* 1 537
+ 543 17
= 542 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 541 549
imp 550 89
* 255 271
s 552
= 7 553
imp 554 89
all 555
imp 556 89
* 1 553
+ 558 5
= 542 559
imp 560 89
all 561
imp 562 89
imp 563 89
imp 557 564
imp 565 89
imp 566 315
imp 567 89
imp 568 89
imp 551 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
all 580
all 581
all 582
all 583
= 470 17
imp 585 89
all 586
imp 587 89
= 470 5
imp 589 89
all 590
imp 591 89
= 470 69
imp 593 89
all 594
imp 595 89
imp 592 596
imp 588 597
all 598
all 599
* 112 1
= 601 17
imp 602 89
all 603
imp 604 89
= 601 69
imp 606 89
all 607
imp 608 89
imp 605 609
all 610
all 611
all 612
imp 173 108
all 614
all 615
= 25 69
imp 617 89
all 618
imp 619 89
imp 592 620
all 621
all 622
= 8 112
imp 624 89
all 625
imp 626 89
= 59 17
imp 628 89
all 629
imp 630 89
imp 627 631
imp 592 632
all 633
imp 121 89
imp 634 635
imp 636 89
imp 637 89
imp 592 638
imp 639 89
imp 640 89
all 641
imp 642 89
all 643
all 644
imp 592 197
all 646
* 5 5
* 5 648
s 649
= 58 650
imp 651 89
all 652
imp 653 89
imp 592 654
all 655
* 112 17
* 657 59
* 148 70
= 658 659
all 660
all 661
all 662
all 663
= 470 127
imp 665 89
all 666
imp 667 89
= 8 127
imp 669 89
all 670
imp 671 89
= 59 244
imp 673 89
all 674
imp 675 89
imp 672 676
imp 592 677
all 678
= 25 112
imp 680 89
all 681
imp 682 89
= 7 17
imp 684 89
all 685
imp 686 89
* 168 244
s 688
* 689 5
* 237 244
s 691
* 692 1
s 693
= 690 694
imp 695 89
all 696
imp 697 89
imp 698 89
all 699
imp 700 89
imp 687 701
imp 683 702
imp 679 703
imp 668 704
all 705
all 706
all 707
all 708
s 70
* 5 710
+ 711 1
* 17 712
s 713
* 327 710
= 714 715
all 716
all 717
all 718
= 59 112
imp 720 89
all 721
imp 722 89
imp 204 723
imp 592 724
all 725
= 7 112
imp 727 89
all 728
imp 729 89
* 6 127
s 731
* 732 1
* 239 17
s 734
= 733 735
imp 736 89
all 737
imp 738 89
imp 730 739
all 740
imp 741 89
all 742
imp 743 89
imp 726 744
imp 588 745
all 746
all 747
s 480
+ 657 5
* 749 750
+ 17 751
* 1 750
+ 753 17
* 754 237
+ 755 5
= 752 756
all 757
all 758
all 759
all 760
* 239 1
= 762 5
imp 763 89
all 764
imp 765 89
+ 244 5
= 767 246
imp 768 89
all 769
imp 770 89
imp 771 89
imp 243 772
imp 773 89
imp 766 774
imp 253 775
all 776
all 777
all 778
all 779
all 780
= 470 112
imp 782 89
all 783
imp 784 89
= 59 127
imp 786 89
all 787
imp 788 89
imp 627 789
imp 592 790
all 791
= 5 246
imp 793 89
all 794
imp 795 89
imp 796 89
imp 243 797
imp 798 89
= 169 244
imp 800 89
all 801
imp 802 89
* 168 271
s 804
= 7 805
imp 806 89
all 807
imp 808 89
* 1 805
+ 810 5
= 542 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 809 816
imp 817 89
= 112 811
imp 819 89
all 820
imp 821 89
imp 822 89
imp 809 823
imp 824 89
imp 818 825
imp 803 826
all 827
all 828
imp 829 89
imp 799 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 627 835
imp 792 836
imp 785 837
all 838
all 839
all 840
all 841
imp 517 672
all 843
all 844
all 845
all 846
imp 200 687
all 848
all 849
+ 535 1
= 851 255
imp 852 89
all 853
imp 854 89
* 535 5
+ 856 112
= 857 244
* 535 1
+ 859 17
= 860 244
imp 861 204
imp 858 862
imp 855 863
all 864
all 865
all 866
all 867
all 868
all 869
= 169 237
imp 871 89
all 872
imp 873 89
+ 480 17
= 875 127
imp 876 89
all 877
imp 878 89
imp 879 89
imp 874 880
imp 881 89
= 481 127
imp 883 89
all 884
imp 885 89
imp 886 89
imp 479 887
imp 888 89
imp 889 104
imp 882 890
all 891
all 892
all 893
all 894
imp 517 508
all 896
all 897
all 898
all 899
= 7 239
imp 901 89
all 902
imp 903 89
+ 245 5
= 244 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
imp 912 104
imp 253 913
all 914
all 915
all 916
all 917
all 918
= 128 5
imp 920 89
all 921
imp 922 89
* 168 127
s 924
= 7 925
imp 926 89
all 927
imp 928 89
* 1 925
+ 930 5
= 112 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 929 936
imp 937 89
imp 818 938
imp 803 939
all 940
all 941
imp 942 89
all 943
imp 944 89
imp 923 945
imp 634 946
imp 592 947
all 948
all 949
all 950
all 951
s 856
= 254 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
= 169 271
imp 967 89
all 968
imp 969 89
* 168 542
s 971
= 7 972
imp 973 89
all 974
imp 975 89
* 1 972
+ 977 5
= 414 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 976 983
imp 984 89
imp 985 517
imp 970 986
all 987
all 988
imp 989 89
imp 966 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
all 998
all 999
all 1000
all 1001
= 851 257
imp 1003 89
all 1004
imp 1005 89
+ 262 127
= 17 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1006 1012
imp 1013 89
v n12
* 255 1015
s 1016
= 169 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 17
= 276 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
v n11
s 1031
* 1032 1015
s 1033
= 7 1034
imp 1035 89
all 1036
imp 1037 89
* 1 1034
+ 1039 5
= 276 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1038 1045
imp 1046 89
imp 1047 315
imp 1048 89
imp 1049 89
imp 1030 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 345
imp 1059 89
imp 1060 89
imp 253 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 275 1069
all 1070
imp 1071 89
imp 1014 1072
imp 1073 89
imp 1074 89
imp 232 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
* 255 542
s 1084
= 169 1085
imp 1086 89
all 1087
imp 1088 89
* 1 1085
+ 1090 17
= 414 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1089 1096
imp 1097 89
s 271
* 1099 542
s 1100
= 7 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 5
= 414 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 315
imp 1115 89
imp 1116 89
imp 1098 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
* 127 112
s 1126
+ 1127 1
s 255
* 1129 5
s 1130
= 1128 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1126
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
= 7 1099
imp 1145 89
all 1146
imp 1147 89
imp 1148 1069
all 1149
imp 1150 89
imp 1144 1151
imp 1152 89
imp 1153 89
imp 232 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1125 1162
imp 1083 1163
all 1164
all 1165
all 1166
all 1167
all 1168
all 1169
= 7 244
imp 1171 89
all 1172
imp 1173 89
* 255 1031
s 1175
= 169 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 17
= 1015 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
* 294 1031
s 1190
= 7 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 5
= 1015 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
imp 1204 315
imp 1205 89
imp 1206 89
imp 1189 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 345
imp 1216 89
imp 1217 89
imp 253 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1174 1226
all 1227
imp 1228 89
imp 966 1229
imp 1230 89
imp 1231 89
imp 232 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
all 1243
all 1244
all 1245
all 1246
v n16
* 255 1248
s 1249
= 169 1250
imp 1251 89
all 1252
imp 1253 89
v n17
* 1 1250
+ 1256 17
= 1255 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1254 1262
imp 1263 89
* 294 1248
s 1265
= 7 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 5
= 1255 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 315
imp 1280 89
imp 1281 89
imp 1264 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 345
imp 1291 89
imp 1292 89
imp 253 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 275 1301
all 1302
imp 1303 89
imp 270 1304
imp 1305 89
imp 1306 89
imp 232 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 345
imp 1316 89
imp 1317 89
imp 253 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 275 1326
all 1327
imp 1328 89
imp 1014 1329
imp 1330 89
imp 1331 89
imp 232 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 275 1226
all 1341
imp 1342 89
imp 270 1343
imp 1344 89
imp 1345 89
imp 232 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1148 1326
all 1355
imp 1356 89
imp 1144 1357
imp 1358 89
imp 1359 89
imp 232 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1354 1368
imp 1340 1369
all 1370
all 1371
all 1372
all 1373
all 1374
v n15
* 255 1376
s 1377
= 169 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 17
= 1248 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
* 294 1376
s 1392
= 7 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 5
= 1248 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 315
imp 1407 89
imp 1408 89
imp 1391 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 345
imp 1418 89
imp 1419 89
imp 253 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 275 1428
all 1429
imp 1430 89
imp 270 1431
imp 1432 89
imp 1433 89
imp 232 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 345
imp 1443 89
imp 1444 89
imp 253 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1174 1453
all 1454
imp 1455 89
imp 966 1456
imp 1457 89
imp 1458 89
imp 232 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
s 535
* 1471 5
s 1472
= 254 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 112
= 17 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
= 7 255
imp 1487 89
all 1488
imp 1489 89
imp 1490 1453
all 1491
imp 1492 89
imp 1486 1493
imp 1494 89
imp 1495 89
imp 232 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1470 1507
all 1508
= 254 219
imp 1510 89
all 1511
imp 1512 89
+ 224 112
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
* 255 283
s 1522
= 169 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 17
= 1376 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
* 294 283
s 1537
= 7 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 5
= 1376 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 315
imp 1552 89
imp 1553 89
imp 1536 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 345
imp 1563 89
imp 1564 89
imp 253 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 275 1573
all 1574
imp 1575 89
imp 270 1576
imp 1577 89
imp 1578 89
imp 232 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 345
imp 1588 89
imp 1589 89
imp 253 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 236 1598
all 1599
imp 1600 89
imp 1521 1601
imp 1602 89
imp 1603 89
imp 232 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
ind 1470
hyp
spec 1613 51 1617
= 1376 285
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 282 1623
imp 1624 89
= 1376 302
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 300 1630
imp 1631 89
imp 1632 315
imp 1633 89
imp 1634 89
imp 1625 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 345
imp 1644 89
imp 1645 89
imp 253 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 275 1654
all 1655
imp 1656 89
imp 270 1657
imp 1658 89
imp 1659 89
imp 232 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 345
imp 1669 89
imp 1670 89
imp 253 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 236 1679
all 1680
imp 1681 89
imp 232 1682
imp 1683 89
imp 1684 89
imp 232 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
spec 396 5 1617
spec 1693 1 1694
mp 395 1618 1695
intro 1696
mp 1615 1616 1697
= 254 1131
imp 1699 89
all 1700
imp 1701 89
+ 1136 112
= 17 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1702 1708
imp 1709 89
imp 1710 1357
imp 1711 89
imp 1712 89
imp 232 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1354 89
all 1725
imp 1174 1069
all 1727
imp 1728 89
imp 966 1729
imp 1730 89
imp 1731 89
imp 232 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1174 356
all 1744
imp 1745 89
imp 966 1746
imp 1747 89
imp 1748 89
imp 232 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
all 1760
= 1376 1182
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1180 1766
imp 1767 89
= 1376 1197
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1195 1773
imp 1774 89
imp 1775 315
imp 1776 89
imp 1777 89
imp 1768 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 345
imp 1787 89
imp 1788 89
imp 253 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1174 1797
all 1798
imp 1799 89
imp 966 1800
imp 1801 89
imp 1802 89
imp 232 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
all 1814
all 1815
spec 1246 112 1617
spec 1816 17 1817
spec 1761 5 1818
spec 1743 5 1819
s 1099
* 1821 5
s 1822
= 254 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 112
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
s 542
= 7 1837
imp 1838 89
all 1839
imp 1840 89
* 255 1255
s 1842
= 169 1843
imp 1844 89
all 1845
imp 1846 89
v n18
* 1 1843
+ 1849 17
= 1848 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1847 1855
imp 1856 89
* 294 1255
s 1858
= 7 1859
imp 1860 89
all 1861
imp 1862 89
* 1 1859
+ 1864 5
= 1848 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1863 1870
imp 1871 89
imp 1872 315
imp 1873 89
imp 1874 89
imp 1857 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 345
imp 1884 89
imp 1885 89
imp 253 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 275 1894
all 1895
imp 1896 89
imp 270 1897
imp 1898 89
imp 1899 89
imp 232 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 345
imp 1909 89
imp 1910 89
imp 253 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1841 1919
all 1920
imp 1921 89
imp 1836 1922
imp 1923 89
imp 1924 89
imp 232 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
spec 1934 59 1617
+ 255 1
* 1099 5
s 1939
= 1938 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 244
= 17 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
= 7 542
imp 1954 89
all 1955
imp 1956 89
imp 1957 1919
all 1958
imp 1959 89
imp 1953 1960
imp 1961 89
imp 1962 89
imp 232 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
= 254 1940
imp 1972 89
all 1973
imp 1974 89
+ 1945 112
= 17 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 1957 1069
all 1984
imp 1985 89
imp 1983 1986
imp 1987 89
imp 1988 89
imp 232 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
* 244 112
s 1998
+ 1999 1
= 2000 1823
imp 2001 89
all 2002
imp 2003 89
+ 1828 1998
= 17 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2004 2010
imp 2011 89
imp 2012 1922
imp 2013 89
imp 2014 89
imp 232 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 1997 2023
imp 1971 2024
* 1837 5
s 2026
= 851 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 127
= 17 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
= 7 414
imp 2041 89
all 2042
imp 2043 89
* 255 1848
s 2045
= 169 2046
imp 2047 89
all 2048
imp 2049 89
v n19
* 1 2046
+ 2052 17
= 2051 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2050 2058
imp 2059 89
* 294 1848
s 2061
= 7 2062
imp 2063 89
all 2064
imp 2065 89
* 1 2062
+ 2067 5
= 2051 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2075 315
imp 2076 89
imp 2077 89
imp 2060 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 345
imp 2087 89
imp 2088 89
imp 253 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 275 2097
all 2098
imp 2099 89
imp 270 2100
imp 2101 89
imp 2102 89
imp 232 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 345
imp 2112 89
imp 2113 89
imp 253 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2044 2122
all 2123
imp 2124 89
imp 2040 2125
imp 2126 89
imp 2127 89
imp 232 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 254 2027
imp 2137 89
all 2138
imp 2139 89
+ 2032 112
= 17 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
s 1015
* 2149 276
s 2150
= 7 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 5
= 283 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 315
imp 2165 89
imp 2166 89
imp 292 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 345
imp 2176 89
imp 2177 89
imp 253 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2044 2186
all 2187
imp 2188 89
imp 2148 2189
imp 2190 89
imp 2191 89
imp 232 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
s 1837
* 2201 5
s 2202
= 1128 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 1126
= 17 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
= 7 415
imp 2217 89
all 2218
imp 2219 89
imp 2220 2122
all 2221
imp 2222 89
imp 2216 2223
imp 2224 89
imp 2225 89
imp 232 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2200 2234
imp 2136 2235
all 2236
* 255 2051
s 2238
= 169 2239
imp 2240 89
all 2241
imp 2242 89
v n20
* 1 2239
+ 2245 17
= 2244 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2243 2251
imp 2252 89
* 294 2051
s 2254
= 7 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 5
= 2244 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2268 315
imp 2269 89
imp 2270 89
imp 2253 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 345
imp 2280 89
imp 2281 89
imp 253 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 275 2290
all 2291
imp 2292 89
imp 270 2293
imp 2294 89
imp 2295 89
imp 232 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 345
imp 2305 89
imp 2306 89
imp 253 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 275 2315
all 2316
imp 2317 89
imp 1014 2318
imp 2319 89
imp 2320 89
imp 232 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 1148 2315
all 2330
imp 2331 89
imp 1144 2332
imp 2333 89
imp 2334 89
imp 232 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 1587 2343
imp 2329 2344
all 2345
all 2346
v n21
= 2348 1257
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 1254 2353
imp 2354 89
= 2348 1272
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 1270 2360
imp 2361 89
imp 2362 315
imp 2363 89
imp 2364 89
imp 2355 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 345
imp 2374 89
imp 2375 89
imp 253 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 275 2384
all 2385
imp 2386 89
imp 270 2387
imp 2388 89
imp 2389 89
imp 232 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 345
imp 2399 89
imp 2400 89
imp 253 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 275 2409
all 2410
imp 2411 89
imp 1014 2412
imp 2413 89
imp 2414 89
imp 232 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
= 1248 1182
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 1180 2428
imp 2429 89
= 1248 1197
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 1195 2435
imp 2436 89
imp 2437 315
imp 2438 89
imp 2439 89
imp 2430 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 345
imp 2449 89
imp 2450 89
imp 253 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 275 2459
all 2460
imp 2461 89
imp 270 2462
imp 2463 89
imp 2464 89
imp 232 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 1148 2409
all 2474
imp 2475 89
imp 1144 2476
imp 2477 89
imp 2478 89
imp 232 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2473 2487
imp 2423 2488
all 2489
all 2490
all 2491
spec 1374 127 1617
spec 2492 112 2493
spec 2347 17 2494
spec 2237 5 2495
spec 2025 1 2496
mp 1340 2497 1617
mp 1354 2498 1617
mp 1368 1937 2499
intro 2500
mp 1936 1617 2501
intro 2502
gen 2503
mp 1726 1820 2504
intro 2505
dne 2506
mp 1724 1617 2507
intro 2508
gen 2509
mp 1469 1617 2510
intro 2511
dne 2512
intro 2513
gen 2514
mp 1509 1698 2515
gen 2516
gen 2517
intro 2518
* 244 127
s 2520
+ 2521 1
= 2522 1823
imp 2523 89
all 2524
imp 2525 89
+ 1828 2520
= 17 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2526 2532
imp 2533 89
imp 2534 1922
imp 2535 89
imp 2536 89
imp 232 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
* 271 244
s 2546
+ 2547 1
= 2548 2203
imp 2549 89
all 2550
imp 2551 89
+ 2208 2546
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2552 2558
imp 2559 89
imp 2560 2223
imp 2561 89
imp 2562 89
imp 232 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
s 398
= 169 2572
imp 2573 89
all 2574
imp 2575 89
= 7 689
imp 2577 89
all 2578
imp 2579 89
* 1 689
+ 2581 5
= 271 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
imp 2589 517
imp 2576 2590
all 2591
all 2592
imp 2593 89
imp 2560 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
s 415
* 2602 5
s 2603
= 254 2604
imp 2605 89
all 2606
imp 2607 89
* 1 2604
+ 2609 112
= 17 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2608 2615
imp 2616 89
= 169 294
imp 2618 89
all 2619
imp 2620 89
imp 818 517
imp 2621 2622
all 2623
all 2624
imp 2625 89
imp 2617 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
= 398 978
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 976 2639
imp 2640 89
imp 2641 517
imp 970 2642
all 2643
all 2644
imp 2645 89
imp 966 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
all 2654
all 2655
spec 1001 5 1617
spec 2656 1 2657
spec 999 535 2658
spec 2634 657 2659
* 542 271
s 2661
+ 2662 1
= 2663 2604
imp 2664 89
all 2665
imp 2666 89
+ 2609 2661
= 17 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
= 7 2572
imp 2676 89
all 2677
imp 2678 89
imp 2679 2315
all 2680
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2684 89
imp 232 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
* 414 542
s 2694
+ 2695 1
s 2572
* 2697 5
s 2698
= 2696 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 2694
= 17 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
= 7 294
imp 2713 89
all 2714
imp 2715 89
* 255 2244
s 2717
= 169 2718
imp 2719 89
all 2720
imp 2721 89
* 1 2718
+ 2723 17
= 2348 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2722 2729
imp 2730 89
* 294 2244
s 2732
= 7 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 5
= 2348 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
imp 2746 315
imp 2747 89
imp 2748 89
imp 2731 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 345
imp 2758 89
imp 2759 89
imp 253 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 275 2768
all 2769
imp 2770 89
imp 270 2771
imp 2772 89
imp 2773 89
imp 232 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 345
imp 2783 89
imp 2784 89
imp 253 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2716 2793
all 2794
imp 2795 89
imp 2712 2796
imp 2797 89
imp 2798 89
imp 232 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
= 112 225
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 223 2812
imp 2813 89
= 112 2668
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2667 2819
imp 2820 89
= 271 246
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 243 2826
imp 2827 89
= 271 337
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 335 2833
imp 2834 89
imp 2835 89
imp 2304 2836
imp 2837 89
imp 2838 89
imp 2828 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2679 2847
all 2848
imp 2849 89
imp 2821 2850
imp 2851 89
imp 2852 89
imp 2814 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
spec 2805 5 1617
spec 2856 1 1617
* 51 112
s 2861
= 217 2862
imp 2863 89
all 2864
imp 2865 89
* 1 2862
+ 2867 51
= 127 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2866 2873
imp 2874 89
= 470 1837
imp 2876 89
all 2877
imp 2878 89
= 470 415
imp 2880 89
all 2881
imp 2882 89
* 51 127
s 2884
= 7 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 5
= 244 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
* 51 17
s 2899
= 7 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 5
= 112 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
imp 2898 2913
imp 2883 2914
spec 2592 0 1617
spec 2915 51 2916
spec 474 271 1617
mp 2879 2917 2918
mp 2875 2919 1617
mp 232 1617 2920
mp 2560 1617 1617
= 1 542
imp 2923 89
* 237 271
s 2925
= 169 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 17
= 542 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
* 329 271
s 2940
= 328 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 69
= 542 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
imp 2954 89
imp 2111 2955
imp 2956 89
imp 2957 89
imp 2939 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
= 7 398
imp 2966 89
all 2967
imp 2968 89
* 237 542
s 2970
= 169 2971
imp 2972 89
all 2973
imp 2974 89
* 1 2971
+ 2976 17
= 414 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2975 2982
imp 2983 89
* 329 542
s 2985
= 328 2986
imp 2987 89
all 2988
imp 2989 89
* 1 2986
+ 2991 69
= 414 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2990 2997
imp 2998 89
imp 2999 89
imp 2304 3000
imp 3001 89
imp 3002 89
imp 2984 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2969 3011
spec 3012 1 1617
mp 2044 3013 1617
* 535 244
s 3015
= 169 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 17
= 271 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
* 1032 2051
s 3030
= 7 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 5
= 2244 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 315
imp 3045 89
imp 3046 89
imp 2253 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 345
imp 3056 89
imp 3057 89
imp 253 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 1957 3066
all 3067
imp 3068 89
imp 1983 3069
imp 3070 89
imp 3071 89
imp 232 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
* 1471 244
s 3081
= 328 3082
imp 3083 89
all 3084
imp 3085 89
* 1 3082
+ 3087 69
= 271 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
imp 3095 89
imp 3080 3096
imp 3097 89
imp 3098 89
imp 3029 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
= 169 553
imp 3108 89
all 3109
imp 3110 89
+ 558 17
= 542 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
* 2149 2244
s 3120
= 7 3121
imp 3122 89
all 3123
imp 3124 89
* 1 3121
+ 3126 5
= 2348 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3125 3132
imp 3133 89
imp 3134 315
imp 3135 89
imp 3136 89
imp 2731 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 345
imp 3146 89
imp 3147 89
imp 253 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 2044 3156
all 3157
imp 3158 89
imp 2148 3159
imp 3160 89
imp 3161 89
imp 232 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
* 1129 271
s 3171
= 328 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 69
= 542 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 89
imp 3170 3186
imp 3187 89
imp 3188 89
imp 3119 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
= 254 3016
imp 3198 89
all 3199
imp 3200 89
+ 3021 112
= 271 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3201 3207
imp 3208 89
s 148
+ 3210 1
= 3211 3082
imp 3212 89
all 3213
imp 3214 89
+ 3087 148
= 271 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3215 3221
imp 3222 89
imp 3223 89
imp 3080 3224
imp 3225 89
imp 3226 89
imp 3209 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
spec 3195 5 1617
spec 3230 1 1617
= 254 294
imp 3235 89
all 3236
imp 3237 89
= 851 1032
imp 3239 89
all 3240
imp 3241 89
* 535 542
s 3243
= 7 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 5
= 414 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
= 7 3016
imp 3258 89
all 3259
imp 3260 89
+ 3021 5
= 271 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3261 3267
imp 3268 89
imp 3257 3269
imp 3242 3270
= 169 2149
imp 3272 89
all 3273
imp 3274 89
* 168 414
s 3276
= 7 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 5
= 398 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
imp 3290 818
imp 3275 3291
all 3292
spec 3293 17 1617
spec 3271 5 3294
mp 3238 3295 1617
mp 2939 3296 1617
mp 253 1617 3297
mp 2111 1617 1617
+ 329 1
= 3300 294
imp 3301 89
all 3302
imp 3303 89
+ 1471 1
= 3305 1032
imp 3306 89
all 3307
imp 3308 89
* 1471 542
s 3310
= 7 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 5
= 414 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
= 7 3082
imp 3325 89
all 3326
imp 3327 89
+ 3087 5
= 271 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
imp 3324 3336
imp 3309 3337
spec 3293 168 1617
spec 3338 59 3339
= 254 293
imp 3341 89
all 3342
imp 3343 89
= 851 5
imp 3345 89
all 3346
imp 3347 89
= 3305 6
imp 3349 89
all 3350
imp 3351 89
imp 3348 3352
spec 175 168 1617
spec 3353 398 3354
mp 3344 3355 1617
mp 3304 3340 3356
mp 2954 3357 1617
mp 344 3299 3358
intro 3359
mp 2113 3298 3360
intro 3361
mp 2116 3234 3362
intro 3363
mp 3232 3233 3364
intro 3365
intro 3366
mp 2954 1617 1617
intro 3368
intro 3369
mp 2956 1617 3370
intro 3371
dne 3372
mp 2954 3367 3373
intro 3374
intro 3299
intro 3376
mp 2956 1617 3377
intro 3378
dne 3379
mp 2111 3375 3380
intro 3381
mp 2957 1617 1617
intro 3383
intro 3384
mp 2959 1617 3385
intro 3386
dne 3387
mp 2957 3382 3388
intro 3389
mp 2939 1617 1617
intro 3391
intro 3392
mp 2959 1617 3393
intro 3394
dne 3395
mp 2939 3390 3396
intro 3397
mp 2960 3398 1617
mp 3197 1617 3399
intro 3400
gen 3401
mp 2962 1617 3402
intro 3403
dne 3404
mp 3107 1617 3405
intro 3406
gen 3407
mp 2965 3014 3408
intro 3409
dne 3410
intro 3411
= 8 414
imp 3413 89
all 3414
imp 3415 89
spec 210 1 1617
spec 209 542 3417
spec 615 1 1617
spec 614 542 3419
mp 2220 3420 1617
mp 3416 3418 3421
mp 2924 3422 1617
mp 2044 3412 3423
mp 2122 1617 3424
intro 3425
= 169 692
imp 3427 89
all 3428
imp 3429 89
* 1 692
+ 3431 17
= 271 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 3430 3437
imp 3438 89
* 329 244
s 3440
= 328 3441
imp 3442 89
all 3443
imp 3444 89
* 1 3441
+ 3446 69
= 271 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3445 3452
imp 3453 89
imp 3454 89
imp 2304 3455
imp 3456 89
imp 3457 89
imp 3439 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
= 1 5
refl 1
law 3468
subst 3467 1 542 1617 3469
+ 415 1
* 2572 112
s 3472
= 3471 3473
imp 3474 89
all 3475
imp 3476 89
* 1 3473
+ 3478 414
= 127 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3477 3484
imp 3485 89
* 1032 5
s 3487
= 254 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 112
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
= 7 1015
imp 3502 89
all 3503
imp 3504 89
s 1248
* 3506 1255
s 3507
= 7 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 5
= 1848 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 315
imp 3522 89
imp 3523 89
imp 1857 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 345
imp 3533 89
imp 3534 89
imp 253 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3505 3543
all 3544
imp 3545 89
imp 3501 3546
imp 3547 89
imp 3548 89
imp 232 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
* 414 5
s 3558
+ 3559 1
* 2697 112
s 3561
= 3560 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 3558
= 127 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
imp 3575 89
imp 3557 3576
imp 3577 89
imp 3578 89
imp 3486 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
* 294 127
s 3585
= 169 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 17
= 244 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
* 2149 5
s 3600
= 254 3601
imp 3602 89
all 3603
imp 3604 89
* 1 3601
+ 3606 112
= 17 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3605 3612
imp 3613 89
= 7 276
imp 3615 89
all 3616
imp 3617 89
s 1255
* 3619 1848
s 3620
= 7 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 5
= 2051 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
imp 3634 315
imp 3635 89
imp 3636 89
imp 2060 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 345
imp 3646 89
imp 3647 89
imp 253 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3618 3656
all 3657
imp 3658 89
imp 3614 3659
imp 3660 89
imp 3661 89
imp 232 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
s 294
* 3671 127
s 3672
= 328 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 69
= 244 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
imp 3686 89
imp 3670 3687
imp 3688 89
imp 3689 89
imp 3599 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
spec 3696 271 1617
+ 1837 1
* 415 17
s 3699
= 3698 3700
imp 3701 89
all 3702
imp 3703 89
* 1 3700
+ 3705 542
= 112 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3704 3711
imp 3712 89
* 294 5
s 3714
= 3471 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 414
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
= 7 1031
imp 3729 89
all 3730
imp 3731 89
s 1376
* 3733 1248
s 3734
= 7 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 5
= 1255 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
imp 3748 315
imp 3749 89
imp 3750 89
imp 1264 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 345
imp 3760 89
imp 3761 89
imp 253 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3732 3770
all 3771
imp 3772 89
imp 3728 3773
imp 3774 89
imp 3775 89
imp 232 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
* 2602 17
s 3785
= 2663 3786
imp 3787 89
all 3788
imp 3789 89
* 1 3786
+ 3791 2661
= 112 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3790 3797
imp 3798 89
imp 3799 89
imp 3784 3800
imp 3801 89
imp 3802 89
imp 3713 3803
imp 3804 89
spec 3582 244 1617
* 415 127
s 3807
= 3698 3808
imp 3809 89
all 3810
imp 3811 89
* 1 3808
+ 3813 542
= 244 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3812 3819
imp 3820 89
= 3471 415
imp 3822 89
all 3823
imp 3824 89
+ 2572 1
= 3826 2572
imp 3827 89
all 3828
imp 3829 89
* 2572 244
s 3831
= 7 3832
imp 3833 89
all 3834
imp 3835 89
* 1 3832
+ 3837 5
= 271 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3836 3843
imp 3844 89
= 7 3473
imp 3846 89
all 3847
imp 3848 89
+ 3478 5
= 127 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3849 3855
imp 3856 89
imp 3845 3857
imp 3830 3858
= 244 931
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 929 3864
imp 3865 89
imp 818 3866
imp 2621 3867
all 3868
spec 3869 542 1617
spec 3859 271 3870
spec 92 1837 1617
mp 3825 3871 3872
mp 3821 3873 1617
mp 3713 1617 3874
mp 3784 1617 1617
mp 3799 3876 1617
intro 3877
mp 3802 3875 3878
intro 3879
mp 3805 3806 3880
intro 3881
mp 3584 3697 3882
intro 3883
subst 3466 542 1 3470 3884
mp 2122 1617 3885
intro 3886
mp 2924 3426 3887
intro 3888
dne 3889
intro 3890
gen 3891
mp 2222 2922 3892
intro 3893
mp 2562 2921 3894
intro 3895
mp 2565 2860 3896
intro 3897
mp 2858 2859 3898
intro 3899
intro 3900
mp 2593 1617 1617
intro 3902
intro 3903
mp 2595 1617 3904
intro 3905
dne 3906
mp 2593 3901 3907
intro 3908
intro 2922
intro 3910
mp 2595 1617 3911
intro 3912
dne 3913
mp 2560 3909 3914
intro 3915
mp 2596 3916 1617
mp 2807 1617 3917
intro 3918
gen 3919
mp 2598 1617 3920
intro 3921
dne 3922
mp 2693 1617 3923
intro 3924
gen 3925
mp 2601 2660 3926
intro 3927
dne 3928
intro 3929
mp 1328 1617 1617
intro 3931
intro 3932
mp 1330 1617 3933
intro 3934
dne 3935
mp 1328 3930 3936
intro 3937
mp 1014 1617 1617
intro 3939
intro 3940
mp 1330 1617 3941
intro 3942
dne 3943
mp 1014 3938 3944
intro 3945
mp 1331 1617 1617
intro 3947
intro 3948
mp 1333 1617 3949
intro 3950
dne 3951
mp 1331 3946 3952
intro 3953
mp 232 1617 1617
intro 3955
intro 3956
mp 1333 1617 3957
intro 3958
dne 3959
mp 232 3954 3960
intro 3961
mp 1334 3962 1617
mp 2571 1617 3963
intro 3964
gen 3965
mp 1336 1617 3966
intro 3967
dne 3968
mp 2545 1617 3969
intro 3970
gen 3971
mp 1339 1617 3972
intro 3973
dne 3974
intro 3975
intro 3976
gen 3977
gen 3978
gen 3979
gen 3980
gen 3981
mp 1375 2519 3982
intro 3983
imp 1490 1226
all 3985
imp 3986 89
imp 1486 3987
imp 3988 89
imp 3989 89
imp 232 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 1243 4001
all 4002
* 255 293
s 4004
= 169 4005
imp 4006 89
all 4007
imp 4008 89
* 1 4005
+ 4010 17
= 1031 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4009 4016
imp 4017 89
* 2572 293
s 4019
= 7 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 5
= 1031 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
imp 4033 315
imp 4034 89
imp 4035 89
imp 4018 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 345
imp 4045 89
imp 4046 89
imp 253 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 236 4055
all 4056
imp 4057 89
imp 1521 4058
imp 4059 89
imp 4060 89
imp 232 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
ind 1243
spec 4070 51 1617
* 415 293
s 4075
= 7 4076
imp 4077 89
all 4078
imp 4079 89
* 1 4076
+ 4081 5
= 1031 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4080 4087
imp 4088 89
imp 4089 315
imp 4090 89
imp 4091 89
imp 4018 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 345
imp 4101 89
imp 4102 89
imp 253 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 236 4111
all 4112
imp 4113 89
imp 232 4114
imp 4115 89
imp 4116 89
imp 232 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
= 1015 406
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 404 4130
imp 4131 89
= 1015 423
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 421 4137
imp 4138 89
imp 4139 315
imp 4140 89
imp 4141 89
imp 4132 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 345
imp 4151 89
imp 4152 89
imp 253 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 236 4161
all 4162
imp 4163 89
imp 232 4164
imp 4165 89
imp 4166 89
imp 232 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
all 4175
spec 468 17 1617
spec 4176 5 4177
spec 4125 1 4178
mp 466 4074 4179
intro 4180
mp 4072 4073 4181
imp 1710 1151
imp 4183 89
imp 4184 89
imp 232 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 1125 89
all 4197
* 535 414
s 4199
= 169 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 17
= 398 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
* 1837 414
s 4214
= 7 4215
imp 4216 89
all 4217
imp 4218 89
* 1 4215
+ 4220 5
= 398 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4219 4226
imp 4227 89
imp 4228 315
imp 4229 89
imp 4230 89
imp 4213 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
* 535 398
s 4243
= 169 4244
imp 4245 89
all 4246
imp 4247 89
* 1 4244
+ 4249 17
= 293 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
= 7 400
imp 4258 89
all 4259
imp 4260 89
+ 405 5
= 293 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
imp 4269 315
imp 4270 89
imp 4271 89
imp 4257 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
all 4283
= 1031 544
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 541 4289
imp 4290 89
= 1031 559
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 557 4296
imp 4297 89
imp 4298 315
imp 4299 89
imp 4300 89
imp 4291 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
all 4312
all 4313
spec 583 127 1617
spec 4314 112 4315
spec 4284 17 4316
spec 4242 5 4317
imp 1841 2186
all 4319
imp 4320 89
imp 1836 4321
imp 4322 89
imp 4323 89
imp 232 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
spec 4333 59 1617
imp 1957 2186
all 4337
imp 4338 89
imp 1953 4339
imp 4340 89
imp 4341 89
imp 232 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
* 1099 414
s 4351
= 169 4352
imp 4353 89
all 4354
imp 4355 89
* 1 4352
+ 4357 17
= 398 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
imp 4365 4231
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 2012 4321
imp 4374 89
imp 4375 89
imp 232 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4373 4384
imp 4350 4385
s 276
* 4387 283
s 4388
= 7 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 5
= 1376 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
imp 4402 315
imp 4403 89
imp 4404 89
imp 1536 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 345
imp 4414 89
imp 4415 89
imp 253 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 2044 4424
all 4425
imp 4426 89
imp 2040 4427
imp 4428 89
imp 4429 89
imp 232 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
* 1837 398
s 4439
= 169 4440
imp 4441 89
all 4442
imp 4443 89
* 1 4440
+ 4445 17
= 293 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4444 4451
imp 4452 89
imp 4453 433
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 2220 4424
all 4462
imp 4463 89
imp 2216 4464
imp 4465 89
imp 4466 89
imp 232 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4461 4475
imp 4438 4476
all 4477
s 283
* 4479 1376
s 4480
= 7 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 5
= 1248 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
imp 4494 315
imp 4495 89
imp 4496 89
imp 1391 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 345
imp 4506 89
imp 4507 89
imp 253 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 275 4516
all 4517
imp 4518 89
imp 1014 4519
imp 4520 89
imp 4521 89
imp 232 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 1148 4516
all 4531
imp 4532 89
imp 1144 4533
imp 4534 89
imp 4535 89
imp 232 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4044 4544
imp 4530 4545
all 4546
all 4547
* 1032 1248
s 4549
= 7 4550
imp 4551 89
all 4552
imp 4553 89
* 1 4550
+ 4555 5
= 1255 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4554 4561
imp 4562 89
imp 4563 315
imp 4564 89
imp 4565 89
imp 1264 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 345
imp 4575 89
imp 4576 89
imp 253 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 275 4585
all 4586
imp 4587 89
imp 1014 4588
imp 4589 89
imp 4590 89
imp 232 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
* 1099 1031
s 4600
= 7 4601
imp 4602 89
all 4603
imp 4604 89
* 1 4601
+ 4606 5
= 1015 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4605 4612
imp 4613 89
imp 4614 315
imp 4615 89
imp 4616 89
imp 1189 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 1148 4585
all 4626
imp 4627 89
imp 1144 4628
imp 4629 89
imp 4630 89
imp 232 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4625 4639
imp 4599 4640
all 4641
all 4642
all 4643
= 1848 1023
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 1021 4649
imp 4650 89
= 1848 1040
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 1038 4656
imp 4657 89
imp 4658 315
imp 4659 89
imp 4660 89
imp 4651 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 345
imp 4670 89
imp 4671 89
imp 253 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 275 4680
all 4681
imp 4682 89
imp 1014 4683
imp 4684 89
imp 4685 89
imp 232 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
= 276 1091
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 1089 4699
imp 4700 89
= 276 1107
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 1105 4706
imp 4707 89
imp 4708 315
imp 4709 89
imp 4710 89
imp 4701 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 1148 4680
all 4720
imp 4721 89
imp 1144 4722
imp 4723 89
imp 4724 89
imp 232 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4719 4733
imp 4694 4734
all 4735
all 4736
all 4737
all 4738
spec 1169 244 1617
spec 4739 127 4740
spec 4644 112 4741
spec 4548 17 4742
spec 4478 5 4743
spec 4386 1 4744
mp 1083 4745 1617
mp 1125 4746 1617
mp 1162 4336 4747
intro 4748
mp 4335 1617 4749
intro 4750
gen 4751
mp 4198 4318 4752
intro 4753
dne 4754
mp 4196 1617 4755
intro 4756
gen 4757
mp 1242 1617 4758
intro 4759
dne 4760
intro 4761
gen 4762
mp 4003 4182 4763
gen 4764
gen 4765
gen 4766
mp 1247 3984 4767
intro 4768
imp 2534 4321
imp 4770 89
imp 4771 89
imp 232 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 2560 4464
imp 4781 89
imp 4782 89
imp 232 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 2679 4516
all 4792
imp 4793 89
imp 2675 4794
imp 4795 89
imp 4796 89
imp 232 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 2716 3770
all 4806
imp 4807 89
imp 2712 4808
imp 4809 89
imp 4810 89
imp 232 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4505 2836
imp 4820 89
imp 4821 89
imp 2828 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 2679 4830
all 4831
imp 4832 89
imp 2821 4833
imp 4834 89
imp 4835 89
imp 2814 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
spec 4817 5 1617
spec 4839 1 1617
imp 4413 2955
imp 4844 89
imp 4845 89
imp 2939 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4505 3000
imp 4854 89
imp 4855 89
imp 2984 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 2969 4864
spec 4865 1 1617
mp 2044 4866 1617
* 1099 1376
s 4868
= 169 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 17
= 1248 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
imp 4882 4497
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 3096
imp 4891 89
imp 4892 89
imp 3029 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
* 1837 1248
s 4902
= 169 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 17
= 1255 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
imp 4916 3751
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 3186
imp 4925 89
imp 4926 89
imp 3119 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4890 3224
imp 4936 89
imp 4937 89
imp 3209 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
spec 4933 5 1617
spec 4941 1 1617
mp 4413 1617 1617
mp 344 4946 3358
intro 4947
mp 4415 3298 4948
intro 4949
mp 4418 4945 4950
intro 4951
mp 4943 4944 4952
intro 4953
intro 4954
mp 4844 1617 3370
intro 4956
dne 4957
mp 2954 4955 4958
intro 4959
intro 4946
intro 4961
mp 4844 1617 4962
intro 4963
dne 4964
mp 4413 4960 4965
intro 4966
mp 4845 1617 1617
intro 4968
intro 4969
mp 4847 1617 4970
intro 4971
dne 4972
mp 4845 4967 4973
intro 4974
mp 4847 1617 3393
intro 4976
dne 4977
mp 2939 4975 4978
intro 4979
mp 4848 4980 1617
mp 4935 1617 4981
intro 4982
gen 4983
mp 4850 1617 4984
intro 4985
dne 4986
mp 4901 1617 4987
intro 4988
gen 4989
mp 4853 4867 4990
intro 4991
dne 4992
intro 4993
mp 2044 4994 3423
mp 4424 1617 4995
intro 4996
imp 4505 3455
imp 4998 89
imp 4999 89
imp 3439 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
* 1032 276
s 5009
= 169 5010
imp 5011 89
all 5012
imp 5013 89
* 1 5010
+ 5015 17
= 283 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5014 5021
imp 5022 89
imp 5023 2167
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 3576
imp 5032 89
imp 5033 89
imp 3486 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
* 2149 283
s 5040
= 169 5041
imp 5042 89
all 5043
imp 5044 89
* 1 5041
+ 5046 17
= 1376 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5045 5052
imp 5053 89
imp 5054 4405
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 3687
imp 5063 89
imp 5064 89
imp 3599 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
spec 5071 271 1617
* 294 1015
s 5073
= 169 5074
imp 5075 89
all 5076
imp 5077 89
* 1 5074
+ 5079 17
= 276 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5078 5085
imp 5086 89
+ 5 542
= 5088 1
imp 5089 89
+ 1 542
= 5091 5
imp 5090 5092
imp 5093 89
imp 1047 5094
imp 5095 89
imp 5096 89
imp 5087 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 3800
imp 5106 89
imp 5107 89
imp 3713 5108
imp 5109 89
spec 5037 244 1617
mp 5105 1617 1617
mp 3799 5112 1617
intro 5113
mp 5107 3875 5114
intro 5115
mp 5110 5111 5116
intro 5117
mp 5039 5072 5118
intro 5119
subst 5008 542 1 3470 5120
mp 4424 1617 5121
intro 5122
mp 2924 4997 5123
intro 5124
dne 5125
intro 5126
gen 5127
mp 4463 2922 5128
intro 5129
mp 4782 2921 5130
intro 5131
mp 4785 4843 5132
intro 5133
mp 4841 4842 5134
intro 5135
intro 5136
mp 2593 5137 3907
intro 5138
mp 2560 5139 3914
intro 5140
mp 2596 5141 1617
mp 4819 1617 5142
intro 5143
gen 5144
mp 2598 1617 5145
intro 5146
dne 5147
mp 4805 1617 5148
intro 5149
gen 5150
mp 2601 2660 5151
intro 5152
dne 5153
intro 5154
mp 1071 1617 1617
intro 5156
intro 5157
mp 1073 1617 5158
intro 5159
dne 5160
mp 1071 5155 5161
intro 5162
mp 1073 1617 3941
intro 5164
dne 5165
mp 1014 5163 5166
intro 5167
mp 1074 1617 1617
intro 5169
intro 5170
mp 1076 1617 5171
intro 5172
dne 5173
mp 1074 5168 5174
intro 5175
mp 1076 1617 3957
intro 5177
dne 5178
mp 232 5176 5179
intro 5180
mp 1077 5181 1617
mp 4791 1617 5182
intro 5183
gen 5184
mp 1079 1617 5185
intro 5186
dne 5187
mp 4780 1617 5188
intro 5189
gen 5190
mp 1082 1617 5191
intro 5192
dne 5193
intro 5194
intro 5195
gen 5196
gen 5197
gen 5198
gen 5199
gen 5200
gen 5201
mp 1170 4769 5202
intro 5203
imp 672 631
imp 592 5205
all 5206
+ 244 17
+ 5208 1
= 5209 5
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5207 5214
imp 5215 89
imp 5216 89
imp 592 5217
imp 5218 89
imp 5219 89
all 5220
+ 271 112
+ 5222 1
= 5223 5
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 634 5228
imp 5229 89
imp 5230 89
imp 592 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
spec 644 113 1617
spec 5236 5 5237
= 169 542
imp 5239 89
all 5240
imp 5241 89
imp 3290 517
imp 5242 5243
all 5244
all 5245
imp 5246 89
imp 1014 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 985 938
imp 970 5256
all 5257
all 5258
imp 5259 89
all 5260
+ 244 1
= 5262 5
imp 5263 89
all 5264
imp 5265 89
= 8 244
imp 5267 89
all 5268
imp 5269 89
imp 5270 631
imp 592 5271
all 5272
+ 271 1
= 5274 5
imp 5275 89
all 5276
imp 5277 89
imp 3290 938
imp 5242 5279
all 5280
all 5281
imp 5282 89
all 5283
imp 5284 89
imp 5278 5285
imp 5273 5286
imp 592 5287
+ 542 1
= 5289 5
imp 5290 89
all 5291
imp 5292 89
* 168 398
s 5294
= 7 5295
imp 5296 89
all 5297
imp 5298 89
* 1 5295
+ 5300 5
= 293 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5299 5306
imp 5307 89
imp 5308 938
imp 803 5309
all 5310
all 5311
imp 5312 89
all 5313
imp 5314 89
imp 5293 5315
imp 634 5316
imp 592 5317
all 5318
+ 414 1
= 5320 5
imp 5321 89
all 5322
imp 5323 89
= 1031 811
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 809 5329
imp 5330 89
imp 5331 938
imp 803 5332
all 5333
all 5334
imp 5335 89
all 5336
imp 5337 89
imp 5324 5338
imp 634 5339
imp 592 5340
all 5341
all 5342
spec 951 127 1617
spec 5343 112 5344
spec 5319 17 5345
spec 5288 1 5346
mp 592 5347 1617
mp 5207 5348 1617
= 5262 5208
imp 5350 89
all 5351
imp 5352 89
= 5274 5222
imp 5354 89
all 5355
imp 5356 89
imp 5227 5278
imp 5357 5358
= 5289 17
imp 5360 89
all 5361
imp 5362 89
imp 108 5293
imp 5363 5364
all 5365
+ 127 5
spec 125 127 1617
spec 5366 5367 5368
spec 5359 1 5369
= 5367 5367
spec 5351 5 1617
refl 5367
law 5373
mp 5371 5372 5374
intro 5375
mp 5353 5370 5376
mp 5213 5377 1617
mp 5266 5349 5378
= 169 414
imp 5380 89
all 5381
imp 5382 89
imp 5308 517
imp 5383 5384
all 5385
all 5386
imp 5387 89
imp 1953 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
* 255 112
s 5397
= 851 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 127
= 5 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
= 127 2582
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 2580 5416
imp 5417 89
= 112 2582
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 2580 5423
imp 5424 89
imp 5418 5425
imp 5242 5426
all 5427
all 5428
imp 5429 89
imp 5411 5430
imp 5431 89
imp 5432 89
all 5433
imp 5270 723
imp 592 5435
all 5436
= 8 271
imp 5438 89
all 5439
imp 5440 89
imp 5441 789
imp 592 5442
all 5443
* 1099 127
s 5445
= 169 5446
imp 5447 89
all 5448
imp 5449 89
* 1 5446
+ 5451 17
= 5 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5450 5457
imp 5458 89
= 244 811
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 809 5464
imp 5465 89
imp 5466 825
imp 5383 5467
all 5468
all 5469
imp 5470 89
imp 5459 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 627 5476
imp 5444 5477
imp 785 5478
imp 627 676
imp 592 5480
all 5481
= 5 3432
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 3430 5487
imp 5488 89
= 271 978
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 976 5494
imp 5495 89
= 112 978
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 976 5501
imp 5502 89
imp 5496 5503
imp 803 5504
all 5505
all 5506
imp 5507 89
imp 5489 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 672 5513
imp 5482 5514
imp 668 5515
all 5516
spec 841 1 1617
spec 840 5 5518
spec 5517 112 5519
spec 5479 17 5520
mp 588 5521 1617
mp 5437 5522 1617
= 5223 17
imp 5524 89
all 5525
imp 5526 89
= 113 5222
imp 5528 89
all 5529
imp 5530 89
+ 542 127
= 128 5532
imp 5533 89
all 5534
imp 5535 89
+ 5532 1
= 5537 5
imp 5538 89
all 5539
imp 5540 89
imp 5541 923
imp 5536 5542
= 5262 17
imp 5544 89
all 5545
imp 5546 89
imp 108 5266
imp 5547 5548
all 5549
spec 125 17 1617
spec 5550 5208 5551
spec 5543 5 5552
+ 17 244
= 5554 5208
spec 5529 244 1617
+ 1 112
= 113 5557
spec 15 17 1617
spec 5558 244 5559
mp 5555 5556 5560
intro 5561
mp 5531 5553 5562
mp 5527 5563 1617
mp 117 5523 5564
+ 1099 1
= 5566 2027
imp 5567 89
all 5568
imp 5569 89
+ 2032 271
= 17 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
= 169 398
imp 5579 89
all 5580
imp 5581 89
* 168 293
s 5583
= 7 5584
imp 5585 89
all 5586
imp 5587 89
* 1 5584
+ 5589 5
= 1031 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
imp 5597 517
imp 5582 5598
all 5599
all 5600
imp 5601 89
imp 5578 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
spec 5608 1 1617
imp 3290 5425
imp 5242 5612
all 5613
all 5614
imp 5615 89
imp 5411 5616
imp 5617 89
spec 5391 17 1617
mp 5411 1617 1617
= 254 414
imp 5621 89
all 5622
imp 5623 89
= 7 2926
imp 5625 89
all 5626
imp 5627 89
+ 2931 5
= 244 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5628 5634
imp 5635 89
= 127 5629
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5628 5641
imp 5642 89
imp 5636 5643
imp 5624 5644
= 244 978
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 976 5650
imp 5651 89
imp 5496 5652
imp 5582 5653
all 5654
spec 5655 5 1617
spec 5645 1 5656
mp 5242 5657 1617
* 237 398
s 5659
= 7 5660
imp 5661 89
all 5662
imp 5663 89
* 1 5660
+ 5665 5
= 293 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5664 5671
imp 5672 89
imp 5673 5636
imp 5624 5674
imp 5597 5496
imp 5582 5676
all 5677
spec 5678 5 1617
spec 5675 1 5679
mp 5242 5680 1617
mp 3290 5681 1617
mp 5418 5658 5682
intro 5683
intro 5684
gen 5685
gen 5686
mp 5615 5620 5687
intro 5688
mp 5618 5619 5689
intro 5690
mp 5393 5611 5691
intro 5692
intro 5693
mp 5429 1617 1617
intro 5695
intro 5696
mp 5431 1617 5697
intro 5698
dne 5699
mp 5429 5694 5700
intro 5701
intro 5620
intro 5703
mp 5431 1617 5704
intro 5705
dne 5706
mp 5411 5702 5707
intro 5708
mp 5432 5709 1617
mp 5610 1617 5710
intro 5711
gen 5712
mp 5434 5565 5713
intro 5714
dne 5715
mp 5396 1617 5716
intro 5717
gen 5718
mp 5261 5379 5719
intro 5720
dne 5721
intro 5722
mp 5213 1617 1617
intro 5724
intro 5725
mp 5215 1617 5726
intro 5727
dne 5728
mp 5213 5723 5729
intro 5730
mp 5207 1617 1617
intro 5732
intro 5733
mp 5215 1617 5734
intro 5735
dne 5736
mp 5207 5731 5737
intro 5738
mp 5216 1617 1617
intro 5740
intro 5741
mp 5218 1617 5742
intro 5743
dne 5744
mp 5216 5739 5745
intro 5746
mp 592 1617 1617
intro 5748
intro 5749
mp 5218 1617 5750
intro 5751
dne 5752
mp 592 5747 5753
intro 5754
mp 5219 5755 1617
mp 5255 1617 5756
intro 5757
gen 5758
mp 5221 5238 5759
intro 5760
dne 5761
gen 5762
gen 5763
gen 5764
gen 5765
mp 1002 5204 5766
intro 5767
= 169 127
imp 5769 89
all 5770
imp 5771 89
imp 985 5425
imp 5772 5773
all 5774
all 5775
imp 5776 89
all 5777
imp 5778 89
imp 627 5779
all 5780
= 25 17
imp 5782 89
all 5783
imp 5784 89
spec 5780 5 1617
spec 92 5 1617
mp 5785 5786 5787
intro 5788
= 169 535
imp 5790 89
all 5791
imp 5792 89
imp 5793 5773
all 5794
all 5795
imp 5796 89
all 5797
imp 5798 89
imp 730 5799
imp 5780 5800
all 5801
= 2 17
imp 5803 89
all 5804
imp 5805 89
= 169 0
imp 5807 89
all 5808
imp 5809 89
imp 5810 939
all 5811
all 5812
imp 5813 89
all 5814
imp 5815 89
imp 5806 5816
ind 5780
= 0 510
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 499 5823
imp 5824 89
imp 2589 5825
imp 5810 5826
all 5827
all 5828
spec 5814 0 1617
= 169 17
imp 5831 89
all 5832
imp 5833 89
spec 181 5 1617
= 254 0
imp 5836 89
all 5837
imp 5838 89
= 254 5
imp 5840 89
all 5841
imp 5842 89
imp 97 5843
imp 5839 5844
= 851 17
imp 5846 89
all 5847
imp 5848 89
imp 108 3348
imp 5849 5850
all 5851
spec 125 6 1617
spec 5852 0 5853
spec 5845 5 5854
mp 5810 5855 1617
spec 97 5 1617
mp 5806 5856 5857
mp 5834 5835 5858
intro 5859
dne 5860
intro 5861
intro 5862
gen 5863
gen 5864
mp 5829 5830 5865
intro 5866
intro 5867
mp 5817 5818 5868
mp 627 1617 1617
= 169 255
imp 5871 89
all 5872
imp 5873 89
imp 3290 825
imp 5874 5875
all 5876
all 5877
imp 5878 89
all 5879
imp 5880 89
= 542 5629
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5628 5886
imp 5887 89
imp 5888 89
all 5889
imp 985 89
all 5891
imp 5892 89
= 398 510
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 499 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
all 5903
spec 527 244 1617
spec 5904 127 5905
spec 5893 5 5906
= 169 1099
imp 5908 89
all 5909
imp 5910 89
imp 5308 5503
imp 5911 5912
all 5913
all 5914
imp 5915 89
all 5916
imp 5917 89
= 5 3022
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 3020 5923
imp 5924 89
imp 5652 5503
imp 970 5926
all 5927
all 5928
imp 5929 89
imp 5925 5930
imp 5931 89
imp 5932 89
all 5933
= 470 244
imp 5935 89
all 5936
imp 5937 89
= 59 271
imp 5939 89
all 5940
imp 5941 89
imp 5270 5942
imp 592 5943
all 5944
= 5 3112
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 3111 5950
imp 5951 89
= 271 3283
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 3281 5957
imp 5958 89
= 112 3283
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 3281 5964
imp 5965 89
imp 5959 5966
imp 5242 5967
all 5968
all 5969
imp 5970 89
imp 5952 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5270 5976
imp 5945 5977
imp 5938 5978
= 470 271
imp 5980 89
all 5981
imp 5982 89
= 59 542
imp 5984 89
all 5985
imp 5986 89
imp 627 5987
imp 592 5988
all 5989
= 5 2977
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 2975 5995
imp 5996 89
= 542 5301
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5299 6002
imp 6003 89
= 112 5301
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 5299 6009
imp 6010 89
imp 6004 6011
imp 803 6012
all 6013
all 6014
imp 6015 89
imp 5997 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 5441 6021
imp 5990 6022
imp 5983 6023
all 6024
= 414 811
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 809 6030
imp 6031 89
imp 6032 825
imp 803 6033
all 6034
all 6035
imp 6036 89
imp 799 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 627 6042
imp 792 6043
imp 785 6044
all 6045
all 6046
spec 841 5 1617
spec 6047 112 6048
spec 6025 17 6049
spec 5979 1 6050
mp 668 6051 1617
= 8 542
imp 6053 89
all 6054
imp 6055 89
imp 6056 5942
imp 592 6057
spec 6058 1 1617
mp 592 6059 1617
= 128 271
imp 6061 89
all 6062
imp 6063 89
= 25 244
imp 6065 89
all 6066
imp 6067 89
imp 5266 108
imp 6068 6069
spec 125 1 1617
spec 124 112 6071
spec 6070 244 6072
mp 672 6073 1617
mp 6064 6074 1617
mp 5441 6060 6075
intro 6076
intro 6077
gen 6078
mp 679 6052 6079
= 5289 127
imp 6081 89
all 6082
imp 6083 89
= 25 414
imp 6085 89
all 6086
imp 6087 89
imp 5324 108
imp 6088 6089
spec 124 271 6071
spec 6090 112 6091
imp 3257 3416
= 8 398
imp 6094 89
all 6095
imp 6096 89
imp 3290 6097
all 6098
= 293 510
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 499 6104
imp 6105 89
= 8 293
imp 6107 89
all 6108
imp 6109 89
imp 6106 6110
all 6111
all 6112
spec 846 271 1617
spec 6113 244 6114
spec 6099 17 6115
spec 6093 1 6116
mp 5888 6117 1617
mp 6056 6092 6118
mp 6084 6119 1617
mp 672 6080 6120
= 169 1837
imp 6122 89
all 6123
imp 6124 89
imp 5597 5966
imp 6125 6126
all 6127
all 6128
imp 6129 89
all 6130
imp 6131 89
spec 6130 1 1617
= 5 244
imp 6134 89
= 254 542
imp 6136 89
all 6137
imp 6138 89
* 237 414
s 6140
= 7 6141
imp 6142 89
all 6143
imp 6144 89
* 1 6141
+ 6146 5
= 271 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6145 6152
imp 6153 89
= 127 6147
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6145 6159
imp 6160 89
imp 6154 6161
imp 6139 6162
= 244 5301
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 5299 6168
imp 6169 89
imp 6004 6170
imp 5383 6171
all 6172
spec 6173 5 1617
spec 6163 1 6174
mp 970 6175 1617
* 237 293
s 6177
= 7 6178
imp 6179 89
all 6180
imp 6181 89
* 1 6178
+ 6183 5
= 1031 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6182 6189
imp 6190 89
imp 6191 6154
imp 6139 6192
* 168 1031
s 6194
= 7 6195
imp 6196 89
all 6197
imp 6198 89
* 1 6195
+ 6200 5
= 1015 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6199 6206
imp 6207 89
imp 6208 6004
imp 5383 6209
all 6210
spec 6211 5 1617
spec 6193 1 6212
mp 970 6213 1617
mp 5308 6214 1617
mp 5652 6176 6215
intro 6216
= 25 271
imp 6218 89
all 6219
imp 6220 89
= 17 1
imp 6222 89
imp 6223 5843
imp 121 6224
spec 210 5 1617
spec 6225 244 6226
= 254 6
imp 6228 89
all 6229
imp 6230 89
imp 6231 121
spec 615 5 1617
spec 6232 244 6233
mp 5911 6234 1617
mp 6221 6227 6235
mp 6135 6236 1617
mp 970 6217 6237
mp 5503 1617 6238
intro 6239
* 6 414
s 6241
= 169 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 17
= 127 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
= 1 17
refl 5
law 6257
subst 6256 5 244 1617 6258
* 1099 398
s 6260
= 7 6261
imp 6262 89
all 6263
imp 6264 89
* 1 6261
+ 6266 5
= 293 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6265 6272
imp 6273 89
= 127 4221
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 4219 6279
imp 6280 89
= 851 6261
imp 6282 89
all 6283
imp 6284 89
+ 6266 127
= 293 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6285 6291
imp 6292 89
* 1837 293
s 6294
= 1938 6295
imp 6296 89
all 6297
imp 6298 89
* 1 6295
+ 6300 244
= 1031 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6299 6306
imp 6307 89
= 7 6295
imp 6309 89
all 6310
imp 6311 89
+ 6300 5
= 1031 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6312 6318
imp 6319 89
= 127 1
imp 6320 6321
imp 6308 6322
* 415 1031
s 6324
= 169 6325
imp 6326 89
all 6327
imp 6328 89
* 1 6325
+ 6330 17
= 1015 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6329 6336
imp 6337 89
= 7 6325
imp 6339 89
all 6340
imp 6341 89
+ 6330 5
= 1015 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6342 6348
imp 6349 89
imp 6350 104
imp 6338 6351
all 6352
* 237 1015
s 6354
= 169 6355
imp 6356 89
all 6357
imp 6358 89
* 1 6355
+ 6360 17
= 276 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
= 7 6355
imp 6369 89
all 6370
imp 6371 89
+ 6360 5
= 276 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6372 6378
imp 6379 89
imp 6380 104
imp 6368 6381
all 6382
all 6383
= 283 246
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 243 6389
imp 6390 89
= 283 905
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 904 6396
imp 6397 89
imp 6398 104
imp 6391 6399
all 6400
all 6401
all 6402
spec 918 398 1617
spec 6403 414 6404
spec 6384 244 6405
spec 6353 112 6406
spec 6323 1 6407
mp 6293 6408 1617
mp 6274 6409 1617
subst 6281 112 1 6410 1617
intro 6411
* 6 293
s 6413
= 169 6414
imp 6415 89
all 6416
imp 6417 89
* 1 6414
+ 6419 17
= 1031 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 6418 6425
imp 6426 89
= 1 271
refl 244
law 6429
subst 6428 244 5 6259 6430
subst 6427 5 244 6431 1617
mp 6274 6412 6432
subst 6255 244 5 6259 6433
mp 5503 1617 6434
intro 6435
mp 6135 6240 6436
intro 6437
dne 6438
intro 6439
intro 6440
gen 6441
gen 6442
mp 5915 6133 6443
intro 6444
intro 6445
mp 5929 1617 1617
intro 6447
intro 6448
mp 5931 1617 6449
intro 6450
dne 6451
mp 5929 6446 6452
intro 6453
mp 5925 1617 1617
intro 6455
intro 6456
mp 5931 1617 6457
intro 6458
dne 6459
mp 5925 6454 6460
intro 6461
mp 5932 6462 1617
mp 6132 1617 6463
intro 6464
gen 6465
mp 5934 6121 6466
intro 6467
dne 6468
mp 5918 1617 6469
intro 6470
gen 6471
mp 5890 5907 6472
intro 6473
dne 6474
mp 5881 1617 6475
intro 6476
gen 6477
mp 5778 5870 6478
intro 6479
dne 6480
intro 6481
= 25 168
imp 6483 89
all 6484
imp 6485 89
imp 186 108
imp 6486 6487
spec 124 193 6071
spec 6488 17 6489
spec 102 1 1617
mp 102 6490 6491
mp 730 6492 1617
mp 627 6482 6493
intro 6494
intro 6495
gen 6496
mp 5802 5869 6497
mp 5781 5789 6498
intro 6499
intro 6500
intro 6501
gen 6502
gen 6503
gen 6504
gen 6505
mp 952 5768 6506
intro 6507
+ 762 5
= 6509 244
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 904 6514
imp 6515 89
+ 762 17
= 6517 244
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 243 6522
imp 6523 89
* 3016 1
+ 6525 112
= 6526 271
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 3201 6531
imp 6532 89
+ 6525 5
= 6534 271
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 3261 6539
imp 6540 89
imp 6541 6222
imp 6533 6542
* 553 1
+ 6544 17
= 6545 542
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 3111 6550
imp 6551 89
+ 6544 5
= 6553 542
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 557 6558
imp 6559 89
imp 6560 104
imp 6552 6561
all 6562
= 875 414
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 874 6568
imp 6569 89
= 481 414
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 479 6575
imp 6576 89
imp 6577 104
imp 6570 6578
all 6579
all 6580
spec 894 127 1617
spec 6581 494 6582
spec 6563 5 6583
spec 6543 1 6584
imp 3269 6541
* 805 1
+ 6587 5
= 6588 542
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 809 6593
imp 6594 89
imp 818 6595
all 6596
= 414 510
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 499 6602
imp 6603 89
= 501 414
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 499 6609
imp 6610 89
imp 6604 6611
all 6612
all 6613
spec 899 127 1617
spec 6614 112 6615
spec 6597 17 6616
spec 6586 5 6617
mp 253 6618 1617
mp 6524 6585 6619
spec 6586 1 6617
mp 912 6621 1617
mp 6516 6620 6622
intro 6623
intro 6624
gen 6625
gen 6626
gen 6627
gen 6628
gen 6629
mp 919 6508 6630
intro 6631
mp 499 1617 1617
intro 6633
intro 6634
mp 516 1617 6635
intro 6636
dne 6637
mp 499 1617 6638
mp 514 1617 1617
intro 6640
intro 6641
mp 516 1617 6642
intro 6643
dne 6644
spec 6519 1 1617
* 239 5
+ 6647 17
= 6648 1
= 1 244
refl 127
law 6651
subst 6650 127 510 1617 6652
= 6648 42
= 762 245
spec 66 495 1617
spec 6655 1 6656
refl 501
law 6658
subst 6654 500 509 6657 6659
subst 6649 510 127 6653 6660
mp 502 6646 6661
intro 6662
mp 6521 1617 6663
intro 6664
gen 6665
mp 513 6645 6666
intro 6667
dne 6668
mp 505 6639 6669
intro 6670
intro 6671
gen 6672
gen 6673
gen 6674
gen 6675
mp 900 6632 6676
intro 6677
imp 861 89
all 6679
= 112 17
+ 856 17
= 857 6682
+ 1 127
= 6684 5557
= 127 112
imp 6685 6686
+ 1 244
= 6688 13
= 244 5
imp 6689 6690
all 6691
spec 46 112 1617
spec 6692 17 6693
spec 6687 856 6694
* 255 17
+ 6696 127
= 6697 1
= 271 1
* 255 1
+ 6700 112
+ 6696 112
= 6701 6702
imp 627 6222
imp 121 6704
spec 214 5 1617
spec 6705 1 6706
= 254 255
imp 6708 89
all 6709
imp 6710 89
= 851 1099
imp 6712 89
all 6713
imp 6714 89
+ 256 112
= 6716 271
+ 6700 127
= 6718 271
imp 6719 204
imp 6717 6720
imp 6715 6721
= 1938 1837
imp 6723 89
all 6724
imp 6725 89
+ 1939 127
= 6727 542
* 1099 1
+ 6729 244
= 6730 542
imp 6731 204
imp 6728 6732
imp 6726 6733
all 6734
= 5566 415
imp 6736 89
all 6737
imp 6738 89
+ 2026 244
= 6740 414
* 1837 1
+ 6742 17
= 6743 414
imp 6744 204
imp 6741 6745
imp 6739 6746
all 6747
all 6748
= 851 2572
imp 6750 89
all 6751
imp 6752 89
* 415 5
+ 6754 112
= 6755 398
* 415 1
+ 6757 17
= 6758 398
imp 6759 204
imp 6756 6760
imp 6753 6761
all 6762
all 6763
all 6764
= 857 293
= 860 293
imp 6767 204
imp 6766 6768
imp 855 6769
all 6770
all 6771
all 6772
all 6773
spec 869 244 1617
spec 6774 127 6775
spec 6765 17 6776
spec 6749 112 6777
spec 6735 1 6778
spec 6722 5 6779
mp 6711 6780 1617
mp 861 6781 1617
mp 858 6782 1617
mp 108 6707 6783
= 1938 1099
imp 6785 89
all 6786
imp 6787 89
= 6697 271
= 6701 271
imp 6790 627
imp 6789 6791
imp 6788 6792
= 5566 1837
imp 6794 89
all 6795
imp 6796 89
+ 1939 244
= 6798 542
+ 6729 127
= 6800 542
imp 6801 204
imp 6799 6802
imp 6797 6803
all 6804
= 3698 415
imp 6806 89
all 6807
imp 6808 89
+ 2026 271
= 6810 414
imp 6811 6745
imp 6809 6812
all 6813
all 6814
spec 6765 112 6776
spec 6815 17 6816
spec 6805 5 6817
spec 6793 1 6818
mp 855 6819 1617
mp 858 6820 1617
mp 861 6821 1617
mp 204 6784 6822
subst 6256 5 1 6823 6258
subst 3467 1 5 6824 3469
refl 6682
law 6826
subst 6703 5 1 6825 6827
= 1 6716
refl 860
law 6830
subst 6829 860 244 1617 6831
subst 6699 860 6682 6828 6832
subst 6698 244 6682 6833 1617
mp 6683 6695 6834
mp 6681 1617 6835
intro 6836
gen 6837
mp 6680 1617 6838
intro 6839
dne 6840
mp 37 1617 6841
intro 6842
gen 6843
mp 878 1617 6844
intro 6845
dne 6846
intro 6847
mp 886 1617 1617
intro 6849
intro 6850
mp 888 1617 6851
intro 6852
dne 6853
mp 886 6848 6854
intro 6855
mp 479 1617 1617
intro 6857
intro 6858
mp 888 1617 6859
intro 6860
dne 6861
mp 479 6856 6862
intro 6863
mp 889 6864 1617
intro 6865
mp 879 1617 1617
intro 6867
intro 6868
mp 881 1617 6869
intro 6870
dne 6871
mp 879 6866 6872
intro 6873
mp 874 1617 1617
intro 6875
intro 6876
mp 881 1617 6877
intro 6878
dne 6879
mp 874 6874 6880
intro 6881
mp 882 6882 1617
intro 6883
intro 6884
gen 6885
gen 6886
gen 6887
gen 6888
mp 895 6678 6889
intro 6890
s 6697
+ 6892 1
= 6893 6697
imp 6894 89
all 6895
imp 6896 89
spec 181 857 1617
+ 6716 1
= 6899 6697
imp 6900 89
all 6901
imp 6902 89
= 6893 6716
imp 6904 89
all 6905
imp 6906 89
* 1099 112
+ 6908 244
s 6909
+ 6910 1
* 1099 17
+ 6912 127
= 6911 6913
imp 6914 89
all 6915
imp 6916 89
+ 6913 1
= 6918 5
imp 6919 89
all 6920
imp 6921 89
= 6911 5
imp 6923 89
all 6924
imp 6925 89
imp 6922 6926
imp 6917 6927
* 1837 127
+ 6929 271
s 6930
+ 6931 1
= 6932 17
imp 6933 89
all 6934
imp 6935 89
= 6932 5
imp 6937 89
all 6938
imp 6939 89
imp 108 6940
imp 6936 6941
all 6942
s 857
spec 125 6944 1617
spec 6943 860 6945
spec 6928 857 6946
+ 6696 255
+ 6948 1
= 6949 6716
imp 6950 89
all 6951
imp 6952 89
= 6893 6948
imp 6954 89
all 6955
imp 6956 89
+ 6908 1099
= 6911 6958
imp 6959 89
all 6960
imp 6961 89
+ 6958 1
= 6963 5
imp 6964 89
all 6965
imp 6966 89
imp 6967 6926
imp 6962 6968
+ 856 535
spec 6943 6970 6945
spec 6969 860 6971
+ 6696 535
+ 6973 1
= 6974 6948
imp 6975 89
all 6976
imp 6977 89
= 6893 6973
imp 6979 89
all 6980
imp 6981 89
+ 6908 255
= 6911 6983
imp 6984 89
all 6985
imp 6986 89
+ 6983 1
= 6988 5
imp 6989 89
all 6990
imp 6991 89
imp 6992 6926
imp 6987 6993
+ 856 237
spec 6943 6995 6945
spec 6994 6970 6996
= 6944 6995
= 6892 1
imp 6999 6926
spec 110 6944 1617
spec 7000 6995 7001
= 1 6973
addS 856 112
law 7004
refl 6995
law 7006
subst 7003 6995 6944 7005 7007
mp 6998 7002 7008
mp 6982 6997 7009
+ 6696 1
= 7011 6696
imp 7012 89
all 7013
imp 7014 89
+ 6908 1
= 7016 6908
imp 7017 89
all 7018
imp 7019 89
= 1938 5
imp 7021 89
all 7022
imp 7023 89
+ 6908 5
= 6988 7025
imp 7026 89
all 7027
imp 7028 89
imp 7024 7029
imp 7020 7030
+ 6929 1
= 7032 6929
imp 7033 89
all 7034
imp 7035 89
+ 6929 17
+ 7037 1
+ 6929 5
= 7038 7039
imp 7040 89
all 7041
imp 7042 89
imp 108 7043
imp 7036 7044
all 7045
* 415 244
+ 7047 1
= 7048 112
imp 7049 89
all 7050
imp 7051 89
+ 7047 17
+ 7053 1
= 7054 135
imp 7055 89
all 7056
imp 7057 89
imp 108 7058
imp 7052 7059
all 7060
all 7061
spec 144 856 1617
spec 7062 856 7063
spec 7046 237 7064
spec 7031 535 7065
spec 92 856 1617
mp 7015 7066 7067
mp 855 7068 1617
mp 6978 7010 7069
mp 6957 6972 7070
+ 256 1
= 7072 6716
imp 7073 89
all 7074
imp 7075 89
= 6949 256
imp 7077 89
all 7078
imp 7079 89
= 6963 6912
imp 7081 89
all 7082
imp 7083 89
+ 6912 1
= 7085 5
imp 7086 89
all 7087
imp 7088 89
imp 7089 6967
imp 7084 7090
+ 6929 1837
+ 7092 1
= 7093 17
imp 7094 89
all 7095
imp 7096 89
= 7093 5
imp 7098 89
all 7099
imp 7100 89
imp 108 7101
imp 7097 7102
all 7103
spec 125 6970 1617
spec 7104 859 7105
spec 7091 860 7106
* 255 168
+ 7108 1
= 7109 256
imp 7110 89
all 7111
imp 7112 89
= 6949 7108
imp 7114 89
all 7115
imp 7116 89
* 1099 237
= 6963 7118
imp 7119 89
all 7120
imp 7121 89
+ 7118 1
= 7123 5
imp 7124 89
all 7125
imp 7126 89
imp 7127 6967
imp 7122 7128
* 535 6
spec 7104 7130 7105
spec 7129 859 7131
= 6970 7130
= 6948 1
imp 7134 6967
spec 110 6970 1617
spec 7135 7130 7136
= 1 7108
mulS 535 5
law 7139
refl 7130
law 7141
subst 7138 7130 6970 7140 7142
mp 7133 7137 7143
mp 7117 7132 7144
= 1938 255
imp 7146 89
all 7147
imp 7148 89
= 5566 1099
imp 7150 89
all 7151
imp 7152 89
= 7123 1939
imp 7154 89
all 7155
imp 7156 89
imp 5843 7157
imp 7153 7158
= 3698 1837
imp 7160 89
all 7161
imp 7162 89
* 1837 17
+ 7164 1
= 7165 2026
imp 7166 89
all 7167
imp 7168 89
imp 108 7169
imp 7163 7170
all 7171
= 3471 112
imp 7173 89
all 7174
imp 7175 89
+ 3699 1
= 7177 148
imp 7178 89
all 7179
imp 7180 89
imp 108 7181
imp 7176 7182
all 7183
all 7184
spec 157 535 1617
spec 7185 535 7186
spec 7172 6 7187
spec 7159 1 7188
spec 92 535 1617
mp 7149 7189 7190
mp 186 7191 1617
mp 7113 7145 7192
mp 7080 7107 7193
= 860 860
spec 7074 17 1617
mp 7195 7196 6831
intro 7197
mp 7076 7194 7198
mp 6953 7071 7199
mp 6907 6947 7200
= 860 857
= 6716 1
imp 7203 6922
spec 110 860 1617
spec 7204 857 7205
= 1 6697
refl 857
law 7208
subst 7207 857 244 1617 7209
subst 7203 244 857 7210 1617
mp 7202 7206 7211
mp 6903 7201 7212
mp 6897 6898 7213
intro 7214
imp 204 89
spec 849 1 1617
spec 848 5 7217
mp 7216 7218 1617
mp 186 7215 7219
intro 7220
dne 7221
intro 7222
intro 7223
intro 7224
gen 7225
gen 7226
gen 7227
gen 7228
gen 7229
gen 7230
mp 870 6891 7231
intro 7232
imp 3467 89
spec 209 5 3417
imp 635 627
spec 206 5 1617
spec 7236 1 7237
mp 200 7238 1617
mp 204 7235 7239
imp 6222 121
spec 110 5 1617
spec 7241 1 7242
subst 3467 1 5 1617 3469
mp 104 7243 7244
mp 108 1617 7245
intro 7246
mp 7234 7240 7247
intro 7248
gen 7249
gen 7250
mp 850 7233 7251
intro 7252
+ 5 509
= 7254 127
spec 6066 509 1617
* 5 239
+ 17 7257
= 7258 1
= 25 42
spec 15 5 1617
spec 7260 509 7261
subst 7259 510 127 6653 7262
mp 7255 7256 7263
intro 7264
mp 6068 1617 7265
intro 7266
gen 7267
mp 513 6645 7268
intro 7269
dne 7270
intro 7271
gen 7272
gen 7273
gen 7274
gen 7275
mp 847 7253 7276
intro 7277
= 7 127
imp 7279 89
all 7280
imp 7281 89
* 6 244
s 7283
* 7284 1
* 3016 17
s 7286
= 7285 7287
imp 7288 89
all 7289
imp 7290 89
imp 7282 7291
all 7292
imp 7293 89
all 7294
imp 204 676
imp 592 7296
all 7297
* 6 271
s 7299
* 7300 1
* 2926 17
s 7302
= 7301 7303
imp 7304 89
all 7305
imp 7306 89
imp 730 7307
all 7308
imp 7309 89
all 7310
imp 7311 89
imp 7298 7312
imp 668 7313
spec 747 17 1617
spec 7314 5 7315
mp 785 7316 1617
mp 792 7317 1617
= 5 3202
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 3201 7323
imp 7324 89
imp 985 5503
imp 970 7326
all 7327
all 7328
imp 7329 89
imp 7325 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
s 6647
* 238 244
+ 7337 17
* 7336 7338
+ 244 7339
= 7340 246
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 243 7345
imp 7346 89
* 553 112
s 7348
* 552 542
+ 7350 127
* 7349 7351
+ 542 7352
= 7353 811
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 809 7358
imp 7359 89
imp 818 7360
imp 803 7361
all 7362
all 7363
imp 7364 89
imp 7347 7365
imp 7366 89
s 500
* 494 127
+ 7369 5
* 7368 7370
+ 127 7371
spec 7333 7372 1617
= 25 238
imp 7374 89
all 7375
imp 7376 89
imp 121 6231
spec 175 5 1617
spec 7378 494 7379
= 128 238
imp 7381 89
all 7382
imp 7383 89
= 25 127
imp 7385 89
all 7386
imp 7387 89
= 113 244
imp 7389 89
all 7390
imp 7391 89
imp 5266 121
imp 7392 7393
= 128 17
imp 7395 89
all 7396
imp 7397 89
imp 108 923
imp 7398 7399
all 7400
spec 125 5 1617
spec 7401 112 7402
spec 7394 494 7403
mp 7388 7404 1617
+ 2884 1
= 7406 238
imp 7407 89
all 7408
imp 7409 89
= 128 2884
imp 7411 89
all 7412
imp 7413 89
* 51 244
= 5262 7415
imp 7416 89
all 7417
imp 7418 89
+ 7415 1
= 7420 5
imp 7421 89
all 7422
imp 7423 89
imp 7424 5266
imp 7419 7425
= 5274 17
imp 7427 89
all 7428
imp 7429 89
imp 108 5278
imp 7430 7431
all 7432
spec 125 112 1617
spec 7433 2861 7434
spec 7426 494 7435
= 112 2861
imp 6321 5266
spec 110 112 1617
spec 7438 2861 7439
= 1 2884
spec 56 112 1617
refl 2861
law 7443
subst 7441 2861 112 7442 7444
mp 7437 7440 7445
mp 7414 7436 7446
= 128 127
imp 7448 89
all 7449
imp 7450 89
= 470 237
imp 7452 89
all 7453
imp 7454 89
= 470 535
imp 7456 89
all 7457
imp 7458 89
= 7420 856
imp 7460 89
all 7461
imp 7462 89
imp 5266 7463
imp 7459 7464
= 470 255
imp 7466 89
all 7467
imp 7468 89
+ 2899 1
= 7470 256
imp 7471 89
all 7472
imp 7473 89
imp 108 7474
imp 7469 7475
all 7476
= 7470 148
imp 7478 89
all 7479
imp 7480 89
imp 108 7481
imp 785 7482
all 7483
all 7484
spec 157 51 1617
spec 7485 168 7486
spec 7477 112 7487
spec 7465 112 7488
spec 474 17 1617
mp 7455 7489 7490
spec 92 112 1617
mp 7451 7491 7492
mp 7410 7447 7493
mp 7384 7405 7494
mp 7377 7380 7495
mp 243 1617 7496
* 1 7370
+ 7498 127
* 7499 495
+ 7500 5
= 7372 7501
spec 7342 7499 1617
s 762
* 7504 7338
+ 244 7505
* 1 7338
+ 7507 244
* 7508 239
+ 7509 17
= 7506 7510
s 6525
* 3015 271
+ 7513 5
* 7512 7514
+ 271 7515
* 1 7514
+ 7517 271
* 7518 3016
+ 7519 5
= 7516 7520
all 7521
s 6544
* 552 17
+ 7524 5
* 7523 7525
+ 17 7526
* 1 7525
+ 7528 17
* 7529 553
+ 7530 5
= 7527 7531
all 7532
all 7533
spec 760 494 1617
spec 7534 127 7535
spec 7522 5 7536
spec 7511 1 7537
mp 7502 7503 7538
intro 7539
mp 7344 7497 7540
intro 7541
mp 7347 1617 7542
= 6587 7352
imp 7544 89
all 7545
imp 7546 89
* 2971 1
= 7548 5
imp 7549 89
all 7550
imp 7551 89
+ 414 5
= 7553 2977
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 2975 7558
imp 7559 89
imp 7552 7560
imp 2984 7561
+ 7513 112
* 7287 7563
* 4200 1
= 7565 5
imp 7566 89
all 7567
imp 7568 89
+ 398 5
= 7570 4206
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 4204 7575
imp 7576 89
imp 7569 7577
imp 4213 7578
all 7579
= 169 5660
imp 7581 89
all 7582
imp 7583 89
+ 5665 17
= 293 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7584 7590
imp 7591 89
* 5660 1
= 7593 5
imp 7594 89
all 7595
imp 7596 89
+ 293 5
= 7598 7585
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 7584 7603
imp 7604 89
imp 7597 7605
imp 7592 7606
all 7607
all 7608
= 1031 246
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 243 7614
imp 7615 89
+ 1031 5
= 7617 246
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 243 7622
imp 7623 89
imp 766 7624
imp 7616 7625
all 7626
all 7627
all 7628
spec 780 271 1617
spec 7629 244 7630
spec 7609 5 7631
spec 7580 1 7632
spec 7562 7564 7633
mp 818 7634 1617
= 6587 7349
imp 7636 89
all 7637
imp 7638 89
* 1101 127
s 7640
= 7548 7641
imp 7642 89
all 7643
imp 7644 89
* 7641 5
= 7548 7646
imp 7647 89
all 7648
imp 7649 89
imp 7645 7650
= 7565 17
imp 7652 89
all 7653
imp 7654 89
= 7565 69
imp 7656 89
all 7657
imp 7658 89
imp 7655 7659
all 7660
spec 612 7284 1617
spec 7661 7287 7662
spec 7651 7563 7663
* 6 542
s 7665
* 7666 1
= 7667 7641
imp 7668 89
all 7669
imp 7670 89
imp 275 7671
spec 7672 5 1617
mp 803 7673 1617
mp 7639 7664 7674
mp 7547 7635 7675
intro 7676
intro 7677
gen 7678
gen 7679
mp 7364 7543 7680
intro 7681
mp 7367 7373 7682
intro 7683
mp 7335 1617 7684
intro 7685
gen 7686
mp 7295 7318 7687
intro 7688
dne 7689
intro 7690
intro 7691
intro 7692
gen 7693
gen 7694
gen 7695
gen 7696
mp 842 7278 7697
intro 7698
mp 243 1617 1617
intro 7700
intro 7701
mp 252 1617 7702
intro 7703
dne 7704
mp 243 1617 7705
mp 250 1617 1617
intro 7707
intro 7708
mp 252 1617 7709
intro 7710
dne 7711
+ 271 17
= 7713 3202
imp 7714 89
all 7715
imp 7716 89
= 6525 17
imp 7718 89
all 7719
+ 542 112
+ 558 127
= 7721 7722
imp 7723 89
all 7724
imp 7725 89
* 8 3016
+ 7727 112
= 7713 7728
spec 7724 8 1617
* 18 553
+ 7731 127
= 5557 7732
* 5 3016
+ 7734 112
refl 271
law 7736
subst 2923 271 7735 1617 7737
* 17 553
+ 7739 127
+ 7740 1
= 7741 7732
= 1 112
* 553 5
= 1 7744
refl 6525
law 7746
subst 7745 6525 17 1617 7747
refl 17
law 7749
subst 7743 17 6525 7748 7750
+ 7740 7744
= 7752 1
* 127 244
* 1 7754
* 1 244
* 5 7754
* 5 244
+ 7758 112
+ 7757 7759
+ 5 7760
+ 7756 7761
+ 7755 7762
+ 1 7763
= 1 7732
= 7732 1
+ 7757 7758
+ 5 7767
+ 7756 7768
+ 7755 7769
+ 1 7770
+ 7771 112
* 244 271
* 5 7773
* 5 271
* 17 7773
* 17 271
+ 7776 7777
+ 17 7778
+ 7775 7779
+ 7774 7780
+ 5 7781
+ 7782 127
= 7783 1
+ 7770 112
+ 1 7785
+ 7781 127
+ 5 7787
= 7788 8
= 7787 1
+ 7769 112
+ 7755 7791
+ 7780 127
+ 7774 7793
+ 7774 1
= 7794 7795
= 7793 1
+ 7768 112
+ 7756 7798
+ 7779 127
+ 7775 7800
+ 7775 1
= 7801 7802
= 7800 1
+ 7767 112
+ 5 7805
+ 7778 127
+ 17 7807
= 7808 25
+ 7778 1
+ 7777 1
+ 7776 7811
= 7810 7812
* 271 542
* 112 7814
+ 7815 5
+ 7816 1
+ 7815 8
= 7817 7818
all 7819
spec 23 7757 1617
spec 7820 7758 7821
spec 7813 112 7822
refl 7806
law 7824
subst 7809 7805 7760 7823 7825
+ 7779 1
+ 17 7810
= 7827 7828
+ 112 8
= 159 7830
all 7831
spec 23 5 1617
spec 7832 7767 7833
spec 7829 112 7834
subst 7804 7806 7761 7826 7835
refl 7799
law 7837
subst 7803 7798 7761 7836 7838
+ 7780 1
+ 7775 7827
= 7840 7841
* 17 542
+ 7843 5
+ 7844 1
+ 7843 8
= 7845 7846
all 7847
spec 23 7756 1617
spec 7848 7768 7849
spec 7842 112 7850
subst 7797 7799 7762 7839 7851
refl 7792
law 7853
subst 7796 7791 7762 7852 7854
+ 7781 1
+ 7774 7840
= 7856 7857
* 17 7814
+ 7859 5
+ 7860 1
+ 7859 8
= 7861 7862
all 7863
spec 23 7755 1617
spec 7864 7769 7865
spec 7858 112 7866
subst 7790 7792 7763 7855 7867
refl 7786
law 7869
subst 7789 7785 7763 7868 7870
+ 7782 1
+ 5 7856
= 7872 7873
spec 23 1 1617
spec 22 7770 7875
spec 7874 112 7876
subst 7784 7786 7764 7871 7877
= 7732 6684
= 7731 1
+ 7754 244
+ 51 7881
* 13 7882
+ 7773 271
+ 51 7884
* 310 7885
= 7886 1
+ 7755 7756
+ 1 7888
+ 7889 7768
+ 7774 7775
+ 5 7891
+ 7892 7779
= 7893 1
+ 7888 7768
+ 1 7895
+ 7891 7779
+ 5 7897
= 7898 8
+ 7891 1
+ 7774 7802
= 7900 7901
spec 7864 7756 7865
spec 7902 7768 7903
refl 7896
law 7905
subst 7899 7895 7770 7904 7906
+ 7892 1
+ 5 7900
= 7908 7909
spec 22 7888 7875
spec 7910 7768 7911
subst 7894 7896 7771 7907 7912
* 1 7882
* 5 7882
+ 7914 7915
* 5 7885
* 17 7885
+ 7917 7918
= 7919 1
+ 7889 7915
+ 7892 7918
= 7922 7908
= 7918 1
* 5 51
* 5 7881
+ 7925 7926
* 17 51
* 17 7884
+ 7928 7929
= 7930 1
+ 5 7926
+ 17 7929
= 7933 25
+ 7773 1
* 17 7935
+ 7776 70
= 7936 7937
* 112 8
+ 148 601
= 7939 7940
all 7941
spec 74 5 1617
spec 7942 7754 7943
spec 7938 244 7944
refl 7932
law 7946
subst 7934 7926 7767 7945 7947
+ 1 7929
= 7930 7949
spec 53 5 1617
refl 7927
law 7952
subst 7950 7925 5 7951 7953
subst 7931 7932 7768 7948 7954
* 17 470
+ 7928 70
= 7956 7957
spec 7942 51 7943
spec 7958 7881 7959
subst 7924 7927 7768 7955 7960
refl 7921
law 7962
subst 7923 7915 7768 7961 7963
+ 1 7918
= 7919 7965
= 7917 1
* 1 7881
+ 52 7968
* 5 7884
+ 7925 7970
= 7971 1
+ 1 7968
+ 5 7970
= 7974 8
* 5 7935
+ 7774 59
= 7976 7977
spec 74 1 1617
spec 73 7754 7979
spec 7978 244 7980
refl 7973
law 7982
subst 7975 7968 7888 7981 7983
+ 1 7970
= 7971 7985
spec 53 1 1617
refl 7969
law 7988
subst 7986 52 1 7987 7989
subst 7972 7973 7889 7984 7990
* 5 470
+ 7925 59
= 7992 7993
spec 73 51 7979
spec 7994 7881 7995
subst 7967 7969 7889 7991 7996
refl 7916
law 7998
subst 7966 7914 7889 7997 7999
subst 7920 7921 7890 7964 8000
* 310 1
+ 59 70
= 8002 8003
spec 80 1 1617
spec 79 5 8005
spec 8004 7882 8006
subst 7887 7916 7890 8001 8007
subst 7887 7890 7771 7913 8008
* 13 3016
* 310 553
= 8011 8002
= 553 1
+ 7881 51
+ 7884 51
= 8015 1
+ 51 244
+ 7754 8017
+ 7773 470
+ 51 7935
= 8019 8020
+ 7814 8
+ 7814 1
+ 5 8023
= 8022 8024
all 8025
spec 34 7754 1617
spec 8026 51 8027
spec 8021 244 8028
+ 244 51
+ 7754 8030
+ 271 51
+ 7773 8032
= 8033 7935
+ 1 271
= 5274 8035
spec 15 244 1617
spec 8036 51 8037
refl 8031
law 8039
subst 8034 8030 8017 8038 8040
+ 7884 1
+ 7773 5274
= 8042 8043
+ 7814 5
+ 8045 1
= 8046 8022
all 8047
spec 23 7754 1617
spec 8048 244 8049
spec 8044 51 8050
subst 8016 8031 8018 8041 8051
subst 8016 8018 7882 8029 8052
s 7881
= 1 8015
+ 7881 0
s 8056
+ 7884 0
s 8058
= 8059 193
add0 7881
law 8061
refl 8057
law 8063
subst 8060 8056 7881 8062 8064
addS 7881 0
law 8066
subst 8016 8057 8054 8065 8067
refl 8014
law 8069
subst 8055 8014 8054 8068 8070
= 553 193
= 552 1
+ 51 127
* 8074 244
* 8017 271
= 8076 1
+ 244 7754
spec 8036 7754 8037
+ 7415 7754
* 51 271
+ 8081 7773
+ 1 7773
= 8082 8083
spec 56 244 1617
refl 8080
law 8086
subst 8084 7415 244 8085 8087
* 8017 1
* 244 1
+ 55 8090
= 8089 8091
+ 51 5
* 8093 1
+ 55 59
= 8094 8095
all 8096
spec 80 51 1617
spec 8097 127 8098
spec 8092 244 8099
subst 8077 8080 8078 8088 8100
subst 8077 8078 7881 8079 8101
* 1 271
= 552 8103
= 255 1
+ 127 51
= 5262 6688
spec 15 127 1617
spec 8107 51 8108
= 1 8030
= 8030 1
+ 127 0
s 8112
+ 244 0
s 8114
= 8115 193
add0 127
law 8117
refl 8113
law 8119
subst 8116 8112 127 8118 8120
addS 127 0
law 8122
subst 8111 8113 535 8121 8123
refl 8106
law 8125
subst 8110 8106 535 8124 8126
subst 8105 8106 8074 8109 8127
refl 3015
law 8129
subst 8104 535 8074 8128 8130
subst 8073 8075 7881 8102 8131
refl 3016
law 8133
subst 8072 3015 7881 8132 8134
subst 8013 8054 8014 8071 8135
subst 8013 8014 7882 8053 8136
refl 8010
law 8138
subst 8012 3016 7882 8137 8139
= 7731 558
spec 7260 1 7261
refl 7727
law 8143
subst 8141 8 13 8142 8144
subst 7880 8010 7883 8140 8145
subst 7880 7883 7771 8009 8146
refl 7728
law 8148
subst 7879 7727 7771 8147 8149
subst 7766 7772 7764 7878 8150
subst 7765 7728 7764 8151 8149
+ 7761 7889
+ 7777 127
+ 7776 8154
+ 17 8155
+ 8156 7892
= 8157 1
+ 7756 7760
+ 7755 8159
+ 1 8160
+ 5 8161
+ 7775 8155
+ 7774 8163
+ 5 8164
+ 17 8165
= 8166 1
+ 5 8160
+ 1 8168
+ 17 8164
+ 5 8170
= 8171 8
= 8170 1
+ 5 8159
+ 7755 8174
+ 17 8163
+ 7774 8176
= 8177 7795
+ 17 7802
+ 7775 25
= 8179 8180
+ 5 113
= 7830 8182
all 8183
spec 34 5 1617
spec 8184 7756 8185
spec 8181 7760 8186
refl 8175
law 8188
subst 8178 8174 7762 8187 8189
+ 17 7795
+ 7774 25
= 8191 8192
spec 8184 7755 8185
spec 8193 8159 8194
subst 8173 8175 7763 8190 8195
refl 8169
law 8197
subst 8172 8168 7763 8196 8198
spec 8184 1 8185
spec 32 8160 8200
subst 8167 8169 7764 8199 8201
+ 7760 7889
+ 5 8203
+ 8155 7892
+ 17 8205
= 8206 25
= 8205 1
+ 7756 7759
+ 7755 8209
+ 1 8210
+ 7757 8211
+ 7775 8154
+ 7774 8213
+ 5 8214
+ 7776 8215
= 8216 1
+ 7757 8210
+ 1 8218
+ 7776 8214
+ 5 8220
= 8221 8
= 8220 1
+ 7757 8209
+ 7755 8224
+ 7776 8213
+ 7774 8226
= 8227 7795
+ 7776 7802
+ 7776 1
+ 7775 8230
= 8229 8231
+ 7815 1
+ 5 8233
= 7818 8234
all 8235
spec 34 7757 1617
spec 8236 7756 8237
spec 8232 7759 8238
refl 8225
law 8240
subst 8228 8224 8159 8239 8241
+ 7776 7795
+ 7774 8230
= 8243 8244
spec 8236 7755 8237
spec 8245 8209 8246
subst 8223 8225 8160 8242 8247
refl 8219
law 8249
subst 8222 8218 8160 8248 8250
+ 7776 8
+ 5 8230
= 8252 8253
spec 8236 1 8237
spec 8254 8210 8255
subst 8217 8219 8161 8251 8256
+ 7759 7889
+ 7757 8258
+ 8154 7892
+ 7776 8260
= 8261 8230
= 8260 1
+ 7756 112
+ 7755 8264
+ 1 8265
+ 7758 8266
+ 7775 127
+ 7774 8268
+ 5 8269
+ 7777 8270
= 8271 1
+ 7758 8265
+ 1 8273
+ 7777 8269
+ 5 8275
= 8276 8
= 8275 1
+ 7758 8264
+ 7755 8279
+ 7777 8268
+ 7774 8281
= 8282 7795
+ 7777 7802
+ 7775 7811
= 8284 8285
* 112 542
+ 8287 8
+ 8287 1
+ 5 8289
= 8288 8290
all 8291
spec 34 7758 1617
spec 8292 7756 8293
spec 8286 112 8294
refl 8280
law 8296
subst 8283 8279 8209 8295 8297
+ 7777 7795
+ 7774 7811
= 8299 8300
spec 8292 7755 8293
spec 8301 8264 8302
subst 8278 8280 8210 8298 8303
refl 8274
law 8305
subst 8277 8273 8210 8304 8306
+ 7777 8
+ 5 7811
= 8308 8309
spec 8292 1 8293
spec 8310 8265 8311
subst 8272 8274 8211 8307 8312
+ 112 7889
+ 7758 8314
+ 127 7892
+ 7777 8316
= 8317 7811
= 8316 1
+ 112 7888
+ 1 8320
+ 127 7891
+ 5 8322
= 8323 8
= 8322 1
+ 112 7756
+ 7755 8326
+ 127 7775
+ 7774 8328
= 8329 7795
= 128 6684
spec 15 112 1617
spec 8331 7756 8332
refl 8327
law 8334
subst 8330 8326 8264 8333 8335
+ 127 7795
+ 7774 128
= 8337 8338
+ 244 8
+ 5 5262
= 8340 8341
all 8342
spec 34 112 1617
spec 8343 7755 8344
spec 8339 7756 8345
subst 8325 8327 8265 8336 8346
refl 8321
law 8348
subst 8324 8320 8265 8347 8349
+ 127 8
+ 5 128
= 8351 8352
spec 8343 1 8344
spec 8353 7888 8354
subst 8319 8321 8266 8350 8355
refl 8315
law 8357
subst 8318 8314 8266 8356 8358
+ 8154 1
+ 7777 128
= 8360 8361
+ 8287 5
+ 8363 1
= 8364 8288
all 8365
spec 23 7758 1617
spec 8366 112 8367
spec 8362 7889 8368
subst 8263 8315 8267 8359 8369
subst 8263 8267 8211 8313 8370
refl 8259
law 8372
subst 8262 8258 8211 8371 8373
+ 8155 1
+ 7776 8360
= 8375 8376
spec 7820 7759 7821
spec 8377 7889 8378
subst 8208 8259 8212 8374 8379
subst 8208 8212 8161 8257 8380
refl 8204
law 8382
subst 8207 8203 8161 8381 8383
+ 8156 1
+ 17 8375
= 8385 8386
spec 7832 7760 7833
spec 8387 7889 8388
subst 8158 8204 8162 8384 8389
subst 8158 8162 7764 8202 8390
+ 7761 6525
+ 8156 7744
= 8393 8385
= 7744 1
* 7882 1
* 7885 5
= 8397 1
* 7881 1
+ 55 8399
* 7884 5
+ 218 8401
= 8402 1
+ 1 8399
+ 5 8401
= 8405 8
= 8401 1
* 7754 1
+ 8408 8090
* 7773 5
* 271 5
+ 8410 8411
= 8412 1
+ 7755 8090
+ 7774 8411
= 8415 7795
* 271 1
= 8417 8103
spec 66 244 1617
spec 8418 1 8419
refl 8414
law 8421
subst 8416 8090 7756 8420 8422
+ 1 8411
= 8412 8424
= 8410 1
* 127 7756
* 244 7775
= 8428 1
* 1 127
* 8430 244
* 7758 1
* 5 8090
= 8432 8433
spec 86 1 1617
spec 85 127 8435
spec 8434 244 8436
* 127 1
* 8438 244
* 244 5
* 8440 271
= 8441 8103
= 8090 7756
spec 66 127 1617
spec 8443 1 8444
refl 8439
law 8446
subst 8442 8438 8430 8445 8447
= 1 8441
* 8440 1
* 244 59
= 8450 8451
* 8411 1
* 271 59
= 8453 8454
all 8455
spec 86 127 1617
spec 8456 1 8457
spec 8452 244 8458
subst 8449 8439 8427 8459 8447
subst 8429 8439 8431 8448 8460
subst 8429 8431 7755 8437 8461
* 127 8090
* 244 8411
= 8464 8090
refl 8463
law 8466
subst 8465 8090 7756 8420 8467
* 7773 1
* 244 8417
= 8469 8470
spec 8456 244 8457
spec 8471 1 8472
subst 8426 8463 8427 8468 8473
subst 8426 8427 7755 8462 8474
refl 8409
law 8476
subst 8425 8408 7755 8475 8477
subst 8413 8414 7888 8423 8478
* 7884 1
+ 8469 8417
= 8480 8481
* 8045 1
* 7814 1
+ 8484 59
= 8483 8485
all 8486
spec 80 7754 1617
spec 8487 244 8488
spec 8482 1 8489
subst 8407 8409 7888 8479 8490
refl 8404
law 8492
subst 8406 8399 7888 8491 8493
+ 1 8401
= 8402 8495
spec 56 1 1617
refl 8400
law 8498
subst 8496 55 1 8497 8499
subst 8403 8404 7889 8494 8500
* 7885 1
+ 55 8480
= 8502 8503
spec 8097 7881 8098
spec 8504 1 8505
subst 8398 8400 7889 8501 8506
= 7744 64
subst 8508 3016 7882 8137 7747
subst 8395 8396 7889 8507 8509
refl 8392
law 8511
subst 8394 6525 7889 8510 8512
+ 1 7744
= 7752 8514
= 7740 1
= 7740 6684
= 7739 1
= 7739 70
refl 7734
law 8520
subst 8519 3016 7882 8137 8521
subst 8518 7915 7768 7961 8522
refl 7735
law 8524
subst 8517 7734 7768 8523 8525
subst 8516 7798 7761 7836 8526
+ 7735 6525
refl 8528
law 8529
subst 8515 7735 7761 8527 8530
subst 7753 8392 8153 8513 8531
subst 7753 8153 7764 8391 8532
subst 7753 7764 7728 8152 8533
subst 7742 6525 17 7751 8534
subst 7733 7735 271 7738 8535
mp 7729 7730 8536
intro 8537
mp 7726 1617 8538
intro 8539
gen 8540
mp 7720 1617 8541
intro 8542
dne 8543
mp 7717 1617 8544
intro 8545
gen 8546
mp 249 7712 8547
intro 8548
dne 8549
mp 771 7706 8550
intro 8551
intro 8552
intro 8553
gen 8554
gen 8555
gen 8556
gen 8557
gen 8558
mp 781 7699 8559
intro 8560
+ 1126 17
* 953 8562
+ 112 8563
= 8564 1
* 5 112
* 1 8566
* 17 112
* 1 8568
* 112 112
* 17 8570
* 1 8571
+ 17 8568
+ 5 8573
+ 8572 8574
+ 8569 8575
+ 8567 8576
+ 64 8577
* 5 8562
+ 8579 112
* 8580 535
+ 8581 17
= 1 8582
= 8582 1
+ 8572 8573
+ 8569 8585
+ 8567 8586
+ 64 8587
+ 8588 5
* 5 17
* 17 127
* 5 8591
* 112 127
* 5 8593
* 127 127
* 112 8595
* 5 8596
+ 112 8593
+ 8597 8598
+ 8594 8599
+ 8592 8600
+ 8590 8601
+ 8602 17
= 8603 1
+ 8587 5
+ 64 8605
+ 8601 17
+ 8590 8607
+ 8590 1
= 8608 8609
= 8607 1
+ 8586 5
+ 8567 8612
+ 8600 17
+ 8592 8614
+ 8592 1
= 8615 8616
= 8614 1
+ 8585 5
+ 8569 8619
+ 8599 17
+ 8594 8621
+ 8594 1
= 8622 8623
= 8621 1
+ 8573 5
+ 8572 8626
+ 8598 17
+ 8597 8628
+ 8597 1
= 8629 8630
= 8628 1
+ 5 8568
+ 17 8633
+ 112 25
+ 17 113
= 8635 8636
all 8353
spec 34 17 1617
spec 8638 5 8639
spec 8637 8568 8640
+ 8568 5
+ 17 8642
+ 8593 17
+ 112 8644
= 8645 113
+ 8593 1
+ 1 8593
= 8647 8648
spec 15 8568 1617
spec 8649 5 8650
refl 8643
law 8652
subst 8646 8642 8633 8651 8653
+ 8598 1
+ 112 8647
= 8655 8656
+ 5367 1
= 8658 8351
all 8659
spec 23 17 1617
spec 8660 8568 8661
spec 8657 5 8662
subst 8632 8643 8634 8654 8663
subst 8632 8634 8574 8641 8664
refl 8627
law 8666
subst 8631 8626 8574 8665 8667
+ 8599 1
+ 8597 8655
= 8669 8670
* 244 244
* 127 8672
* 17 8673
+ 8674 5
+ 8675 1
+ 8674 8
= 8676 8677
all 8678
spec 23 8572 1617
spec 8679 8573 8680
spec 8671 5 8681
subst 8625 8627 8575 8668 8682
refl 8620
law 8684
subst 8624 8619 8575 8683 8685
+ 8600 1
+ 8594 8669
= 8687 8688
* 17 7754
+ 8690 5
+ 8691 1
+ 8690 8
= 8692 8693
all 8694
spec 23 8569 1617
spec 8695 8585 8696
spec 8689 5 8697
subst 8618 8620 8576 8686 8698
refl 8613
law 8700
subst 8617 8612 8576 8699 8701
+ 8601 1
+ 8592 8687
= 8703 8704
* 112 244
* 17 8706
+ 8707 5
+ 8708 1
+ 8707 8
= 8709 8710
all 8711
spec 23 8567 1617
spec 8712 8586 8713
spec 8705 5 8714
subst 8611 8613 8577 8702 8715
refl 8606
law 8717
subst 8610 8605 8577 8716 8718
+ 8602 1
+ 8590 8703
= 8720 8721
+ 8642 1
+ 8568 8
= 8723 8724
all 8725
spec 23 64 1617
spec 8726 8587 8727
spec 8722 5 8728
subst 8604 8606 8578 8719 8729
= 8582 42
= 8581 1
+ 8569 17
+ 64 8733
+ 51 112
* 8734 8735
+ 8594 112
+ 8590 8737
* 8738 8074
= 8739 1
+ 64 8567
+ 8741 8586
+ 8590 8592
+ 8743 1
+ 8590 8616
= 8744 8745
spec 8726 8567 8727
spec 8746 8586 8747
* 64 8735
* 8733 8735
+ 8749 8750
* 8590 8074
* 8737 8074
+ 8752 8753
= 8754 1
+ 8741 8750
+ 8743 8753
= 8757 8744
= 8753 1
+ 8569 8572
+ 8760 8573
+ 8594 8597
+ 8762 1
+ 8594 8630
= 8763 8764
spec 8695 8572 8696
spec 8765 8573 8766
* 8569 8735
* 17 8735
+ 8768 8769
* 8594 8074
* 112 8074
+ 8771 8772
= 8773 1
+ 8760 8769
+ 8762 8772
= 8776 8763
= 8772 1
+ 7928 8568
* 112 51
+ 8780 8593
= 8781 8648
spec 53 17 1617
refl 8779
law 8784
subst 8782 7928 17 8783 8785
* 112 470
+ 8780 601
= 8787 8788
* 127 8
* 127 5
+ 8791 8438
= 8790 8792
all 8793
spec 74 17 1617
spec 8794 51 8795
spec 8789 112 8796
subst 8778 8779 8573 8786 8797
refl 8775
law 8799
subst 8777 8769 8573 8798 8800
+ 1 8772
= 8773 8802
= 8771 1
* 8569 51
* 8569 112
+ 8805 8806
* 8594 51
* 8594 127
+ 8808 8809
= 8810 1
+ 8569 8806
+ 8594 8809
= 8813 8623
= 8809 1
* 8568 112
* 1 8816
* 8593 127
* 5 8818
= 8819 59
* 8593 1
* 112 8438
= 8821 8822
* 8791 1
* 127 59
= 8824 8825
all 8826
spec 86 17 1617
spec 8827 112 8828
spec 8823 112 8829
refl 8817
law 8831
subst 8820 8816 8571 8830 8832
* 8594 1
* 5 8821
= 8834 8835
spec 85 8568 8435
spec 8836 112 8837
subst 8815 8817 8572 8833 8838
refl 8812
law 8840
subst 8814 8806 8572 8839 8841
+ 1 8809
= 8810 8843
spec 53 8569 1617
refl 8807
law 8846
subst 8844 8805 8569 8845 8847
subst 8811 8812 8760 8842 8848
* 8594 470
+ 8808 8834
= 8850 8851
* 8690 8
* 8690 5
* 8690 1
+ 8854 8855
= 8853 8856
all 8857
spec 74 8569 1617
spec 8858 51 8859
spec 8852 112 8860
subst 8804 8807 8760 8849 8861
refl 8770
law 8863
subst 8803 8768 8760 8862 8864
subst 8774 8775 8761 8801 8865
* 8737 1
+ 8834 601
= 8867 8868
* 8691 1
+ 8855 59
= 8870 8871
all 8872
spec 80 8569 1617
spec 8873 17 8874
spec 8869 8735 8875
subst 8759 8770 8761 8866 8876
subst 8759 8761 8586 8767 8877
refl 8756
law 8879
subst 8758 8750 8586 8878 8880
+ 1 8753
= 8754 8882
= 8752 1
* 64 51
* 64 112
+ 8885 8886
* 8590 51
* 8590 127
+ 8888 8889
= 8890 1
+ 64 8886
+ 8590 8889
= 8893 8609
* 8590 1
* 5 70
= 8895 8896
spec 85 5 8435
spec 8897 112 8898
refl 8892
law 8900
subst 8894 8886 8567 8899 8901
+ 1 8889
= 8890 8903
spec 53 64 1617
refl 8887
law 8906
subst 8904 8885 64 8905 8907
subst 8891 8892 8741 8902 8908
* 8590 470
+ 8888 8895
= 8910 8911
* 8568 8
* 8568 5
* 8568 1
+ 8914 8915
= 8913 8916
all 8917
spec 74 64 1617
spec 8918 51 8919
spec 8912 112 8920
subst 8884 8887 8741 8909 8921
refl 8751
law 8923
subst 8883 8749 8741 8922 8924
subst 8755 8756 8742 8881 8925
* 8738 1
+ 8895 8867
= 8927 8928
* 8642 1
+ 8915 59
= 8930 8931
all 8932
spec 80 64 1617
spec 8933 8733 8934
spec 8929 8735 8935
subst 8740 8751 8742 8926 8936
subst 8740 8742 8588 8748 8937
* 8734 237
* 8738 535
= 8940 8927
= 535 1
+ 112 51
spec 8331 51 8332
= 1 8106
= 8106 1
+ 112 0
s 8947
= 8113 193
add0 112
law 8950
refl 8948
law 8952
subst 8949 8947 112 8951 8953
addS 112 0
law 8955
subst 8946 8948 237 8954 8956
refl 8943
law 8958
subst 8945 8943 237 8957 8959
subst 8942 8943 8735 8944 8960
refl 8939
law 8962
subst 8941 237 8735 8961 8963
* 1 535
= 8581 8965
= 8580 1
+ 64 8569
+ 8968 17
+ 8590 8594
+ 8970 1
+ 8590 8623
= 8971 8972
spec 8726 8569 8727
spec 8973 17 8974
= 8580 5557
= 8579 1
* 1 8633
* 5 25
+ 8590 59
= 8979 8980
spec 73 5 7979
spec 8981 8568 8982
= 8579 59
= 8562 1
= 8562 42
= 8438 8430
spec 66 112 1617
spec 8987 17 8988
refl 750
law 8990
subst 8986 657 8568 8989 8991
subst 8985 8642 8633 8651 8992
refl 753
law 8994
subst 8984 750 8633 8993 8995
subst 8977 8978 8968 8983 8996
refl 754
law 8998
subst 8976 753 8968 8997 8999
subst 8967 8969 8734 8975 9000
refl 755
law 9002
subst 8966 754 8734 9001 9003
subst 8732 8939 8736 8964 9004
subst 8732 8736 8588 8938 9005
refl 756
law 9007
subst 8731 755 8588 9006 9008
subst 8584 8589 8578 8730 9009
subst 8583 756 8578 9010 9008
+ 8572 8633
+ 8569 9012
+ 8567 9013
+ 64 9014
+ 17 9015
+ 17 8593
+ 8597 9017
+ 8594 9018
+ 8592 9019
+ 8590 9020
+ 112 9021
= 9022 1
+ 17 9014
+ 64 9024
+ 112 9020
+ 8590 9026
= 9027 8609
= 9026 1
+ 17 9013
+ 8567 9030
+ 112 9019
+ 8592 9032
= 9033 8616
= 9032 1
+ 17 9012
+ 8569 9036
+ 112 9018
+ 8594 9038
= 9039 8623
= 9038 1
+ 8572 8634
+ 112 9017
+ 8597 9043
= 9044 8630
refl 9042
law 9046
subst 9045 8634 8574 8641 9047
+ 112 8630
+ 8597 113
= 9049 9050
spec 8638 8572 8639
spec 9051 8633 9052
subst 9041 9042 8575 9048 9053
refl 9037
law 9055
subst 9040 9036 8575 9054 9056
+ 112 8623
+ 8594 113
= 9058 9059
spec 8638 8569 8639
spec 9060 9012 9061
subst 9035 9037 8576 9057 9062
refl 9031
law 9064
subst 9034 9030 8576 9063 9065
+ 112 8616
+ 8592 113
= 9067 9068
spec 8638 8567 8639
spec 9069 9013 9070
subst 9029 9031 8577 9066 9071
refl 9025
law 9073
subst 9028 9024 8577 9072 9074
+ 112 8609
+ 8590 113
= 9076 9077
spec 8638 64 8639
spec 9078 9014 9079
subst 9023 9025 8578 9075 9080
= 8564 113
= 8563 1
* 1 112
+ 1 9084
+ 51 9085
* 9086 8633
* 5 127
+ 5 9088
+ 51 9089
* 9090 9017
= 9091 1
+ 8567 8760
+ 64 9093
+ 8633 9094
+ 8592 8762
+ 8590 9096
+ 9017 9097
= 9098 1
+ 8572 8568
+ 8569 9100
+ 8567 9101
+ 64 9102
+ 5 9103
+ 8597 8593
+ 8594 9105
+ 8592 9106
+ 8590 9107
+ 17 9108
= 9109 1
+ 5 9102
+ 64 9111
+ 17 9107
+ 8590 9113
= 9114 8609
= 9113 1
+ 5 9101
+ 8567 9117
+ 17 9106
+ 8592 9119
= 9120 8616
= 9119 1
+ 5 9100
+ 8569 9123
+ 17 9105
+ 8594 9125
= 9126 8623
+ 17 8630
+ 8597 25
= 9128 9129
spec 8184 8572 8185
spec 9130 8568 9131
refl 9124
law 9133
subst 9127 9123 9012 9132 9134
+ 17 8623
+ 8594 25
= 9136 9137
spec 8184 8569 8185
spec 9138 9100 9139
subst 9122 9124 9013 9135 9140
refl 9118
law 9142
subst 9121 9117 9013 9141 9143
+ 17 8616
+ 8592 25
= 9145 9146
spec 8184 8567 8185
spec 9147 9101 9148
subst 9116 9118 9014 9144 9149
refl 9112
law 9151
subst 9115 9111 9014 9150 9152
+ 17 8609
+ 8590 25
= 9154 9155
spec 8184 64 8185
spec 9156 9102 9157
subst 9110 9112 9015 9153 9158
+ 8568 9094
+ 5 9160
+ 8593 9097
+ 17 9162
= 9163 25
= 9162 1
+ 8568 9093
+ 64 9166
+ 8593 9096
+ 8590 9168
= 9169 8609
= 9168 1
+ 8568 8760
+ 8567 9172
+ 8593 8762
+ 8592 9174
= 9175 8616
= 9174 1
+ 8568 8572
+ 8569 9178
+ 8593 8597
+ 8594 9180
= 9181 8623
spec 8649 8572 8650
refl 9179
law 9184
subst 9182 9178 9100 9183 9185
+ 8593 8623
+ 8594 8647
= 9187 9188
+ 7754 8
+ 7754 1
+ 5 9191
= 9190 9192
all 9193
spec 34 8568 1617
spec 9194 8569 9195
spec 9189 8572 9196
subst 9177 9179 9101 9186 9197
refl 9173
law 9199
subst 9176 9172 9101 9198 9200
+ 8593 8616
+ 8592 8647
= 9202 9203
spec 9194 8567 9195
spec 9204 8760 9205
subst 9171 9173 9102 9201 9206
refl 9167
law 9208
subst 9170 9166 9102 9207 9209
+ 8593 8609
+ 8590 8647
= 9211 9212
spec 9194 64 9195
spec 9213 9093 9214
subst 9165 9167 9103 9210 9215
refl 9161
law 9217
subst 9164 9160 9103 9216 9218
+ 9017 1
+ 17 8647
= 9220 9221
spec 7832 8568 7833
spec 9222 9094 9223
subst 9099 9161 9104 9219 9224
subst 9099 9104 9015 9159 9225
* 51 8633
* 9085 8633
+ 9227 9228
* 51 9017
* 9089 9017
+ 9230 9231
= 9232 1
+ 8633 9228
+ 9017 9231
= 9235 9220
= 9231 1
+ 8567 8572
+ 8968 9238
+ 8592 8597
+ 8970 9240
= 9241 1
+ 8569 9238
+ 64 9243
+ 8594 9240
+ 8590 9245
= 9246 8609
+ 8594 8616
+ 8592 8623
= 9248 9249
+ 8690 1
+ 5 9251
= 8693 9252
all 9253
spec 34 8569 1617
spec 9254 8567 9255
spec 9250 8572 9256
refl 9244
law 9258
subst 9247 9243 9093 9257 9259
spec 8973 9238 8974
subst 9242 9244 9094 9260 9261
* 9084 8633
+ 8978 9263
* 5 9017
* 9088 9017
+ 9265 9266
= 9267 1
+ 8968 9263
+ 8970 9266
= 9270 8971
= 9266 1
* 9084 5
* 9084 8568
+ 9273 9274
* 9088 17
* 9088 8593
+ 9276 9277
= 9278 1
+ 8567 9274
+ 8592 9277
= 9281 8616
= 9277 1
* 112 8568
* 1 9284
* 127 8593
* 5 9286
= 9287 59
= 9286 1
* 657 112
* 1126 127
= 9291 8430
refl 9290
law 9293
subst 9292 657 8568 8989 9294
= 1 9291
* 1126 1
* 127 601
= 9297 9298
all 8452
spec 86 112 1617
spec 9300 17 9301
spec 9299 112 9302
subst 9296 9290 9284 9303 9294
subst 9289 9290 8816 9295 9304
subst 9289 8816 8571 8830 9305
refl 9285
law 9307
subst 9288 9284 8571 9306 9308
* 9088 1
* 5 8438
= 9310 9311
spec 85 112 8435
spec 9312 8568 9313
subst 9283 9285 8572 9309 9314
refl 9280
law 9316
subst 9282 9274 8572 9315 9317
+ 1 9277
= 9278 9319
= 9276 1
* 1 148
* 5 146
= 9323 59
spec 8987 5 8988
refl 9322
law 9326
subst 9324 148 8566 9325 9327
spec 9312 5 9313
subst 9321 9322 8567 9328 9329
refl 9275
law 9331
subst 9320 9273 8567 9330 9332
subst 9279 9280 9238 9318 9333
* 9088 25
+ 9276 9310
= 9335 9336
* 17 244
* 9338 8
* 9338 5
* 9338 1
+ 9340 9341
= 9339 9342
all 9343
spec 74 9084 1617
spec 9344 5 9345
spec 9337 8568 9346
subst 9272 9275 9238 9334 9347
refl 9269
law 9349
subst 9271 9263 9238 9348 9350
+ 1 9266
= 9267 9352
refl 9264
law 9354
subst 9353 8978 8968 8983 9355
subst 9268 9269 9239 9351 9356
* 9089 1
+ 59 9310
= 9358 9359
spec 79 9084 8005
spec 9360 8633 9361
subst 9237 9264 9239 9357 9362
subst 9237 9239 9094 9262 9363
refl 9234
law 9365
subst 9236 9228 9094 9364 9366
+ 1 9231
= 9232 9368
= 9230 1
* 51 8568
+ 218 9371
* 51 8593
+ 2899 9373
= 9374 1
+ 5 9371
+ 17 9373
= 9377 25
spec 56 8568 1617
refl 9376
law 9380
subst 9378 9371 8568 9379 9381
+ 1 9373
= 9374 9383
spec 56 5 1617
refl 9372
law 9386
subst 9384 218 5 9385 9387
subst 9375 9376 8633 9382 9388
* 51 25
+ 2899 55
= 9390 9391
* 51 8
+ 218 55
= 9393 9394
all 9395
spec 74 51 1617
spec 9396 5 9397
spec 9392 8568 9398
subst 9370 9372 8633 9389 9399
refl 9229
law 9401
subst 9369 9227 8633 9400 9402
subst 9233 9234 9095 9367 9403
* 9090 1
+ 55 9358
= 9405 9406
spec 8097 9085 8098
spec 9407 8633 9408
subst 9092 9229 9095 9404 9409
subst 9092 9095 9015 9226 9410
* 9086 750
* 9090 8562
= 9413 9405
refl 9412
law 9415
subst 9414 750 8633 8993 9416
* 1 8562
= 8563 9418
= 953 1
+ 9085 51
+ 9089 51
= 9422 1
+ 51 9084
+ 1 9424
+ 5 470
+ 51 8
= 9426 9427
spec 34 1 1617
spec 33 51 9429
spec 9428 9084 9430
+ 9084 51
+ 1 9432
+ 9088 51
+ 5 9434
= 9435 8
+ 9088 1
+ 1 9088
= 9437 9438
spec 15 9084 1617
spec 9439 51 9440
refl 9433
law 9442
subst 9436 9432 9424 9441 9443
+ 9089 1
+ 5 9437
= 9445 9446
spec 22 9084 7875
spec 9447 51 9448
subst 9423 9433 9425 9444 9449
subst 9423 9425 9086 9431 9450
s 9085
= 1 9422
+ 9085 0
s 9454
+ 9089 0
s 9456
= 9457 193
add0 9085
law 9459
refl 9455
law 9461
subst 9458 9454 9085 9460 9462
addS 9085 0
law 9464
subst 9423 9455 9452 9463 9465
refl 9421
law 9467
subst 9453 9421 9452 9466 9468
= 953 193
= 856 1
* 8735 1
* 8074 5
= 9473 1
+ 55 601
+ 218 8791
= 9476 1
+ 1 601
+ 5 8791
= 9479 8
spec 8987 1 8988
refl 9478
law 9482
subst 9480 601 9084 9481 9483
+ 1 8791
= 9476 9485
refl 9475
law 9487
subst 9486 55 1 8497 9488
subst 9477 9478 9085 9484 9489
* 8074 1
+ 55 8438
= 9491 9492
spec 8097 112 8098
spec 9493 1 9494
subst 9474 9475 9085 9490 9495
= 856 64
refl 480
law 9498
subst 9497 237 8735 8961 9499
subst 9471 9472 9085 9496 9500
refl 749
law 9502
subst 9470 480 9085 9501 9503
subst 9420 9452 9421 9469 9504
subst 9420 9421 9086 9451 9505
refl 751
law 9507
subst 9419 749 9086 9506 9508
subst 9083 9412 9087 9417 9509
subst 9083 9087 9015 9411 9510
refl 752
law 9512
subst 9082 751 9015 9511 9513
subst 8565 9016 8578 9081 9514
subst 8565 8578 756 9011 9515
gen 9516
gen 9517
gen 9518
gen 9519
mp 761 8561 9520
intro 9521
imp 730 7291
all 9523
imp 9524 89
all 9525
imp 9526 89
imp 204 9527
all 9528
spec 9528 1 1617
spec 92 1 1617
mp 92 9530 9531
intro 9532
imp 479 7291
all 9534
imp 9535 89
all 9536
imp 9537 89
imp 687 9538
imp 9528 9539
all 9540
imp 236 739
all 9542
imp 9543 89
all 9544
imp 9545 89
imp 97 9546
ind 9528
* 6 112
s 9549
* 9550 1
* 495 0
s 9552
= 9551 9553
imp 9554 89
all 9555
imp 9556 89
imp 236 9557
all 9558
spec 9544 0 1617
spec 181 1 1617
imp 97 186
imp 5810 9562
= 254 17
imp 9564 89
all 9565
imp 9566 89
imp 108 5843
imp 9567 9568
all 9569
spec 125 193 1617
spec 9570 0 9571
spec 9563 1 9572
mp 236 9573 1617
spec 97 1 1617
mp 97 9574 9575
mp 180 9561 9576
intro 9577
dne 9578
intro 9579
gen 9580
mp 9559 9560 9581
intro 9582
intro 9583
mp 9547 9548 9584
spec 6488 5 6489
mp 102 9586 6491
mp 687 9587 1617
mp 204 1617 9588
= 7 535
imp 9590 89
all 9591
imp 9592 89
* 553 17
s 9594
= 7301 9595
imp 9596 89
all 9597
imp 9598 89
imp 9593 9599
all 9600
imp 9601 89
all 9602
imp 9603 89
* 692 5
= 9605 7512
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
= 169 112
imp 9612 89
all 9613
imp 9614 89
= 113 112
imp 9616 89
all 9617
imp 9618 89
* 805 5
= 9620 7523
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 7282 9627
imp 7451 9628
imp 5945 9629
imp 5938 9630
imp 5441 5987
imp 592 9632
all 9633
* 972 5
s 7548
= 9635 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 687 9643
imp 6068 9644
imp 9634 9645
imp 5983 9646
all 9647
= 470 542
imp 9649 89
all 9650
imp 9651 89
= 59 414
imp 9653 89
all 9654
imp 9655 89
imp 672 9656
imp 592 9657
all 9658
* 3277 5
* 6141 1
s 9661
= 9660 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 687 9669
imp 683 9670
imp 9659 9671
imp 9652 9672
all 9673
all 9674
spec 708 112 1617
spec 9675 17 9676
spec 9648 17 9677
spec 9631 5 9678
mp 668 9679 1617
mp 679 9680 1617
spec 92 17 1617
mp 9619 9681 9682
mp 9615 9683 1617
* 1101 17
s 9685
= 7667 9686
imp 9687 89
all 9688
imp 9689 89
imp 1490 9690
all 9691
imp 9692 89
all 9693
imp 9694 89
* 6242 1
* 4215 17
s 9697
= 9696 9698
imp 9699 89
all 9700
imp 9701 89
imp 1148 9702
all 9703
imp 9704 89
all 9705
imp 9706 89
* 127 9686
+ 9708 17
* 1101 9709
s 9710
= 7667 9711
imp 9712 89
all 9713
imp 9714 89
imp 1490 9715
all 9716
* 17 7512
+ 9718 1
spec 9705 9719 1617
* 3277 1
= 9721 5
imp 9722 89
all 9723
imp 9724 89
s 7744
* 7349 9726
* 112 9726
+ 9728 5
* 553 9729
s 9730
= 1 9711
* 1101 1
s 9733
* 127 9734
+ 9735 1
* 1101 9736
s 9737
* 7641 9734
= 9738 9739
* 4215 1
s 9741
* 5 9742
+ 9743 1
* 4215 9744
s 9745
* 4215 5
s 9747
* 9748 9742
= 9746 9749
all 9750
spec 718 553 1617
spec 9751 112 9752
spec 9740 5 9753
refl 9731
law 9755
subst 9732 9731 9727 9754 9756
= 1 127
imp 9758 89
* 7641 9686
= 7667 9760
imp 9761 89
all 9762
imp 9763 89
* 4215 244
s 9765
= 9721 9766
imp 9767 89
all 9768
imp 9769 89
* 9766 5
= 9721 9771
imp 9772 89
all 9773
imp 9774 89
imp 9770 9775
= 7593 17
imp 9777 89
all 9778
imp 9779 89
= 7593 69
imp 9781 89
all 9782
imp 9783 89
imp 9780 9784
all 9785
* 193 271
s 9787
spec 612 9788 1617
spec 9786 7349 9789
spec 9776 9726 9790
= 9696 9766
imp 9792 89
all 9793
imp 9794 89
imp 275 9795
spec 9796 1 1617
spec 209 127 3417
spec 614 127 3419
mp 1490 9799 1617
mp 5270 9798 9800
mp 9759 9801 1617
mp 1174 9797 9802
mp 7671 9791 9803
mp 9764 1617 9804
intro 9805
* 4215 112
s 9807
* 9766 9808
= 9696 9809
imp 9810 89
all 9811
imp 9812 89
subst 3467 1 127 1617 3469
* 4352 1
= 9815 5
imp 9816 89
all 9817
imp 9818 89
* 9726 7349
= 1 9760
* 7641 1
* 1 7641
= 9822 9823
spec 66 7349 1617
spec 9824 9726 9825
refl 9727
law 9827
subst 9821 9727 9820 9826 9828
* 1085 1
= 9830 9686
imp 9831 89
all 9832
imp 9833 89
= 9815 9808
imp 9835 89
all 9836
imp 9837 89
* 9808 5
= 9815 9839
imp 9840 89
all 9841
imp 9842 89
imp 9838 9843
* 4440 1
= 9845 17
imp 9846 89
all 9847
imp 9848 89
= 9845 69
imp 9850 89
all 9851
imp 9852 89
imp 9849 9853
all 9854
spec 612 537 1617
spec 9855 9726 9856
spec 9844 7349 9857
* 537 17
= 9859 9726
spec 9832 17 1617
mp 9860 9861 1617
intro 9862
mp 9834 9858 9863
subst 9819 9820 9727 9829 9864
subst 9813 127 1 9814 9865
mp 9764 1617 9866
intro 9867
mp 9759 9806 9868
intro 9869
dne 9870
subst 9725 9727 9731 9757 9871
intro 9872
gen 9873
mp 9717 9720 9874
intro 9875
mp 9707 1617 9876
intro 9877
gen 9878
mp 9608 1617 9879
intro 9880
dne 9881
mp 9695 1617 9882
intro 9883
gen 9884
mp 9611 9684 9885
intro 9886
dne 9887
mp 9604 1617 9888
intro 9889
gen 9890
mp 9526 9589 9891
intro 9892
dne 9893
intro 9894
intro 9895
gen 9896
mp 9541 9585 9897
mp 9529 9533 9898
intro 9899
intro 9900
gen 9901
gen 9902
mp 748 9522 9903
intro 9904
* 17 3210
+ 9906 5
* 112 9907
s 9908
= 9909 1
* 17 17
* 5 9911
* 1 9912
* 1 17
+ 9914 8590
+ 9913 9915
+ 51 9916
s 657
* 9918 3210
= 1 9919
= 9919 1
+ 51 8590
+ 51 9914
* 9922 9923
+ 51 8568
+ 51 8566
* 9925 9926
= 9927 1
+ 9913 8590
+ 9923 9929
* 5 8571
+ 9931 8568
+ 9926 9932
= 9933 1
+ 9914 9929
+ 51 9935
+ 8566 9932
+ 51 9937
= 9938 470
+ 9931 1
+ 8566 9940
+ 8566 1
+ 9931 9942
= 9941 9943
+ 8591 8
+ 8591 1
+ 5 9946
= 9945 9947
all 9948
spec 34 9914 1617
spec 9949 9913 9950
spec 9944 8590 9951
refl 9936
law 9953
subst 9939 9935 9916 9952 9954
+ 9926 1
+ 51 9942
= 9956 9957
+ 8093 1
= 9959 9427
all 9960
spec 23 51 1617
spec 9961 9914 9962
spec 9958 9929 9963
subst 9934 9936 9917 9955 9964
* 51 9923
* 8590 9923
+ 9966 9967
* 51 9926
* 8568 9926
+ 9969 9970
= 9971 1
+ 9923 9967
+ 9926 9970
= 9974 9956
= 9970 1
+ 8590 9913
+ 8568 1
+ 1 8568
= 9978 9979
spec 15 8590 1617
spec 9980 9913 9981
* 8590 9914
+ 8888 9983
* 8568 51
* 8568 8566
+ 9985 9986
= 9987 1
+ 8590 9983
+ 8568 9986
= 9990 9978
= 9986 1
* 1 9911
* 5 9993
* 5 8570
* 17 9995
= 9996 1
* 64 9911
spec 8897 9911 8898
* 59 9911
* 69 8570
* 1 8570
= 10001 10002
= 70 9914
spec 66 5 1617
spec 10004 1 10005
refl 10000
law 10007
subst 10003 59 64 10006 10008
= 1 10001
* 148 1
* 112 59
= 10011 10012
all 10013
spec 86 5 1617
spec 10014 1 10015
spec 84 9911 10016
subst 10010 10000 9994 10017 10008
subst 9997 10000 9998 10009 10018
subst 9997 9998 9913 9999 10019
* 17 9914
* 5 10021
* 112 8566
* 17 10023
= 10024 70
= 10023 1
* 9914 17
* 8566 1
* 5 601
= 10028 10029
spec 85 17 8435
spec 10030 17 10031
* 70 17
* 148 112
= 10034 9084
= 601 9084
spec 66 17 1617
spec 10036 1 10037
refl 10033
law 10039
subst 10035 70 9914 10038 10040
= 1 10034
spec 8827 1 8828
spec 10013 17 10043
subst 10042 10033 10021 10044 10040
subst 10026 10033 10027 10041 10045
subst 10026 10027 9993 10032 10046
refl 10022
law 10048
subst 10025 10021 9993 10047 10049
* 17 601
= 8915 10051
spec 10014 17 10015
spec 10052 9914 10053
subst 9992 10022 9994 10050 10054
subst 9992 9994 9913 10020 10055
refl 9989
law 10057
subst 9991 9983 9913 10056 10058
+ 1 9986
= 9987 10060
spec 53 8590 1617
refl 9984
law 10063
subst 10061 8888 8590 10062 10064
subst 9988 9989 9977 10059 10065
* 8568 470
+ 9985 8915
= 10067 10068
* 8593 8
* 8593 5
+ 10071 8821
= 10070 10072
all 10073
spec 74 8590 1617
spec 10074 51 10075
spec 10069 9914 10076
subst 9976 9984 9977 10066 10077
subst 9976 9977 9929 9982 10078
refl 9973
law 10080
subst 9975 9967 9929 10079 10081
+ 1 9970
= 9971 10083
= 9969 1
* 51 51
* 51 9914
+ 10086 10087
* 51 8566
+ 10086 10089
= 10090 1
+ 51 10087
+ 51 10089
= 10093 470
spec 56 9914 1617
refl 10092
law 10096
subst 10094 10087 9914 10095 10097
+ 1 10089
= 10090 10099
spec 56 51 1617
refl 10088
law 10102
subst 10100 10086 51 10101 10103
subst 10091 10092 9923 10098 10104
* 51 470
+ 10086 55
= 10106 10107
spec 9396 51 9397
spec 10108 9914 10109
subst 10085 10088 9923 10105 10110
refl 9968
law 10112
subst 10084 9966 9923 10111 10113
subst 9972 9973 9930 10082 10114
* 9925 1
+ 55 8915
= 10116 10117
spec 8097 8590 8098
spec 10118 9923 10119
subst 9928 9968 9930 10115 10120
subst 9928 9930 9917 9965 10121
* 9922 710
* 9925 3210
= 10124 10116
= 3210 1
+ 9914 51
+ 1 8566
= 9942 10128
spec 15 9914 1617
spec 10129 51 10130
s 9914
+ 8566 51
= 1 10133
= 10133 1
+ 9914 0
s 10136
+ 8566 0
s 10138
= 10139 193
add0 9914
law 10141
refl 10137
law 10143
subst 10140 10136 9914 10142 10144
addS 9914 0
law 10146
subst 10135 10137 10132 10145 10147
refl 10127
law 10149
subst 10134 10127 10132 10148 10150
= 3210 193
refl 710
law 10153
subst 10152 70 9914 10038 10154
subst 10126 10132 10127 10151 10155
subst 10126 10127 9923 10131 10156
refl 10123
law 10158
subst 10125 710 9923 10157 10159
* 1 3210
= 9919 10161
= 9918 1
+ 8590 51
spec 9980 51 9981
s 8590
+ 8568 51
= 1 10167
= 10167 1
+ 8590 0
s 10170
+ 8568 0
s 10172
= 10173 193
add0 8590
law 10175
refl 10171
law 10177
subst 10174 10170 8590 10176 10178
addS 8590 0
law 10180
subst 10169 10171 10166 10179 10181
refl 10164
law 10183
subst 10168 10164 10166 10182 10184
= 9918 193
spec 10036 5 10037
refl 327
law 10188
subst 10186 69 8590 10187 10189
subst 10163 10166 10164 10185 10190
subst 10163 10164 9922 10165 10191
refl 715
law 10193
subst 10162 327 9922 10192 10194
subst 9921 10123 9924 10160 10195
subst 9921 9924 9917 10122 10196
subst 9920 715 9917 10197 10194
+ 9916 51
+ 8566 8568
+ 9931 10200
+ 10201 51
= 10202 1
+ 51 9915
+ 9913 10204
+ 9931 470
+ 51 9940
= 10206 10207
* 17 8596
+ 10209 8
+ 10209 1
+ 5 10211
= 10210 10212
all 10213
spec 34 9913 1617
spec 10214 51 10215
spec 10208 9915 10216
+ 9915 51
+ 9913 10218
+ 10200 51
+ 9931 10220
= 10221 9940
= 10220 1
+ 9914 9922
+ 8566 470
= 10225 9957
spec 9949 51 9950
spec 10226 8590 10227
+ 9914 10164
+ 8566 10167
= 10230 9942
refl 10229
law 10232
subst 10231 10164 9922 10165 10233
+ 10200 1
+ 8566 9978
= 10235 10236
+ 8591 5
+ 10238 1
= 10239 9945
all 10240
spec 23 9914 1617
spec 10241 8590 10242
spec 10237 51 10243
subst 10223 10229 10224 10234 10244
subst 10223 10224 10204 10228 10245
refl 10219
law 10247
subst 10222 10218 10204 10246 10248
+ 10201 1
+ 9931 10235
= 10250 10251
+ 10209 5
+ 10253 1
= 10254 10210
all 10255
spec 23 9913 1617
spec 10256 9915 10257
spec 10252 51 10258
subst 10203 10219 10205 10249 10259
subst 10203 10205 9917 10217 10260
s 9916
= 1 10202
+ 9916 0
s 10264
+ 10201 0
s 10266
= 10267 193
add0 9916
law 10269
refl 10265
law 10271
subst 10268 10264 9916 10270 10272
addS 9916 0
law 10274
subst 10203 10265 10262 10273 10275
refl 10199
law 10277
subst 10263 10199 10262 10276 10278
= 9909 193
= 9908 1
* 1 8590
+ 10282 5
+ 1 10283
* 17 10284
* 5 8568
+ 10286 17
+ 5 10287
* 112 10288
= 10289 1
* 17 10283
+ 70 10291
* 112 10287
+ 148 10293
= 10294 1
+ 9914 10291
+ 8566 10293
= 10297 9942
= 10293 1
* 17 10282
+ 10300 69
* 112 10286
+ 10302 657
= 10303 1
+ 9913 69
+ 9931 657
= 10306 9940
refl 10305
law 10308
subst 10307 69 8590 10187 10309
+ 1 657
= 10303 10311
= 10302 1
* 17 8590
* 1 10314
* 5 9284
= 10316 59
= 9284 1
* 8590 17
spec 10052 17 10053
* 69 17
= 9290 9084
refl 10321
law 10323
subst 10322 69 8590 10187 10324
= 1 9290
* 657 1
* 112 70
= 10327 10328
spec 8827 5 8828
spec 10329 17 10330
subst 10326 10321 10314 10331 10324
subst 10318 10321 10319 10325 10332
subst 10318 10319 9912 10320 10333
refl 10315
law 10335
subst 10317 10314 9912 10334 10336
* 9914 8590
spec 10030 8590 10031
* 70 8590
* 148 8568
= 10341 8569
refl 10340
law 10343
subst 10342 70 9914 10038 10344
= 1 10341
spec 10013 8590 10043
subst 10346 10340 10300 10347 10344
subst 10313 10340 10338 10345 10348
subst 10313 10338 10315 10339 10349
subst 10313 10315 9913 10337 10350
refl 10301
law 10352
subst 10312 10300 9913 10351 10353
subst 10304 10305 9929 10310 10354
+ 10286 1
* 112 10356
+ 10302 601
= 10357 10358
spec 8794 10282 8795
spec 10359 5 10360
subst 10299 10301 9929 10355 10361
refl 10296
law 10363
subst 10298 10291 9929 10362 10364
+ 1 10293
= 10294 10366
refl 10292
law 10368
subst 10367 70 9914 10038 10369
subst 10295 10296 9935 10365 10370
spec 8794 1 8795
spec 7941 10283 10372
subst 10290 10292 9935 10371 10373
subst 10290 9935 9916 9952 10374
= 9908 601
= 9907 1
+ 10283 1
+ 10287 5
= 10379 1
+ 10282 13
+ 10286 8
+ 5 10356
= 10382 10383
* 17 8593
+ 10385 8
+ 10385 1
+ 5 10387
= 10386 10388
all 10389
spec 34 10282 1617
spec 10390 1 10391
spec 10384 5 10392
+ 10282 8
+ 10286 18
= 10395 10356
refl 10394
law 10397
subst 10396 8 13 8142 10398
+ 10287 1
+ 10286 25
= 10400 10401
+ 10385 5
+ 10403 1
= 10404 10386
all 10405
spec 23 10282 1617
spec 10406 5 10407
spec 10402 1 10408
subst 10380 10394 10381 10399 10409
subst 10380 10381 10284 10393 10410
= 9907 13
= 9906 1
* 5 9923
* 17 9926
= 10415 1
+ 5 10282
spec 7260 10282 7261
* 5 9914
+ 7925 10419
* 17 8566
+ 7928 10421
= 10422 1
+ 5 10419
+ 17 10421
= 10425 25
= 10421 1
* 64 17
spec 8897 17 8898
* 59 17
* 69 112
= 10431 9084
refl 10430
law 10433
subst 10432 59 64 10006 10434
= 1 10431
spec 84 17 10016
subst 10436 10430 10419 10437 10434
subst 10427 10430 10428 10435 10438
subst 10427 10428 10282 10429 10439
refl 10424
law 10441
subst 10426 10419 10282 10440 10442
+ 1 10421
= 10422 10444
refl 10420
law 10446
subst 10445 7925 5 7951 10447
subst 10423 10424 10417 10443 10448
spec 7958 9914 7959
subst 10416 10420 10417 10449 10450
subst 10416 10417 10283 10418 10451
= 9906 70
refl 711
law 10454
subst 10453 710 9923 10157 10455
subst 10413 10414 10283 10452 10456
refl 712
law 10458
subst 10412 711 10283 10457 10459
subst 10377 10378 10284 10411 10460
refl 713
law 10462
subst 10376 712 10284 10461 10463
subst 10281 10285 9916 10375 10464
refl 714
law 10466
subst 10280 713 9916 10465 10467
subst 9910 10262 10199 10279 10468
subst 9910 10199 9917 10261 10469
subst 9910 9917 715 10198 10470
gen 10471
gen 10472
gen 10473
mp 719 9905 10474
intro 10475
* 2926 5
* 537 1
s 10478
= 10477 10479
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
= 58 244
imp 10487 89
all 10488
spec 5944 193 1617
spec 474 1 1617
mp 474 10490 10491
= 113 127
imp 10493 89
all 10494
imp 10495 89
imp 923 186
imp 5772 10497
spec 9570 17 9571
spec 10498 112 10499
+ 193 5
= 10501 17
spec 728 5 1617
+ 6 17
= 10504 1
+ 51 13
+ 168 5
= 1 10507
= 10507 1
+ 51 17
+ 10510 5
= 10511 1
+ 51 18
= 10513 470
refl 9427
law 10515
subst 10514 8 13 8142 10516
+ 10510 1
+ 51 25
= 10518 10519
spec 9961 5 9962
spec 10520 1 10521
subst 10512 9427 10506 10517 10522
= 10507 13
= 168 1
+ 5 51
spec 7260 51 7261
+ 17 51
= 1 10528
= 10528 1
+ 5 0
s 10531
+ 17 0
s 10533
= 10534 193
add0 5
law 10536
refl 10532
law 10538
subst 10535 10531 5 10537 10539
addS 5 0
law 10541
subst 10530 10532 6 10540 10542
refl 10526
law 10544
subst 10529 10526 6 10543 10545
subst 10525 10526 8093 10527 10546
refl 7
law 10548
subst 10524 6 8093 10547 10549
subst 10509 9959 10506 10523 10550
subst 10508 7 10506 10551 10549
+ 470 5
spec 9961 1 9962
spec 9960 5 10554
= 10504 42
= 6 1
+ 1 51
spec 15 1 1617
spec 14 51 10559
= 1 10526
= 10526 1
+ 1 0
s 10563
= 10532 193
add0 1
law 10566
refl 10564
law 10568
subst 10565 10563 1 10567 10569
addS 1 0
law 10571
subst 10562 10564 193 10570 10572
refl 10558
law 10574
subst 10561 10558 193 10573 10575
subst 10557 10558 470 10560 10576
refl 10501
law 10578
subst 10556 193 470 10577 10579
subst 10505 10553 10506 10555 10580
subst 10505 10506 7 10552 10581
subst 10505 7 17 1617 10582
mp 10502 10503 10583
intro 10584
mp 730 10500 10585
mp 10496 10586 1617
mp 7282 10492 10587
* 3244 5
s 9830
= 10589 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
* 2926 1
* 2925 2925
* 2925 10599
s 10600
= 10598 10601
imp 10602 89
all 10603
= 470 2925
imp 10605 89
all 10606
imp 10607 89
spec 655 688 1617
= 470 856
imp 10610 89
all 10611
imp 10612 89
imp 592 10613
imp 7459 10614
spec 599 168 1617
spec 10615 244 10616
mp 7455 10617 7490
mp 5983 10618 1617
mp 10608 10609 10619
* 255 414
s 10621
* 10622 5
s 9815
= 10623 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
* 535 17
* 535 3243
* 10632 10633
+ 10634 5
* 3244 10635
= 10636 10590
imp 10637 89
all 10638
imp 10639 89
* 237 5
* 237 2925
* 10641 10642
+ 10643 1
spec 10629 10644 1617
* 2926 10644
* 537 10643
s 10647
= 10646 10648
spec 10638 10643 1617
= 10636 1
* 2926 10643
+ 10652 10598
* 3244 10634
+ 10654 10589
= 10655 1
+ 10652 10601
* 3243 3243
* 3243 10658
s 10659
+ 10654 10660
= 10661 1
* 804 10643
s 10663
+ 10652 10664
* 2970 10634
s 10666
+ 10654 10667
= 10668 1
+ 2926 804
* 10670 10643
s 10671
+ 3244 2970
* 10673 10634
s 10674
* 1 10634
s 10676
= 10675 10677
= 1 1085
= 1085 1
+ 237 168
* 10681 271
s 10682
+ 535 237
* 10684 542
s 10685
= 10686 1
+ 2925 804
s 10688
= 1 10673
+ 3244 1
+ 3243 1
s 10692
= 10691 10693
spec 11 2925 1617
spec 10694 804 10695
refl 10670
law 10697
subst 10690 10670 10689 10696 10698
= 10686 193
* 10684 1
+ 859 480
= 10701 10702
+ 255 5
* 10704 1
+ 6700 59
= 10705 10706
all 10707
spec 80 237 1617
spec 10708 168 10709
spec 10703 271 10710
refl 10683
law 10712
subst 10700 10682 10688 10711 10713
subst 10687 10689 10670 10699 10714
* 1 542
s 10716
= 1085 10717
+ 237 17
s 10719
= 1 10684
addS 237 17
law 10722
refl 10681
law 10724
subst 10721 10681 10720 10723 10725
= 255 193
+ 535 112
= 1 10728
refl 10719
law 10730
subst 10729 10719 127 1617 10731
refl 535
law 10733
subst 10727 127 10719 10732 10734
subst 8105 10720 10681 10726 10735
refl 537
law 10737
subst 10718 535 10681 10736 10738
subst 10680 10683 10670 10715 10739
subst 10679 537 10670 10740 10738
refl 10672
law 10742
subst 10678 10670 537 10741 10743
+ 10652 10663
s 10745
+ 10654 10666
s 10747
= 10748 193
= 1 10674
* 10673 1
* 3244 1
* 2970 1
+ 10752 10753
= 10751 10754
+ 10622 5
* 10756 1
* 10622 1
+ 10758 59
= 10757 10759
all 10760
spec 80 2926 1617
spec 10761 804 10762
spec 10755 10643 10763
refl 10671
law 10765
subst 10750 10671 10745 10764 10766
refl 10746
law 10768
subst 10749 10745 10671 10767 10769
addS 10652 10663
law 10771
subst 10669 10746 10672 10770 10772
subst 10669 10672 10648 10744 10773
+ 10654 193
= 10661 10775
= 1 10666
= 10666 1
* 168 10641
* 271 10642
* 10779 10780
* 542 10633
* 1 10782
= 10783 10659
* 237 10632
= 1 10785
= 10785 1
* 168 5
* 237 10788
* 237 17
* 535 10790
= 10791 859
refl 10789
law 10793
subst 10792 10788 271 1617 10794
+ 10286 8566
+ 8590 10796
+ 5 10797
= 1 10791
= 10791 1
+ 5 8590
* 8735 10801
* 8074 8573
= 10803 1
+ 10801 10796
+ 8573 1
+ 17 9978
= 10806 10807
spec 7832 8590 7833
spec 10808 10796 10809
* 51 10801
* 112 10801
+ 10811 10812
* 51 8573
* 127 8573
+ 10814 10815
= 10816 1
+ 10801 10812
+ 8573 10815
= 10819 10806
= 10815 1
+ 8566 10286
+ 1 8591
= 9946 10823
spec 15 8566 1617
spec 10824 10286 10825
* 112 8590
+ 148 10827
* 127 8568
+ 146 10829
= 10830 1
+ 8566 10827
+ 8591 10829
= 10833 9946
= 10829 1
* 5 657
* 17 1126
= 10837 70
refl 10836
law 10839
subst 10838 657 8568 8989 10840
* 8566 17
* 8591 1
* 17 8438
= 10843 10844
spec 10014 112 10015
spec 10845 17 10846
* 148 17
* 146 112
= 10849 9084
refl 10848
law 10851
subst 10850 148 8566 9325 10852
= 1 10849
* 146 1
* 127 70
= 10855 10856
spec 9300 5 9301
spec 10857 17 10858
subst 10854 10848 10827 10859 10852
subst 10835 10848 10842 10853 10860
subst 10835 10842 10836 10847 10861
subst 10835 10836 10286 10841 10862
refl 10832
law 10864
subst 10834 10827 10286 10863 10865
+ 1 10829
= 10830 10867
refl 10828
law 10869
subst 10868 148 8566 9325 10870
subst 10831 10832 10822 10866 10871
* 127 25
+ 146 8438
= 10873 10874
* 244 8
+ 8440 8090
= 10876 10877
all 10878
spec 74 112 1617
spec 10879 5 10880
spec 10875 8590 10881
subst 10821 10828 10822 10872 10882
subst 10821 10822 10796 10826 10883
refl 10818
law 10885
subst 10820 10812 10796 10884 10886
+ 1 10815
= 10816 10888
= 10814 1
* 51 8590
+ 218 10891
+ 2899 9371
= 10893 1
+ 5 10891
+ 17 9371
= 10896 25
spec 56 8590 1617
refl 10895
law 10899
subst 10897 10891 8590 10898 10900
+ 1 9371
= 10893 10902
refl 10892
law 10904
subst 10903 218 5 9385 10905
subst 10894 10895 10801 10901 10906
spec 9392 8590 9398
subst 10890 10892 10801 10907 10908
refl 10813
law 10910
subst 10889 10811 10801 10909 10911
subst 10817 10818 10805 10887 10912
spec 9493 10801 9494
subst 10804 10813 10805 10913 10914
subst 10804 10805 10798 10810 10915
* 8735 10788
* 8074 10790
= 10918 9491
= 10790 1
* 10510 5
* 8735 17
= 10922 1
+ 218 69
+ 2899 657
= 10925 1
+ 5 69
+ 17 657
= 10928 25
refl 10927
law 10930
subst 10929 69 8590 10187 10931
= 10925 10311
refl 10924
law 10934
subst 10933 218 5 9385 10935
subst 10926 10927 10801 10932 10936
= 9472 9475
spec 8097 17 8098
spec 10938 5 10939
subst 10923 10924 10801 10937 10940
= 10790 9914
= 237 1
spec 5558 51 5559
= 1 8943
= 8943 1
= 8948 193
add0 17
law 10948
refl 10534
law 10950
subst 10947 10533 17 10949 10951
addS 17 0
law 10953
subst 10946 10534 168 10952 10954
refl 10528
law 10956
subst 10945 10528 168 10955 10957
subst 10943 10528 10510 10944 10958
refl 10788
law 10960
subst 10942 168 10510 10959 10961
subst 10920 10921 10801 10941 10962
refl 10917
law 10964
subst 10919 10788 10801 10963 10965
* 1 10790
= 10791 10967
subst 10968 237 8735 8961 10794
subst 10800 10917 10802 10966 10969
subst 10800 10802 10798 10916 10970
subst 10799 10789 10798 10971 10794
+ 5 8566
* 10510 10973
+ 17 8591
* 8735 10975
= 10976 1
+ 8590 10286
+ 10973 10978
+ 8568 10385
+ 10975 10980
= 10981 1
+ 8566 10978
+ 5 10983
+ 8591 10980
+ 17 10985
= 10986 25
= 10985 1
+ 8590 10822
+ 8591 10385
+ 8568 10990
= 10991 9978
refl 10989
law 10993
subst 10992 10822 10796 10826 10994
+ 8591 9978
+ 8568 9946
= 10996 10997
+ 8706 8
+ 8706 1
+ 5 11000
= 10999 11001
all 11002
spec 34 8566 1617
spec 11003 8590 11004
spec 10998 10286 11005
subst 10988 10989 10797 10995 11006
refl 10984
law 11008
subst 10987 10983 10797 11007 11009
+ 10975 1
+ 17 9946
= 11011 11012
spec 7832 8566 7833
spec 11013 10978 11014
subst 10982 10984 10798 11010 11015
* 51 10973
* 17 10973
+ 11017 11018
* 51 10975
* 112 10975
+ 11020 11021
= 11022 1
+ 10973 11018
+ 10975 11021
= 11025 11011
= 11021 1
+ 69 10421
* 112 8591
+ 657 11029
= 11030 1
+ 8590 10421
+ 8568 11029
= 11033 9978
= 11029 1
* 8590 112
spec 10052 112 10053
* 657 127
= 11038 8430
refl 10431
law 11040
subst 11039 69 8590 10187 11041
= 1 11038
spec 10329 112 10330
subst 11043 10431 10421 11044 11041
subst 11035 10431 11036 11042 11045
subst 11035 11036 10286 11037 11046
refl 11032
law 11048
subst 11034 10421 10286 11047 11049
+ 1 11029
= 11030 11051
refl 11028
law 11053
subst 11052 69 8590 10187 11054
subst 11031 11032 10978 11050 11055
* 112 25
+ 657 601
= 11057 11058
spec 8794 5 8795
spec 11059 8566 11060
subst 11027 11028 10978 11056 11061
refl 11024
law 11063
subst 11026 11018 10978 11062 11064
+ 1 11021
= 11022 11066
= 11020 1
+ 218 10089
* 51 8591
+ 2899 11070
= 11071 1
+ 5 10089
+ 17 11070
= 11074 25
spec 56 8566 1617
refl 11073
law 11077
subst 11075 10089 8566 11076 11078
+ 1 11070
= 11071 11080
refl 11069
law 11082
subst 11081 218 5 9385 11083
subst 11072 11073 10973 11079 11084
spec 9392 8566 9398
subst 11068 11069 10973 11085 11086
refl 11019
law 11088
subst 11067 11017 10973 11087 11089
subst 11023 11024 10979 11065 11090
spec 10938 10973 10939
subst 10977 11019 10979 11091 11092
subst 10977 10979 10798 11016 11093
* 10510 10641
* 8735 10632
= 11096 9472
= 10632 1
* 8735 5
* 8074 17
= 11100 1
+ 218 148
+ 2899 146
= 11103 1
+ 5 148
+ 17 146
= 11106 25
refl 11105
law 11108
subst 11107 148 8566 9325 11109
+ 1 146
= 11103 11111
refl 11102
law 11113
subst 11112 218 5 9385 11114
subst 11104 11105 10973 11110 11115
spec 9493 5 9494
subst 11101 11102 10973 11116 11117
= 10632 9914
refl 10641
law 11120
subst 11119 237 8735 8961 11121
subst 11098 11099 10973 11118 11122
refl 11095
law 11124
subst 11097 10641 10973 11123 11125
* 1 10632
= 10785 11127
refl 10779
law 11129
subst 11128 168 10510 10959 11130
subst 10787 11095 10974 11126 11131
subst 10787 10974 10798 11094 11132
subst 10787 10798 10789 10972 11133
subst 10787 10789 2925 10795 11134
subst 10786 10779 2925 11135 11130
* 3243 1
= 11137 10659
= 1 10782
= 10782 1
* 271 237
* 11141 2925
* 542 535
* 11143 3243
* 1 3243
= 11144 11145
* 542 1
= 11147 10716
spec 66 271 1617
spec 11148 237 11149
refl 11142
law 11151
subst 11146 11141 2925 11150 11152
= 1 11144
* 11143 1
* 542 859
= 11155 11156
* 3558 1
* 414 59
= 11158 11159
all 11160
spec 86 271 1617
spec 11161 237 11162
spec 11157 2925 11163
subst 11154 11142 10780 11164 11152
subst 11140 11142 10599 11153 11165
refl 10780
law 11167
subst 11139 10780 10599 11166 11168
refl 10600
law 11170
subst 11138 10599 10780 11169 11171
subst 10784 2925 10779 11136 11172
* 10632 1
* 2970 11174
* 10785 11147
= 11175 11176
* 4199 59
* 414 1
* 856 11179
= 11178 11180
all 11181
* 6696 59
* 256 70
= 11183 11184
all 11185
all 11186
spec 663 168 1617
spec 11187 271 11188
spec 11182 10641 11189
spec 11177 10642 11190
subst 10778 10781 10600 11173 11191
refl 10663
law 11193
subst 10777 10663 10600 11192 11194
refl 10657
law 11196
subst 10776 10600 10663 11195 11197
subst 10662 10665 10648 10774 11198
+ 10654 1
= 10655 11200
refl 10653
law 11202
subst 11201 10598 10601 1617 11203
subst 10656 10657 10648 11199 11204
+ 10634 1
* 3244 11206
+ 10654 10752
= 11207 11208
* 10622 8
+ 10623 10758
= 11210 11211
all 11212
spec 74 2926 1617
spec 11213 10643 11214
spec 11209 1 11215
subst 10651 10653 10648 11205 11216
mp 10649 10650 11217
intro 11218
mp 10640 10645 11219
intro 11220
mp 10631 1617 11221
intro 11222
gen 11223
mp 10604 10620 11224
intro 11225
dne 11226
mp 10597 1617 11227
intro 11228
gen 11229
mp 10489 10588 11230
intro 11231
dne 11232
mp 10486 1617 11233
intro 11234
gen 11235
mp 686 1617 11236
intro 11237
dne 11238
intro 11239
intro 11240
intro 11241
intro 11242
gen 11243
gen 11244
gen 11245
gen 11246
mp 709 10476 11247
intro 11248
* 1126 69
= 11250 1
* 112 83
* 112 69
* 127 11253
= 11254 1
* 112 8896
* 146 148
= 1 11257
spec 10857 70 10858
refl 659
law 11260
subst 11258 659 11256 11259 11261
= 11254 8438
= 11253 1
* 17 148
= 1 11265
= 11265 1
= 11265 70
refl 8896
law 11269
subst 11268 70 9914 10038 11270
subst 11267 10419 10282 10440 11271
subst 11266 8896 10282 11272 11270
* 17 64
= 10827 1
* 1 69
= 10836 59
refl 11276
law 11278
subst 11277 69 8590 10187 11279
* 9914 5
spec 10030 5 10031
* 70 5
= 10848 9914
refl 11283
law 11285
subst 11284 70 9914 10038 11286
= 1 10848
spec 10013 5 10043
subst 11288 11283 11274 11289 11286
subst 11275 11283 11281 11287 11290
subst 11275 11281 11276 11282 11291
subst 11275 11276 10282 11280 11292
= 11253 601
refl 83
law 11295
subst 11294 59 64 10006 11296
subst 11264 11274 10282 11293 11297
subst 11264 10282 8896 11273 11298
refl 11252
law 11300
subst 11263 83 8896 11299 11301
subst 11255 11256 659 11262 11302
spec 9299 59 9302
subst 11251 11252 659 11303 11304
gen 11305
gen 11306
gen 11307
gen 11308
mp 664 11249 11309
intro 11310
spec 646 1 1617
mp 592 11312 1617
* 168 1
* 17 9911
s 11315
= 11314 11316
imp 11317 89
all 11318
imp 11319 89
s 59
* 6 11321
= 11322 650
spec 11318 11321 1617
s 64
* 193 11325
* 1 1
* 1 11327
s 11328
= 11326 11329
subst 6256 5 193 1617 6258
s 6
* 6 5
s 11333
* 11332 11334
= 11335 1
+ 11327 11328
+ 11327 11337
+ 11327 11338
+ 1 11339
+ 1 11340
+ 1 11341
+ 51 11342
+ 51 11343
* 193 193
* 193 11345
s 11346
* 6 6
* 6 11348
s 11349
= 1 11350
= 11350 1
+ 11343 51
+ 648 649
+ 648 11354
+ 648 11355
+ 5 11356
+ 5 11357
+ 5 11358
+ 51 11359
+ 11360 51
= 11361 1
+ 11342 51
+ 51 11363
+ 11359 51
+ 51 11365
= 11366 470
= 11365 1
+ 51 11341
+ 1 11369
spec 9428 11341 9430
+ 11341 51
+ 1 11372
+ 11358 51
+ 5 11374
= 11375 8
= 11374 1
+ 51 11340
+ 1 11378
spec 9428 11340 9430
+ 11340 51
+ 1 11381
+ 11357 51
+ 5 11383
= 11384 8
= 11383 1
+ 51 11339
+ 1 11387
spec 9428 11339 9430
+ 11339 51
+ 1 11390
+ 11356 51
+ 5 11392
= 11393 8
= 11392 1
+ 51 11338
+ 11327 11396
+ 648 470
+ 648 1
+ 51 11399
= 11398 11400
+ 9911 8
+ 9911 1
+ 5 11403
= 11402 11404
all 11405
spec 34 11327 1617
spec 11406 51 11407
spec 11401 11338 11408
+ 11338 51
+ 11327 11410
+ 11355 51
+ 648 11412
= 11413 11399
= 11412 1
+ 51 11337
+ 11327 11416
spec 11401 11337 11408
+ 11337 51
+ 11327 11419
+ 11354 51
+ 648 11421
= 11422 11399
= 11421 1
+ 51 11328
+ 11327 11425
spec 11401 11328 11408
+ 11328 51
+ 11327 11428
+ 649 51
+ 648 11430
= 11431 11399
+ 649 1
+ 1 649
= 11433 11434
spec 15 11328 1617
spec 11435 51 11436
refl 11429
law 11438
subst 11432 11428 11425 11437 11439
+ 11354 1
+ 648 11433
= 11441 11442
+ 9911 5
+ 11444 1
= 11445 11402
all 11446
spec 23 11327 1617
spec 11447 11328 11448
spec 11443 51 11449
subst 11424 11429 11426 11440 11450
subst 11424 11426 11416 11427 11451
refl 11420
law 11453
subst 11423 11419 11416 11452 11454
+ 11355 1
+ 648 11441
= 11456 11457
spec 11447 11337 11448
spec 11458 51 11459
subst 11415 11420 11417 11455 11460
subst 11415 11417 11396 11418 11461
refl 11411
law 11463
subst 11414 11410 11396 11462 11464
+ 11356 1
+ 648 11456
= 11466 11467
spec 11447 11338 11448
spec 11468 51 11469
subst 11395 11411 11397 11465 11470
subst 11395 11397 11387 11409 11471
refl 11391
law 11473
subst 11394 11390 11387 11472 11474
+ 11357 1
+ 5 11466
= 11476 11477
spec 22 11339 7875
spec 11478 51 11479
subst 11386 11391 11388 11475 11480
subst 11386 11388 11378 11389 11481
refl 11382
law 11483
subst 11385 11381 11378 11482 11484
+ 11358 1
+ 5 11476
= 11486 11487
spec 22 11340 7875
spec 11488 51 11489
subst 11377 11382 11379 11485 11490
subst 11377 11379 11369 11380 11491
refl 11373
law 11493
subst 11376 11372 11369 11492 11494
+ 11359 1
+ 5 11486
= 11496 11497
spec 22 11341 7875
spec 11498 51 11499
subst 11368 11373 11370 11495 11500
subst 11368 11370 11343 11371 11501
refl 11364
law 11503
subst 11367 11363 11343 11502 11504
+ 11360 1
+ 51 11496
= 11506 11507
spec 9961 11342 9962
spec 11508 51 11509
subst 11362 11364 11344 11505 11510
s 11343
= 1 11361
+ 11343 0
s 11514
+ 11360 0
s 11516
= 11517 193
add0 11343
law 11519
refl 11515
law 11521
subst 11518 11514 11343 11520 11522
addS 11343 0
law 11524
subst 11362 11515 11512 11523 11525
refl 11353
law 11527
subst 11513 11353 11512 11526 11528
= 11350 193
= 11349 1
+ 1 11327
+ 1 11532
+ 51 11533
* 470 11534
+ 5 648
+ 5 11536
+ 51 11537
* 8093 11538
= 11539 1
+ 1 11338
+ 11534 11541
+ 5 11355
+ 11538 11543
= 11544 1
+ 11533 11541
+ 51 11546
+ 11537 11543
+ 51 11548
= 11549 470
= 11548 1
+ 11532 11541
+ 1 11552
+ 11536 11543
+ 5 11554
= 11555 8
= 11554 1
+ 11327 11541
+ 1 11558
+ 648 11543
+ 5 11560
= 11561 8
+ 648 8
+ 5 11399
= 11563 11564
spec 11406 1 11407
spec 11565 11338 11566
refl 11559
law 11568
subst 11562 11558 11340 11567 11569
+ 11536 1
= 11571 11564
spec 22 11327 7875
spec 11572 11541 11573
subst 11557 11559 11341 11570 11574
refl 11553
law 11576
subst 11556 11552 11341 11575 11577
+ 11537 1
+ 5 11571
= 11579 11580
spec 22 11532 7875
spec 11581 11541 11582
subst 11551 11553 11342 11578 11583
refl 11547
law 11585
subst 11550 11546 11342 11584 11586
+ 11538 1
+ 51 11579
= 11588 11589
spec 9961 11533 9962
spec 11590 11541 11591
subst 11545 11547 11343 11587 11592
* 51 11534
* 1 11534
+ 11594 11595
* 51 11538
* 5 11538
+ 11597 11598
= 11599 1
+ 11534 11595
+ 11538 11598
= 11602 11588
= 11598 1
* 1 11533
+ 52 11605
* 5 11537
+ 7925 11607
= 11608 1
+ 1 11605
+ 5 11607
= 11611 8
= 11607 1
* 1 11532
+ 11327 11614
* 5 11536
+ 648 11616
= 11617 11399
* 5 8
+ 648 59
= 11619 11620
spec 73 1 7979
spec 11621 11327 11622
refl 11615
law 11624
subst 11618 11614 11337 11623 11625
spec 11621 11532 11622
subst 11613 11615 11338 11626 11627
refl 11610
law 11629
subst 11612 11605 11338 11628 11630
+ 1 11607
= 11608 11632
refl 11606
law 11634
subst 11633 52 1 7987 11635
subst 11609 11610 11541 11631 11636
spec 7994 11533 7995
subst 11604 11606 11541 11637 11638
refl 11601
law 11640
subst 11603 11595 11541 11639 11641
+ 1 11598
= 11599 11643
= 11597 1
* 51 11533
+ 10086 11646
* 51 11537
+ 10086 11648
= 11649 1
+ 51 11646
+ 51 11648
= 11652 470
= 11648 1
* 51 11532
+ 55 11655
* 51 11536
+ 218 11657
= 11658 1
+ 1 11655
+ 5 11657
= 11661 8
= 11657 1
* 51 11327
+ 55 11664
* 51 648
+ 218 11666
= 11667 1
+ 1 11664
+ 5 11666
= 11670 8
spec 56 11327 1617
refl 11669
law 11673
subst 11671 11664 11327 11672 11674
+ 1 11666
= 11667 11676
refl 11665
law 11678
subst 11677 55 1 8497 11679
subst 11668 11669 11532 11675 11680
spec 9396 1 9397
spec 9395 11327 11682
subst 11663 11665 11532 11681 11683
refl 11660
law 11685
subst 11662 11655 11532 11684 11686
+ 1 11657
= 11658 11688
refl 11656
law 11690
subst 11689 55 1 8497 11691
subst 11659 11660 11533 11687 11692
spec 9395 11532 11682
subst 11654 11656 11533 11693 11694
refl 11651
law 11696
subst 11653 11646 11533 11695 11697
+ 1 11648
= 11649 11699
refl 11647
law 11701
subst 11700 10086 51 10101 11702
subst 11650 11651 11534 11698 11703
spec 10108 11533 10109
subst 11645 11647 11534 11704 11705
refl 11596
law 11707
subst 11644 11594 11534 11706 11708
subst 11600 11601 11542 11642 11709
spec 8097 1 8098
spec 8096 11534 11711
subst 11540 11596 11542 11710 11712
subst 11540 11542 11343 11593 11713
* 470 11345
* 8093 11348
= 11716 8094
= 11348 1
* 470 470
* 8093 8093
= 11720 1
+ 470 11532
spec 9960 11532 10554
* 1 470
+ 10106 11724
* 51 8093
* 5 8093
+ 11726 11727
= 11728 1
+ 470 11724
+ 8093 11727
= 11731 9959
= 11727 1
+ 52 11327
+ 7925 648
+ 1 648
= 11735 11736
refl 11734
law 11738
subst 11737 52 1 7987 11739
spec 7994 1 7995
subst 11733 11734 11532 11740 11741
refl 11730
law 11743
subst 11732 11724 11532 11742 11744
+ 1 11727
= 11728 11746
= 11726 1
+ 10086 218
= 11749 1
+ 51 55
+ 51 218
= 11752 470
refl 11751
law 11754
subst 11753 55 1 8497 11755
+ 1 218
= 11749 11757
refl 10107
law 11759
subst 11758 10086 51 10101 11760
subst 11750 11751 470 11756 11761
spec 10108 1 10109
subst 11748 10107 470 11762 11763
refl 11725
law 11765
subst 11747 10106 470 11764 11766
subst 11729 11730 11722 11745 11767
spec 8096 470 11711
subst 11721 11725 11722 11768 11769
subst 11721 11722 11534 11723 11770
* 470 193
* 8093 6
= 11773 8094
refl 11772
law 11775
subst 11774 193 470 10577 11776
* 1 6
= 11348 11778
refl 11345
law 11780
subst 11779 193 470 10577 11781
subst 11718 11772 11719 11777 11782
subst 11718 11719 11534 11771 11783
refl 11715
law 11785
subst 11717 11345 11534 11784 11786
* 1 11348
= 11349 11788
refl 11346
law 11790
subst 11789 193 470 10577 11791
subst 11531 11715 11535 11787 11792
subst 11531 11535 11343 11714 11793
refl 11347
law 11795
subst 11530 11346 11343 11794 11796
subst 11352 11512 11353 11529 11797
subst 11352 11353 11344 11511 11798
subst 11351 11347 11344 11799 11796
+ 51 470
+ 51 11532
* 11801 11802
+ 51 8093
+ 51 11536
* 11804 11805
= 11806 1
+ 1 11541
+ 51 11808
+ 11802 11809
+ 5 11543
+ 51 11811
+ 11805 11812
= 11813 1
+ 11532 11809
+ 51 11815
+ 11536 11812
+ 51 11817
= 11818 470
= 11817 1
+ 11327 11809
+ 1 11821
+ 648 11812
+ 5 11823
= 11824 8
= 11823 1
+ 11327 11808
+ 51 11827
+ 648 11811
+ 51 11829
= 11830 470
= 11829 1
spec 11565 11541 11566
subst 11832 11559 11341 11570 11833
refl 11828
law 11835
subst 11831 11827 11341 11834 11836
spec 11401 11808 11408
subst 11826 11828 11369 11837 11838
refl 11822
law 11840
subst 11825 11821 11369 11839 11841
spec 11572 11809 11573
subst 11820 11822 11370 11842 11843
subst 11820 11370 11343 11371 11844
refl 11816
law 11846
subst 11819 11815 11343 11845 11847
+ 11805 1
+ 51 11571
= 11849 11850
spec 9961 11532 9962
spec 11851 11809 11852
subst 11814 11816 11344 11848 11853
* 51 11802
* 470 11802
+ 11855 11856
* 51 11805
* 8093 11805
+ 11858 11859
= 11860 1
+ 11802 11856
+ 11805 11859
= 11863 11849
= 11859 1
+ 1 11337
+ 11802 11866
+ 5 11354
+ 11805 11868
= 11869 1
+ 11532 11866
+ 51 11871
+ 11536 11868
+ 51 11873
= 11874 470
= 11873 1
+ 11327 11866
+ 1 11877
+ 648 11868
+ 5 11879
= 11880 8
spec 11565 11337 11566
refl 11878
law 11883
subst 11881 11877 11541 11882 11884
spec 11572 11866 11573
subst 11876 11878 11808 11885 11886
refl 11872
law 11888
subst 11875 11871 11808 11887 11889
spec 11851 11866 11852
subst 11870 11872 11809 11890 11891
* 1 11802
+ 11855 11893
* 5 11805
+ 11858 11895
= 11896 1
+ 11802 11893
+ 11805 11895
= 11899 11849
= 11895 1
+ 52 11614
+ 7925 11616
= 11903 1
+ 1 11614
+ 5 11616
= 11906 8
refl 11905
law 11908
subst 11907 11614 11337 11623 11909
+ 1 11616
= 11903 11911
refl 11902
law 11913
subst 11912 52 1 7987 11914
subst 11904 11905 11866 11910 11915
spec 7994 11532 7995
subst 11901 11902 11866 11916 11917
refl 11898
law 11919
subst 11900 11893 11866 11918 11920
+ 1 11895
= 11896 11922
= 11858 1
+ 10086 11655
+ 10086 11657
= 11926 1
+ 51 11655
+ 51 11657
= 11929 470
refl 11928
law 11931
subst 11930 11655 11532 11684 11932
= 11926 11688
refl 11925
law 11935
subst 11934 10086 51 10101 11936
subst 11927 11928 11802 11933 11937
spec 10108 11532 10109
subst 11924 11925 11802 11938 11939
refl 11894
law 11941
subst 11923 11855 11802 11940 11942
subst 11897 11898 11867 11921 11943
spec 8096 11802 11711
subst 11865 11894 11867 11944 11945
subst 11865 11867 11809 11892 11946
refl 11862
law 11948
subst 11864 11856 11809 11947 11949
+ 1 11859
= 11860 11951
refl 11857
law 11953
subst 11952 11855 11802 11940 11954
subst 11861 11862 11810 11950 11955
* 11804 1
+ 55 8094
= 11957 11958
spec 8097 470 8098
spec 11959 11802 11960
subst 11807 11857 11810 11956 11961
subst 11807 11810 11344 11854 11962
* 193 1
s 11964
* 11801 11965
* 11804 11334
= 11967 11957
= 11334 1
+ 11532 51
+ 11536 51
= 11971 1
+ 51 11327
+ 1 11973
spec 9428 11327 9430
+ 11327 51
+ 1 11976
+ 648 51
+ 5 11978
= 11979 8
= 11399 11736
spec 15 11327 1617
spec 11981 51 11982
refl 11977
law 11984
subst 11980 11976 11973 11983 11985
spec 11572 51 11573
subst 11972 11977 11974 11986 11987
subst 11972 11974 11802 11975 11988
s 11532
= 1 11971
+ 11532 0
s 11992
+ 11536 0
s 11994
= 11995 193
add0 11532
law 11997
refl 11993
law 11999
subst 11996 11992 11532 11998 12000
addS 11532 0
law 12002
subst 11972 11993 11990 12001 12003
refl 11970
law 12005
subst 11991 11970 11990 12004 12006
= 11334 193
= 11333 1
* 470 1
* 8093 5
= 12011 1
+ 55 11327
+ 218 648
= 12014 11736
refl 12013
law 12016
subst 12015 55 1 8497 12017
spec 8096 1 11711
subst 12012 12013 11532 12018 12019
= 11333 64
refl 11964
law 12022
subst 12021 193 470 10577 12023
subst 12009 12010 11532 12020 12024
refl 11965
law 12026
subst 12008 11964 11532 12025 12027
subst 11969 11990 11970 12007 12028
subst 11969 11970 11802 11989 12029
refl 11966
law 12031
subst 11968 11965 11802 12030 12032
* 1 11334
= 11335 12034
s 193
= 11332 1
+ 470 51
+ 8093 51
= 12039 1
+ 51 10558
+ 51 10526
= 12042 470
refl 12041
law 12044
subst 12043 10558 470 10560 12045
spec 9960 51 10554
subst 12040 12041 11801 12046 12047
s 470
= 1 12039
+ 470 0
s 12051
+ 8093 0
s 12053
= 12054 193
add0 470
law 12056
refl 12052
law 12058
subst 12055 12051 470 12057 12059
addS 470 0
law 12061
subst 12040 12052 12049 12060 12062
refl 12038
law 12064
subst 12050 12038 12049 12063 12065
= 11332 193
refl 12036
law 12068
subst 12067 193 470 10577 12069
subst 12037 12049 12038 12066 12070
subst 12037 12038 11801 12048 12071
* 12036 11965
refl 12073
law 12074
subst 12035 12036 11801 12072 12075
subst 11336 11966 11803 12033 12076
subst 11336 11803 11344 11963 12077
subst 11336 11344 11347 11800 12078
subst 11330 193 5 11331 12079
mp 11323 11324 12080
intro 12081
mp 11320 1617 12082
intro 12083
gen 12084
mp 196 11313 12085
intro 12086
dne 12087
intro 12088
gen 12089
mp 656 11311 12090
intro 12091
spec 198 1 1617
= 0 1
imp 12094 89
imp 592 12095
spec 189 0 1617
spec 12096 1 12097
mp 592 12098 1617
subst 3467 1 0 1617 3469
mp 12094 12099 12100
intro 12101
mp 192 12093 12102
intro 12103
gen 12104
mp 647 12092 12105
intro 12106
= 8 237
imp 12108 89
all 12109
imp 12110 89
imp 12111 631
imp 592 12112
all 12113
imp 12114 635
imp 12115 89
imp 12116 89
imp 592 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 643 12122
all 12123
= 8 0
imp 12125 89
all 12126
imp 12127 89
imp 12128 631
imp 592 12129
all 12130
imp 12131 200
imp 12132 89
imp 12133 89
imp 592 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
ind 643
= 59 168
imp 12141 89
all 12142
imp 12143 89
imp 12128 12144
imp 592 12145
all 12146
imp 102 89
imp 12147 12148
imp 12149 89
imp 12150 89
imp 474 12151
imp 12152 89
spec 12137 193 1617
mp 474 1617 10491
= 470 0
imp 12156 89
all 12157
imp 12158 89
spec 181 0 1617
imp 108 592
imp 588 12161
all 12162
spec 125 51 1617
spec 12163 1 12164
spec 12162 0 12165
mp 592 12166 1617
mp 12128 12167 1617
mp 12159 12160 12168
intro 12169
dne 12170
intro 12171
intro 12172
gen 12173
mp 12147 1617 12174
mp 102 12175 6491
intro 12176
mp 12150 12155 12177
intro 12178
mp 12153 12154 12179
intro 12180
mp 12139 12140 12181
= 8 535
imp 12183 89
all 12184
imp 12185 89
imp 12186 631
imp 592 12187
all 12188
imp 923 89
imp 12189 12190
imp 12191 89
imp 12192 89
imp 592 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
* 5 168
= 470 12199
imp 12200 89
all 12201
imp 12202 89
* 17 237
= 59 12204
imp 12205 89
all 12206
imp 12207 89
imp 12111 12208
imp 592 12209
all 12210
= 113 12199
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 12211 12216
imp 12217 89
imp 12218 89
imp 12203 12219
imp 12220 89
spec 12196 11778 1617
= 470 168
imp 12223 89
all 12224
imp 12225 89
spec 599 1 1617
spec 598 6 12227
mp 592 12228 1617
spec 474 5 1617
mp 12226 12229 12230
mp 12203 1617 12231
= 1 168
imp 12233 89
= 70 112
imp 12235 89
all 12236
imp 12237 89
= 70 148
imp 12239 89
all 12240
imp 12241 89
imp 12238 12242
spec 612 1 1617
spec 611 5 12244
spec 12243 168 12245
imp 672 723
imp 592 12247
spec 12248 1 1617
mp 592 12249 1617
spec 614 17 3419
spec 209 168 3417
mp 12111 12252 1617
mp 12234 12253 1617
mp 479 12251 12254
mp 627 12250 12255
mp 631 12246 12256
mp 12208 1617 12257
intro 12258
= 64 12199
spec 12206 5 1617
= 9914 12204
subst 3467 1 168 1617 3469
* 1 237
= 480 12264
spec 66 168 1617
spec 12265 5 12266
subst 12262 168 1 12263 12267
mp 12260 12261 12268
intro 12269
mp 12208 1617 12270
intro 12271
mp 12234 12259 12272
intro 12273
dne 12274
intro 12275
intro 12276
gen 12277
mp 12211 1617 12278
= 8 12199
imp 12280 89
all 12281
imp 12282 89
spec 5550 1 5551
spec 7400 11778 12284
mp 121 12285 1617
spec 622 1 1617
spec 621 6 12287
mp 12226 12288 12230
mp 12283 12286 12289
mp 12215 12279 12290
intro 12291
mp 12218 12232 12292
intro 12293
mp 12221 12222 12294
intro 12295
intro 12296
mp 121 1617 1617
intro 12298
intro 12299
mp 636 1617 12300
intro 12301
dne 12302
mp 121 12297 12303
intro 12304
mp 634 1617 1617
intro 12306
intro 12307
mp 636 1617 12308
intro 12309
dne 12310
mp 634 12305 12311
intro 12312
mp 637 1617 1617
intro 12314
intro 12315
mp 639 1617 12316
intro 12317
dne 12318
mp 637 12313 12319
intro 12320
mp 639 1617 5750
intro 12322
dne 12323
mp 592 12321 12324
intro 12325
mp 640 12326 1617
mp 12198 1617 12327
intro 12328
gen 12329
mp 642 1617 12330
intro 12331
dne 12332
intro 12333
gen 12334
mp 12124 12182 12335
gen 12336
mp 645 12107 12337
intro 12338
+ 7928 1
= 12340 69
imp 12341 89
all 12342
imp 12343 89
= 25 7928
imp 12345 89
all 12346
imp 12347 89
= 113 8780
imp 12349 89
all 12350
imp 12351 89
+ 8780 1
= 12353 5
imp 12354 89
all 12355
imp 12356 89
imp 12357 121
imp 12352 12358
spec 7401 7925 7402
spec 12359 59 12360
= 5 7925
spec 7241 7925 7242
= 1 7928
refl 7925
law 12365
subst 12364 7925 5 7951 12366
mp 12362 12363 12367
mp 12348 12361 12368
= 12353 148
imp 12370 89
all 12371
imp 12372 89
imp 592 12373
imp 9619 12374
= 147 8791
imp 12376 89
all 12377
imp 12378 89
imp 108 12379
imp 7451 12380
all 12381
= 5262 112
imp 12383 89
all 12384
imp 12385 89
* 244 17
+ 12387 1
= 12388 148
imp 12389 89
all 12390
imp 12391 89
imp 108 12392
imp 12386 12393
all 12394
all 12395
spec 157 5 1617
spec 12396 5 12397
spec 12382 51 12398
spec 12375 1 12399
mp 5785 12400 5787
mp 592 12401 1617
mp 12344 12369 12402
intro 12403
gen 12404
gen 12405
mp 623 12339 12406
intro 12407
+ 10528 1
= 12409 10526
imp 12410 89
all 12411
imp 12412 89
= 8658 18
imp 12414 89
all 12415
imp 12416 89
imp 12417 7398
all 12418
spec 166 5 1617
spec 12419 1 12420
spec 164 51 12421
= 169 10526
imp 12423 89
all 12424
imp 12425 89
= 12409 168
imp 12427 89
all 12428
imp 12429 89
+ 8943 1
= 12431 237
imp 12432 89
all 12433
imp 12434 89
= 12431 5
imp 12436 89
all 12437
imp 12438 89
imp 5843 12439
imp 12435 12440
+ 8106 1
= 12442 17
imp 12443 89
all 12444
imp 12445 89
= 12442 5
imp 12447 89
all 12448
imp 12449 89
imp 108 12450
imp 12446 12451
all 12452
spec 125 10526 1617
spec 12453 6 12454
spec 12441 10558 12455
= 10526 6
imp 10530 12439
spec 110 10526 1617
spec 12458 6 12459
refl 6
law 12461
subst 12233 6 8093 10547 12462
subst 10530 8093 6 12463 10527
mp 12457 12460 12464
mp 12430 12456 12465
= 7 10526
imp 12467 89
all 12468
imp 12469 89
= 254 168
imp 12471 89
all 12472
imp 12473 89
imp 186 5843
imp 12474 12475
spec 5852 193 5853
spec 12476 10558 12477
mp 173 12478 1617
= 193 10558
imp 10557 186
spec 110 193 1617
spec 12481 10558 12482
subst 10561 10558 470 10560 10575
subst 10557 470 10558 12484 10577
mp 12480 12483 12485
mp 12470 12479 12486
mp 12426 12466 12487
mp 12413 12422 12488
intro 12489
gen 12490
gen 12491
mp 616 12408 12492
intro 12493
= 8438 657
imp 12495 89
all 12496
imp 12497 89
* 112 64
= 12499 69
spec 12496 64 1617
* 127 8590
= 12502 1
* 601 5
* 8791 17
= 12505 9914
refl 12504
law 12507
subst 12506 601 17 1617 12508
= 1 12505
spec 9300 1 9301
spec 8826 5 12511
subst 12510 12504 12499 12512 12508
subst 12503 12504 69 12509 12513
mp 12500 12501 12514
intro 12515
mp 12498 1617 12516
intro 12517
gen 12518
mp 604 1617 12519
intro 12520
dne 12521
intro 12522
gen 12523
gen 12524
gen 12525
mp 613 12494 12526
intro 12527
+ 10086 1
= 12529 69
imp 12530 89
all 12531
imp 12532 89
= 470 10086
imp 12534 89
all 12535
imp 12536 89
= 12529 5
imp 12538 89
all 12539
imp 12540 89
imp 12541 592
imp 12537 12542
spec 12163 10086 12164
spec 12543 59 12544
= 51 10086
= 51 1
imp 12547 592
spec 110 51 1617
spec 12548 10086 12549
= 1 10086
refl 10086
law 12552
subst 12551 10086 51 10101 12553
mp 12546 12550 12554
mp 12537 12545 12555
= 12529 148
imp 12557 89
all 12558
imp 12559 89
imp 592 12560
imp 785 12561
= 7470 8791
imp 12563 89
all 12564
imp 12565 89
imp 108 12566
imp 668 12567
all 12568
spec 7485 5 7486
spec 12569 51 12570
spec 12562 1 12571
mp 588 12572 1617
mp 592 12573 1617
mp 12533 12556 12574
intro 12575
intro 12576
gen 12577
gen 12578
mp 600 12528 12579
intro 12580
imp 3866 89
all 12582
imp 2589 89
all 12584
imp 12585 89
= 542 510
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 499 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
all 12596
spec 527 112 1617
spec 12597 17 12598
spec 12586 1 12599
imp 4198 89
imp 3269 89
all 12602
imp 818 89
all 12604
imp 12605 89
imp 6604 89
all 12607
imp 12608 89
all 12609
spec 527 127 1617
spec 12610 112 12611
spec 12606 17 12612
imp 4373 89
all 12614
imp 12615 89
imp 119 624
imp 12617 89
all 12618
imp 12619 89
spec 533 5 1617
spec 12620 1 12621
imp 4461 89
all 12623
imp 12624 89
spec 12623 1 1617
= 851 1085
imp 12627 89
all 12628
imp 12629 89
+ 1090 127
= 414 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 12630 12636
imp 12637 89
= 135 1
imp 12639 89
= 13 112
imp 12640 12641
imp 12642 89
imp 1114 12643
imp 12644 89
imp 12645 89
imp 12638 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
spec 4371 17 1617
= 254 537
imp 12653 89
all 12654
imp 12655 89
+ 543 112
= 542 12657
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
imp 12656 12662
imp 12663 89
imp 3119 530
imp 12665 89
imp 12666 89
imp 12664 12667
imp 12668 89
spec 12649 5 1617
mp 12664 1617 1617
mp 3119 1617 1617
mp 529 12672 1617
intro 12673
mp 12666 12671 12674
intro 12675
mp 12669 12670 12676
intro 12677
mp 12651 12652 12678
intro 12679
mp 4373 12626 12680
intro 12681
mp 12625 1617 12682
intro 12683
gen 12684
mp 531 12622 12685
intro 12686
dne 12687
mp 12616 1617 12688
intro 12689
gen 12690
mp 12603 12613 12691
intro 12692
dne 12693
mp 12601 1617 12694
intro 12695
gen 12696
mp 12583 12600 12697
intro 12698
dne 12699
gen 12700
gen 12701
gen 12702
gen 12703
mp 584 12581 12704
intro 12705
imp 115 680
imp 12707 89
all 12708
imp 12709 89
spec 12708 1 1617
intro 1617
mp 529 12711 12712
intro 12713
mp 12710 1617 12714
intro 12715
gen 12716
mp 203 7239 12717
intro 12718
dne 12719
mp 532 1617 12720
intro 12721
mp 105 1617 1617
intro 12723
dne 12724
intro 12725
mp 529 12711 12726
intro 12727
mp 12710 1617 12728
intro 12729
gen 12730
mp 107 1617 12731
intro 12732
dne 12733
mp 532 1617 12734
intro 12735
mp 200 12722 12736
intro 12737
dne 12738
gen 12739
gen 12740
mp 534 12706 12741
intro 12742
imp 508 89
all 12744
= 6509 17
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 904 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
* 193 5
spec 492 12756 1617
spec 12755 17 12757
imp 912 89
all 12759
imp 12760 89
spec 12759 1 1617
imp 6516 912
* 689 1
+ 12764 5
= 12765 271
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
imp 2580 12770
imp 12771 89
imp 12772 2589
all 12773
= 501 542
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
imp 499 12779
imp 12780 89
imp 12781 12593
all 12782
all 12783
spec 521 112 1617
spec 12784 17 12785
spec 12774 5 12786
spec 12763 1 12787
mp 508 12788 1617
mp 517 12762 12789
intro 12790
mp 12761 1617 12791
intro 12792
gen 12793
mp 12745 12758 12794
intro 12795
dne 12796
gen 12797
gen 12798
gen 12799
mp 528 12743 12800
intro 12801
mp 507 1617 6635
intro 12803
dne 12804
mp 499 1617 12805
mp 505 1617 1617
intro 12807
intro 12808
mp 507 1617 12809
intro 12810
dne 12811
spec 248 1 1617
= 244 1
= 1 6648
subst 12815 501 127 1617 6659
subst 12814 501 510 6660 12816
mp 511 12813 12817
intro 12818
mp 250 1617 12819
intro 12820
gen 12821
mp 504 12812 12822
intro 12823
dne 12824
mp 514 12806 12825
intro 12826
intro 12827
gen 12828
gen 12829
gen 12830
gen 12831
mp 522 12802 12832
intro 12833
= 481 168
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
imp 479 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 491 12844
all 12845
= 7 168
imp 12847 89
all 12848
imp 12849 89
+ 11314 5
= 12851 0
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12850 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
ind 491
+ 58 0
= 12863 0
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
imp 474 12868
imp 12869 89
spec 12859 0 1617
* 193 0
+ 12872 0
= 12873 0
spec 12865 0 1617
* 6 0
+ 12876 0
= 12877 1
mul0 193
law 12879
add0 12872
law 12881
subst 12878 12872 0 12880 12882
mp 12874 12875 12883
intro 12884
mp 12867 12155 12885
intro 12886
mp 12870 12871 12887
intro 12888
mp 12861 12862 12889
+ 859 5
= 12891 237
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
imp 9593 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
mp 485 1617 1617
intro 12902
intro 12903
mp 487 1617 12904
intro 12905
dne 12906
+ 6700 5
= 12908 535
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
imp 1490 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
= 6 237
imp 12919 89
s 168
+ 12921 1
= 12922 535
imp 12923 89
all 12924
imp 12925 89
+ 859 168
= 12927 237
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12926 12932
imp 12933 89
spec 12916 6 1617
imp 10525 89
= 3300 5
imp 12937 89
all 12938
imp 12939 89
imp 12936 12940
imp 5843 12941
spec 210 6 1617
spec 12942 237 12943
mp 5793 12944 1617
mp 12920 12945 1617
mp 12926 1617 12946
+ 480 6
= 12948 168
spec 12929 1 1617
+ 856 168
= 12951 1
s 481
s 6682
= 12954 193
refl 12953
law 12956
subst 12955 481 17 1617 12957
addS 480 5
law 12959
subst 12952 12953 168 12958 12960
mp 12949 12950 12961
intro 12962
mp 12931 12947 12963
intro 12964
mp 12934 12935 12965
intro 12966
mp 12918 1617 12967
intro 12968
+ 859 0
= 12970 237
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 7459 12975
imp 12976 89
spec 12916 0 1617
spec 474 112 1617
mp 7459 1617 12979
* 237 193
+ 12981 0
= 12982 168
spec 12972 193 1617
+ 7130 0
= 12985 1
+ 480 237
= 6970 1
+ 64 1
+ 64 168
= 12989 12990
= 1 535
subst 12233 6 237 1617 12462
refl 237
law 12994
subst 12992 237 6 12993 12995
+ 58 6
refl 12997
law 12998
subst 12991 6 237 12996 12999
subst 12988 12948 168 12961 13000
mulS 237 1
law 13002
add0 12981
law 13004
subst 12986 12981 12987 13003 13005
subst 12986 12987 168 13001 13006
mp 12983 12984 13007
intro 13008
mp 12974 12980 13009
intro 13010
mp 12977 12978 13011
intro 13012
mp 12918 1617 13013
intro 13014
mp 12920 12969 13015
intro 13016
dne 13017
mp 12918 1617 13018
intro 13019
gen 13020
mp 484 12907 13021
intro 13022
dne 13023
intro 13024
mp 487 1617 6859
intro 13026
dne 13027
mp 479 13025 13028
mp 12901 1617 13029
intro 13030
gen 13031
mp 490 1617 13032
intro 13033
dne 13034
intro 13035
gen 13036
mp 12846 12890 13037
gen 13038
mp 493 12834 13039
intro 13040
imp 97 474
spec 175 0 1617
spec 13042 1 13043
mp 97 13044 9575
gen 13045
mp 475 13041 13046
intro 13047
= 51 225
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 223 13053
imp 13054 89
= 51 246
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 243 13060
imp 13061 89
= 169 10622
imp 13063 89
all 13064
imp 13065 89
* 1 10622
+ 13067 17
= 398 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13066 13073
imp 13074 89
imp 13075 4231
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
= 51 337
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
imp 335 13088
imp 13089 89
imp 13090 89
imp 13083 13091
imp 13092 89
imp 13093 89
imp 13062 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 236 13102
all 13103
imp 13104 89
imp 13055 13105
imp 13106 89
imp 13107 89
imp 13055 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
spec 464 51 1617
s 10086
= 217 13115
imp 13116 89
all 13117
imp 13118 89
* 1 13115
+ 13120 51
= 51 13121
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 13119 13126
imp 13127 89
* 237 51
s 13129
= 169 13130
imp 13131 89
all 13132
imp 13133 89
* 1 13130
+ 13135 17
= 51 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13134 13141
imp 13142 89
* 329 51
s 13144
= 328 13145
imp 13146 89
all 13147
imp 13148 89
* 1 13145
+ 13150 69
= 51 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13149 13156
imp 13157 89
imp 13158 89
imp 1125 13159
imp 13160 89
imp 13161 89
imp 13143 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 236 13170
all 13171
imp 13172 89
imp 13128 13173
imp 13174 89
imp 13175 89
imp 13128 13176
imp 13177 89
spec 13111 51 1617
= 216 13115
= 216 1
= 217 5
imp 13182 89
all 13183
imp 13184 89
imp 13181 13185
spec 110 216 1617
spec 13186 13115 13187
+ 51 51
= 1 13115
= 13115 1
= 1 13189
= 13189 1
+ 51 0
s 13194
= 13195 193
add0 51
law 13197
refl 13195
law 13199
subst 13196 13194 51 13198 13200
addS 51 0
law 13202
subst 13193 13195 216 13201 13203
refl 13189
law 13205
subst 13192 13189 216 13204 13206
= 13115 193
refl 13115
law 13209
subst 13208 10086 51 10101 13210
subst 13191 216 13189 13207 13211
subst 13190 13115 13189 13212 13210
subst 13181 13189 13115 13213 13207
mp 13180 13188 13214
mp 13119 1617 13215
* 0 13115
+ 13217 51
= 51 13218
spec 13123 0 1617
= 1 13218
= 13218 1
+ 0 51
spec 3 51 1617
= 13218 10558
= 13217 1
* 0 13189
spec 49 13189 1617
= 13217 48
refl 13217
law 13230
subst 13229 13115 13189 13212 13231
subst 13226 13227 0 13228 13232
refl 13218
law 13234
subst 13225 13217 0 13233 13235
subst 13222 13223 51 13224 13236
subst 13221 13218 51 13237 13235
mp 13219 13220 13238
intro 13239
mp 13125 13216 13240
intro 13241
mp 13128 1617 13242
mp 13172 13243 9581
intro 13244
mp 13175 13243 13245
intro 13246
mp 13178 13179 13247
intro 13248
mp 13113 13114 13249
intro 13250
gen 13251
gen 13252
gen 13253
mp 469 13048 13254
intro 13255
= 7 5074
imp 13257 89
all 13258
imp 13259 89
+ 5079 5
= 276 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13260 13266
imp 13267 89
imp 13268 315
imp 13269 89
imp 13270 89
imp 1030 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 345
imp 13280 89
imp 13281 89
imp 253 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 275 13290
all 13291
imp 13292 89
imp 270 13293
imp 13294 89
imp 13295 89
imp 232 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 13091
imp 13305 89
imp 13306 89
imp 13062 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 236 13315
all 13316
imp 13317 89
imp 13055 13318
imp 13319 89
imp 13320 89
imp 13055 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
spec 393 51 1617
imp 1354 13159
imp 13328 89
imp 13329 89
imp 13143 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 236 13338
all 13339
imp 13340 89
imp 13128 13341
imp 13342 89
imp 13343 89
imp 13128 13344
imp 13345 89
spec 13324 51 1617
mp 13340 13243 9581
intro 13348
mp 13343 13243 13349
intro 13350
mp 13346 13347 13351
intro 13352
mp 13326 13327 13353
intro 13354
gen 13355
gen 13356
mp 397 13256 13357
intro 13358
spec 5852 1 5853
spec 9569 5 13360
spec 6225 1 6226
mp 108 13362 1617
mp 187 13363 1617
mp 186 13361 13364
mp 204 13365 1617
mp 5834 5835 13366
intro 13367
dne 13368
intro 13369
intro 13370
gen 13371
gen 13372
mp 215 13359 13373
intro 13374
mp 192 12093 1617
= 851 112
imp 13377 89
all 13378
imp 13379 89
spec 13378 1 1617
+ 535 5
= 13382 1
= 1 133
refl 135
law 13385
subst 13384 135 17 1617 13386
subst 7743 17 135 13387 7750
= 13382 128
+ 51 5557
+ 112 193
+ 127 6
= 1 13392
= 13392 1
+ 112 470
+ 127 8093
= 13396 1
+ 51 113
+ 51 5367
= 13399 470
spec 8331 1 8332
refl 13398
law 13402
subst 13400 113 5557 13401 13403
+ 127 470
+ 51 128
= 13405 13406
spec 8343 51 8344
spec 13407 1 13408
subst 13397 13398 13390 13404 13409
= 13392 128
refl 13391
law 13412
subst 13411 193 470 10577 13413
subst 13394 13395 13390 13410 13414
subst 13393 13391 13390 13415 13413
+ 8735 1
+ 8074 5
= 13418 1
+ 8074 1
= 13420 13406
spec 9961 112 9962
spec 13421 1 13422
subst 13419 13398 13390 13404 13423
= 13382 13
refl 254
law 13426
subst 13425 237 8735 8961 13427
subst 13383 13417 13390 13424 13428
subst 13383 13390 13391 13416 13429
subst 13389 193 5 11331 13430
subst 13383 135 17 13388 13431
mp 9564 13381 13432
intro 13433
mp 13380 1617 13434
intro 13435
gen 13436
mp 196 13376 13437
intro 13438
dne 13439
mp 9567 1617 13440
intro 13441
= 112 1
= 112 113
= 1 8947
refl 10533
law 13446
subst 13445 10533 17 10949 13447
subst 13444 0 1 12100 13448
subst 13443 25 5 1617 13449
mp 37 1617 13450
intro 13451
dne 13452
mp 9567 1617 13453
intro 13454
mp 192 13442 13455
intro 13456
dne 13457
mp 9567 1617 13458
intro 13459
gen 13460
mp 107 1617 13461
intro 13462
dne 13463
intro 13464
intro 13465
gen 13466
gen 13467
mp 211 13375 13468
intro 13469
imp 186 89
= 8 168
imp 13472 89
all 13473
imp 13474 89
imp 13471 13475
all 13476
imp 206 13477
all 13478
imp 97 89
imp 13480 12128
all 13481
ind 206
mp 97 1617 9575
intro 13484
dne 13485
intro 13486
gen 13487
mp 13482 13483 13488
= 25 237
imp 13490 89
all 13491
imp 13492 89
spec 175 1 1617
spec 174 17 13494
imp 12190 672
spec 13496 1 1617
= 851 6
imp 13498 89
all 13499
imp 13500 89
imp 923 13501
spec 175 17 1617
spec 13502 1 13503
mp 121 13504 1617
subst 3348 193 5 11331 13505
mp 9567 1617 13506
intro 13507
mp 635 13497 13508
mp 627 13495 13509
subst 12186 193 5 11331 13510
mp 13493 1617 13511
intro 13512
gen 13513
mp 196 13376 13514
intro 13515
dne 13516
mp 13475 1617 13517
intro 13518
spec 97 6 1617
subst 12111 0 1 12100 13520
mp 13475 1617 13521
intro 13522
mp 192 13519 13523
intro 13524
dne 13525
intro 13526
gen 13527
intro 13528
gen 13529
mp 13479 13489 13530
mp 207 13470 13531
intro 13532
= 193 0
imp 13534 89
= 6 193
imp 13536 89
all 13537
imp 13538 89
imp 13535 13539
imp 198 13540
all 13541
= 0 0
imp 13543 89
= 0 193
imp 13545 89
all 13546
imp 13547 89
imp 13544 13548
ind 198
refl 0
law 13551
mp 13543 1617 13552
intro 13553
dne 13554
intro 13555
mp 13549 13550 13556
= 193 193
spec 13537 1 1617
refl 193
law 13560
mp 13558 13559 13561
intro 13562
intro 13563
intro 13564
gen 13565
mp 13542 13557 13566
mp 199 13533 13567
intro 13568
mp 186 13361 1617
spec 110 1 1617
spec 109 5 13571
subst 6256 5 1 1617 6258
mp 3467 13572 13573
mp 204 13570 13574
mp 5834 5835 13575
intro 13576
intro 13577
gen 13578
gen 13579
mp 190 13569 13580
intro 13581
nz 1
law 13583
+ 5 193
= 13585 10531
+ 1 6
= 13587 10563
= 6 0
imp 13588 13589
+ 1 168
= 13591 13
= 168 5
imp 13592 13593
all 13594
spec 46 193 1617
spec 13595 0 13596
spec 13590 5 13597
+ 17 6
= 13599 1
= 1 10533
refl 10531
law 13602
subst 13601 10531 5 10537 13603
subst 10509 5 10531 13604 1617
+ 17 8093
= 13606 1
+ 17 470
= 13608 10519
spec 8184 51 8185
spec 13609 1 13610
subst 13607 9427 10506 10517 13611
= 13599 25
refl 13585
law 13614
subst 13613 193 470 10577 13615
subst 13600 9426 10506 13612 13616
subst 13600 10506 7 10552 13617
subst 13600 7 10531 13605 13618
mp 13586 13598 13619
mp 13534 13584 13620
mp 89 1617 13621
intro 13622
gen 13623
mp 179 1617 13624
intro 13625
dne 13626
intro 13627
gen 13628
mp 182 13582 13629
intro 13630
spec 12472 1 1617
+ 237 5
= 13633 193
= 1 135
refl 25
law 13636
subst 13635 25 5 1617 13637
subst 6256 5 25 13638 6258
= 13633 1
+ 51 42
s 25
s 135
= 1 13643
= 13643 1
+ 42 51
+ 5 112
+ 13647 51
= 13648 1
+ 1 10510
spec 9428 17 9430
+ 1 10528
+ 5 8943
= 13653 8
refl 13652
law 13655
subst 13654 10528 10510 10944 13656
+ 13647 1
= 13658 8182
spec 22 17 7875
spec 13659 51 13660
subst 13649 13652 13650 13657 13661
subst 13649 13650 13641 13651 13662
s 42
= 1 13648
+ 42 0
s 13666
+ 13647 0
s 13668
= 13669 193
add0 42
law 13671
refl 13667
law 13673
subst 13670 13666 42 13672 13674
addS 42 0
law 13676
subst 13649 13667 13664 13675 13677
refl 13646
law 13679
subst 13665 13646 13664 13678 13680
= 13643 193
spec 5558 1 5559
refl 13642
law 13684
subst 13682 25 42 13683 13685
subst 13645 13664 13646 13681 13686
subst 13645 13646 13641 13663 13687
subst 13644 13642 13641 13688 13685
+ 8735 5
= 13690 1
+ 51 135
= 13692 470
refl 10519
law 13694
subst 13693 25 42 13683 13695
= 13417 13398
spec 9961 17 9962
spec 13697 1 13698
subst 13691 10519 13641 13696 13699
= 13633 13
refl 169
law 13702
subst 13701 168 10510 10959 13703
subst 13640 10518 13641 13700 13704
subst 13640 13641 13642 13689 13705
subst 13634 25 5 13639 13706
mp 170 13632 13707
intro 13708
mp 12474 1617 13709
intro 13710
gen 13711
mp 107 1617 13712
intro 13713
dne 13714
intro 13715
gen 13716
gen 13717
mp 176 13631 13718
intro 13719
spec 130 1 1617
+ 113 5
= 13722 18
= 8658 113
= 5367 112
imp 13724 13725
= 5209 8
= 5208 5
imp 13727 13728
all 13729
spec 40 113 1617
spec 13730 17 13731
spec 13726 5 13732
+ 5367 17
= 13734 1
+ 1 13647
+ 133 5
= 1 13737
= 13737 1
+ 17 127
+ 13740 5
= 13741 1
+ 5 5557
spec 32 112 8200
+ 17 5367
= 13745 25
refl 8182
law 13747
subst 13746 113 5557 13401 13748
+ 13740 1
+ 17 128
= 13750 13751
spec 7832 112 7833
spec 13752 1 13753
subst 13742 8182 13743 13749 13754
subst 13742 13743 13736 13744 13755
= 13737 13
spec 8331 5 8332
refl 159
law 13759
subst 13757 135 13647 13758 13760
subst 13739 13658 13736 13756 13761
subst 13738 159 13736 13762 13760
+ 5557 5
+ 5 127
+ 13765 17
= 13766 1
+ 1 135
+ 5 133
= 13769 8
refl 13768
law 13771
subst 13770 135 13647 13758 13772
+ 13765 1
= 13774 8352
spec 22 112 7875
spec 13775 5 13776
subst 13767 13768 13736 13773 13777
= 13734 42
refl 13722
law 13780
subst 13779 113 5557 13401 13781
subst 13735 13764 13736 13778 13782
subst 13735 13736 159 13763 13783
subst 13735 159 18 1617 13784
mp 13723 13733 13785
mp 114 13721 13786
intro 13787
mp 132 1617 13788
intro 13789
gen 13790
mp 162 1617 13791
intro 13792
dne 13793
intro 13794
gen 13795
gen 13796
gen 13797
mp 167 13720 13798
intro 13799
+ 1998 1
= 13801 146
imp 13802 89
all 13803
imp 13804 89
* 271 127
+ 13806 1
= 13807 1998
imp 13808 89
all 13809
imp 13810 89
+ 8566 8438
+ 1998 13812
= 13813 146
spec 13809 13812 1617
+ 8591 64
+ 13806 13816
= 13817 9084
= 1 7713
refl 767
law 13820
subst 13819 767 127 1617 13821
subst 6650 127 767 13822 6652
* 7713 5
+ 8591 13824
+ 13806 13825
* 7713 1
= 13826 13827
= 1 5367
refl 113
law 13830
subst 13829 113 17 1617 13831
subst 7743 17 113 13832 7750
= 13826 1
+ 8566 8706
+ 7756 13835
+ 64 13836
* 767 113
* 7713 5367
= 1 13839
= 13839 1
+ 5 244
* 13842 5557
+ 17 271
* 13844 13765
= 13845 1
+ 64 8566
+ 7756 8706
+ 13847 13848
+ 8590 8591
* 127 271
+ 7775 13851
+ 13850 13852
= 13853 1
+ 8566 13848
+ 64 13855
+ 8591 13852
+ 8590 13857
= 13858 8609
+ 8591 7802
+ 7775 9946
= 13860 13861
spec 11003 7756 11004
spec 13862 8706 13863
refl 13856
law 13865
subst 13859 13855 13836 13864 13866
+ 13850 1
+ 8590 9946
= 13868 13869
spec 8726 8566 8727
spec 13870 13848 13871
subst 13854 13856 13837 13867 13872
* 5 5557
* 244 5557
+ 13874 13875
* 17 13765
* 271 13765
+ 13877 13878
= 13879 1
+ 13847 13875
+ 13850 13878
= 13882 13868
= 13878 1
+ 8090 1998
+ 8411 13806
= 13886 1
+ 7756 1998
+ 7775 13806
= 13889 7802
spec 8418 112 8419
refl 13888
law 13892
subst 13890 1998 8706 13891 13893
+ 1 13806
= 13886 13895
refl 13885
law 13897
subst 13896 8090 7756 8420 13898
subst 13887 13888 13848 13894 13899
* 271 8
+ 8411 8417
= 13901 13902
* 542 8
* 542 5
+ 13905 11147
= 13904 13906
all 13907
spec 74 244 1617
spec 13908 1 13909
spec 13903 112 13910
subst 13884 13885 13848 13900 13911
refl 13881
law 13913
subst 13883 13875 13848 13912 13914
+ 1 13878
= 13879 13916
= 13877 1
+ 59 8566
+ 69 8591
= 13920 10823
refl 13919
law 13922
subst 13921 59 64 10006 13923
spec 7942 1 7943
spec 72 112 13925
subst 13918 13919 13847 13924 13926
refl 13876
law 13928
subst 13917 13874 13847 13927 13929
subst 13880 13881 13849 13915 13930
* 13844 1
+ 70 8417
= 13932 13933
* 135 1
+ 601 59
= 13935 13936
all 13937
spec 80 5 1617
spec 13938 244 13939
spec 13934 5557 13940
subst 13846 13876 13849 13931 13941
subst 13846 13849 13837 13873 13942
* 13842 113
* 13844 5367
= 13945 13932
refl 13944
law 13947
subst 13946 113 5557 13401 13948
* 1 5367
= 13839 13950
spec 8036 5 8037
refl 13838
law 13953
subst 13951 767 13842 13952 13954
subst 13841 13944 13843 13949 13955
subst 13841 13843 13837 13943 13956
subst 13840 13838 13837 13957 13954
+ 7756 8566
+ 64 13959
+ 8706 13960
+ 7775 8591
+ 8590 13962
+ 13851 13963
= 13964 1
+ 8706 13959
+ 64 13966
+ 13851 13962
+ 8590 13968
= 13969 8609
= 13968 1
+ 8706 8566
+ 7756 13972
+ 13851 8591
+ 7775 13974
= 13975 7802
+ 13851 1
+ 1 13851
= 13977 13978
spec 15 8706 1617
spec 13979 8566 13980
refl 13973
law 13982
subst 13976 13972 13835 13981 13983
+ 13851 7802
+ 7775 13977
= 13985 13986
* 244 542
+ 13988 8
+ 13988 1
+ 5 13990
= 13989 13991
all 13992
spec 34 8706 1617
spec 13993 7756 13994
spec 13987 8566 13995
subst 13971 13973 13836 13984 13996
refl 13967
law 13998
subst 13970 13966 13836 13997 13999
+ 13851 8609
+ 8590 13977
= 14001 14002
spec 13993 64 13994
spec 14003 13959 14004
subst 13965 13967 13837 14000 14005
* 767 1
+ 8566 14007
+ 8706 14008
+ 13851 13825
= 14010 13977
= 13825 1
+ 64 7756
+ 8566 14013
+ 8590 7775
+ 8591 14015
= 14016 1
+ 8566 7756
+ 64 14018
+ 8591 7775
+ 8590 14020
= 14021 8609
spec 10824 7756 10825
refl 14019
law 14024
subst 14022 14018 13959 14023 14025
+ 8591 8609
= 14027 13869
spec 11003 64 11004
spec 14028 7756 14029
subst 14017 14019 13960 14026 14030
= 13825 9946
= 13824 1
* 13842 1
* 13844 5
= 14035 1
+ 59 8090
+ 69 8411
= 14038 1
+ 64 8090
+ 8590 8411
= 14041 8609
refl 14040
law 14043
subst 14042 8090 7756 8420 14044
= 14038 8424
refl 14037
law 14047
subst 14046 59 64 10006 14048
subst 14039 14040 14013 14045 14049
spec 13934 1 13940
subst 14036 14037 14013 14050 14051
= 13824 64
refl 14007
law 14054
subst 14053 767 13842 13952 14055
subst 14033 14034 14013 14052 14056
refl 14008
law 14058
subst 14032 14007 14013 14057 14059
subst 14012 14014 13960 14031 14060
refl 14009
law 14062
subst 14011 14008 13960 14061 14063
+ 1 13825
= 13826 14065
+ 1998 14008
refl 14067
law 14068
subst 14066 1998 8706 13891 14069
subst 13834 14009 13961 14064 14070
subst 13834 13961 13837 14006 14071
subst 13834 13837 13838 13958 14072
subst 13828 113 17 13833 14073
subst 13818 767 127 13823 14074
mp 13814 13815 14075
intro 14076
mp 13811 1617 14077
intro 14078
gen 14079
mp 116 1617 14080
intro 14081
dne 14082
mp 13805 1617 14083
intro 14084
gen 14085
mp 131 1617 14086
intro 14087
dne 14088
intro 14089
intro 14090
gen 14091
gen 14092
gen 14093
gen 14094
mp 158 13800 14095
intro 14096
+ 244 112
+ 14098 1
= 14099 133
imp 14100 89
all 14101
imp 14102 89
+ 271 127
+ 14104 1
= 14105 14098
imp 14106 89
all 14107
imp 14108 89
+ 14098 8
= 14110 133
spec 14107 8 1617
+ 14104 18
= 14113 5557
+ 7713 1
= 14113 14115
= 14113 1
+ 112 244
+ 5 14118
+ 1 14119
+ 767 113
+ 7713 5367
= 1 14122
= 14122 1
+ 13842 5557
+ 13844 13765
= 14126 1
+ 1 14118
+ 5 14128
spec 32 14118 8200
+ 244 5557
+ 5 14131
+ 271 13765
+ 17 14133
= 14134 25
= 14133 1
+ 1 14098
+ 5 14104
= 14138 8
spec 8036 112 8037
refl 14137
law 14141
subst 14139 14098 14118 14140 14142
+ 271 8
+ 5 5274
= 14144 14145
+ 542 8
+ 5 5289
= 14147 14148
all 14149
spec 34 244 1617
spec 14150 1 14151
spec 14146 112 14152
subst 14136 14137 14128 14143 14153
refl 14132
law 14155
subst 14135 14131 14128 14154 14156
+ 13844 1
+ 17 5274
= 14158 14159
spec 7832 244 7833
spec 14160 5557 14161
subst 14127 14132 14129 14157 14162
subst 14127 14129 14120 14130 14163
+ 13842 113
+ 13844 5367
= 14166 14158
refl 14165
law 14168
subst 14167 113 5557 13401 14169
+ 1 5367
= 14122 14171
refl 14121
law 14173
subst 14172 767 13842 13952 14174
subst 14124 14165 14125 14170 14175
subst 14124 14125 14120 14164 14176
subst 14123 14121 14120 14177 14174
+ 14118 13
+ 127 271
+ 14180 310
= 14181 1
+ 1 13842
+ 112 14183
+ 5 13844
+ 127 14185
= 14186 1
+ 112 13842
+ 1 14188
+ 127 13844
+ 5 14190
= 14191 8
+ 127 25
= 14193 13751
spec 8343 5 8344
spec 14194 244 14195
refl 14189
law 14197
subst 14192 14188 14119 14196 14198
spec 8353 13842 8354
subst 14187 14189 14120 14199 14200
+ 244 13
+ 112 14202
+ 271 310
+ 127 14204
= 14205 128
= 14204 1
+ 1 767
+ 5 7713
= 14209 8
refl 14208
law 14211
subst 14210 767 13842 13952 14212
spec 14146 5 14152
subst 14207 14208 14183 14213 14214
refl 14203
law 14216
subst 14206 14202 14183 14215 14217
+ 14180 1
+ 127 5274
= 14219 14220
+ 767 1
= 14222 8340
all 14223
spec 23 112 1617
spec 14224 244 14225
spec 14221 13 14226
subst 14182 14203 14184 14218 14227
subst 14182 14184 14120 14201 14228
+ 14118 8
+ 14180 18
= 14231 14219
refl 14230
law 14233
subst 14232 8 13 8142 14234
+ 1 18
= 14113 14236
refl 14110
law 14238
subst 14237 14098 14118 14140 14239
subst 14117 14230 14179 14235 14240
subst 14117 14179 14120 14229 14241
subst 14117 14120 14121 14178 14242
subst 14116 113 17 13833 14243
subst 14114 767 127 13823 14244
mp 14111 14112 14245
intro 14246
mp 14109 1617 14247
intro 14248
gen 14249
mp 116 1617 14250
intro 14251
dne 14252
mp 14103 1617 14253
intro 14254
gen 14255
mp 131 1617 14256
intro 14257
dne 14258
intro 14259
intro 14260
gen 14261
gen 14262
gen 14263
gen 14264
mp 145 14097 14265
intro 14266
= 8351 17
spec 12384 8 1617
+ 244 18
= 14270 1
= 14270 13
= 1 5208
subst 14273 5367 112 1617 5374
refl 112
law 14275
subst 9758 112 5367 14274 14276
+ 1 13765
+ 5208 5
= 1 14279
= 14279 1
+ 5554 5
= 14282 1
+ 5 6684
spec 32 127 8200
+ 17 767
= 14286 25
spec 8107 1 8108
refl 8352
law 14289
subst 14287 128 6684 14288 14290
+ 5554 1
+ 17 5262
= 14292 14293
spec 7832 127 7833
spec 14294 1 14295
subst 14283 8352 14284 14291 14296
subst 14283 14284 14278 14285 14297
= 14279 13
spec 8107 5 8108
refl 8658
law 14301
subst 14299 5367 13765 14300 14302
subst 14281 13774 14278 14298 14303
subst 14280 8658 14278 14304 14302
+ 127 13
+ 244 310
= 14307 1
+ 5 5208
= 14309 8
refl 14171
law 14311
subst 14310 5367 13765 14300 14312
all 14146
spec 34 127 1617
spec 14314 1 14315
spec 8342 5 14316
subst 14308 14171 14278 14313 14317
= 14270 5262
refl 8351
law 14320
subst 14319 8 13 8142 14321
subst 14271 14306 14278 14318 14322
subst 14271 14278 8658 14305 14323
subst 14272 5367 112 14277 14324
subst 14271 113 17 13833 14325
mp 14268 14269 14326
intro 14327
mp 12386 1617 14328
intro 14329
gen 14330
mp 116 1617 14331
intro 14332
dne 14333
mp 7398 1617 14334
intro 14335
gen 14336
mp 116 1617 14337
intro 14338
dne 14339
intro 14340
intro 14341
gen 14342
gen 14343
gen 14344
mp 126 14267 14345
intro 14346
= 10531 1
spec 106 0 1617
= 10533 1
subst 14350 5 1 1617 10537
mp 14348 14349 14351
intro 14352
intro 14353
gen 14354
gen 14355
mp 111 14347 14356
intro 14357
= 10558 193
spec 100 51 1617
= 1 6
subst 14361 193 470 10577 13561
subst 10562 470 193 14362 10560
mp 14359 14360 14363
intro 14364
gen 14365
mp 103 14358 14366
intro 14367
spec 95 1 1617
spec 3 1 1617
mp 3 14369 14370
intro 14371
gen 14372
mp 98 14368 14373
intro 14374
= 10563 1
spec 90 0 1617
mp 14376 14377 10567
intro 14378
gen 14379
mp 93 14375 14380
intro 14381
* 69 193
* 5 193
* 17 14384
= 14383 14385
imp 84 14386
all 14387
* 59 0
* 1 0
* 5 14390
= 14389 14391
ind 84
* 69 0
= 14394 1
* 5 0
* 17 0
= 14397 70
= 1 14396
mul0 1
law 14400
refl 14390
law 14402
subst 14399 14390 0 14401 14403
refl 14396
law 14405
subst 14398 0 14390 14404 14406
= 1 14397
mul0 5
law 14409
subst 14408 14396 0 14410 14406
subst 12094 14396 14391 14407 14411
mul0 59
law 14413
subst 14395 0 14391 14412 14414
mp 14392 14393 14415
* 657 6
= 14417 1
+ 82 69
* 657 5
+ 14420 657
= 14421 1
+ 83 69
+ 11253 657
= 14424 1
+ 59 5
* 17 14426
+ 69 17
* 112 14428
= 14429 601
* 17 6
= 1 14431
mulS 5 1
law 14433
refl 14384
law 14435
subst 14432 14384 14426 14434 14436
refl 14427
law 14438
subst 14430 14426 14384 14437 14439
= 1 14429
+ 69 1
* 112 14442
+ 11253 601
= 14443 14444
spec 8794 59 8795
spec 14445 5 14446
subst 14441 14427 14423 14447 14439
subst 14425 14427 14385 14440 14448
= 14421 10311
refl 14419
law 14451
subst 14450 82 83 1617 14452
subst 14422 14423 14385 14449 14453
mulS 69 1
law 14455
subst 14418 14419 14385 14454 14456
intro 14457
gen 14458
mp 14388 14416 14459
gen 14460
gen 14461
mp 87 14382 14462
intro 14463
+ 112 17
* 14465 5
= 14466 1
* 1 18
* 5 14465
= 14469 1
+ 9914 64
+ 8566 8590
= 14472 1
+ 70 64
+ 148 8590
+ 148 1
= 14475 14476
spec 66 1 1617
spec 65 5 14478
refl 14474
law 14480
subst 14477 64 59 14479 14481
+ 1 8590
= 14472 14483
spec 65 17 14478
refl 14471
law 14486
subst 14484 9914 70 14485 14487
subst 14473 14474 77 14482 14488
* 5 113
+ 8566 59
= 14490 14491
spec 73 17 7979
spec 14492 5 14493
subst 14470 14471 77 14489 14494
* 14465 1
* 1 14465
= 14496 14497
spec 66 18 1617
spec 14498 1 14499
subst 14467 14468 77 14495 14500
gen 14501
gen 14502
gen 14503
mp 81 14464 14504
intro 14505
* 17 13585
* 17 193
+ 69 14508
= 14507 14509
imp 72 14510
all 14511
* 5 10563
+ 59 14396
= 14513 14514
ind 72
* 17 10531
= 14517 1
= 69 1
+ 59 0
+ 69 0
= 14521 14442
refl 14520
law 14523
subst 14522 0 14396 14411 14524
= 1 14521
add0 59
law 14527
subst 14526 14520 59 14528 14524
subst 14519 14520 14514 14525 14529
= 14517 70
refl 14513
law 14532
subst 14531 10563 1 10567 14533
subst 14518 59 14514 14530 14534
mp 14515 14516 14535
* 112 13599
= 14537 1
* 17 9
s 18
* 112 14540
= 14541 1
+ 68 17
* 112 18
+ 14544 112
= 14545 1
+ 71 17
+ 657 148
+ 14548 112
= 14549 1
+ 70 17
+ 69 14551
+ 148 112
+ 657 14553
+ 657 1
= 14554 14555
* 112 6
= 1 14557
mulS 17 1
law 14559
refl 14508
law 14561
subst 14558 14508 14551 14560 14562
refl 14552
law 14564
subst 14556 14551 14508 14563 14565
+ 14548 1
+ 657 14476
= 14567 14568
+ 1126 5
+ 14570 1
+ 1126 8
= 14571 14572
all 14573
spec 23 69 1617
spec 14574 70 14575
spec 14569 17 14576
subst 14550 14552 14509 14566 14577
= 14545 5557
refl 14543
law 14580
subst 14579 68 71 1617 14581
subst 14546 14547 14509 14578 14582
mulS 17 8
law 14584
subst 14542 14543 14509 14583 14585
= 14537 601
addS 5 1
law 14588
refl 14507
law 14590
subst 14587 13585 9 14589 14591
subst 14538 14539 14509 14586 14592
intro 14593
gen 14594
mp 14512 14536 14595
gen 14596
gen 14597
mp 75 14506 14598
intro 14599
= 14384 12756
imp 65 14601
all 14602
= 14390 48
ind 65
= 14396 1
* 0 5
= 1 14607
spec 49 1 1617
refl 48
law 14610
subst 14608 48 0 14609 14611
subst 14606 0 48 14612 14401
mp 14604 14605 14613
= 14431 1
= 14428 1
+ 64 5
* 6 17
= 1 14618
spec 62 1 1617
spec 61 5 14620
refl 12756
law 14622
subst 14619 12756 14617 14621 14623
= 14428 42
refl 14426
law 14626
subst 14625 59 64 1617 14627
subst 14616 14617 12756 14624 14628
subst 14615 14426 12756 14629 14434
intro 14630
gen 14631
mp 14603 14614 14632
gen 14633
mp 67 14600 14634
intro 14635
* 6 193
+ 14384 193
= 14637 14638
imp 61 14639
all 14640
+ 14390 0
= 12872 14642
ind 61
= 12876 1
+ 14396 0
= 1 14646
add0 14390
law 14648
refl 14642
law 14650
subst 14647 14642 14390 14649 14651
subst 12094 14390 14642 14652 14404
subst 14645 0 14642 14653 12880
mp 14643 14644 14654
* 168 6
= 14656 1
+ 10788 168
= 14658 1
+ 60 6
+ 69 5
+ 14661 168
= 14662 1
+ 60 5
s 14664
+ 14661 17
s 14666
= 14667 1
+ 14426 1
s 14669
+ 14428 5
s 14671
= 14672 1
+ 14426 193
+ 14428 6
= 14675 13587
refl 14674
law 14677
subst 14676 14426 14384 14437 14678
= 1 14675
addS 14426 1
law 14681
subst 14680 14674 14670 14682 14678
subst 14673 14674 14638 14679 14683
= 14667 193
+ 14661 1
+ 14442 5
= 14686 14687
+ 750 1
+ 14555 5
= 14689 14690
all 14691
spec 29 59 1617
spec 14692 1 14693
spec 14688 5 14694
refl 14665
law 14696
subst 14685 14664 14669 14695 14697
subst 14668 14670 14638 14684 14698
addS 60 5
law 14700
subst 14663 14665 14638 14699 14701
= 14658 13591
subst 14703 58 60 1617 12999
subst 14659 14660 14638 14702 14704
mulS 6 1
law 14706
subst 14657 12997 14638 14705 14707
intro 14708
gen 14709
mp 14641 14655 14710
gen 14711
mp 63 14636 14712
intro 14713
* 51 193
= 14715 193
imp 56 14716
all 14717
* 51 0
= 14719 0
ind 56
mul0 51
law 14722
mp 14720 14721 14723
* 51 6
= 14725 1
+ 55 51
+ 218 51
= 14728 1
+ 55 0
s 14730
+ 218 0
s 14732
= 14733 1
s 55
= 219 193
refl 14735
law 14737
subst 14736 55 1 1617 14738
= 14733 193
add0 55
law 14741
refl 14731
law 14743
subst 14740 14730 55 14742 14744
subst 14734 14735 193 14739 14745
addS 55 0
law 14747
subst 14729 14731 193 14746 14748
mulS 51 1
law 14750
subst 14726 14727 193 14749 14751
intro 14752
gen 14753
mp 14718 14724 14754
mp 57 14714 14755
intro 14756
= 7925 1
+ 14390 1
+ 14396 5
= 14760 1
= 14760 13
refl 14759
law 14763
subst 14762 14390 0 14401 14764
subst 14761 2 1 14370 14765
mulS 1 0
law 14767
subst 14758 14759 1 14766 14768
gen 14769
mp 54 14757 14770
intro 14771
* 0 193
= 14773 0
imp 49 14774
all 14775
* 0 0
= 14777 0
ind 49
mul0 0
law 14780
mp 14778 14779 14781
* 0 6
= 14783 1
+ 48 0
+ 14607 0
= 14786 1
add0 48
law 14788
subst 14787 48 0 1617 14789
mulS 0 1
law 14791
subst 14784 14785 0 14790 14792
intro 14793
gen 14794
mp 14776 14782 14795
mp 50 14772 14796
intro 14797
= 113 25
imp 14799 6681
= 128 8
= 127 5
imp 14801 14802
all 14803
spec 40 17 1617
spec 14804 5 14805
spec 14800 1 14806
= 13647 1
spec 14 5 10559
subst 14808 13 8 14809 1617
subst 12639 42 8 14810 13683
mp 36 14807 14811
intro 14812
gen 14813
gen 14814
gen 14815
mp 47 14798 14816
intro 14817
+ 17 193
= 14819 13585
imp 14820 37
imp 38 14821
all 14822
= 10531 10563
imp 14824 104
ind 38
subst 14350 10563 1 10567 1617
subst 6222 10531 1 14827 13604
intro 14828
mp 14825 14826 14829
= 13642 9
inj 25 8
law 14832
+ 112 6
= 14834 1
subst 14835 13585 9 14589 1617
= 1 14834
addS 17 1
law 14838
refl 14819
law 14840
subst 14837 14819 13642 14839 14841
subst 13645 14819 9 14836 14842
mp 14831 14833 14843
mp 36 1617 14844
intro 14845
intro 14846
gen 14847
mp 14823 14830 14848
gen 14849
gen 14850
mp 41 14818 14851
intro 14852
+ 112 18
= 14854 1
+ 14465 5
= 14856 1
+ 310 1
+ 17 112
+ 14859 1
= 14860 8636
spec 7832 17 7833
spec 14861 1 14862
= 14856 13
spec 5558 5 5559
refl 19
law 14866
subst 14864 18 310 14865 14867
subst 14857 14858 31 14863 14868
= 1 14856
+ 14465 1
= 14871 8635
spec 8660 5 8661
spec 14872 1 14873
subst 14870 19 20 14874 14867
subst 14855 19 31 14869 14875
gen 14876
gen 14877
gen 14878
mp 35 14853 14879
intro 14880
+ 17 13
+ 135 17
= 1 14883
spec 8660 1 8661
spec 7831 5 14885
refl 26
law 14887
subst 14884 26 14882 14886 14888
= 14854 113
refl 20
law 14891
subst 14890 8 13 8142 14892
subst 14855 14882 26 14889 14893
subst 14857 20 26 14894 14874
gen 14895
gen 14896
gen 14897
mp 30 14881 14898
intro 14899
+ 18 193
+ 17 13585
= 14901 14902
imp 21 14903
all 14904
+ 8 0
+ 5 10563
= 14906 14907
ind 21
+ 18 0
= 14910 1
= 18 25
= 1 10531
refl 10563
law 14914
subst 14913 10563 1 10567 14915
refl 8
law 14917
subst 14912 1 10563 14916 14918
add0 8
law 14920
subst 14911 8 14907 14919 14921
mp 14908 14909 14922
+ 14465 6
= 14924 1
s 19
s 14856
= 14927 1
s 20
s 14854
= 14930 1
+ 17 9
+ 112 14540
= 14933 113
= 1 13599
subst 14935 13585 9 14589 13615
refl 14932
law 14937
subst 14934 9 13585 14936 14938
= 1 14933
addS 17 8
law 14941
subst 14940 14932 14929 14942 14938
subst 14931 14932 14902 14939 14943
= 14927 193
refl 14926
law 14946
subst 14945 19 20 1617 14947
subst 14928 14929 14902 14944 14948
addS 18 1
law 14950
subst 14925 14926 14902 14949 14951
intro 14952
gen 14953
mp 14905 14923 14954
gen 14955
gen 14956
mp 24 14900 14957
intro 14958
= 13585 10501
imp 14 14960
all 14961
= 10563 2
ind 14
+ 0 5
= 1 14965
refl 2
law 14967
subst 14966 2 1 14370 14968
subst 14348 1 2 14969 10567
mp 14963 14964 14970
= 14540 1
s 13
= 1 10504
spec 11 1 1617
spec 10 5 14975
subst 14974 10501 14973 14976 10579
= 14540 193
refl 9
law 14979
subst 14978 8 13 1617 14980
subst 14972 14973 10501 14977 14981
subst 13600 9 10501 14982 14589
intro 14983
gen 14984
mp 14962 14971 14985
gen 14986
mp 16 14959 14987
intro 14988
+ 6 193
s 13585
= 14990 14991
imp 10 14992
all 14993
+ 193 0
= 14995 10564
ind 10
+ 6 0
= 14998 1
subst 13536 1 10563 14916 13561
add0 193
law 15001
subst 14999 193 10564 15000 15002
mp 14996 14997 15003
+ 168 6
= 15005 1
s 7
s 10507
= 15008 1
s 9
s 14540
= 15011 193
refl 15010
law 15013
subst 15012 9 13585 14936 15014
= 15008 193
refl 15007
law 15017
subst 15016 7 9 1617 15018
subst 15009 15010 14991 15015 15019
addS 6 1
law 15021
subst 15006 15007 14991 15020 15022
intro 15023
gen 15024
mp 14994 15004 15025
gen 15026
mp 12 14989 15027
intro 15028
+ 0 193
= 15030 193
imp 3 15031
all 15032
+ 0 0
= 15034 0
ind 3
add0 0
law 15037
mp 15035 15036 15038
+ 0 6
= 15040 1
s 2
s 14965
= 15043 193
refl 15042
law 15045
subst 15044 2 1 1617 15046
addS 0 1
law 15048
subst 15041 15042 193 15047 15049
intro 15050
gen 15051
mp 15033 15039 15052
mp 4 15029 15053"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)) → False)) → False) → False)) → False) → (((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)))) ∧ ((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))))))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))))))) :=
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
