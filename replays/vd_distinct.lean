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
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
v n3
= 11 12
imp 13 6
all 14
imp 15 6
v n4
s 17
v n6
* 18 19
s 20
= 3 21
imp 22 6
all 23
imp 24 6
v n7
* 2 21
+ 27 0
= 26 28
imp 29 6
all 30
imp 31 6
imp 32 6
imp 25 33
imp 34 6
s 12
* 36 19
s 37
= 11 38
imp 39 6
all 40
imp 41 6
* 2 38
+ 43 4
= 26 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 42 49
imp 50 6
z
+ 4 52
= 53 2
imp 54 6
+ 2 52
= 56 4
imp 55 57
imp 58 6
imp 51 59
imp 60 6
imp 61 6
imp 35 62
imp 63 6
imp 64 6
all 65
imp 66 6
imp 67 6
all 68
imp 69 6
imp 70 6
imp 16 71
imp 9 72
all 73
all 74
+ 36 2
= 76 17
imp 77 6
all 78
imp 79 6
= 3 17
imp 81 6
all 82
imp 83 6
v n5
* 36 85
s 86
= 11 87
imp 88 6
all 89
imp 90 6
* 2 87
+ 92 4
= 19 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
* 1 85
s 101
= 11 102
imp 103 6
all 104
imp 105 6
* 2 102
+ 107 4
= 19 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 106 113
imp 114 6
= 0 4
imp 115 116
imp 100 117
imp 84 118
imp 80 119
all 120
all 121
all 122
imp 75 123
all 124
all 125
all 126"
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
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
s 17
+ 90 1
= 91 6
imp 92 77
all 93
imp 94 77
imp 86 95
all 96
all 97
= 1 0
imp 99 77
s 1
= 5 101
imp 102 77
all 103
imp 104 77
imp 100 105
all 106
imp 86 77
= 8 17
imp 109 77
all 110
imp 111 77
imp 108 112
all 113
all 114
imp 82 77
= 91 5
imp 117 77
all 118
imp 119 77
imp 116 120
imp 86 121
all 122
all 123
= 7 17
imp 125 77
all 126
imp 127 77
imp 108 128
all 129
all 130
v n4
* 90 132
s 133
= 7 134
imp 135 77
all 136
imp 137 77
v n5
* 1 134
+ 140 5
= 139 141
imp 142 77
all 143
imp 144 77
imp 145 77
imp 138 146
imp 147 77
v n3
s 149
* 150 132
s 151
= 7 152
imp 153 77
all 154
imp 155 77
* 1 152
+ 157 5
= 139 158
imp 159 77
all 160
imp 161 77
imp 162 77
imp 156 163
imp 164 77
s 132
v n6
* 166 167
s 168
= 91 169
imp 170 77
all 171
imp 172 77
v n7
* 1 169
+ 175 17
= 174 176
imp 177 77
all 178
imp 179 77
imp 180 77
imp 173 181
imp 182 77
s 139
* 184 167
s 185
= 7 186
imp 187 77
all 188
imp 189 77
* 1 186
+ 191 5
= 174 192
imp 193 77
all 194
imp 195 77
imp 196 77
imp 190 197
imp 198 77
+ 5 0
= 200 1
imp 201 77
+ 1 0
= 203 5
imp 202 204
imp 205 77
imp 199 206
imp 207 77
imp 208 77
imp 183 209
imp 210 77
imp 211 77
all 212
imp 213 77
imp 214 77
all 215
imp 216 77
imp 165 217
imp 148 218
all 219
all 220
all 221
all 222
all 223
= 17 5
imp 225 77
hyp
+ 149 1
= 228 17
imp 229 77
all 230
imp 231 77
imp 232 77
* 166 174
s 234
= 91 235
imp 236 77
all 237
imp 238 77
v n8
* 1 235
+ 241 17
= 240 242
imp 243 77
all 244
imp 245 77
imp 246 77
imp 239 247
imp 248 77
* 184 174
s 250
= 7 251
imp 252 77
all 253
imp 254 77
* 1 251
+ 256 5
= 240 257
imp 258 77
all 259
imp 260 77
imp 261 77
imp 255 262
imp 263 77
imp 264 206
imp 265 77
imp 266 77
imp 249 267
imp 268 77
imp 269 77
all 270
imp 271 77
imp 272 77
all 273
imp 274 77
+ 150 1
= 276 132
imp 277 77
all 278
imp 279 77
= 91 149
imp 281 77
all 282
imp 283 77
= 276 5
imp 285 77
all 286
imp 287 77
= 7 139
imp 289 77
all 290
imp 291 77
* 184 240
s 293
= 91 294
imp 295 77
all 296
imp 297 77
v n9
* 1 294
+ 300 17
= 299 301
imp 302 77
all 303
imp 304 77
imp 305 77
imp 298 306
imp 307 77
* 150 240
s 309
= 7 310
imp 311 77
all 312
imp 313 77
* 1 310
+ 315 5
= 299 316
imp 317 77
all 318
imp 319 77
imp 320 77
imp 314 321
imp 322 77
imp 323 206
imp 324 77
imp 325 77
imp 308 326
imp 327 77
imp 328 77
all 329
imp 330 77
imp 331 77
all 332
imp 333 77
imp 334 77
imp 292 335
imp 288 336
= 7 167
imp 338 77
all 339
imp 340 77
* 166 299
s 342
= 91 343
imp 344 77
all 345
imp 346 77
v n10
* 1 343
+ 349 17
= 348 350
imp 351 77
all 352
imp 353 77
imp 354 77
imp 347 355
imp 356 77
* 150 299
s 358
= 7 359
imp 360 77
all 361
imp 362 77
* 1 359
+ 364 5
= 348 365
imp 366 77
all 367
imp 368 77
imp 369 77
imp 363 370
imp 371 77
imp 372 206
imp 373 77
imp 374 77
imp 357 375
imp 376 77
imp 377 77
all 378
imp 379 77
imp 380 77
all 381
imp 382 77
imp 383 77
imp 341 384
imp 120 385
all 386
spec 387 5 227
spec 337 17 388
+ 132 1
= 390 5
imp 391 77
all 392
imp 393 77
imp 394 77
= 7 132
imp 396 77
all 397
imp 398 77
imp 395 399
spec 130 17 227
spec 400 5 401
mp 233 402 227
mp 284 389 403
mp 280 404 227
* 150 139
s 406
= 7 407
imp 408 77
all 409
imp 410 77
* 1 407
+ 412 5
= 167 413
imp 414 77
all 415
imp 416 77
imp 417 77
imp 411 418
imp 419 77
* 90 139
s 421
= 7 422
imp 423 77
all 424
imp 425 77
* 1 422
+ 427 5
= 167 428
imp 429 77
all 430
imp 431 77
imp 432 77
imp 426 433
imp 434 77
* 150 167
s 436
= 7 437
imp 438 77
all 439
imp 440 77
* 1 437
+ 442 5
= 174 443
imp 444 77
all 445
imp 446 77
imp 447 77
imp 441 448
imp 449 77
= 7 169
imp 451 77
all 452
imp 453 77
+ 175 5
= 174 455
imp 456 77
all 457
imp 458 77
imp 459 77
imp 454 460
imp 461 77
s 167
* 463 240
s 464
= 7 465
imp 466 77
all 467
imp 468 77
* 1 465
+ 470 5
= 299 471
imp 472 77
all 473
imp 474 77
imp 475 77
imp 469 476
imp 477 77
imp 478 206
imp 479 77
imp 480 77
imp 308 481
imp 482 77
imp 483 77
all 484
imp 485 77
imp 486 77
all 487
imp 488 77
imp 462 489
imp 450 490
* 90 174
s 492
= 7 493
imp 494 77
all 495
imp 496 77
* 1 493
+ 498 5
= 240 499
imp 500 77
all 501
imp 502 77
imp 503 77
imp 497 504
imp 505 77
s 174
* 507 299
s 508
= 7 509
imp 510 77
all 511
imp 512 77
* 1 509
+ 514 5
= 348 515
imp 516 77
all 517
imp 518 77
imp 519 77
imp 513 520
imp 521 77
imp 522 206
imp 523 77
imp 524 77
imp 357 525
imp 526 77
imp 527 77
all 528
imp 529 77
imp 530 77
all 531
imp 532 77
imp 264 533
imp 506 534
all 535
* 90 240
s 537
= 7 538
imp 539 77
all 540
imp 541 77
* 1 538
+ 543 5
= 299 544
imp 545 77
all 546
imp 547 77
imp 548 77
imp 542 549
imp 550 77
* 166 348
s 552
= 91 553
imp 554 77
all 555
imp 556 77
v n11
* 1 553
+ 559 17
= 558 560
imp 561 77
all 562
imp 563 77
imp 564 77
imp 557 565
imp 566 77
* 184 348
s 568
= 7 569
imp 570 77
all 571
imp 572 77
* 1 569
+ 574 5
= 558 575
imp 576 77
all 577
imp 578 77
imp 579 77
imp 573 580
imp 581 77
imp 582 206
imp 583 77
imp 584 77
imp 567 585
imp 586 77
imp 587 77
all 588
imp 589 77
imp 590 77
all 591
imp 592 77
imp 323 593
imp 551 594
all 595
all 596
= 348 141
imp 598 77
all 599
imp 600 77
imp 601 77
imp 138 602
imp 603 77
= 348 158
imp 605 77
all 606
imp 607 77
imp 608 77
imp 156 609
imp 610 77
v n12
= 612 176
imp 613 77
all 614
imp 615 77
imp 616 77
imp 173 617
imp 618 77
= 612 192
imp 620 77
all 621
imp 622 77
imp 623 77
imp 190 624
imp 625 77
imp 626 206
imp 627 77
imp 628 77
imp 619 629
imp 630 77
imp 631 77
all 632
imp 633 77
imp 634 77
all 635
imp 636 77
imp 611 637
imp 604 638
all 639
all 640
all 641
spec 223 139 227
spec 642 132 643
spec 597 17 644
spec 536 5 645
spec 491 1 646
mp 435 647 227
mp 420 648 227
mp 275 405 649
intro 650
dne 651
mp 225 227 652
intro 653
= 91 251
imp 655 77
all 656
imp 657 77
+ 256 17
= 240 659
imp 660 77
all 661
imp 662 77
imp 663 77
imp 658 664
imp 665 77
= 7 235
imp 667 77
all 668
imp 669 77
+ 241 5
= 240 671
imp 672 77
all 673
imp 674 77
imp 675 77
imp 670 676
imp 677 77
imp 678 206
imp 679 77
imp 680 77
imp 666 681
imp 682 77
imp 683 77
all 684
imp 685 77
imp 686 77
all 687
imp 688 77
= 91 132
imp 690 77
all 691
imp 692 77
= 276 17
imp 694 77
all 695
imp 696 77
+ 166 1
= 698 5
imp 699 77
all 700
imp 701 77
= 91 465
imp 703 77
all 704
imp 705 77
+ 470 17
= 299 707
imp 708 77
all 709
imp 710 77
imp 711 77
imp 706 712
imp 713 77
imp 714 326
imp 715 77
imp 716 77
all 717
imp 718 77
imp 719 77
all 720
imp 721 77
imp 722 77
imp 292 723
imp 702 724
spec 387 17 227
spec 725 5 726
= 149 1
imp 728 77
imp 729 702
imp 394 730
spec 123 17 227
spec 731 5 732
mp 232 733 227
mp 226 734 227
mp 697 727 735
mp 693 736 227
= 7 294
imp 738 77
all 739
imp 740 77
+ 300 5
= 299 742
imp 743 77
all 744
imp 745 77
imp 746 77
imp 741 747
imp 748 77
imp 749 206
imp 750 77
imp 751 77
imp 714 752
imp 753 77
imp 754 77
all 755
imp 756 77
imp 757 77
all 758
imp 759 77
imp 450 760
imp 462 761
* 463 299
s 763
= 7 764
imp 765 77
all 766
imp 767 77
* 1 764
+ 769 5
= 348 770
imp 771 77
all 772
imp 773 77
imp 774 77
imp 768 775
imp 776 77
imp 777 206
imp 778 77
imp 779 77
imp 357 780
imp 781 77
imp 782 77
all 783
imp 784 77
imp 785 77
all 786
imp 787 77
imp 678 788
imp 506 789
all 790
spec 597 5 644
spec 791 17 792
spec 762 1 793
mp 420 794 227
mp 435 795 227
mp 689 737 796
intro 797
dne 798
mp 225 227 799
intro 800
mp 233 654 801
intro 802
dne 803
mp 225 227 804
intro 805
mp 225 227 227
intro 807
mp 226 806 808
intro 809
dne 810
intro 811
intro 812
intro 813
intro 814
gen 815
gen 816
gen 817
intro 818
gen 819
gen 820
gen 821
intro 822
= 91 407
imp 824 77
all 825
imp 826 77
+ 412 17
= 167 828
imp 829 77
all 830
imp 831 77
imp 832 77
imp 827 833
imp 834 77
* 166 139
s 836
= 7 837
imp 838 77
all 839
imp 840 77
* 1 837
+ 842 5
= 167 843
imp 844 77
all 845
imp 846 77
imp 847 77
imp 841 848
imp 849 77
imp 850 206
imp 851 77
imp 852 77
imp 835 853
imp 854 77
imp 855 77
all 856
imp 857 77
spec 215 1 227
= 203 1
imp 860 77
imp 861 860
imp 862 77
imp 165 863
imp 864 77
imp 865 77
imp 148 866
imp 867 77
spec 856 1 227
mp 148 227 227
mp 165 227 227
add0 1
law 872
intro 873
mp 862 871 874
intro 875
mp 865 870 876
intro 877
mp 868 869 878
intro 879
mp 858 859 880
intro 881
intro 882
intro 883
gen 884
gen 885
gen 886
gen 887
gen 888
mp 224 823 889
intro 890
= 1 5
imp 892 77
spec 123 1 227
spec 122 5 894
= 228 5
imp 896 77
all 897
imp 898 77
imp 899 77
= 8 149
imp 901 77
all 902
imp 903 77
imp 900 904
spec 114 5 227
spec 905 1 906
mp 108 907 227
mp 112 895 908
= 17 1
imp 910 899
spec 88 5 227
spec 911 1 912
refl 1
law 914
subst 892 1 5 227 915
mp 82 913 916
mp 86 227 917
intro 918
mp 893 909 919
intro 920
gen 921
gen 922
mp 131 891 923
intro 924
spec 106 1 227
mp 100 926 227
= 698 149
imp 928 77
all 929
imp 930 77
spec 929 1 227
+ 166 5
= 933 1
+ 149 5
= 1 149
+ 132 17
= 1 937
refl 935
law 939
subst 938 935 17 227 940
refl 17
law 942
subst 936 17 935 941 943
= 933 390
= 1 17
refl 5
law 947
subst 946 5 101 227 948
+ 1 149
+ 39 950
+ 149 101
+ 132 6
= 1 953
= 953 1
+ 39 1
+ 149 956
+ 39 5
+ 132 958
= 959 1
+ 39 228
+ 132 5
+ 39 962
= 963 956
+ 1 132
= 390 965
spec 15 149 227
spec 966 1 967
refl 961
law 969
subst 964 228 950 968 970
+ 132 956
+ 39 390
= 972 973
+ 139 8
+ 139 1
+ 5 976
= 975 977
all 978
spec 34 149 227
spec 979 39 980
spec 974 1 981
subst 960 961 951 971 982
= 953 390
= 6 1
+ 1 39
spec 15 1 227
spec 14 39 987
+ 5 39
= 1 989
= 989 1
s 203
s 200
= 993 101
refl 992
law 995
subst 994 203 1 873 996
addS 1 0
law 998
subst 991 992 101 997 999
refl 986
law 1001
subst 990 986 101 1000 1002
subst 985 986 956 988 1003
refl 952
law 1005
subst 984 101 956 1004 1006
subst 955 957 951 983 1007
subst 954 952 951 1008 1006
+ 39 149
+ 1010 1
+ 39 132
+ 1012 5
= 1013 1
+ 1012 1
= 1015 973
+ 958 1
+ 39 8
= 1017 1018
all 1019
spec 23 39 227
spec 1020 149 1021
spec 1016 1 1022
subst 1014 961 951 971 1023
= 933 13
= 166 1
+ 149 39
spec 966 39 967
+ 132 39
= 1 1029
= 1029 1
+ 149 0
s 1032
+ 132 0
s 1034
= 1035 101
add0 149
law 1037
refl 1033
law 1039
subst 1036 1032 149 1038 1040
addS 149 0
law 1042
subst 1031 1033 150 1041 1043
refl 1027
law 1045
subst 1030 1027 150 1044 1046
subst 1026 1027 1010 1028 1047
refl 276
law 1049
subst 1025 150 1010 1048 1050
subst 934 1011 951 1024 1051
subst 934 951 952 1009 1052
subst 945 101 5 949 1053
subst 934 935 17 944 1054
mp 694 932 1055
intro 1056
mp 931 227 1057
intro 1058
gen 1059
mp 104 927 1060
intro 1061
dne 1062
mp 697 227 1063
intro 1064
= 149 228
subst 892 1 0 227 915
= 1 1032
+ 17 0
add0 17
law 1070
refl 1069
law 1072
subst 1068 1069 17 1071 1073
subst 1066 0 1 1067 1074
subst 728 25 5 227 1075
mp 225 227 1076
intro 1077
dne 1078
mp 697 227 1079
intro 1080
mp 100 1065 1081
intro 1082
dne 1083
mp 697 227 1084
intro 1085
gen 1086
mp 85 227 1087
intro 1088
dne 1089
intro 1090
intro 1091
gen 1092
gen 1093
mp 124 925 1094
intro 1095
imp 120 77
= 8 90
imp 1098 77
all 1099
imp 1100 77
imp 1097 1101
all 1102
imp 114 1103
all 1104
imp 80 77
= 8 0
imp 1107 77
all 1108
imp 1109 77
imp 1106 1110
all 1111
ind 114
spec 80 1 227
mp 80 227 1114
intro 1115
dne 1116
intro 1117
gen 1118
mp 1112 1113 1119
= 25 150
imp 1121 77
all 1122
imp 1123 77
= 8 166
imp 1125 77
all 1126
imp 1127 77
spec 97 1 227
spec 96 17 1129
= 8 132
imp 1131 77
all 1132
imp 1133 77
imp 395 1134
spec 1135 1 227
= 698 6
imp 1137 77
all 1138
imp 1139 77
imp 394 1140
spec 97 17 227
spec 1141 1 1142
mp 899 1143 227
subst 702 101 5 949 1144
mp 697 227 1145
intro 1146
mp 900 1136 1147
mp 904 1130 1148
subst 1128 101 5 949 1149
mp 1124 227 1150
intro 1151
gen 1152
mp 104 927 1153
intro 1154
dne 1155
mp 1101 227 1156
intro 1157
= 8 150
imp 1159 77
all 1160
imp 1161 77
spec 80 6 227
subst 1162 0 1 1067 1163
mp 1101 227 1164
intro 1165
mp 100 1158 1166
intro 1167
dne 1168
intro 1169
gen 1170
intro 1171
gen 1172
mp 1105 1120 1173
mp 115 1096 1174
intro 1175
= 101 0
imp 1177 77
= 6 101
imp 1179 77
all 1180
imp 1181 77
imp 1178 1182
imp 106 1183
all 1184
= 0 0
imp 1186 77
= 0 101
imp 1188 77
all 1189
imp 1190 77
imp 1187 1191
ind 106
refl 0
law 1194
mp 1186 227 1195
intro 1196
dne 1197
intro 1198
mp 1192 1193 1199
= 101 101
spec 1180 1 227
refl 101
law 1203
mp 1201 1202 1204
intro 1205
intro 1206
intro 1207
gen 1208
mp 1185 1200 1209
mp 107 1176 1210
intro 1211
= 276 90
imp 1213 77
all 1214
imp 1215 77
spec 1214 1 227
+ 150 5
= 1218 101
= 1 935
refl 25
law 1221
subst 1220 25 5 227 1222
subst 946 5 25 1223 948
= 1218 1
+ 1 17
+ 39 1226
s 25
s 935
= 1 1229
= 1229 1
+ 1226 39
+ 5 149
+ 1233 39
= 1234 1
+ 39 17
+ 1 1236
+ 5 956
= 1238 1018
spec 34 1 227
spec 33 39 1240
spec 1239 17 1241
+ 17 39
+ 1 1243
+ 5 1027
= 1245 8
= 228 950
spec 15 17 227
spec 1247 39 1248
refl 1244
law 1250
subst 1246 1243 1236 1249 1251
+ 1233 1
+ 5 228
= 1253 1254
spec 23 1 227
spec 22 17 1256
spec 1255 39 1257
subst 1235 1244 1237 1252 1258
subst 1235 1237 1227 1242 1259
s 1226
= 1 1234
+ 1226 0
s 1263
+ 1233 0
s 1265
= 1266 101
add0 1226
law 1268
refl 1264
law 1270
subst 1267 1263 1226 1269 1271
addS 1226 0
law 1273
subst 1235 1264 1261 1272 1274
refl 1232
law 1276
subst 1262 1232 1261 1275 1277
= 1229 101
spec 1247 1 1248
refl 1228
law 1281
subst 1279 25 1226 1280 1282
subst 1231 1261 1232 1278 1283
subst 1231 1232 1227 1260 1284
subst 1230 1228 1227 1285 1282
+ 1236 1
+ 1010 5
= 1288 1
+ 39 25
+ 39 935
= 1291 956
refl 1290
law 1293
subst 1292 25 1226 1280 1294
= 1011 961
spec 1020 17 1021
spec 1296 1 1297
subst 1289 1290 1227 1295 1298
= 1218 13
= 150 1
= 1 1027
= 1027 1
s 1069
= 1033 101
refl 1304
law 1306
subst 1305 1069 17 1071 1307
addS 17 0
law 1309
subst 1303 1304 90 1308 1310
refl 1243
law 1312
subst 1302 1243 90 1311 1313
subst 1301 1243 1236 1249 1314
refl 91
law 1316
subst 1300 90 1236 1315 1317
subst 1225 1287 1227 1299 1318
subst 1225 1227 1228 1286 1319
subst 1219 25 5 1224 1320
mp 92 1217 1321
intro 1322
mp 1216 227 1323
intro 1324
gen 1325
mp 85 227 1326
intro 1327
dne 1328
intro 1329
gen 1330
gen 1331
mp 98 1212 1332
intro 1333
spec 84 0 227
= 1069 1
add0 5
law 1337
subst 1336 5 1 227 1338
mp 201 1335 1339
intro 1340
intro 1341
gen 1342
gen 1343
mp 89 1334 1344
intro 1345
spec 78 1 227
spec 3 1 227
mp 3 1347 1348
intro 1349
gen 1350
mp 81 1346 1351
intro 1352
* 57 101
* 5 101
* 17 1355
= 1354 1356
imp 72 1357
all 1358
* 47 0
* 1 0
* 5 1361
= 1360 1362
ind 72
* 57 0
= 1365 1
= 0 1
* 5 0
* 17 0
= 1369 58
= 1 1368
mul0 1
law 1372
refl 1361
law 1374
subst 1371 1361 0 1373 1375
refl 1368
law 1377
subst 1370 0 1361 1376 1378
= 1 1369
mul0 5
law 1381
subst 1380 1368 0 1382 1378
subst 1367 1368 1362 1379 1383
mul0 47
law 1385
subst 1366 0 1362 1384 1386
mp 1363 1364 1387
* 149 17
* 1389 6
= 1390 1
+ 70 57
* 1389 5
+ 1393 1389
= 1394 1
+ 71 57
* 149 57
+ 1397 1389
= 1398 1
+ 47 5
* 17 1400
+ 57 17
* 149 1402
* 149 1
= 1403 1404
* 17 6
= 1 1406
mulS 5 1
law 1408
refl 1355
law 1410
subst 1407 1355 1400 1409 1411
refl 1401
law 1413
subst 1405 1400 1355 1412 1414
= 1 1403
+ 57 1
* 149 1417
+ 1397 1404
= 1418 1419
* 132 8
* 132 5
* 132 1
+ 1422 1423
= 1421 1424
all 1425
spec 62 17 227
spec 1426 47 1427
spec 1420 5 1428
subst 1416 1401 1396 1429 1414
subst 1399 1401 1356 1415 1430
+ 1 1389
= 1394 1432
refl 1392
law 1434
subst 1433 70 71 227 1435
subst 1395 1396 1356 1431 1436
mulS 57 1
law 1438
subst 1391 1392 1356 1437 1439
intro 1440
gen 1441
mp 1359 1388 1442
gen 1443
gen 1444
mp 75 1353 1445
intro 1446
+ 149 17
* 1448 5
= 1449 1
* 1 18
* 5 1448
= 1452 1
* 1 17
+ 1454 52
* 5 149
* 5 17
+ 1456 1457
= 1458 1
+ 58 52
* 149 5
+ 1461 1457
+ 1461 1
= 1462 1463
spec 54 1 227
spec 53 5 1465
refl 1460
law 1467
subst 1464 52 47 1466 1468
+ 1 1457
= 1458 1470
spec 53 17 1465
refl 1455
law 1473
subst 1471 1454 58 1472 1474
subst 1459 1460 65 1469 1475
* 5 228
+ 1456 47
= 1477 1478
spec 62 1 227
spec 61 17 1480
spec 1479 5 1481
subst 1453 1455 65 1476 1482
* 1448 1
* 1 1448
= 1484 1485
spec 54 18 227
spec 1486 1 1487
subst 1450 1451 65 1483 1488
gen 1489
gen 1490
gen 1491
mp 69 1447 1492
intro 1493
+ 5 101
* 17 1495
* 17 101
+ 57 1497
= 1496 1498
imp 60 1499
all 1500
* 5 203
+ 47 1368
= 1502 1503
ind 60
* 17 200
= 1506 1
= 57 1
+ 47 0
+ 57 0
= 1510 1417
refl 1509
law 1512
subst 1511 0 1368 1383 1513
= 1 1510
add0 47
law 1516
subst 1515 1509 47 1517 1513
subst 1508 1509 1503 1514 1518
= 1506 58
refl 1502
law 1521
subst 1520 203 1 873 1522
subst 1507 47 1503 1519 1523
mp 1504 1505 1524
+ 17 6
* 149 1526
= 1527 1
* 17 9
s 18
* 149 1530
= 1531 1
+ 56 17
* 149 18
+ 1534 149
= 1535 1
+ 59 17
+ 1389 1461
+ 1538 149
= 1539 1
+ 58 17
+ 57 1541
+ 1461 149
+ 1389 1543
+ 1389 1
= 1544 1545
* 149 6
= 1 1547
mulS 17 1
law 1549
refl 1497
law 1551
subst 1548 1497 1541 1550 1552
refl 1542
law 1554
subst 1546 1541 1497 1553 1555
+ 1538 1
+ 1389 1463
= 1557 1558
* 132 149
+ 1560 5
+ 1561 1
+ 1560 8
= 1562 1563
all 1564
spec 23 57 227
spec 1565 58 1566
spec 1559 17 1567
subst 1540 1542 1498 1556 1568
= 1535 950
refl 1533
law 1571
subst 1570 56 59 227 1572
subst 1536 1537 1498 1569 1573
mulS 17 8
law 1575
subst 1532 1533 1498 1574 1576
= 1527 1404
addS 5 1
law 1579
refl 1496
law 1581
subst 1578 1495 9 1580 1582
subst 1528 1529 1498 1577 1583
intro 1584
gen 1585
mp 1501 1525 1586
gen 1587
gen 1588
mp 63 1494 1589
intro 1590
* 101 5
= 1355 1592
imp 53 1593
all 1594
= 1361 36
ind 53
= 1368 1
* 0 5
= 1 1599
spec 37 1 227
refl 36
law 1602
subst 1600 36 0 1601 1603
subst 1598 0 36 1604 1373
mp 1596 1597 1605
= 1406 1
= 1402 1
+ 52 5
* 6 17
= 1 1610
spec 50 1 227
spec 49 5 1612
refl 1592
law 1614
subst 1611 1592 1609 1613 1615
= 1402 1226
refl 1400
law 1618
subst 1617 47 52 227 1619
subst 1608 1609 1592 1616 1620
subst 1607 1400 1592 1621 1409
intro 1622
gen 1623
mp 1595 1606 1624
gen 1625
mp 55 1591 1626
intro 1627
* 6 101
+ 1355 101
= 1629 1630
imp 49 1631
all 1632
* 101 0
+ 1361 0
= 1634 1635
ind 49
* 6 0
= 1638 1
+ 1368 0
= 1 1640
add0 1361
law 1642
refl 1635
law 1644
subst 1641 1635 1361 1643 1645
subst 1367 1361 1635 1646 1376
mul0 101
law 1648
subst 1639 0 1635 1647 1649
mp 1636 1637 1650
* 90 6
= 1652 1
+ 46 6
* 90 5
+ 1655 90
= 1656 1
+ 48 6
+ 57 5
+ 1659 90
= 1660 1
+ 48 5
s 1662
+ 1659 17
s 1664
= 1665 1
+ 1400 1
s 1667
+ 1402 5
s 1669
= 1670 1
+ 1400 101
+ 1402 6
+ 1 6
= 1673 1674
refl 1672
law 1676
subst 1675 1400 1355 1412 1677
= 1 1673
addS 1400 1
law 1680
subst 1679 1672 1668 1681 1677
subst 1671 1672 1630 1678 1682
= 1665 101
+ 1659 1
+ 1417 5
= 1685 1686
+ 1389 5
+ 1688 1
+ 1545 5
= 1689 1690
all 1691
spec 29 47 227
spec 1692 1 1693
spec 1687 5 1694
refl 1663
law 1696
subst 1684 1662 1667 1695 1697
subst 1666 1668 1630 1683 1698
addS 48 5
law 1700
subst 1661 1663 1630 1699 1701
+ 1 90
= 1656 1703
refl 1654
law 1705
subst 1704 46 48 227 1706
subst 1657 1658 1630 1702 1707
mulS 6 1
law 1709
subst 1653 1654 1630 1708 1710
intro 1711
gen 1712
mp 1633 1651 1713
gen 1714
mp 51 1628 1715
intro 1716
* 39 101
= 1718 101
imp 44 1719
all 1720
* 39 0
= 1722 0
ind 44
mul0 39
law 1725
mp 1723 1724 1726
* 39 6
= 1728 1
+ 43 39
* 39 5
+ 1731 39
= 1732 1
+ 43 0
s 1734
+ 1731 0
s 1736
= 1737 1
s 43
s 1731
= 1740 101
refl 1739
law 1742
subst 1741 43 1 227 1743
= 1737 101
add0 43
law 1746
refl 1735
law 1748
subst 1745 1734 43 1747 1749
subst 1738 1739 101 1744 1750
addS 43 0
law 1752
subst 1733 1735 101 1751 1753
mulS 39 1
law 1755
subst 1729 1730 101 1754 1756
intro 1757
gen 1758
mp 1721 1727 1759
mp 45 1717 1760
intro 1761
* 5 39
= 1763 1
+ 1361 1
+ 1368 5
= 1766 1
= 1766 13
refl 1765
law 1769
subst 1768 1361 0 1373 1770
subst 1767 2 1 1348 1771
mulS 1 0
law 1773
subst 1764 1765 1 1772 1774
gen 1775
mp 42 1762 1776
intro 1777
* 0 101
= 1779 0
imp 37 1780
all 1781
* 0 0
= 1783 0
ind 37
mul0 0
law 1786
mp 1784 1785 1787
* 0 6
= 1789 1
+ 36 0
+ 1599 0
= 1792 1
add0 36
law 1794
subst 1793 36 0 227 1795
mulS 0 1
law 1797
subst 1790 1791 0 1796 1798
intro 1799
gen 1800
mp 1782 1788 1801
mp 38 1778 1802
intro 1803
+ 149 18
= 1805 1
+ 1448 5
= 1807 1
+ 5 17
+ 1809 1
+ 17 149
+ 1811 1
+ 17 228
= 1812 1813
+ 935 1
+ 149 8
= 1815 1816
all 1817
spec 23 5 227
spec 1818 17 1819
spec 1814 1 1820
= 1807 13
spec 1247 5 1248
refl 19
law 1824
subst 1822 18 1809 1823 1825
subst 1808 1810 31 1821 1826
= 1 1807
+ 1448 1
+ 149 25
= 1829 1830
+ 962 1
+ 132 8
= 1832 1833
all 1834
spec 23 17 227
spec 1835 5 1836
spec 1831 1 1837
subst 1828 19 20 1838 1825
subst 1806 19 31 1827 1839
gen 1840
gen 1841
gen 1842
mp 35 1804 1843
intro 1844
+ 17 13
+ 935 17
= 1 1847
spec 1835 1 1836
spec 1817 5 1849
refl 26
law 1851
subst 1848 26 1846 1850 1852
= 1805 228
= 25 1226
spec 15 5 227
spec 1855 1 1856
refl 20
law 1858
subst 1854 8 13 1857 1859
subst 1806 1846 26 1853 1860
subst 1808 20 26 1861 1838
gen 1862
gen 1863
gen 1864
mp 30 1845 1865
intro 1866
+ 18 101
+ 17 1495
= 1868 1869
imp 21 1870
all 1871
+ 8 0
+ 5 203
= 1873 1874
ind 21
+ 18 0
= 1877 1
= 18 25
= 1 200
refl 203
law 1881
subst 1880 203 1 873 1882
refl 8
law 1884
subst 1879 1 203 1883 1885
add0 8
law 1887
subst 1878 8 1874 1886 1888
mp 1875 1876 1889
+ 1448 6
= 1891 1
s 19
s 1807
= 1894 1
s 20
s 1805
= 1897 1
+ 17 9
+ 149 1530
= 1900 228
= 1 1526
refl 1495
law 1903
subst 1902 1495 9 1580 1904
refl 1899
law 1906
subst 1901 9 1495 1905 1907
= 1 1900
addS 17 8
law 1910
subst 1909 1899 1896 1911 1907
subst 1898 1899 1869 1908 1912
= 1894 101
refl 1893
law 1915
subst 1914 19 20 227 1916
subst 1895 1896 1869 1913 1917
addS 18 1
law 1919
subst 1892 1893 1869 1918 1920
intro 1921
gen 1922
mp 1872 1890 1923
gen 1924
gen 1925
mp 24 1867 1926
intro 1927
+ 101 5
= 1495 1929
imp 14 1930
all 1931
= 203 2
ind 14
+ 0 5
= 1 1935
refl 2
law 1937
subst 1936 2 1 1348 1938
subst 201 1 2 1939 873
mp 1933 1934 1940
= 1526 1
= 1530 1
s 13
+ 6 17
= 1 1945
spec 11 1 227
spec 10 5 1947
refl 1929
law 1949
subst 1946 1929 1944 1948 1950
= 1530 101
refl 9
law 1953
subst 1952 8 13 227 1954
subst 1943 1944 1929 1951 1955
subst 1942 9 1929 1956 1580
intro 1957
gen 1958
mp 1932 1941 1959
gen 1960
mp 16 1928 1961
intro 1962
+ 6 101
s 1495
= 1964 1965
imp 10 1966
all 1967
+ 101 0
= 1969 992
ind 10
+ 6 0
= 1972 1
subst 1179 1 203 1883 1204
add0 101
law 1975
subst 1973 101 992 1974 1976
mp 1970 1971 1977
+ 90 6
= 1979 1
s 7
+ 90 5
s 1982
= 1983 1
s 9
s 1530
= 1986 101
refl 1985
law 1988
subst 1987 9 1495 1905 1989
= 1983 101
refl 1981
law 1992
subst 1991 7 9 227 1993
subst 1984 1985 1965 1990 1994
addS 6 1
law 1996
subst 1980 1981 1965 1995 1997
intro 1998
gen 1999
mp 1968 1978 2000
gen 2001
mp 12 1963 2002
intro 2003
+ 0 101
= 2005 101
imp 3 2006
all 2007
+ 0 0
= 2009 0
ind 3
add0 0
law 2012
mp 2010 2011 2013
+ 0 6
= 2015 1
s 2
s 1935
= 2018 101
refl 2017
law 2020
subst 2019 2 1 227 2021
addS 0 1
law 2023
subst 2016 2017 101 2022 2024
intro 2025
gen 2026
mp 2008 2014 2027
mp 4 2004 2028"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((n5 + 0) = n6) → False) → ((n6 + 0) = n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (n3 = n4)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) ∧ ((((n5 + 0) = n6) → False) → ((n6 + 0) = n5)))))) → False))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (n3 = n4)))))))))))) :=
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
