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
v n11
* 67 68
s 69
= 51 70
imp 71 9
all 72
imp 73 9
v n12
* 3 70
+ 76 13
= 75 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 74 82
imp 83 9
v n10
s 85
* 86 68
s 87
= 44 88
imp 89 9
all 90
imp 91 9
* 3 88
+ 93 5
= 75 94
imp 95 9
all 96
imp 97 9
imp 98 9
imp 92 99
imp 100 9
+ 5 13
= 102 3
imp 103 9
+ 3 13
= 105 5
imp 104 106
imp 107 9
imp 101 108
imp 109 9
imp 110 9
imp 84 111
imp 112 9
imp 113 9
all 114
imp 115 9
imp 116 9
all 117
imp 118 9
* 13 5
s 120
+ 121 3
s 24
* 123 26
s 124
= 122 125
imp 126 9
all 127
imp 128 9
* 3 125
+ 130 120
= 45 131
imp 132 9
all 133
imp 134 9
imp 135 9
imp 129 136
imp 137 9
imp 138 9
imp 119 139
imp 140 9
imp 141 9
imp 66 142
imp 143 9
imp 144 9
all 145
imp 146 9
imp 147 9
all 148
imp 149 9
imp 49 150
all 151
imp 152 9
imp 42 153
imp 154 9
imp 155 9
imp 22 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 161 9
all 162
imp 163 9
= 3 0
imp 165 9
= 44 23
imp 167 9
all 168
imp 169 9
v n7
* 24 171
s 172
= 51 173
imp 174 9
all 175
imp 176 9
v n8
* 3 173
+ 179 13
= 178 180
imp 181 9
all 182
imp 183 9
imp 184 9
imp 177 185
imp 186 9
v n6
s 188
* 189 171
s 190
= 44 191
imp 192 9
all 193
imp 194 9
* 3 191
+ 196 5
= 178 197
imp 198 9
all 199
imp 200 9
imp 201 9
imp 195 202
imp 203 9
+ 5 0
= 205 3
imp 206 9
+ 3 0
= 208 5
imp 207 209
imp 210 9
imp 204 211
imp 212 9
imp 213 9
imp 187 214
imp 215 9
imp 216 9
all 217
imp 218 9
imp 219 9
all 220
imp 221 9
imp 222 9
imp 170 223
all 224
imp 166 225
imp 225 166
imp 227 9
imp 226 228
imp 229 9
imp 164 230
all 231
all 232
all 233
all 234
all 235"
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
v n10
* 217 366
s 367
= 160 368
imp 369 80
all 370
imp 371 80
v n11
* 1 368
+ 374 17
= 373 375
imp 376 80
all 377
imp 378 80
imp 379 80
imp 372 380
imp 381 80
v n9
s 383
* 384 366
s 385
= 7 386
imp 387 80
all 388
imp 389 80
* 1 386
+ 391 5
= 373 392
imp 393 80
all 394
imp 395 80
imp 396 80
imp 390 397
imp 398 80
+ 5 17
= 400 1
imp 401 80
= 42 5
imp 402 403
imp 404 80
imp 399 405
imp 406 80
imp 407 80
imp 382 408
imp 409 80
imp 410 80
all 411
imp 412 80
imp 413 80
all 414
imp 415 80
s 66
+ 417 1
s 237
* 419 118
s 420
= 418 421
imp 422 80
all 423
imp 424 80
* 1 421
+ 426 66
= 216 427
imp 428 80
all 429
imp 430 80
imp 431 80
imp 425 432
imp 433 80
imp 434 80
imp 416 435
imp 436 80
imp 437 80
imp 312 438
imp 439 80
imp 440 80
all 441
imp 442 80
imp 443 80
all 444
imp 445 80
imp 365 446
all 447
imp 448 80
imp 361 449
imp 450 80
imp 451 80
imp 348 452
imp 453 80
imp 454 80
all 455
imp 456 80
imp 457 80
all 458
imp 459 80
= 1 51
imp 460 461
all 462
all 463
all 464
all 465
s 214
* 467 5
s 468
= 349 469
imp 470 80
all 471
imp 472 80
* 1 469
+ 474 103
= 17 475
imp 476 80
all 477
imp 478 80
imp 479 80
imp 473 480
imp 481 80
= 7 217
imp 483 80
all 484
imp 485 80
* 217 373
s 487
= 160 488
imp 489 80
all 490
imp 491 80
v n12
* 1 488
+ 494 17
= 493 495
imp 496 80
all 497
imp 498 80
imp 499 80
imp 492 500
imp 501 80
s 366
* 503 373
s 504
= 7 505
imp 506 80
all 507
imp 508 80
* 1 505
+ 510 5
= 493 511
imp 512 80
all 513
imp 514 80
imp 515 80
imp 509 516
imp 517 80
imp 518 405
imp 519 80
imp 520 80
imp 502 521
imp 522 80
imp 523 80
all 524
imp 525 80
imp 526 80
all 527
imp 528 80
imp 529 435
imp 530 80
imp 531 80
imp 312 532
imp 533 80
imp 534 80
all 535
imp 536 80
imp 537 80
all 538
imp 539 80
imp 486 540
all 541
imp 542 80
imp 482 543
imp 544 80
imp 545 80
imp 348 546
imp 547 80
imp 548 80
all 549
imp 550 80
imp 551 80
all 552
imp 553 80
v n6
s 555
* 556 5
s 557
= 215 558
imp 559 80
all 560
imp 561 80
* 1 558
+ 563 118
= 17 564
imp 565 80
all 566
imp 567 80
imp 568 80
imp 562 569
imp 570 80
v n7
= 7 572
imp 573 80
all 574
imp 575 80
v n13
* 217 577
s 578
= 160 579
imp 580 80
all 581
imp 582 80
v n14
* 1 579
+ 585 17
= 584 586
imp 587 80
all 588
imp 589 80
imp 590 80
imp 583 591
imp 592 80
s 493
* 594 577
s 595
= 7 596
imp 597 80
all 598
imp 599 80
* 1 596
+ 601 5
= 584 602
imp 603 80
all 604
imp 605 80
imp 606 80
imp 600 607
imp 608 80
imp 609 405
imp 610 80
imp 611 80
imp 593 612
imp 613 80
imp 614 80
all 615
imp 616 80
imp 617 80
all 618
imp 619 80
imp 620 435
imp 621 80
imp 622 80
imp 312 623
imp 624 80
imp 625 80
all 626
imp 627 80
imp 628 80
all 629
imp 630 80
imp 576 631
all 632
imp 633 80
imp 571 634
imp 635 80
imp 636 80
imp 348 637
imp 638 80
imp 639 80
all 640
imp 641 80
imp 642 80
all 643
imp 644 80
v n8
* 556 646
s 647
= 160 648
imp 649 80
all 650
imp 651 80
* 1 648
+ 653 17
= 383 654
imp 655 80
all 656
imp 657 80
imp 658 80
imp 652 659
imp 660 80
s 572
* 662 646
s 663
= 7 664
imp 665 80
all 666
imp 667 80
* 1 664
+ 669 5
= 383 670
imp 671 80
all 672
imp 673 80
imp 674 80
imp 668 675
imp 676 80
imp 677 405
imp 678 80
imp 679 80
imp 661 680
imp 681 80
imp 682 80
all 683
imp 684 80
imp 685 80
all 686
imp 687 80
= 17 56
imp 689 80
imp 688 690
imp 691 80
imp 692 80
imp 645 693
imp 694 80
imp 695 80
all 696
imp 697 80
imp 698 80
all 699
imp 700 80
imp 554 701
all 702
all 703
all 704
all 705
all 706
= 56 0
imp 708 80
= 5 0
imp 710 80
imp 709 711
all 712
all 713
imp 164 99
all 715
all 716
imp 709 183
all 718
all 719
= 126 17
imp 721 80
= 18 103
imp 722 723
= 25 103
imp 106 725
imp 726 95
imp 724 727
all 728
all 729
all 730
all 731
* 217 572
s 733
= 160 734
imp 735 80
all 736
imp 737 80
* 1 734
+ 739 17
= 646 740
imp 741 80
all 742
imp 743 80
imp 744 80
imp 738 745
imp 746 80
* 556 572
s 748
= 7 749
imp 750 80
all 751
imp 752 80
* 1 749
+ 754 5
= 646 755
imp 756 80
all 757
imp 758 80
imp 759 80
imp 753 760
imp 761 80
+ 5 103
= 763 1
imp 764 80
+ 1 103
= 766 5
imp 765 767
imp 768 80
imp 762 769
imp 770 80
imp 771 80
imp 747 772
imp 773 80
imp 774 80
all 775
imp 776 80
imp 777 80
all 778
imp 779 80
imp 762 405
imp 781 80
imp 782 80
imp 747 783
imp 784 80
imp 785 80
all 786
imp 787 80
imp 788 80
all 789
imp 790 80
imp 791 95
imp 780 792
all 793
all 794
all 795
all 796
all 797
all 798
+ 51 1
= 800 17
imp 801 80
all 802
imp 803 80
= 800 5
imp 805 80
all 806
imp 807 80
= 800 66
imp 809 80
all 810
imp 811 80
imp 808 812
imp 804 813
all 814
all 815
imp 183 709
imp 711 817
all 818
all 819
s 222
= 349 821
imp 822 80
all 823
imp 824 80
* 1 821
+ 826 103
= 17 827
imp 828 80
all 829
imp 830 80
imp 831 80
imp 825 832
imp 833 80
= 7 216
imp 835 80
all 836
imp 837 80
imp 838 540
all 839
imp 840 80
imp 834 841
imp 842 80
imp 843 80
imp 348 844
imp 845 80
imp 846 80
all 847
imp 848 80
imp 849 80
all 850
imp 851 80
= 7 103
imp 853 80
all 854
imp 855 80
* 237 572
s 857
= 160 858
imp 859 80
all 860
imp 861 80
* 1 858
+ 863 17
= 646 864
imp 865 80
all 866
imp 867 80
imp 868 80
imp 862 869
imp 870 80
+ 5 0
= 872 1
imp 873 80
+ 1 0
= 875 5
imp 874 876
imp 877 80
imp 762 878
imp 879 80
imp 880 80
imp 871 881
imp 882 80
imp 883 80
all 884
imp 885 80
imp 886 80
all 887
imp 888 80
imp 889 80
imp 856 890
all 891
imp 183 892
imp 892 183
imp 894 80
imp 893 895
imp 896 80
imp 852 897
all 898
imp 254 890
all 900
imp 183 901
imp 901 183
imp 903 80
imp 902 904
imp 905 80
imp 554 906
all 907
imp 899 908
all 909
* 237 555
s 911
= 160 912
imp 913 80
all 914
imp 915 80
* 1 912
+ 917 17
= 572 918
imp 919 80
all 920
imp 921 80
imp 922 80
imp 916 923
imp 924 80
* 217 555
s 926
= 7 927
imp 928 80
all 929
imp 930 80
* 1 927
+ 932 5
= 572 933
imp 934 80
all 935
imp 936 80
imp 937 80
imp 931 938
imp 939 80
imp 940 878
imp 941 80
imp 942 80
imp 925 943
imp 944 80
imp 945 80
all 946
imp 947 80
imp 948 80
all 949
imp 950 80
imp 951 80
imp 365 952
all 953
imp 183 954
imp 954 183
imp 956 80
imp 955 957
imp 958 80
imp 460 959
all 960
ind 899
hyp
spec 172 1 963
= 160 0
imp 965 80
all 966
imp 967 80
imp 88 177
imp 968 969
= 349 17
imp 971 80
all 972
imp 973 80
= 349 5
imp 975 80
all 976
imp 977 80
imp 99 978
imp 974 979
all 980
spec 116 184 963
spec 981 0 982
spec 970 1 983
mp 365 984 963
spec 88 1 963
mp 88 985 986
mp 171 964 987
intro 988
dne 989
intro 990
gen 991
intro 992
mp 955 963 993
= 1 5
imp 365 540
all 996
imp 997 80
imp 361 998
imp 999 80
imp 1000 80
imp 348 1001
imp 1002 80
imp 1003 80
all 1004
imp 1005 80
imp 1006 80
all 1007
imp 1008 80
imp 1009 461
* 217 493
s 1011
= 160 1012
imp 1013 80
all 1014
imp 1015 80
* 1 1012
+ 1017 17
= 577 1018
imp 1019 80
all 1020
imp 1021 80
imp 1022 80
imp 1016 1023
imp 1024 80
* 384 493
s 1026
= 7 1027
imp 1028 80
all 1029
imp 1030 80
* 1 1027
+ 1032 5
= 577 1033
imp 1034 80
all 1035
imp 1036 80
imp 1037 80
imp 1031 1038
imp 1039 80
imp 1040 405
imp 1041 80
imp 1042 80
imp 1025 1043
imp 1044 80
imp 1045 80
all 1046
imp 1047 80
imp 1048 80
all 1049
imp 1050 80
imp 1051 435
imp 1052 80
imp 1053 80
imp 312 1054
imp 1055 80
imp 1056 80
all 1057
imp 1058 80
imp 1059 80
all 1060
imp 1061 80
imp 365 1062
all 1063
imp 1064 80
imp 361 1065
imp 1066 80
imp 1067 80
imp 348 1068
imp 1069 80
imp 1070 80
all 1071
imp 1072 80
imp 1073 80
all 1074
imp 1075 80
imp 1076 461
all 1077
= 584 375
imp 1079 80
all 1080
imp 1081 80
imp 1082 80
imp 372 1083
imp 1084 80
= 584 392
imp 1086 80
all 1087
imp 1088 80
imp 1089 80
imp 390 1090
imp 1091 80
imp 1092 405
imp 1093 80
imp 1094 80
imp 1085 1095
imp 1096 80
imp 1097 80
all 1098
imp 1099 80
imp 1100 80
all 1101
imp 1102 80
imp 1103 435
imp 1104 80
imp 1105 80
imp 312 1106
imp 1107 80
imp 1108 80
all 1109
imp 1110 80
imp 1111 80
all 1112
imp 1113 80
imp 365 1114
all 1115
imp 1116 80
imp 361 1117
imp 1118 80
imp 1119 80
imp 348 1120
imp 1121 80
imp 1122 80
all 1123
imp 1124 80
imp 1125 80
all 1126
imp 1127 80
imp 1128 461
all 1129
all 1130
spec 465 103 963
spec 1131 17 1132
spec 1078 5 1133
spec 1010 1 1134
mp 460 1135 963
refl 1
law 1137
subst 995 1 51 1136 1138
nz 0
law 1140
subst 183 51 1 1139 1141
intro 1142
mp 956 994 1143
intro 1144
intro 1145
gen 1146
mp 961 962 1147
s 217
* 1149 5
s 1150
= 349 1151
imp 1152 80
all 1153
imp 1154 80
* 1 1151
+ 1156 103
= 17 1157
imp 1158 80
all 1159
imp 1160 80
imp 1161 80
imp 1155 1162
imp 1163 80
= 7 556
imp 1165 80
all 1166
imp 1167 80
s 373
* 1169 493
s 1170
= 7 1171
imp 1172 80
all 1173
imp 1174 80
* 1 1171
+ 1176 5
= 577 1177
imp 1178 80
all 1179
imp 1180 80
imp 1181 80
imp 1175 1182
imp 1183 80
imp 1184 405
imp 1185 80
imp 1186 80
imp 1025 1187
imp 1188 80
imp 1189 80
all 1190
imp 1191 80
imp 1192 80
all 1193
imp 1194 80
imp 1195 435
imp 1196 80
imp 1197 80
imp 312 1198
imp 1199 80
imp 1200 80
all 1201
imp 1202 80
imp 1203 80
all 1204
imp 1205 80
imp 1168 1206
all 1207
imp 1208 80
imp 1164 1209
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
* 662 5
s 1221
= 215 1222
imp 1223 80
all 1224
imp 1225 80
* 1 1222
+ 1227 118
= 17 1228
imp 1229 80
all 1230
imp 1231 80
imp 1232 80
imp 1226 1233
imp 1234 80
= 7 646
imp 1236 80
all 1237
imp 1238 80
* 217 584
s 1240
= 160 1241
imp 1242 80
all 1243
imp 1244 80
v n15
* 1 1241
+ 1247 17
= 1246 1248
imp 1249 80
all 1250
imp 1251 80
imp 1252 80
imp 1245 1253
imp 1254 80
s 577
* 1256 584
s 1257
= 7 1258
imp 1259 80
all 1260
imp 1261 80
* 1 1258
+ 1263 5
= 1246 1264
imp 1265 80
all 1266
imp 1267 80
imp 1268 80
imp 1262 1269
imp 1270 80
imp 1271 405
imp 1272 80
imp 1273 80
imp 1255 1274
imp 1275 80
imp 1276 80
all 1277
imp 1278 80
imp 1279 80
all 1280
imp 1281 80
imp 1282 435
imp 1283 80
imp 1284 80
imp 312 1285
imp 1286 80
imp 1287 80
all 1288
imp 1289 80
imp 1290 80
all 1291
imp 1292 80
imp 1239 1293
all 1294
imp 1295 80
imp 1235 1296
imp 1297 80
imp 1298 80
imp 348 1299
imp 1300 80
imp 1301 80
all 1302
imp 1303 80
imp 1304 80
all 1305
imp 1306 80
* 662 383
s 1308
= 160 1309
imp 1310 80
all 1311
imp 1312 80
* 1 1309
+ 1314 17
= 366 1315
imp 1316 80
all 1317
imp 1318 80
imp 1319 80
imp 1313 1320
imp 1321 80
s 646
* 1323 383
s 1324
= 7 1325
imp 1326 80
all 1327
imp 1328 80
* 1 1325
+ 1330 5
= 366 1331
imp 1332 80
all 1333
imp 1334 80
imp 1335 80
imp 1329 1336
imp 1337 80
imp 1338 405
imp 1339 80
imp 1340 80
imp 1322 1341
imp 1342 80
imp 1343 80
all 1344
imp 1345 80
imp 1346 80
all 1347
imp 1348 80
imp 1349 690
imp 1350 80
imp 1351 80
imp 1307 1352
imp 1353 80
imp 1354 80
all 1355
imp 1356 80
imp 1357 80
all 1358
imp 1359 80
imp 1220 1360
imp 486 631
all 1362
imp 1363 80
imp 482 1364
imp 1365 80
imp 1366 80
imp 348 1367
imp 1368 80
imp 1369 80
all 1370
imp 1371 80
imp 1372 80
all 1373
imp 1374 80
* 217 1246
s 1376
= 160 1377
imp 1378 80
all 1379
imp 1380 80
v n16
* 1 1377
+ 1383 17
= 1382 1384
imp 1385 80
all 1386
imp 1387 80
imp 1388 80
imp 1381 1389
imp 1390 80
s 584
* 1392 1246
s 1393
= 7 1394
imp 1395 80
all 1396
imp 1397 80
* 1 1394
+ 1399 5
= 1382 1400
imp 1401 80
all 1402
imp 1403 80
imp 1404 80
imp 1398 1405
imp 1406 80
imp 1407 405
imp 1408 80
imp 1409 80
imp 1391 1410
imp 1411 80
imp 1412 80
all 1413
imp 1414 80
imp 1415 80
all 1416
imp 1417 80
imp 1418 435
imp 1419 80
imp 1420 80
imp 312 1421
imp 1422 80
imp 1423 80
all 1424
imp 1425 80
imp 1426 80
all 1427
imp 1428 80
imp 576 1429
all 1430
imp 1431 80
imp 571 1432
imp 1433 80
imp 1434 80
imp 348 1435
imp 1436 80
imp 1437 80
all 1438
imp 1439 80
imp 1440 80
all 1441
imp 1442 80
* 556 366
s 1444
= 160 1445
imp 1446 80
all 1447
imp 1448 80
* 1 1445
+ 1450 17
= 373 1451
imp 1452 80
all 1453
imp 1454 80
imp 1455 80
imp 1449 1456
imp 1457 80
imp 1458 408
imp 1459 80
imp 1460 80
all 1461
imp 1462 80
imp 1463 80
all 1464
imp 1465 80
imp 1466 690
imp 1467 80
imp 1468 80
imp 1443 1469
imp 1470 80
imp 1471 80
all 1472
imp 1473 80
imp 1474 80
all 1475
imp 1476 80
imp 1375 1477
all 1478
* 503 584
s 1480
= 7 1481
imp 1482 80
all 1483
imp 1484 80
* 1 1481
+ 1486 5
= 1246 1487
imp 1488 80
all 1489
imp 1490 80
imp 1491 80
imp 1485 1492
imp 1493 80
imp 1494 405
imp 1495 80
imp 1496 80
imp 1255 1497
imp 1498 80
imp 1499 80
all 1500
imp 1501 80
imp 1502 80
all 1503
imp 1504 80
imp 1505 435
imp 1506 80
imp 1507 80
imp 312 1508
imp 1509 80
imp 1510 80
all 1511
imp 1512 80
imp 1513 80
all 1514
imp 1515 80
imp 486 1516
all 1517
imp 1518 80
imp 482 1519
imp 1520 80
imp 1521 80
imp 348 1522
imp 1523 80
imp 1524 80
all 1525
imp 1526 80
imp 1527 80
all 1528
imp 1529 80
* 217 1382
s 1531
= 160 1532
imp 1533 80
all 1534
imp 1535 80
v n17
* 1 1532
+ 1538 17
= 1537 1539
imp 1540 80
all 1541
imp 1542 80
imp 1543 80
imp 1536 1544
imp 1545 80
* 594 1382
s 1547
= 7 1548
imp 1549 80
all 1550
imp 1551 80
* 1 1548
+ 1553 5
= 1537 1554
imp 1555 80
all 1556
imp 1557 80
imp 1558 80
imp 1552 1559
imp 1560 80
imp 1561 405
imp 1562 80
imp 1563 80
imp 1546 1564
imp 1565 80
imp 1566 80
all 1567
imp 1568 80
imp 1569 80
all 1570
imp 1571 80
imp 1572 435
imp 1573 80
imp 1574 80
imp 312 1575
imp 1576 80
imp 1577 80
all 1578
imp 1579 80
imp 1580 80
all 1581
imp 1582 80
imp 576 1583
all 1584
imp 1585 80
imp 571 1586
imp 1587 80
imp 1588 80
imp 348 1589
imp 1590 80
imp 1591 80
all 1592
imp 1593 80
imp 1594 80
all 1595
imp 1596 80
* 556 373
s 1598
= 160 1599
imp 1600 80
all 1601
imp 1602 80
* 1 1599
+ 1604 17
= 493 1605
imp 1606 80
all 1607
imp 1608 80
imp 1609 80
imp 1603 1610
imp 1611 80
* 662 373
s 1613
= 7 1614
imp 1615 80
all 1616
imp 1617 80
* 1 1614
+ 1619 5
= 493 1620
imp 1621 80
all 1622
imp 1623 80
imp 1624 80
imp 1618 1625
imp 1626 80
imp 1627 405
imp 1628 80
imp 1629 80
imp 1612 1630
imp 1631 80
imp 1632 80
all 1633
imp 1634 80
imp 1635 80
all 1636
imp 1637 80
imp 1638 690
imp 1639 80
imp 1640 80
imp 1597 1641
imp 1642 80
imp 1643 80
all 1644
imp 1645 80
imp 1646 80
all 1647
imp 1648 80
imp 1530 1649
all 1650
all 1651
= 1382 495
imp 1653 80
all 1654
imp 1655 80
imp 1656 80
imp 492 1657
imp 1658 80
= 1382 511
imp 1660 80
all 1661
imp 1662 80
imp 1663 80
imp 509 1664
imp 1665 80
imp 1666 405
imp 1667 80
imp 1668 80
imp 1659 1669
imp 1670 80
imp 1671 80
all 1672
imp 1673 80
imp 1674 80
all 1675
imp 1676 80
imp 1677 435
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
imp 486 1688
all 1689
imp 1690 80
imp 482 1691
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
v n18
= 1703 586
imp 1704 80
all 1705
imp 1706 80
imp 1707 80
imp 583 1708
imp 1709 80
= 1703 602
imp 1711 80
all 1712
imp 1713 80
imp 1714 80
imp 600 1715
imp 1716 80
imp 1717 405
imp 1718 80
imp 1719 80
imp 1710 1720
imp 1721 80
imp 1722 80
all 1723
imp 1724 80
imp 1725 80
all 1726
imp 1727 80
imp 1728 435
imp 1729 80
imp 1730 80
imp 312 1731
imp 1732 80
imp 1733 80
all 1734
imp 1735 80
imp 1736 80
all 1737
imp 1738 80
imp 576 1739
all 1740
imp 1741 80
imp 571 1742
imp 1743 80
imp 1744 80
imp 348 1745
imp 1746 80
imp 1747 80
all 1748
imp 1749 80
imp 1750 80
all 1751
imp 1752 80
= 577 654
imp 1754 80
all 1755
imp 1756 80
imp 1757 80
imp 652 1758
imp 1759 80
= 577 670
imp 1761 80
all 1762
imp 1763 80
imp 1764 80
imp 668 1765
imp 1766 80
imp 1767 405
imp 1768 80
imp 1769 80
imp 1760 1770
imp 1771 80
imp 1772 80
all 1773
imp 1774 80
imp 1775 80
all 1776
imp 1777 80
imp 1778 690
imp 1779 80
imp 1780 80
imp 1753 1781
imp 1782 80
imp 1783 80
all 1784
imp 1785 80
imp 1786 80
all 1787
imp 1788 80
imp 1702 1789
all 1790
all 1791
all 1792
spec 706 118 963
spec 1793 103 1794
spec 1652 17 1795
spec 1479 5 1796
spec 1361 1 1797
mp 554 1798 963
= 7 214
imp 1800 80
all 1801
imp 1802 80
* 237 646
s 1804
= 160 1805
imp 1806 80
all 1807
imp 1808 80
* 1 1805
+ 1810 17
= 383 1811
imp 1812 80
all 1813
imp 1814 80
imp 1815 80
imp 1809 1816
imp 1817 80
imp 677 878
imp 1819 80
imp 1820 80
imp 1818 1821
imp 1822 80
imp 1823 80
all 1824
imp 1825 80
imp 1826 80
all 1827
imp 1828 80
imp 1829 80
imp 1803 1830
all 1831
imp 711 1832
imp 1832 711
imp 1834 80
imp 1833 1835
imp 1836 80
= 17 0
imp 1838 80
* 237 383
s 1840
= 160 1841
imp 1842 80
all 1843
imp 1844 80
* 1 1841
+ 1846 17
= 366 1847
imp 1848 80
all 1849
imp 1850 80
imp 1851 80
imp 1845 1852
imp 1853 80
imp 1338 878
imp 1855 80
imp 1856 80
imp 1854 1857
imp 1858 80
imp 1859 80
all 1860
imp 1861 80
imp 1862 80
all 1863
imp 1864 80
imp 1865 80
imp 486 1866
all 1867
imp 1839 1868
imp 1868 1839
imp 1870 80
imp 1869 1871
imp 1872 80
= 1 118
imp 1874 80
= 7 555
imp 1876 80
all 1877
imp 1878 80
* 237 366
s 1880
= 160 1881
imp 1882 80
all 1883
imp 1884 80
* 1 1881
+ 1886 17
= 373 1887
imp 1888 80
all 1889
imp 1890 80
imp 1891 80
imp 1885 1892
imp 1893 80
imp 399 878
imp 1895 80
imp 1896 80
imp 1894 1897
imp 1898 80
imp 1899 80
all 1900
imp 1901 80
imp 1902 80
all 1903
imp 1904 80
imp 1905 80
imp 1879 1906
all 1907
imp 1839 1908
imp 1908 1839
imp 1910 80
imp 1909 1911
+ 217 1
= 1913 1222
imp 1914 80
all 1915
imp 1916 80
+ 1227 216
= 17 1918
imp 1919 80
all 1920
imp 1921 80
imp 1922 80
imp 1917 1923
imp 1924 80
imp 1925 1296
imp 1926 80
imp 1927 80
imp 348 1928
imp 1929 80
imp 1930 80
all 1931
imp 1932 80
imp 1933 80
all 1934
imp 1935 80
* 1323 5
s 1937
= 349 1938
imp 1939 80
all 1940
imp 1941 80
* 1 1938
+ 1943 103
= 17 1944
imp 1945 80
all 1946
imp 1947 80
imp 1948 80
imp 1942 1949
imp 1950 80
= 7 383
imp 1952 80
all 1953
imp 1954 80
imp 1955 1429
all 1956
imp 1957 80
imp 1951 1958
imp 1959 80
imp 1960 80
imp 348 1961
imp 1962 80
imp 1963 80
all 1964
imp 1965 80
imp 1966 80
all 1967
imp 1968 80
* 237 373
s 1970
= 160 1971
imp 1972 80
all 1973
imp 1974 80
* 1 1971
+ 1976 17
= 493 1977
imp 1978 80
all 1979
imp 1980 80
imp 1981 80
imp 1975 1982
imp 1983 80
imp 518 878
imp 1985 80
imp 1986 80
imp 1984 1987
imp 1988 80
imp 1989 80
all 1990
imp 1991 80
imp 1992 80
all 1993
imp 1994 80
imp 1995 80
imp 576 1996
all 1997
imp 183 1998
imp 1998 183
imp 2000 80
imp 1999 2001
imp 2002 80
imp 1969 2003
spec 2004 17 963
mp 1936 2005 963
mp 1909 963 963
intro 2007
intro 2008
mp 1912 2006 2009
intro 2010
dne 2011
= 66 0
imp 2013 80
* 103 1
= 2015 0
imp 2016 80
= 103 0
imp 2018 80
imp 2017 2019
spec 713 17 963
spec 2020 5 2021
subst 183 103 66 963 963
mp 2014 2022 2023
mp 1839 2012 2024
spec 1907 1 2025
= 8 216
imp 2027 80
all 2028
imp 2029 80
spec 201 1 963
spec 200 118 2031
spec 716 1 963
spec 715 118 2033
mp 486 2034 963
mp 2030 2032 2035
mp 1875 2036 963
mp 838 2026 2037
mp 1866 963 2038
intro 2039
imp 2017 183
spec 719 17 963
spec 2041 5 2042
mp 2014 2043 2023
imp 1322 1857
imp 2045 80
imp 2046 80
all 2047
imp 2048 80
imp 2049 80
all 2050
imp 2051 80
imp 1338 769
imp 2053 80
imp 2054 80
imp 1322 2055
imp 2056 80
imp 2057 80
all 2058
imp 2059 80
imp 2060 80
all 2061
imp 2062 80
* 1323 366
s 2064
= 160 2065
imp 2066 80
all 2067
imp 2068 80
* 1 2065
+ 2070 17
= 373 2071
imp 2072 80
all 2073
imp 2074 80
imp 2075 80
imp 2069 2076
imp 2077 80
+ 5 118
= 2079 1
imp 2080 80
+ 1 118
= 2082 5
imp 2081 2083
imp 2084 80
imp 399 2085
imp 2086 80
imp 2087 80
imp 2078 2088
imp 2089 80
imp 2090 80
all 2091
imp 2092 80
imp 2093 80
all 2094
imp 2095 80
imp 2078 408
imp 2097 80
imp 2098 80
all 2099
imp 2100 80
imp 2101 80
all 2102
imp 2103 80
= 17 1
imp 2104 2105
imp 2096 2106
* 384 373
s 2108
= 160 2109
imp 2110 80
all 2111
imp 2112 80
* 1 2109
+ 2114 17
= 493 2115
imp 2116 80
all 2117
imp 2118 80
imp 2119 80
imp 2113 2120
imp 2121 80
imp 518 769
imp 2123 80
imp 2124 80
imp 2122 2125
imp 2126 80
imp 2127 80
all 2128
imp 2129 80
imp 2130 80
all 2131
imp 2132 80
imp 2122 521
imp 2134 80
imp 2135 80
all 2136
imp 2137 80
imp 2138 80
all 2139
imp 2140 80
imp 2141 95
imp 2133 2142
all 2143
imp 1184 769
imp 2145 80
imp 2146 80
imp 1025 2147
imp 2148 80
imp 2149 80
all 2150
imp 2151 80
imp 2152 80
all 2153
imp 2154 80
imp 1195 95
imp 2155 2156
all 2157
all 2158
* 556 577
s 2160
= 7 2161
imp 2162 80
all 2163
imp 2164 80
* 1 2161
+ 2166 5
= 584 2167
imp 2168 80
all 2169
imp 2170 80
imp 2171 80
imp 2165 2172
imp 2173 80
imp 2174 769
imp 2175 80
imp 2176 80
imp 593 2177
imp 2178 80
imp 2179 80
all 2180
imp 2181 80
imp 2182 80
all 2183
imp 2184 80
imp 2174 405
imp 2186 80
imp 2187 80
imp 593 2188
imp 2189 80
imp 2190 80
all 2191
imp 2192 80
imp 2193 80
all 2194
imp 2195 80
imp 2196 95
imp 2185 2197
all 2198
all 2199
all 2200
= 1246 740
imp 2202 80
all 2203
imp 2204 80
imp 2205 80
imp 738 2206
imp 2207 80
= 1246 755
imp 2209 80
all 2210
imp 2211 80
imp 2212 80
imp 753 2213
imp 2214 80
imp 2215 769
imp 2216 80
imp 2217 80
imp 2208 2218
imp 2219 80
imp 2220 80
all 2221
imp 2222 80
imp 2223 80
all 2224
imp 2225 80
imp 2215 405
imp 2227 80
imp 2228 80
imp 2208 2229
imp 2230 80
imp 2231 80
all 2232
imp 2233 80
imp 2234 80
all 2235
imp 2236 80
imp 2237 95
imp 2226 2238
all 2239
all 2240
all 2241
all 2242
spec 798 572 963
spec 2243 555 2244
spec 2201 216 2245
spec 2159 118 2246
spec 2144 5 2247
spec 2107 0 2248
mp 2063 2249 963
mp 2052 2250 963
intro 2251
subst 1905 1 118 963 963
mp 2052 2252 2253
mp 710 2044 2254
intro 2255
mp 1866 963 2256
intro 2257
mp 1875 2040 2258
intro 2259
dne 2260
intro 2261
gen 2262
intro 2263
mp 1869 963 2264
= 1 103
refl 17
law 2267
subst 2266 17 56 963 2268
= 67 0
imp 2270 80
imp 183 2271
imp 1839 2272
spec 819 5 963
spec 2273 1 2274
imp 838 1866
all 2276
imp 711 2277
imp 2277 711
imp 2279 80
imp 2278 2280
= 349 1222
imp 2282 80
all 2283
imp 2284 80
+ 1227 103
= 17 2286
imp 2287 80
all 2288
imp 2289 80
imp 2290 80
imp 2285 2291
imp 2292 80
imp 2293 1296
imp 2294 80
imp 2295 80
imp 348 2296
imp 2297 80
imp 2298 80
all 2299
imp 2300 80
imp 2301 80
all 2302
imp 2303 80
imp 183 1908
imp 1908 183
imp 2306 80
imp 2305 2307
imp 2308 80
imp 2304 2309
spec 2310 5 963
mp 645 2311 963
mp 2279 963 963
intro 2313
intro 2314
mp 2281 2312 2315
intro 2316
dne 2317
imp 1168 1906
spec 2319 1 963
+ 216 1
= 2321 217
imp 2322 80
all 2323
imp 2324 80
= 160 555
imp 2326 80
all 2327
imp 2328 80
+ 555 1
= 2330 5
imp 2331 80
all 2332
imp 2333 80
imp 2334 177
imp 2329 2335
spec 981 118 982
spec 2336 214 2337
mp 838 2338 963
spec 93 118 963
mp 2325 2339 2340
mp 486 2320 2341
intro 2342
gen 2343
mp 2277 2318 2344
mp 711 2275 2345
imp 661 1821
imp 2347 80
imp 2348 80
all 2349
imp 2350 80
imp 2351 80
all 2352
imp 2353 80
= 215 214
imp 2355 80
all 2356
imp 2357 80
spec 1867 103 963
spec 83 237 963
mp 2358 2359 2360
subst 1349 1 0 963 963
mp 2354 2361 2362
intro 2363
mp 183 2346 2364
subst 183 56 17 2269 2365
intro 2366
mp 1870 2265 2367
intro 2368
intro 2369
mp 689 963 963
intro 2371
intro 2372
mp 691 963 2373
intro 2374
dne 2375
mp 689 2370 2376
intro 2377
mp 688 963 963
intro 2379
intro 2380
mp 691 963 2381
intro 2382
dne 2383
mp 688 2378 2384
intro 2385
mp 692 963 963
intro 2387
intro 2388
mp 694 963 2389
intro 2390
dne 2391
mp 692 2386 2392
intro 2393
mp 645 963 963
intro 2395
intro 2396
mp 694 963 2397
intro 2398
dne 2399
mp 645 2394 2400
intro 2401
mp 695 2402 963
mp 1873 963 2403
intro 2404
gen 2405
mp 697 963 2406
intro 2407
dne 2408
mp 1837 963 2409
intro 2410
gen 2411
mp 700 1799 2412
intro 2413
dne 2414
intro 2415
gen 2416
intro 2417
gen 2418
mp 910 1148 2419
gen 2420
gen 2421
gen 2422
intro 2423
= 0 56
= 0 1
imp 2426 80
imp 808 2427
spec 180 0 963
spec 2428 56 2429
= 800 103
imp 2431 80
all 2432
imp 2433 80
= 800 139
imp 2435 80
all 2436
imp 2437 80
imp 808 2438
imp 2434 2439
spec 815 5 963
spec 2440 1 2441
= 0 5
imp 2443 80
= 2 17
imp 2445 80
all 2446
imp 2447 80
imp 2427 808
imp 88 2449
spec 201 0 963
spec 2450 5 2451
spec 88 5 963
mp 2448 2452 2453
refl 0
law 2455
subst 182 0 5 963 2456
mp 710 963 2457
intro 2458
mp 2444 2454 2459
mp 804 2442 2460
spec 2450 1 2451
mp 88 2462 986
subst 182 0 1 963 2456
mp 182 963 2464
intro 2465
mp 2427 2463 2466
mp 808 2461 2467
mp 812 2430 2468
= 1 66
refl 56
law 2471
subst 2470 56 0 963 2472
mp 2425 2469 2473
intro 2474
intro 2475
intro 2476
gen 2477
gen 2478
mp 820 2424 2479
intro 2480
* 51 51
+ 2482 1
= 2483 66
imp 2484 80
all 2485
imp 2486 80
= 800 2482
imp 2488 80
all 2489
imp 2490 80
= 2483 5
imp 2492 80
all 2493
imp 2494 80
imp 2495 808
imp 2491 2496
imp 99 808
imp 804 2498
all 2499
spec 116 51 963
spec 2500 2482 2501
spec 2497 56 2502
= 51 2482
= 51 1
imp 2505 808
spec 101 51 963
spec 2506 2482 2507
= 1 2482
spec 53 51 963
refl 2482
law 2511
subst 2509 2482 51 2510 2512
mp 2504 2508 2513
mp 2491 2503 2514
= 2483 139
imp 2516 80
all 2517
imp 2518 80
imp 808 2519
imp 2434 2520
= 800 118
imp 2522 80
all 2523
imp 2524 80
* 51 17
+ 2526 1
* 118 5
= 2527 2528
imp 2529 80
all 2530
imp 2531 80
imp 99 2532
imp 2525 2533
all 2534
= 2527 139
imp 2536 80
all 2537
imp 2538 80
imp 99 2539
imp 2434 2540
all 2541
all 2542
spec 148 51 963
spec 2543 5 2544
spec 2535 51 2545
spec 2521 1 2546
mp 804 2547 963
mp 808 2548 963
mp 2487 2515 2549
intro 2550
intro 2551
gen 2552
gen 2553
mp 816 2481 2554
intro 2555
= 103 17
imp 1338 2085
imp 2558 80
imp 2559 80
imp 1322 2560
imp 2561 80
imp 2562 80
all 2563
imp 2564 80
imp 2565 80
all 2566
= 118 103
= 216 118
+ 103 118
= 2570 17
imp 2571 80
+ 17 118
= 2573 103
imp 2572 2574
+ 103 216
= 2576 17
imp 2577 80
+ 17 216
= 2579 103
imp 2578 2580
+ 118 555
= 2582 103
imp 2583 80
+ 103 555
= 2585 118
imp 2584 2586
= 104 118
imp 121 2588
= 555 1
imp 2589 2590
imp 2587 2591
+ 216 5
= 2593 118
imp 2594 80
+ 118 5
= 2596 216
imp 2595 2597
= 2321 118
imp 2599 80
= 119 216
imp 2600 2601
imp 2602 95
imp 2598 2603
all 2604
+ 555 5
= 2606 17
imp 2607 80
= 18 555
imp 2608 2609
= 2330 17
imp 2611 80
= 25 555
imp 2612 2613
imp 2614 95
imp 2610 2615
all 2616
all 2617
spec 731 103 963
spec 2618 17 2619
spec 2605 216 2620
spec 2592 118 2621
mp 2581 2622 963
+ 118 216
= 2624 1
imp 2625 80
+ 1 216
= 2627 118
imp 2626 2628
= 349 1325
imp 2630 80
all 2631
imp 2632 80
+ 1330 103
= 366 2634
imp 2635 80
all 2636
imp 2637 80
imp 2638 80
imp 2633 2639
imp 2640 80
= 160 386
imp 2642 80
all 2643
imp 2644 80
+ 391 17
= 373 2646
imp 2647 80
all 2648
imp 2649 80
imp 2650 80
imp 2645 2651
imp 2652 80
imp 399 95
imp 2653 2654
= 160 505
imp 2656 80
all 2657
imp 2658 80
+ 510 17
= 493 2660
imp 2661 80
all 2662
imp 2663 80
imp 2664 80
imp 2659 2665
imp 2666 80
imp 518 95
imp 2667 2668
all 2669
* 237 493
s 2671
= 160 2672
imp 2673 80
all 2674
imp 2675 80
* 1 2672
+ 2677 17
= 577 2678
imp 2679 80
all 2680
imp 2681 80
imp 2682 80
imp 2676 2683
imp 2684 80
= 7 2672
imp 2686 80
all 2687
imp 2688 80
+ 2677 5
= 577 2690
imp 2691 80
all 2692
imp 2693 80
imp 2694 80
imp 2689 2695
imp 2696 80
imp 2697 95
imp 2685 2698
all 2699
all 2700
= 584 305
imp 2702 80
all 2703
imp 2704 80
imp 2705 80
imp 303 2706
imp 2707 80
= 584 317
imp 2709 80
all 2710
imp 2711 80
imp 2712 80
imp 316 2713
imp 2714 80
imp 2715 95
imp 2708 2716
all 2717
all 2718
all 2719
spec 330 383 963
spec 2720 646 2721
spec 2701 572 2722
spec 2670 1 2723
spec 2655 17 2724
mp 1338 2725 963
mp 2641 2726 963
= 2627 5
imp 2728 80
+ 5 216
= 2730 1
imp 2729 2731
= 215 1309
imp 2733 80
all 2734
imp 2735 80
+ 1314 118
= 366 2737
imp 2738 80
all 2739
imp 2740 80
imp 2741 80
imp 2736 2742
imp 2743 80
= 349 2065
imp 2745 80
all 2746
imp 2747 80
+ 2070 103
= 373 2749
imp 2750 80
all 2751
imp 2752 80
imp 2753 80
imp 2748 2754
imp 2755 80
= 7 2065
imp 2757 80
all 2758
imp 2759 80
+ 2070 5
= 373 2761
imp 2762 80
all 2763
imp 2764 80
imp 2765 80
imp 2760 2766
imp 2767 80
imp 2768 2105
imp 2756 2769
= 7 2109
imp 2771 80
all 2772
imp 2773 80
+ 2114 5
= 493 2775
imp 2776 80
all 2777
imp 2778 80
imp 2779 80
imp 2774 2780
imp 2781 80
imp 2782 95
imp 2122 2783
all 2784
spec 2701 555 2722
spec 2785 5 2786
spec 2770 103 2787
mp 1322 2788 963
mp 2744 2789 963
subst 2732 5 103 2790 963
subst 2629 1 17 2727 2791
mp 2575 2623 2792
intro 2793
mp 2084 963 963
intro 2795
intro 2796
mp 2558 963 2797
intro 2798
dne 2799
mp 2084 2794 2800
intro 2801
mp 1338 963 963
intro 2803
intro 2804
mp 2558 963 2805
intro 2806
dne 2807
mp 1338 2802 2808
intro 2809
mp 2559 963 963
intro 2811
intro 2812
mp 2561 963 2813
intro 2814
dne 2815
mp 2559 2810 2816
intro 2817
mp 1322 963 963
intro 2819
intro 2820
mp 2561 963 2821
intro 2822
dne 2823
mp 1322 2818 2824
intro 2825
mp 2562 2826 963
mp 2569 963 2827
intro 2828
gen 2829
mp 2564 963 2830
intro 2831
dne 2832
mp 2568 963 2833
intro 2834
gen 2835
mp 2567 963 2836
intro 2837
dne 2838
intro 2839
mp 768 963 963
intro 2841
intro 2842
mp 770 963 2843
intro 2844
dne 2845
mp 768 2840 2846
intro 2847
mp 762 963 963
intro 2849
intro 2850
mp 770 963 2851
intro 2852
dne 2853
mp 762 2848 2854
intro 2855
mp 771 963 963
intro 2857
intro 2858
mp 773 963 2859
intro 2860
dne 2861
mp 771 2856 2862
intro 2863
mp 747 963 963
intro 2865
intro 2866
mp 773 963 2867
intro 2868
dne 2869
mp 747 2864 2870
intro 2871
mp 774 2872 963
mp 2557 963 2873
intro 2874
gen 2875
mp 776 963 2876
intro 2877
dne 2878
mp 37 963 2879
intro 2880
gen 2881
mp 779 963 2882
intro 2883
dne 2884
intro 2885
intro 2886
gen 2887
gen 2888
gen 2889
gen 2890
gen 2891
gen 2892
mp 799 2556 2893
intro 2894
= 18 25
= 766 13
= 103 5
imp 2897 2898
all 2899
spec 46 5 963
spec 2900 1 2901
spec 44 17 2902
+ 103 17
= 2904 1
= 1 126
refl 25
law 2907
subst 2906 25 103 963 2908
subst 2905 103 25 2909 963
mp 2896 2903 2910
intro 2911
mp 106 963 963
mp 725 2912 2913
mp 95 963 2914
intro 2915
= 17 103
= 126 1
= 2596 1
subst 2919 17 103 963 963
= 126 13
subst 2921 17 103 963 2908
subst 2918 104 103 2920 2922
mp 725 2912 2923
intro 2924
imp 2588 80
all 2926
imp 2927 80
= 119 5
imp 2929 80
all 2930
imp 2931 80
= 8 118
imp 2933 80
all 2934
imp 2935 80
= 103 1
imp 2936 2937
imp 2932 2938
spec 205 17 963
spec 2939 103 2940
spec 2926 5 963
mp 723 2942 963
intro 2943
mp 2928 2941 2944
spec 121 1 963
mp 105 2946 963
intro 2947
mp 123 2945 2948
mp 2917 2925 2949
mp 95 963 2950
intro 2951
mp 106 2916 2952
intro 2953
dne 2954
intro 2955
mp 722 963 963
mp 723 2956 2957
mp 95 963 2958
intro 2959
= 126 104
spec 44 103 2902
= 124 1
= 1 2596
refl 104
law 2965
subst 2964 104 17 963 2966
subst 2963 17 104 2967 963
mp 2961 2962 2968
intro 2969
subst 2918 103 17 963 963
= 2596 13
subst 2972 103 17 963 2966
subst 2919 25 17 2971 2973
mp 105 2970 2974
intro 2975
= 2321 5
imp 2977 80
all 2978
imp 2979 80
= 118 1
imp 2030 2981
imp 2980 2982
spec 205 103 963
spec 2983 17 2984
spec 121 5 963
mp 721 2986 963
intro 2987
mp 123 2985 2988
spec 2926 1 963
mp 725 2990 963
intro 2991
mp 2928 2989 2992
mp 2557 2976 2993
intro 2994
mp 725 2995 2913
mp 95 963 2996
intro 2997
mp 95 963 2969
intro 2999
mp 106 2998 3000
intro 3001
dne 3002
mp 95 963 3003
intro 3004
mp 722 2960 3005
intro 3006
dne 3007
intro 3008
intro 3009
gen 3010
gen 3011
gen 3012
gen 3013
mp 732 2895 3014
intro 3015
subst 995 1 0 963 1138
mul0 5
law 3018
subst 2270 0 1 3017 3019
mp 708 963 3020
intro 3021
intro 3022
gen 3023
gen 3024
mp 720 3016 3025
intro 3026
+ 17 51
+ 3028 1
+ 5 51
= 3029 3030
imp 3031 80
all 3032
imp 3033 80
+ 2596 1
= 3035 18
imp 3036 80
all 3037
imp 3038 80
= 119 17
imp 3040 80
all 3041
imp 3042 80
imp 3039 3043
all 3044
spec 157 5 963
spec 3045 1 3046
spec 155 51 3047
= 160 3030
imp 3049 80
all 3050
imp 3051 80
= 3029 159
imp 3053 80
all 3054
imp 3055 80
+ 103 51
+ 3057 1
= 3058 237
imp 3059 80
all 3060
imp 3061 80
= 3058 5
imp 3063 80
all 3064
imp 3065 80
imp 978 3066
imp 3062 3067
+ 1 51
+ 118 51
+ 3070 1
= 3071 17
imp 3072 80
all 3073
imp 3074 80
= 3071 5
imp 3076 80
all 3077
imp 3078 80
imp 99 3079
imp 3075 3080
all 3081
spec 116 3030 963
spec 3082 6 3083
spec 3068 3069 3084
= 3030 6
= 3028 1
imp 3087 3066
spec 101 3030 963
spec 3088 6 3089
+ 51 5
= 1 159
= 159 1
= 25 42
spec 15 5 963
spec 3094 51 3095
= 1 3028
s 872
+ 17 0
s 3099
= 3100 184
add0 5
law 3102
refl 3098
law 3104
subst 3101 872 5 3103 3105
addS 5 0
law 3107
subst 3087 3098 6 3106 3108
refl 3030
law 3110
subst 3097 3030 6 3109 3111
subst 3093 3030 3091 3096 3112
refl 6
law 3114
subst 3092 6 3091 3113 3115
subst 3087 3091 6 3116 3096
mp 3086 3090 3117
mp 3056 3085 3118
= 7 3030
imp 3120 80
all 3121
imp 3122 80
= 349 159
imp 3124 80
all 3125
imp 3126 80
imp 177 978
imp 3127 3128
= 215 17
imp 3130 80
all 3131
imp 3132 80
= 215 5
imp 3134 80
all 3135
imp 3136 80
imp 99 3137
imp 3133 3138
all 3139
spec 116 6 963
spec 3140 184 3141
spec 3129 3069 3142
mp 164 3143 963
= 184 3069
= 6 1
imp 3146 177
spec 101 184 963
spec 3147 3069 3148
= 1 3030
spec 15 1 963
spec 14 51 3151
refl 3069
law 3153
subst 3150 3069 800 3152 3154
= 3030 1
s 875
= 3098 184
add0 1
law 3159
refl 3157
law 3161
subst 3158 875 1 3160 3162
addS 1 0
law 3164
subst 3156 3157 184 3163 3165
subst 3150 3069 184 3166 3154
subst 3146 3069 800 3152 3167
subst 3146 800 3069 3155 3168
mp 3145 3149 3169
mp 3123 3144 3170
mp 3052 3119 3171
mp 3034 3048 3172
intro 3173
gen 3174
gen 3175
mp 717 3027 3176
intro 3177
= 61 0
= 1 17
refl 5
law 3181
subst 3180 5 0 963 3182
spec 49 1 963
subst 3179 0 5 3183 3184
mp 708 963 3185
intro 3186
intro 3187
gen 3188
gen 3189
mp 714 3178 3190
intro 3191
= 103 56
imp 3193 80
imp 1349 3194
imp 3195 80
imp 3196 80
imp 1307 3197
imp 3198 80
imp 3199 80
all 3200
imp 3201 80
imp 3202 80
all 3203
imp 3204 80
= 215 1938
imp 3206 80
all 3207
imp 3208 80
+ 1943 118
= 17 3210
imp 3211 80
all 3212
imp 3213 80
imp 3214 80
imp 3209 3215
imp 3216 80
imp 3217 1958
imp 3218 80
imp 3219 80
imp 348 3220
imp 3221 80
imp 3222 80
all 3223
imp 3224 80
imp 3225 80
all 3226
imp 3227 80
= 118 56
imp 3229 80
imp 2104 3230
imp 3231 80
imp 3232 80
imp 3228 3233
imp 3234 80
imp 3235 80
all 3236
imp 3237 80
imp 3238 80
all 3239
imp 3240 80
* 556 103
s 3242
= 160 3243
imp 3244 80
all 3245
imp 3246 80
* 1 3243
+ 3248 17
= 118 3249
imp 3250 80
all 3251
imp 3252 80
imp 3253 80
imp 3247 3254
imp 3255 80
s 556
* 3257 103
s 3258
= 418 3259
imp 3260 80
all 3261
imp 3262 80
* 1 3259
+ 3264 66
= 118 3265
imp 3266 80
all 3267
imp 3268 80
imp 3269 80
imp 3263 3270
imp 3271 80
imp 3272 80
imp 2104 3273
imp 3274 80
imp 3275 80
imp 3256 3276
imp 3277 80
imp 3278 80
all 3279
imp 3280 80
imp 3281 80
all 3282
spec 541 103 963
mp 2358 3284 2360
* 384 5
s 3286
= 215 3287
imp 3288 80
all 3289
imp 3290 80
* 1 3287
+ 3292 118
= 17 3293
imp 3294 80
all 3295
imp 3296 80
imp 3297 80
imp 3291 3298
imp 3299 80
= 7 366
imp 3301 80
all 3302
imp 3303 80
s 1246
* 3305 1382
s 3306
= 7 3307
imp 3308 80
all 3309
imp 3310 80
* 1 3307
+ 3312 5
= 1537 3313
imp 3314 80
all 3315
imp 3316 80
imp 3317 80
imp 3311 3318
imp 3319 80
imp 3320 405
imp 3321 80
imp 3322 80
imp 1546 3323
imp 3324 80
imp 3325 80
all 3326
imp 3327 80
imp 3328 80
all 3329
imp 3330 80
imp 3331 435
imp 3332 80
imp 3333 80
imp 312 3334
imp 3335 80
imp 3336 80
all 3337
imp 3338 80
imp 3339 80
all 3340
imp 3341 80
imp 3304 3342
all 3343
imp 3344 80
imp 3300 3345
imp 3346 80
imp 3347 80
imp 348 3348
imp 3349 80
imp 3350 80
all 3351
imp 3352 80
imp 3353 80
all 3354
imp 3355 80
= 216 56
imp 3357 80
imp 2141 3358
imp 3359 80
imp 3360 80
imp 3356 3361
imp 3362 80
imp 3363 80
all 3364
imp 3365 80
imp 3366 80
all 3367
imp 3368 80
* 503 5
s 3370
= 215 3371
imp 3372 80
all 3373
imp 3374 80
* 1 3371
+ 3376 118
= 17 3377
imp 3378 80
all 3379
imp 3380 80
imp 3381 80
imp 3375 3382
imp 3383 80
= 7 373
imp 3385 80
all 3386
imp 3387 80
* 217 1537
s 3389
= 160 3390
imp 3391 80
all 3392
imp 3393 80
* 1 3390
+ 3395 17
= 1703 3396
imp 3397 80
all 3398
imp 3399 80
imp 3400 80
imp 3394 3401
imp 3402 80
s 1382
* 3404 1537
s 3405
= 7 3406
imp 3407 80
all 3408
imp 3409 80
* 1 3406
+ 3411 5
= 1703 3412
imp 3413 80
all 3414
imp 3415 80
imp 3416 80
imp 3410 3417
imp 3418 80
imp 3419 405
imp 3420 80
imp 3421 80
imp 3403 3422
imp 3423 80
imp 3424 80
all 3425
imp 3426 80
imp 3427 80
all 3428
imp 3429 80
imp 3430 435
imp 3431 80
imp 3432 80
imp 312 3433
imp 3434 80
imp 3435 80
all 3436
imp 3437 80
imp 3438 80
all 3439
imp 3440 80
imp 3388 3441
all 3442
imp 3443 80
imp 3384 3444
imp 3445 80
imp 3446 80
imp 348 3447
imp 3448 80
imp 3449 80
all 3450
imp 3451 80
imp 3452 80
all 3453
imp 3454 80
* 503 493
s 3456
= 160 3457
imp 3458 80
all 3459
imp 3460 80
* 1 3457
+ 3462 17
= 577 3463
imp 3464 80
all 3465
imp 3466 80
imp 3467 80
imp 3461 3468
imp 3469 80
imp 3470 1187
imp 3471 80
imp 3472 80
all 3473
imp 3474 80
imp 3475 80
all 3476
imp 3477 80
= 555 56
imp 3479 80
imp 3478 3480
imp 3481 80
imp 3482 80
imp 3455 3483
imp 3484 80
imp 3485 80
all 3486
imp 3487 80
imp 3488 80
all 3489
imp 3490 80
= 1913 3287
imp 3492 80
all 3493
imp 3494 80
+ 3292 216
= 17 3496
imp 3497 80
all 3498
imp 3499 80
imp 3500 80
imp 3495 3501
imp 3502 80
imp 3503 3345
imp 3504 80
imp 3505 80
imp 348 3506
imp 3507 80
imp 3508 80
all 3509
imp 3510 80
imp 3511 80
all 3512
imp 3513 80
= 216 67
imp 3515 80
imp 2141 3516
imp 3517 80
imp 3518 80
imp 3514 3519
imp 3520 80
imp 3521 80
all 3522
imp 3523 80
spec 3489 5 963
spec 3522 1 963
= 216 341
imp 3527 80
all 3528
imp 3529 80
imp 3530 80
imp 339 3531
imp 3532 80
= 216 2286
imp 3534 80
all 3535
imp 3536 80
imp 3537 80
imp 2285 3538
imp 3539 80
= 646 305
imp 3541 80
all 3542
imp 3543 80
imp 3544 80
imp 303 3545
imp 3546 80
= 646 427
imp 3548 80
all 3549
imp 3550 80
imp 3551 80
imp 425 3552
imp 3553 80
imp 3554 80
imp 1282 3555
imp 3556 80
imp 3557 80
imp 3547 3558
imp 3559 80
imp 3560 80
all 3561
imp 3562 80
imp 3563 80
all 3564
imp 3565 80
imp 1239 3566
all 3567
imp 3568 80
imp 3540 3569
imp 3570 80
imp 3571 80
imp 3533 3572
imp 3573 80
imp 3574 80
all 3575
imp 3576 80
spec 3226 103 963
* 51 103
s 3579
= 333 3580
imp 3581 80
all 3582
imp 3583 80
* 1 3580
+ 3585 51
= 118 3586
imp 3587 80
all 3588
imp 3589 80
imp 3590 80
imp 3584 3591
imp 3592 80
* 419 555
s 3594
= 418 3595
imp 3596 80
all 3597
imp 3598 80
* 1 3595
+ 3600 66
= 572 3601
imp 3602 80
all 3603
imp 3604 80
imp 3605 80
imp 3599 3606
imp 3607 80
imp 3608 80
imp 620 3609
imp 3610 80
imp 3611 80
imp 925 3612
imp 3613 80
imp 3614 80
all 3615
imp 3616 80
imp 3617 80
all 3618
imp 3619 80
imp 576 3620
all 3621
imp 3622 80
imp 3256 3623
imp 3624 80
imp 3625 80
imp 3593 3626
imp 3627 80
spec 3575 17 963
mp 3593 963 963
mp 3256 963 963
= 7 662
imp 3632 80
all 3633
imp 3634 80
= 7 1323
imp 3636 80
all 3637
imp 3638 80
* 419 572
s 3640
= 418 3641
imp 3642 80
all 3643
imp 3644 80
* 1 3641
+ 3646 66
= 646 3647
imp 3648 80
all 3649
imp 3650 80
imp 3651 80
imp 3645 3652
imp 3653 80
imp 3654 80
imp 1282 3655
imp 3656 80
imp 3657 80
imp 871 3658
imp 3659 80
imp 3660 80
all 3661
imp 3662 80
imp 3663 80
all 3664
imp 3665 80
imp 3639 3666
spec 3667 1 963
+ 572 1
= 3669 662
imp 3670 80
all 3671
imp 3672 80
= 160 646
imp 3674 80
all 3675
imp 3676 80
+ 646 1
= 3678 5
imp 3679 80
all 3680
imp 3681 80
imp 3682 177
imp 3677 3683
spec 981 555 982
spec 3684 556 3685
mp 576 3686 963
spec 93 555 963
mp 3673 3687 3688
mp 3635 3668 3689
intro 3690
gen 3691
mp 3622 3631 3692
intro 3693
mp 3625 3630 3694
intro 3695
mp 3628 3629 3696
intro 3697
mp 3577 3578 3698
intro 3699
mp 3228 963 3700
mp 2104 963 963
= 1913 3259
imp 3703 80
all 3704
imp 3705 80
+ 3264 216
= 118 3707
imp 3708 80
all 3709
imp 3710 80
imp 3711 80
imp 3706 3712
imp 3713 80
+ 556 1
s 662
* 3716 118
s 3717
= 3715 3718
imp 3719 80
all 3720
imp 3721 80
* 1 3718
+ 3723 555
= 216 3724
imp 3725 80
all 3726
imp 3727 80
imp 3728 80
imp 3722 3729
imp 3730 80
= 7 3718
imp 3732 80
all 3733
imp 3734 80
+ 3723 5
= 216 3736
imp 3737 80
all 3738
imp 3739 80
imp 3740 80
imp 3735 3741
imp 3742 80
= 216 1
imp 3743 3744
imp 3731 3745
s 1323
* 3747 216
s 3748
= 160 3749
imp 3750 80
all 3751
imp 3752 80
* 1 3749
+ 3754 17
= 555 3755
imp 3756 80
all 3757
imp 3758 80
imp 3759 80
imp 3753 3760
imp 3761 80
= 7 3749
imp 3763 80
all 3764
imp 3765 80
+ 3754 5
= 555 3767
imp 3768 80
all 3769
imp 3770 80
imp 3771 80
imp 3766 3772
imp 3773 80
imp 3774 95
imp 3762 3775
all 3776
= 7 912
imp 3778 80
all 3779
imp 3780 80
+ 917 5
= 572 3782
imp 3783 80
all 3784
imp 3785 80
imp 3786 80
imp 3781 3787
imp 3788 80
imp 3789 95
imp 925 3790
all 3791
all 3792
= 646 317
imp 3794 80
all 3795
imp 3796 80
imp 3797 80
imp 316 3798
imp 3799 80
imp 3800 95
imp 3547 3801
all 3802
all 3803
all 3804
spec 330 103 963
spec 3805 17 3806
spec 3793 217 3807
spec 3777 118 3808
spec 3746 56 3809
mp 3714 3810 963
mp 3272 3811 963
mp 3229 3702 3812
intro 3813
mp 3232 3701 3814
intro 3815
mp 3235 3526 3816
intro 3817
mp 3524 3525 3818
intro 3819
intro 3820
mp 3272 963 963
intro 3822
intro 3823
mp 3274 963 3824
intro 3825
dne 3826
mp 3272 3821 3827
intro 3828
intro 3702
intro 3830
mp 3274 963 3831
intro 3832
dne 3833
mp 2104 3829 3834
intro 3835
mp 3275 963 963
intro 3837
intro 3838
mp 3277 963 3839
intro 3840
dne 3841
mp 3275 3836 3842
intro 3843
intro 3631
intro 3845
mp 3277 963 3846
intro 3847
dne 3848
mp 3256 3844 3849
intro 3850
mp 3278 3851 963
mp 3491 963 3852
intro 3853
gen 3854
mp 3280 963 3855
intro 3856
dne 3857
mp 3369 963 3858
intro 3859
gen 3860
mp 3283 3285 3861
intro 3862
dne 3863
intro 3864
mp 542 963 963
intro 3866
intro 3867
mp 544 963 3868
intro 3869
dne 3870
mp 542 3865 3871
intro 3872
mp 482 963 963
intro 3874
intro 3875
mp 544 963 3876
intro 3877
dne 3878
mp 482 3873 3879
intro 3880
mp 545 963 963
intro 3882
intro 3883
mp 547 963 3884
intro 3885
dne 3886
mp 545 3881 3887
intro 3888
mp 348 963 963
intro 3890
intro 3891
mp 547 963 3892
intro 3893
dne 3894
mp 348 3889 3895
intro 3896
mp 548 3897 963
mp 3241 963 3898
intro 3899
gen 3900
mp 550 963 3901
intro 3902
dne 3903
mp 3205 963 3904
intro 3905
gen 3906
mp 553 963 3907
intro 3908
dne 3909
intro 3910
gen 3911
gen 3912
gen 3913
gen 3914
gen 3915
mp 707 3192 3916
intro 3917
= 5 51
= 17 51
s 2526
= 215 3921
imp 3922 80
all 3923
imp 3924 80
* 1 3921
+ 3926 118
= 103 3927
imp 3928 80
all 3929
imp 3930 80
imp 3931 80
imp 3925 3932
imp 3933 80
= 7 3921
imp 3935 80
all 3936
imp 3937 80
+ 3926 5
= 103 3939
imp 3940 80
all 3941
imp 3942 80
imp 3943 80
imp 3938 3944
imp 3945 80
imp 3946 2937
imp 3934 3947
= 160 3580
imp 3949 80
all 3950
imp 3951 80
+ 3585 17
= 118 3953
imp 3954 80
all 3955
imp 3956 80
imp 3957 80
imp 3952 3958
imp 3959 80
= 7 3580
imp 3961 80
all 3962
imp 3963 80
+ 3585 5
= 118 3965
imp 3966 80
all 3967
imp 3968 80
imp 3969 80
imp 3964 3970
imp 3971 80
imp 3972 95
imp 3960 3973
all 3974
= 555 305
imp 3976 80
all 3977
imp 3978 80
imp 3979 80
imp 303 3980
imp 3981 80
= 555 317
imp 3983 80
all 3984
imp 3985 80
imp 3986 80
imp 316 3987
imp 3988 80
imp 3989 95
imp 3982 3990
all 3991
all 3992
all 3993
spec 330 5 963
spec 3994 1 3995
spec 328 0 3996
spec 3975 17 3997
spec 3948 51 3998
mp 361 3999 963
mp 348 4000 963
intro 4001
mp 448 963 963
intro 4003
intro 4004
mp 450 963 4005
intro 4006
dne 4007
mp 448 4002 4008
intro 4009
mp 361 963 963
intro 4011
intro 4012
mp 450 963 4013
intro 4014
dne 4015
mp 361 4010 4016
intro 4017
mp 451 963 963
intro 4019
intro 4020
mp 453 963 4021
intro 4022
dne 4023
mp 451 4018 4024
intro 4025
mp 453 963 3892
intro 4027
dne 4028
mp 348 4026 4029
intro 4030
mp 454 4031 963
mp 3920 963 4032
intro 4033
gen 4034
mp 456 963 4035
intro 4036
dne 4037
mp 3919 963 4038
intro 4039
gen 4040
mp 459 963 4041
intro 4042
dne 4043
intro 4044
gen 4045
gen 4046
gen 4047
gen 4048
mp 466 3918 4049
intro 4050
* 299 1
+ 4052 5
= 4053 216
imp 4054 80
all 4055
imp 4056 80
imp 4057 80
imp 316 4058
imp 4059 80
+ 4052 17
= 4061 216
imp 4062 80
all 4063
imp 4064 80
imp 4065 80
imp 303 4066
imp 4067 80
* 214 216
s 4069
= 349 4070
imp 4071 80
all 4072
imp 4073 80
* 4070 1
+ 4075 103
= 4076 555
imp 4077 80
all 4078
imp 4079 80
imp 4080 80
imp 4074 4081
imp 4082 80
= 7 4070
imp 4084 80
all 4085
imp 4086 80
+ 4075 5
= 4088 555
imp 4089 80
all 4090
imp 4091 80
imp 4092 80
imp 4087 4093
imp 4094 80
imp 4095 2105
imp 4083 4096
= 160 927
imp 4098 80
all 4099
imp 4100 80
* 927 1
+ 4102 17
= 4103 572
imp 4104 80
all 4105
imp 4106 80
imp 4107 80
imp 4101 4108
imp 4109 80
+ 4102 5
= 4111 572
imp 4112 80
all 4113
imp 4114 80
imp 4115 80
imp 931 4116
imp 4117 80
imp 4118 95
imp 4110 4119
all 4120
= 243 646
imp 4122 80
all 4123
imp 4124 80
imp 4125 80
imp 241 4126
imp 4127 80
= 255 646
imp 4129 80
all 4130
imp 4131 80
imp 4132 80
imp 254 4133
imp 4134 80
imp 4135 95
imp 4128 4136
all 4137
all 4138
spec 267 118 963
spec 4139 269 4140
spec 4121 5 4141
spec 4097 1 4142
* 1 4070
+ 4144 5
= 555 4145
imp 4146 80
all 4147
imp 4148 80
imp 4149 80
imp 4087 4150
imp 4151 80
imp 4152 4095
* 159 555
s 4154
= 7 4155
imp 4156 80
all 4157
imp 4158 80
* 1 4155
+ 4160 5
= 572 4161
imp 4162 80
all 4163
imp 4164 80
imp 4165 80
imp 4159 4166
imp 4167 80
* 4155 1
+ 4169 5
= 4170 572
imp 4171 80
all 4172
imp 4173 80
imp 4174 80
imp 4159 4175
imp 4176 80
imp 4168 4177
all 4178
= 646 276
imp 4180 80
all 4181
imp 4182 80
imp 4183 80
imp 274 4184
imp 4185 80
= 285 646
imp 4187 80
all 4188
imp 4189 80
imp 4190 80
imp 274 4191
imp 4192 80
imp 4186 4193
all 4194
all 4195
spec 296 118 963
spec 4196 103 4197
spec 4179 17 4198
spec 4153 5 4199
mp 312 4200 963
mp 4068 4143 4201
spec 4153 1 4199
mp 324 4203 963
mp 4060 4202 4204
intro 4205
intro 4206
gen 4207
gen 4208
gen 4209
gen 4210
gen 4211
mp 331 4051 4212
intro 4213
mp 274 963 963
intro 4215
intro 4216
mp 282 963 4217
intro 4218
dne 4219
mp 274 963 4220
mp 280 963 963
intro 4222
intro 4223
mp 282 963 4224
intro 4225
dne 4226
spec 4063 1 963
* 299 5
+ 4229 17
= 4230 1
= 1 216
refl 118
law 4233
subst 4232 118 276 963 4234
= 4230 42
= 4052 304
spec 63 270 963
spec 4237 1 4238
refl 285
law 4240
subst 4236 284 275 4239 4241
subst 4231 276 118 4235 4242
mp 286 4228 4243
intro 4244
mp 4065 963 4245
intro 4246
gen 4247
mp 279 4227 4248
intro 4249
dne 4250
mp 289 4221 4251
intro 4252
intro 4253
gen 4254
gen 4255
gen 4256
gen 4257
mp 297 4214 4258
intro 4259
imp 227 80
all 4261
+ 222 17
= 223 4263
= 2082 766
imp 4265 2568
= 2627 13
= 216 5
imp 4267 4268
all 4269
spec 46 103 963
spec 4270 17 4271
spec 4266 222 4272
* 217 17
+ 4274 118
= 4275 1
* 217 1
+ 4277 103
+ 4274 103
= 4278 4279
= 8 103
imp 4281 80
all 4282
imp 4283 80
imp 4284 2105
imp 112 4285
spec 205 5 963
spec 4286 1 4287
= 349 217
imp 4289 80
all 4290
imp 4291 80
= 215 556
imp 4293 80
all 4294
imp 4295 80
* 217 5
+ 4297 103
= 4298 555
+ 4277 118
= 4300 555
imp 4301 195
imp 4299 4302
imp 4296 4303
= 1913 662
imp 4305 80
all 4306
imp 4307 80
+ 557 118
= 4309 572
* 556 1
+ 4311 216
= 4312 572
imp 4313 195
imp 4310 4314
imp 4308 4315
all 4316
= 3715 1323
imp 4318 80
all 4319
imp 4320 80
+ 1221 216
= 4322 646
* 662 1
+ 4324 17
= 4325 646
imp 4326 195
imp 4323 4327
imp 4321 4328
all 4329
all 4330
= 215 384
imp 4332 80
all 4333
imp 4334 80
+ 1937 103
= 4336 383
* 1323 1
+ 4338 17
= 4339 383
imp 4340 195
imp 4337 4341
imp 4335 4342
all 4343
all 4344
all 4345
= 223 366
= 226 366
imp 4348 195
imp 4347 4349
imp 221 4350
all 4351
all 4352
all 4353
all 4354
spec 235 216 963
spec 4355 118 4356
spec 4346 17 4357
spec 4331 103 4358
spec 4317 1 4359
spec 4304 5 4360
mp 4292 4361 963
mp 227 4362 963
mp 224 4363 963
mp 99 4288 4364
= 1913 556
imp 4366 80
all 4367
imp 4368 80
= 4275 555
= 4278 555
imp 4371 4284
imp 4370 4372
imp 4369 4373
= 3715 662
imp 4375 80
all 4376
imp 4377 80
+ 557 216
= 4379 572
+ 4311 118
= 4381 572
imp 4382 195
imp 4380 4383
imp 4378 4384
all 4385
+ 662 1
= 4387 1323
imp 4388 80
all 4389
imp 4390 80
+ 1221 555
= 4392 646
imp 4393 4327
imp 4391 4394
all 4395
all 4396
spec 4346 103 4357
spec 4397 17 4398
spec 4386 5 4399
spec 4374 1 4400
mp 221 4401 963
mp 224 4402 963
mp 227 4403 963
mp 195 4365 4404
subst 3180 5 1 4405 3182
subst 995 1 5 4406 1138
refl 4263
law 4408
subst 4280 5 1 4407 4409
= 1 4298
refl 226
law 4412
subst 4411 226 216 963 4413
subst 2590 226 4263 4410 4414
subst 4276 216 4263 4415 963
mp 4264 4273 4416
mp 2557 963 4417
intro 4418
gen 4419
mp 4262 963 4420
intro 4421
dne 4422
mp 37 963 4423
intro 4424
gen 4425
mp 246 963 4426
intro 4427
dne 4428
intro 4429
mp 259 963 963
intro 4431
intro 4432
mp 261 963 4433
intro 4434
dne 4435
mp 259 4430 4436
intro 4437
mp 254 963 963
intro 4439
intro 4440
mp 261 963 4441
intro 4442
dne 4443
mp 254 4438 4444
intro 4445
mp 262 4446 963
intro 4447
mp 247 963 963
intro 4449
intro 4450
mp 249 963 4451
intro 4452
dne 4453
mp 247 4448 4454
intro 4455
mp 241 963 963
intro 4457
intro 4458
mp 249 963 4459
intro 4460
dne 4461
mp 241 4456 4462
intro 4463
mp 250 4464 963
intro 4465
intro 4466
gen 4467
gen 4468
gen 4469
gen 4470
mp 268 4260 4471
intro 4472
s 4275
+ 4474 1
= 4475 4275
imp 4476 80
all 4477
imp 4478 80
spec 172 223 963
+ 4298 1
= 4481 4275
imp 4482 80
all 4483
imp 4484 80
= 4475 4298
imp 4486 80
all 4487
imp 4488 80
+ 3242 216
s 4490
+ 4491 1
* 556 17
+ 4493 118
= 4492 4494
imp 4495 80
all 4496
imp 4497 80
+ 4494 1
= 4499 5
imp 4500 80
all 4501
imp 4502 80
= 4492 5
imp 4504 80
all 4505
imp 4506 80
imp 4503 4507
imp 4498 4508
* 662 118
+ 4510 555
s 4511
+ 4512 1
= 4513 17
imp 4514 80
all 4515
imp 4516 80
= 4513 5
imp 4518 80
all 4519
imp 4520 80
imp 99 4521
imp 4517 4522
all 4523
s 223
spec 116 4525 963
spec 4524 226 4526
spec 4509 223 4527
+ 4274 217
+ 4529 1
= 4530 4298
imp 4531 80
all 4532
imp 4533 80
= 4475 4529
imp 4535 80
all 4536
imp 4537 80
+ 3242 556
= 4492 4539
imp 4540 80
all 4541
imp 4542 80
+ 4539 1
= 4544 5
imp 4545 80
all 4546
imp 4547 80
imp 4548 4507
imp 4543 4549
+ 222 214
spec 4524 4551 4526
spec 4550 226 4552
+ 4274 214
+ 4554 1
= 4555 4529
imp 4556 80
all 4557
imp 4558 80
= 4475 4554
imp 4560 80
all 4561
imp 4562 80
+ 3242 217
= 4492 4564
imp 4565 80
all 4566
imp 4567 80
+ 4564 1
= 4569 5
imp 4570 80
all 4571
imp 4572 80
imp 4573 4507
imp 4568 4574
+ 222 237
spec 4524 4576 4526
spec 4575 4551 4577
= 4525 4576
= 4474 1
imp 4580 4507
spec 101 4525 963
spec 4581 4576 4582
= 1 4554
addS 222 103
law 4585
refl 4576
law 4587
subst 4584 4576 4525 4586 4588
mp 4579 4583 4589
mp 4563 4578 4590
+ 4274 1
= 4592 4274
imp 4593 80
all 4594
imp 4595 80
+ 3242 1
= 4597 3242
imp 4598 80
all 4599
imp 4600 80
= 1913 5
imp 4602 80
all 4603
imp 4604 80
+ 3242 5
= 4569 4606
imp 4607 80
all 4608
imp 4609 80
imp 4605 4610
imp 4601 4611
+ 4510 1
= 4613 4510
imp 4614 80
all 4615
imp 4616 80
+ 4510 17
+ 4618 1
+ 4510 5
= 4619 4620
imp 4621 80
all 4622
imp 4623 80
imp 99 4624
imp 4617 4625
all 4626
* 1323 216
+ 4628 1
= 4629 103
imp 4630 80
all 4631
imp 4632 80
+ 4628 17
+ 4634 1
= 4635 126
imp 4636 80
all 4637
imp 4638 80
imp 99 4639
imp 4633 4640
all 4641
all 4642
spec 135 222 963
spec 4643 222 4644
spec 4627 237 4645
spec 4612 214 4646
spec 83 222 963
mp 4596 4647 4648
mp 221 4649 963
mp 4559 4591 4650
mp 4538 4553 4651
+ 4297 1
= 4653 4298
imp 4654 80
all 4655
imp 4656 80
= 4530 4297
imp 4658 80
all 4659
imp 4660 80
= 4544 4493
imp 4662 80
all 4663
imp 4664 80
+ 4493 1
= 4666 5
imp 4667 80
all 4668
imp 4669 80
imp 4670 4548
imp 4665 4671
+ 4510 662
+ 4673 1
= 4674 17
imp 4675 80
all 4676
imp 4677 80
= 4674 5
imp 4679 80
all 4680
imp 4681 80
imp 99 4682
imp 4678 4683
all 4684
spec 116 4551 963
spec 4685 225 4686
spec 4672 226 4687
* 217 159
+ 4689 1
= 4690 4297
imp 4691 80
all 4692
imp 4693 80
= 4530 4689
imp 4695 80
all 4696
imp 4697 80
* 556 237
= 4544 4699
imp 4700 80
all 4701
imp 4702 80
+ 4699 1
= 4704 5
imp 4705 80
all 4706
imp 4707 80
imp 4708 4548
imp 4703 4709
* 214 6
spec 4685 4711 4686
spec 4710 225 4712
= 4551 4711
= 4529 1
imp 4715 4548
spec 101 4551 963
spec 4716 4711 4717
= 1 4689
mulS 214 5
law 4720
refl 4711
law 4722
subst 4719 4711 4551 4721 4723
mp 4714 4718 4724
mp 4698 4713 4725
= 1913 217
imp 4727 80
all 4728
imp 4729 80
= 3715 556
imp 4731 80
all 4732
imp 4733 80
= 4704 557
imp 4735 80
all 4736
imp 4737 80
imp 978 4738
imp 4734 4739
= 4387 662
imp 4741 80
all 4742
imp 4743 80
* 662 17
+ 4745 1
= 4746 1221
imp 4747 80
all 4748
imp 4749 80
imp 99 4750
imp 4744 4751
all 4752
+ 1323 1
= 4754 103
imp 4755 80
all 4756
imp 4757 80
* 1323 17
+ 4759 1
= 4760 139
imp 4761 80
all 4762
imp 4763 80
imp 99 4764
imp 4758 4765
all 4766
all 4767
spec 148 214 963
spec 4768 214 4769
spec 4753 6 4770
spec 4740 1 4771
spec 83 214 963
mp 4730 4772 4773
mp 177 4774 963
mp 4694 4726 4775
mp 4661 4688 4776
= 226 226
spec 4655 17 963
mp 4778 4779 4413
intro 4780
mp 4657 4777 4781
mp 4534 4652 4782
mp 4489 4528 4783
= 226 223
= 4298 1
imp 4786 4503
spec 101 226 963
spec 4787 223 4788
= 1 4275
refl 223
law 4791
subst 4790 223 216 963 4792
subst 4786 216 223 4793 963
mp 4785 4789 4794
mp 4485 4784 4795
mp 4479 4480 4796
intro 4797
imp 195 80
spec 212 1 963
spec 211 5 4800
mp 4799 4801 963
mp 177 4798 4802
intro 4803
dne 4804
intro 4805
intro 4806
intro 4807
gen 4808
gen 4809
gen 4810
gen 4811
gen 4812
gen 4813
mp 236 4473 4814
intro 4815
imp 995 80
spec 200 5 2031
imp 112 80
imp 4819 4284
spec 197 5 963
spec 4820 1 4821
mp 191 4822 963
mp 195 4818 4823
imp 2105 112
spec 101 5 963
spec 4825 1 4826
subst 995 1 5 963 1138
mp 95 4827 4828
mp 99 963 4829
intro 4830
mp 4817 4824 4831
intro 4832
gen 4833
gen 4834
mp 213 4816 4835
intro 4836
= 160 17
imp 4838 80
all 4839
imp 4840 80
spec 172 5 963
spec 3140 1 3141
spec 980 5 4843
imp 2105 80
imp 4845 978
imp 112 4846
spec 201 5 963
spec 4847 1 4848
mp 99 4849 963
mp 178 4850 963
mp 177 4844 4851
mp 195 4852 963
mp 4841 4842 4853
intro 4854
dne 4855
intro 4856
intro 4857
gen 4858
gen 4859
mp 206 4837 4860
intro 4861
spec 189 1 963
mp 183 4863 963
= 215 103
imp 4865 80
all 4866
imp 4867 80
spec 4866 1 963
+ 214 5
= 4870 1
= 1 124
refl 126
law 4873
subst 4872 126 17 963 4874
subst 2266 17 126 4875 2268
= 4870 119
subst 3180 5 184 963 3182
+ 51 766
+ 103 184
+ 118 6
= 1 4881
= 4881 1
+ 103 800
+ 118 3091
= 4885 1
+ 51 104
+ 51 2596
= 4888 800
= 119 2082
spec 15 103 963
spec 4890 1 4891
refl 4887
law 4893
subst 4889 104 766 4892 4894
+ 118 800
+ 51 119
= 4896 4897
+ 216 8
+ 5 2321
= 4899 4900
all 4901
spec 34 103 963
spec 4902 51 4903
spec 4898 1 4904
subst 4886 4887 4879 4895 4905
= 4881 119
refl 4880
law 4908
subst 4907 184 800 3168 4909
subst 4883 4884 4879 4906 4910
subst 4882 4880 4879 4911 4909
+ 51 103
+ 4913 1
+ 51 118
+ 4915 5
= 4916 1
+ 4915 1
= 4918 4897
+ 3091 1
+ 51 8
= 4920 4921
all 4922
spec 23 51 963
spec 4923 103 4924
spec 4919 1 4925
subst 4917 4887 4879 4895 4926
= 4870 13
= 214 1
spec 4890 51 4891
= 1 3070
= 3070 1
+ 103 0
s 4933
+ 118 0
s 4935
= 4936 184
add0 103
law 4938
refl 4934
law 4940
subst 4937 4933 103 4939 4941
addS 103 0
law 4943
subst 4932 4934 237 4942 4944
refl 3057
law 4946
subst 4931 3057 237 4945 4947
subst 4929 3057 4913 4930 4948
refl 349
law 4950
subst 4928 237 4913 4949 4951
subst 4871 4914 4879 4927 4952
subst 4871 4879 4880 4912 4953
subst 4877 184 5 4878 4954
subst 4871 126 17 4876 4955
mp 971 4869 4956
intro 4957
mp 4868 963 4958
intro 4959
gen 4960
mp 187 4864 4961
intro 4962
dne 4963
mp 974 963 4964
intro 4965
= 103 104
= 1 4933
add0 17
law 4969
refl 3099
law 4971
subst 4968 3099 17 4970 4972
subst 4967 0 1 3017 4973
subst 2937 25 5 963 4974
mp 37 963 4975
intro 4976
dne 4977
mp 974 963 4978
intro 4979
mp 183 4966 4980
intro 4981
dne 4982
mp 974 963 4983
intro 4984
gen 4985
mp 98 963 4986
intro 4987
dne 4988
intro 4989
intro 4990
gen 4991
gen 4992
mp 202 4862 4993
intro 4994
imp 177 80
= 8 159
imp 4997 80
all 4998
imp 4999 80
imp 4996 5000
all 5001
imp 197 5002
all 5003
imp 88 80
= 8 0
imp 5006 80
all 5007
imp 5008 80
imp 5005 5009
all 5010
ind 197
mp 88 963 986
intro 5013
dne 5014
intro 5015
gen 5016
mp 5011 5012 5017
= 25 237
imp 5019 80
all 5020
imp 5021 80
= 8 214
imp 5023 80
all 5024
imp 5025 80
spec 166 1 963
spec 165 17 5027
imp 2932 80
imp 5029 2936
spec 5030 1 963
= 215 6
imp 5032 80
all 5033
imp 5034 80
imp 2932 5035
spec 166 17 963
spec 5036 1 5037
mp 112 5038 963
subst 3137 184 5 4878 5039
mp 974 963 5040
intro 5041
mp 4819 5031 5042
mp 4284 5028 5043
subst 5026 184 5 4878 5044
mp 5022 963 5045
intro 5046
gen 5047
mp 187 4864 5048
intro 5049
dne 5050
mp 5000 963 5051
intro 5052
= 8 237
imp 5054 80
all 5055
imp 5056 80
spec 88 6 963
subst 5057 0 1 3017 5058
mp 5000 963 5059
intro 5060
mp 183 5053 5061
intro 5062
dne 5063
intro 5064
gen 5065
intro 5066
gen 5067
mp 5004 5018 5068
mp 198 4995 5069
intro 5070
= 184 0
imp 5072 80
= 6 184
imp 5074 80
all 5075
imp 5076 80
imp 5073 5077
imp 189 5078
all 5079
= 0 0
imp 5081 80
= 0 184
imp 5083 80
all 5084
imp 5085 80
imp 5082 5086
ind 189
mp 5081 963 2456
intro 5089
dne 5090
intro 5091
mp 5087 5088 5092
= 184 184
spec 5075 1 963
refl 184
law 5096
mp 5094 5095 5097
intro 5098
intro 5099
intro 5100
gen 5101
mp 5080 5093 5102
mp 190 5071 5103
intro 5104
mp 177 4844 963
spec 101 1 963
spec 100 5 5107
subst 3180 5 1 963 3182
mp 995 5108 5109
mp 195 5106 5110
mp 4841 4842 5111
intro 5112
intro 5113
gen 5114
gen 5115
mp 181 5105 5116
intro 5117
nz 1
law 5119
+ 5 184
= 5121 872
+ 1 6
= 5123 875
= 6 0
imp 5124 5125
+ 1 159
= 5127 13
= 159 5
imp 5128 5129
all 5130
spec 46 184 963
spec 5131 0 5132
spec 5126 5 5133
+ 17 6
= 5135 1
+ 159 5
= 5137 1
= 1 3099
refl 872
law 5140
subst 5139 872 5 3103 5141
subst 5138 5 872 5142 963
+ 51 13
= 1 5137
+ 51 17
+ 5146 5
= 5147 1
+ 51 18
= 5149 800
spec 3094 1 3095
refl 4921
law 5152
subst 5150 8 13 5151 5153
+ 5146 1
+ 51 25
= 5155 5156
spec 4923 5 4924
spec 5157 1 5158
subst 5148 4921 5144 5154 5159
= 5137 13
refl 7
law 5162
subst 5161 6 3091 3113 5163
subst 5138 4920 5144 5160 5164
subst 5145 7 5144 5165 5163
+ 5 800
+ 17 3091
= 5168 1
+ 17 800
= 5170 5156
+ 103 8
+ 5 104
= 5172 5173
all 5174
spec 34 5 963
spec 5175 51 5176
spec 5171 1 5177
subst 5169 4921 5144 5154 5178
= 5135 25
refl 5121
law 5181
subst 5180 184 800 3168 5182
subst 5136 5167 5144 5179 5183
subst 5136 5144 7 5166 5184
subst 5136 7 872 5143 5185
mp 5122 5134 5186
mp 5072 5120 5187
mp 80 963 5188
intro 5189
gen 5190
mp 170 963 5191
intro 5192
dne 5193
intro 5194
gen 5195
mp 173 5118 5196
intro 5197
spec 3125 1 963
+ 237 5
= 5200 184
subst 2906 25 5 963 2908
subst 3180 5 25 5202 3182
= 5200 1
+ 51 42
s 25
s 126
= 1 5207
= 5207 1
+ 42 51
+ 763 51
= 5211 1
+ 1 5146
= 5167 4921
spec 34 1 963
spec 33 51 5215
spec 5214 17 5216
+ 1 3028
+ 5 3057
= 5219 8
= 104 766
spec 15 17 963
spec 5221 51 5222
refl 5218
law 5224
subst 5220 3028 5146 5223 5225
+ 763 1
= 5227 5173
spec 23 1 963
spec 22 17 5229
spec 5228 51 5230
subst 5212 5218 5213 5226 5231
subst 5212 5213 5205 5217 5232
s 42
= 1 5211
+ 42 0
s 5236
+ 763 0
s 5238
= 5239 184
add0 42
law 5241
refl 5237
law 5243
subst 5240 5236 42 5242 5244
addS 42 0
law 5246
subst 5212 5237 5234 5245 5247
refl 5210
law 5249
subst 5235 5210 5234 5248 5250
= 5207 184
spec 5221 1 5222
refl 5206
law 5254
subst 5252 25 42 5253 5255
subst 5209 5234 5210 5251 5256
subst 5209 5210 5205 5233 5257
subst 5208 5206 5205 5258 5255
+ 4913 5
= 5260 1
+ 51 126
= 5262 800
refl 5156
law 5264
subst 5263 25 42 5253 5265
= 4914 4887
spec 4923 17 4924
spec 5267 1 5268
subst 5261 5156 5205 5266 5269
= 5200 13
= 237 1
= 1 3057
= 3057 1
= 4934 184
refl 3100
law 5276
subst 5275 3099 17 4970 5277
addS 17 0
law 5279
subst 5274 3100 159 5278 5280
refl 3028
law 5282
subst 5273 3028 159 5281 5283
subst 5272 3028 5146 5223 5284
refl 160
law 5286
subst 5271 159 5146 5285 5287
subst 5204 5155 5205 5270 5288
subst 5204 5205 5206 5259 5289
subst 5201 25 5 5203 5290
mp 161 5199 5291
intro 5292
mp 3127 963 5293
intro 5294
gen 5295
mp 98 963 5296
intro 5297
dne 5298
intro 5299
gen 5300
gen 5301
mp 167 5198 5302
intro 5303
+ 104 5
= 5305 18
= 3035 104
= 2596 103
imp 5307 5308
+ 216 17
+ 5310 1
= 5311 8
= 5310 5
imp 5312 5313
all 5314
spec 40 104 963
spec 5315 17 5316
spec 5309 5 5317
+ 2596 17
= 5319 1
+ 1 763
+ 124 5
= 1 5322
= 5322 1
+ 2573 5
= 5325 1
+ 5 766
spec 5175 1 5176
spec 32 103 5328
+ 17 2596
= 5330 25
refl 5173
law 5332
subst 5331 104 766 4892 5333
+ 2573 1
+ 17 119
= 5335 5336
= 150 5172
all 5338
spec 23 5 963
spec 5339 103 5340
spec 5337 1 5341
subst 5326 5173 5327 5334 5342
subst 5326 5327 5321 5329 5343
= 5322 13
spec 4890 5 4891
refl 150
law 5347
subst 5345 126 763 5346 5348
subst 5324 5227 5321 5344 5349
subst 5323 150 5321 5350 5348
+ 766 5
+ 2079 17
= 5353 1
+ 1 126
+ 5 124
= 5356 8
refl 5355
law 5358
subst 5357 126 763 5346 5359
+ 2079 1
+ 5 119
= 5361 5362
spec 22 103 5229
spec 5363 5 5364
subst 5354 5355 5321 5360 5365
= 5319 42
refl 5305
law 5368
subst 5367 104 766 4892 5369
subst 5320 5352 5321 5366 5370
subst 5320 5321 150 5351 5371
subst 5320 150 18 963 5372
mp 5306 5318 5373
mp 105 2946 5374
intro 5375
mp 123 963 5376
intro 5377
gen 5378
mp 153 963 5379
intro 5380
dne 5381
intro 5382
gen 5383
gen 5384
gen 5385
mp 158 5304 5386
intro 5387
* 216 103
+ 5389 1
= 5390 137
imp 5391 80
all 5392
imp 5393 80
* 555 118
+ 5395 1
= 5396 5389
imp 5397 80
all 5398
imp 5399 80
* 5 103
* 118 1
+ 5401 5402
+ 5389 5403
= 5404 137
spec 5398 5403 963
* 17 118
+ 5407 61
+ 5395 5408
* 1 103
= 5409 5410
+ 555 17
= 1 5412
refl 2593
law 5414
subst 5413 2593 118 963 5415
subst 4232 118 2593 5416 4234
* 5412 5
+ 5407 5418
+ 5395 5419
* 5412 1
= 5420 5421
subst 2266 17 104 2967 2268
= 5420 1
* 1 216
* 103 216
+ 5401 5426
+ 5425 5427
+ 61 5428
* 2593 104
* 5412 2596
= 1 5431
= 5431 1
* 2730 766
+ 17 555
* 5435 2079
= 5436 1
+ 61 5401
+ 5425 5426
+ 5438 5439
* 5 17
+ 5441 5407
* 5 555
* 118 555
+ 5443 5444
+ 5442 5445
= 5446 1
+ 5401 5439
+ 61 5448
+ 5407 5445
+ 5441 5450
+ 5441 1
= 5451 5452
+ 5443 1
+ 5407 5454
+ 5407 1
+ 5443 5456
= 5455 5457
+ 5426 8
+ 5426 1
+ 5 5460
= 5459 5461
all 5462
spec 34 5401 963
spec 5463 5425 5464
spec 5458 5426 5465
refl 5449
law 5467
subst 5453 5448 5428 5466 5468
+ 5442 1
+ 5441 5456
= 5470 5471
* 17 103
+ 5473 5
+ 5474 1
+ 5473 8
= 5475 5476
all 5477
spec 23 61 963
spec 5478 5401 5479
spec 5472 5439 5480
subst 5447 5449 5429 5469 5481
* 5 766
* 216 766
+ 5483 5484
* 17 2079
* 555 2079
+ 5486 5487
= 5488 1
+ 5438 5484
+ 5442 5487
= 5491 5470
= 5487 1
* 216 1
+ 5494 5389
* 555 5
+ 5496 5395
= 5497 1
+ 5425 5389
+ 5443 5395
= 5500 5454
* 555 1
* 1 555
= 5502 5503
spec 63 216 963
spec 5504 103 5505
refl 5499
law 5507
subst 5501 5389 5426 5506 5508
+ 1 5395
= 5497 5510
spec 5504 1 5505
refl 5495
law 5513
subst 5511 5494 5425 5512 5514
subst 5498 5499 5439 5509 5515
* 555 8
+ 5496 5502
= 5517 5518
* 572 8
* 572 5
* 572 1
+ 5521 5522
= 5520 5523
all 5524
spec 71 216 963
spec 5525 1 5526
spec 5519 103 5527
subst 5493 5495 5439 5516 5528
refl 5490
law 5530
subst 5492 5484 5439 5529 5531
+ 1 5487
= 5488 5533
= 5486 1
+ 56 5401
+ 66 5407
+ 1 5407
= 5537 5538
* 1 17
= 67 5540
spec 63 5 963
spec 5541 1 5542
refl 5536
law 5544
subst 5539 56 61 5543 5545
* 103 8
+ 139 2015
= 5547 5548
all 5549
spec 71 5 963
spec 5550 1 5551
spec 69 103 5552
subst 5535 5536 5438 5546 5553
refl 5485
law 5555
subst 5534 5483 5438 5554 5556
subst 5489 5490 5440 5532 5557
* 5435 1
+ 67 5502
= 5559 5560
* 126 1
+ 2015 56
= 5562 5563
all 5564
spec 77 5 963
spec 5565 216 5566
spec 5561 766 5567
subst 5437 5485 5440 5558 5568
subst 5437 5440 5429 5482 5569
* 2730 104
* 5435 2596
= 5572 5559
refl 5571
law 5574
subst 5573 104 766 4892 5575
* 1 2596
= 5431 5577
+ 1 555
= 2330 5579
spec 15 216 963
spec 5580 5 5581
refl 5430
law 5583
subst 5578 2593 2730 5582 5584
subst 5433 5571 5434 5576 5585
subst 5433 5434 5429 5570 5586
subst 5432 5430 5429 5587 5584
+ 5425 5401
+ 61 5589
+ 5426 5590
+ 5443 5407
+ 5441 5592
+ 5444 5593
= 5594 1
+ 5426 5589
+ 61 5596
+ 5444 5592
+ 5441 5598
= 5599 5452
= 5598 1
+ 5426 5401
+ 5425 5602
+ 5444 5407
+ 5443 5604
= 5605 5454
+ 5444 1
+ 1 5444
= 5607 5608
spec 15 5426 963
spec 5609 5401 5610
refl 5603
law 5612
subst 5606 5602 5427 5611 5613
+ 5444 5454
+ 5443 5607
= 5615 5616
* 216 572
+ 5618 8
+ 5618 1
+ 5 5620
= 5619 5621
all 5622
spec 34 5426 963
spec 5623 5425 5624
spec 5617 5401 5625
subst 5601 5603 5428 5614 5626
refl 5597
law 5628
subst 5600 5596 5428 5627 5629
+ 5444 5452
+ 5441 5607
= 5631 5632
spec 5623 61 5624
spec 5633 5589 5634
subst 5595 5597 5429 5630 5635
* 2593 1
+ 5401 5637
+ 5426 5638
+ 5444 5419
= 5640 5607
= 5419 1
+ 61 5425
+ 5401 5643
+ 5441 5443
+ 5407 5645
= 5646 1
+ 5401 5425
+ 61 5648
+ 5407 5443
+ 5441 5650
= 5651 5452
= 5456 5538
spec 15 5401 963
spec 5653 5425 5654
refl 5649
law 5656
subst 5652 5648 5589 5655 5657
+ 5407 5452
= 5659 5471
spec 5463 61 5464
spec 5660 5425 5661
subst 5647 5649 5590 5658 5662
= 5419 5456
= 5418 1
* 2730 1
* 5435 5
= 5667 1
+ 56 5494
+ 66 5496
= 5670 1
+ 61 5494
+ 5441 5496
= 5673 5452
refl 5672
law 5675
subst 5674 5494 5425 5512 5676
+ 1 5496
= 5670 5678
refl 5669
law 5680
subst 5679 56 61 5543 5681
subst 5671 5672 5643 5677 5682
spec 5561 1 5567
subst 5668 5669 5643 5683 5684
= 5418 61
refl 5637
law 5687
subst 5686 2593 2730 5582 5688
subst 5665 5666 5643 5685 5689
refl 5638
law 5691
subst 5664 5637 5643 5690 5692
subst 5642 5644 5590 5663 5693
refl 5639
law 5695
subst 5641 5638 5590 5694 5696
+ 1 5419
= 5420 5698
+ 5389 5638
refl 5700
law 5701
subst 5699 5389 5426 5506 5702
subst 5424 5639 5591 5697 5703
subst 5424 5591 5429 5636 5704
subst 5424 5429 5430 5588 5705
subst 5422 104 17 5423 5706
subst 5411 2593 118 5417 5707
mp 5405 5406 5708
intro 5709
mp 5400 963 5710
intro 5711
gen 5712
mp 107 963 5713
intro 5714
dne 5715
mp 5394 963 5716
intro 5717
gen 5718
mp 122 963 5719
intro 5720
dne 5721
intro 5722
intro 5723
gen 5724
gen 5725
gen 5726
gen 5727
mp 149 5388 5728
intro 5729
+ 216 103
+ 5731 1
= 5732 124
imp 5733 80
all 5734
imp 5735 80
+ 555 118
+ 5737 1
= 5738 5731
imp 5739 80
all 5740
imp 5741 80
+ 5731 8
= 5743 124
spec 5740 8 963
+ 5737 18
= 5746 766
+ 5412 1
= 5746 5748
= 5746 1
+ 5 2576
+ 1 5751
+ 2593 104
+ 5412 2596
= 1 5754
= 5754 1
+ 2730 766
+ 5435 2079
= 5758 1
+ 1 2576
+ 5 5760
spec 32 2576 5328
+ 216 766
+ 5 5763
+ 555 2079
+ 17 5765
= 5766 25
= 5765 1
+ 1 5731
+ 5 5737
= 5770 8
spec 5580 103 5581
refl 5769
law 5773
subst 5771 5731 2576 5772 5774
+ 555 8
+ 5 2330
= 5776 5777
+ 572 8
+ 5 3669
= 5779 5780
all 5781
spec 34 216 963
spec 5782 1 5783
spec 5778 103 5784
subst 5768 5769 5760 5775 5785
refl 5764
law 5787
subst 5767 5763 5760 5786 5788
+ 5435 1
+ 17 2330
= 5790 5791
spec 5339 216 5340
spec 5792 766 5793
subst 5759 5764 5761 5789 5794
subst 5759 5761 5752 5762 5795
+ 2730 104
+ 5435 2596
= 5798 5790
refl 5797
law 5800
subst 5799 104 766 4892 5801
+ 1 2596
= 5754 5803
refl 5753
law 5805
subst 5804 2593 2730 5582 5806
subst 5756 5797 5757 5802 5807
subst 5756 5757 5752 5796 5808
subst 5755 5753 5752 5809 5806
+ 2576 13
+ 2582 400
= 5812 1
+ 1 2730
+ 103 5814
+ 5 5435
+ 118 5816
= 5817 1
+ 103 2730
+ 1 5819
+ 118 5435
+ 5 5821
= 5822 8
+ 118 25
= 5824 5336
spec 4902 5 4903
spec 5825 216 5826
refl 5820
law 5828
subst 5823 5819 5751 5827 5829
+ 118 8
= 5831 5362
spec 4902 1 4903
spec 5832 2730 5833
subst 5818 5820 5752 5830 5834
+ 216 13
+ 103 5836
+ 555 400
+ 118 5838
= 5839 119
= 5838 1
+ 1 2593
+ 5 5412
= 5843 8
refl 5842
law 5845
subst 5844 2593 2730 5582 5846
spec 5778 5 5784
subst 5841 5842 5814 5847 5848
refl 5837
law 5850
subst 5840 5836 5814 5849 5851
+ 2582 1
+ 118 2330
= 5853 5854
+ 2593 1
= 5856 4899
all 5857
spec 23 103 963
spec 5858 216 5859
spec 5855 13 5860
subst 5813 5837 5815 5852 5861
subst 5813 5815 5752 5835 5862
+ 2576 8
+ 2582 18
= 5865 5853
refl 5864
law 5867
subst 5866 8 13 5151 5868
+ 1 18
= 5746 5870
refl 5743
law 5872
subst 5871 5731 2576 5772 5873
subst 5750 5864 5811 5869 5874
subst 5750 5811 5752 5863 5875
subst 5750 5752 5753 5810 5876
subst 5749 104 17 5423 5877
subst 5747 2593 118 5417 5878
mp 5744 5745 5879
intro 5880
mp 5742 963 5881
intro 5882
gen 5883
mp 107 963 5884
intro 5885
dne 5886
mp 5736 963 5887
intro 5888
gen 5889
mp 122 963 5890
intro 5891
dne 5892
intro 5893
intro 5894
gen 5895
gen 5896
gen 5897
gen 5898
mp 136 5730 5899
intro 5900
= 2321 103
imp 5902 80
all 5903
imp 5904 80
= 5831 17
spec 5903 8 963
+ 216 18
= 5908 1
= 5908 13
= 1 5310
refl 2596
law 5912
subst 5911 2596 103 963 5913
refl 103
law 5915
subst 1874 103 2596 5914 5916
+ 1 2079
+ 5310 5
= 1 5919
= 5919 1
+ 2579 5
= 5922 1
+ 5 2082
spec 32 118 5328
+ 17 2593
= 5926 25
= 2321 2627
spec 15 118 963
spec 5928 1 5929
refl 5362
law 5931
subst 5927 119 2082 5930 5932
+ 2579 1
+ 17 2321
= 5934 5935
spec 5339 118 5340
spec 5936 1 5937
subst 5923 5362 5924 5933 5938
subst 5923 5924 5918 5925 5939
= 5919 13
spec 5928 5 5929
refl 3035
law 5943
subst 5941 2596 2079 5942 5944
subst 5921 5361 5918 5940 5945
subst 5920 3035 5918 5946 5944
+ 118 13
+ 216 400
= 5949 1
+ 5 5310
= 5951 8
refl 5803
law 5953
subst 5952 2596 2079 5942 5954
all 5778
spec 34 118 963
spec 5956 1 5957
spec 4901 5 5958
subst 5950 5803 5918 5955 5959
= 5908 2321
refl 5831
law 5962
subst 5961 8 13 5151 5963
subst 5909 5948 5918 5960 5964
subst 5909 5918 3035 5947 5965
subst 5910 2596 103 5917 5966
subst 5909 104 17 5423 5967
mp 5906 5907 5968
intro 5969
mp 5905 963 5970
intro 5971
gen 5972
mp 107 963 5973
intro 5974
dne 5975
mp 3043 963 5976
intro 5977
gen 5978
mp 107 963 5979
intro 5980
dne 5981
intro 5982
intro 5983
gen 5984
gen 5985
gen 5986
mp 117 5901 5987
intro 5988
spec 97 0 963
= 3099 1
subst 5991 5 1 963 3103
mp 873 5990 5992
intro 5993
intro 5994
gen 5995
gen 5996
mp 102 5989 5997
intro 5998
= 3069 184
spec 91 51 963
= 1 6
subst 6002 184 800 3168 5097
subst 3156 800 184 6003 3152
mp 6000 6001 6004
intro 6005
gen 6006
mp 94 5999 6007
intro 6008
spec 86 1 963
spec 3 1 963
mp 3 6010 6011
intro 6012
gen 6013
mp 89 6009 6014
intro 6015
= 875 1
spec 81 0 963
mp 6017 6018 3160
intro 6019
gen 6020
mp 84 6016 6021
intro 6022
* 2904 5
= 6024 1
* 1 18
* 5 2904
= 6027 1
+ 5540 61
+ 5401 5441
= 6030 1
+ 67 61
+ 139 5441
+ 139 1
= 6033 6034
spec 63 1 963
spec 62 5 6036
refl 6032
law 6038
subst 6035 61 56 6037 6039
+ 1 5441
= 6030 6041
spec 62 17 6036
refl 6029
law 6044
subst 6042 5540 67 6043 6045
subst 6031 6032 74 6040 6046
* 5 104
+ 5401 56
= 6048 6049
spec 71 1 963
spec 70 17 6051
spec 6050 5 6052
subst 6028 6029 74 6047 6053
* 2904 1
* 1 2904
= 6055 6056
spec 63 18 963
spec 6057 1 6058
subst 6025 6026 74 6054 6059
gen 6060
gen 6061
gen 6062
mp 78 6023 6063
intro 6064
* 17 5121
* 17 184
+ 66 6067
= 6066 6068
imp 69 6069
all 6070
* 5 875
* 5 0
+ 56 6073
= 6072 6074
ind 69
* 17 872
= 6077 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 6081 6082
* 17 0
= 1 6084
refl 6073
law 6086
subst 6085 6073 0 3019 6087
refl 6080
law 6089
subst 6083 0 6073 6088 6090
= 1 6081
add0 56
law 6093
subst 6092 6080 56 6094 6090
subst 6079 6080 6074 6091 6095
= 6077 67
refl 6072
law 6098
subst 6097 875 1 3160 6099
subst 6078 56 6074 6096 6100
mp 6075 6076 6101
* 103 5135
= 6103 1
* 17 9
s 18
* 103 6106
= 6107 1
+ 65 17
* 103 18
+ 6110 103
= 6111 1
+ 68 17
* 103 17
+ 6114 139
+ 6115 103
= 6116 1
+ 67 17
+ 66 6118
+ 139 103
+ 6114 6120
+ 6114 1
= 6121 6122
* 103 6
= 1 6124
mulS 17 1
law 6126
refl 6067
law 6128
subst 6125 6067 6118 6127 6129
refl 6119
law 6131
subst 6123 6118 6067 6130 6132
+ 6115 1
+ 6114 6034
= 6134 6135
* 118 103
+ 6137 5
+ 6138 1
+ 6137 8
= 6139 6140
all 6141
spec 23 66 963
spec 6142 67 6143
spec 6136 17 6144
subst 6117 6119 6068 6133 6145
= 6111 766
refl 6109
law 6148
subst 6147 65 68 963 6149
subst 6112 6113 6068 6146 6150
mulS 17 8
law 6152
subst 6108 6109 6068 6151 6153
= 6103 2015
addS 5 1
law 6156
refl 6066
law 6158
subst 6155 5121 9 6157 6159
subst 6104 6105 6068 6154 6160
intro 6161
gen 6162
mp 6071 6102 6163
gen 6164
gen 6165
mp 72 6065 6166
intro 6167
* 5 184
* 184 5
= 6169 6170
imp 62 6171
all 6172
* 1 0
= 6174 48
ind 62
= 6073 1
* 0 5
= 1 6178
refl 48
law 6180
subst 6179 48 0 3184 6181
mul0 1
law 6183
subst 6177 0 48 6182 6184
mp 6175 6176 6185
* 17 6
= 6187 1
+ 56 5
+ 66 17
= 6190 1
+ 61 5
* 6 17
= 1 6193
spec 59 1 963
spec 58 5 6195
refl 6170
law 6197
subst 6194 6170 6192 6196 6198
= 6190 42
refl 6189
law 6201
subst 6200 56 61 963 6202
subst 6191 6192 6170 6199 6203
mulS 5 1
law 6205
subst 6188 6189 6170 6204 6206
intro 6207
gen 6208
mp 6173 6186 6209
gen 6210
mp 64 6168 6211
intro 6212
* 6 184
+ 6169 184
= 6214 6215
imp 58 6216
all 6217
* 184 0
+ 6174 0
= 6219 6220
ind 58
* 6 0
= 6223 1
+ 6073 0
= 1 6225
add0 6174
law 6227
refl 6220
law 6229
subst 6226 6220 6174 6228 6230
= 1 6073
refl 6174
law 6233
subst 6232 6174 0 6184 6234
subst 2426 6174 6220 6231 6235
mul0 184
law 6237
subst 6224 0 6220 6236 6238
mp 6221 6222 6239
* 159 6
= 6241 1
+ 55 6
* 159 5
+ 6244 159
= 6245 1
+ 57 6
+ 66 5
+ 6248 159
= 6249 1
+ 57 5
s 6251
+ 6248 17
s 6253
= 6254 1
+ 6189 1
s 6256
+ 6190 5
s 6258
= 6259 1
+ 6189 184
+ 6190 6
= 6262 5123
= 1 6187
refl 6169
law 6265
subst 6264 6169 6189 6206 6266
refl 6261
law 6268
subst 6263 6189 6169 6267 6269
= 1 6262
addS 6189 1
law 6272
subst 6271 6261 6257 6273 6269
subst 6260 6261 6215 6270 6274
= 6254 184
+ 6248 1
+ 6082 5
= 6277 6278
+ 6114 5
+ 6280 1
+ 6122 5
= 6281 6282
all 6283
spec 29 56 963
spec 6284 1 6285
spec 6279 5 6286
refl 6252
law 6288
subst 6276 6251 6256 6287 6289
subst 6255 6257 6215 6275 6290
addS 57 5
law 6292
subst 6250 6252 6215 6291 6293
= 6245 5127
refl 6243
law 6296
subst 6295 55 57 963 6297
subst 6246 6247 6215 6294 6298
mulS 6 1
law 6300
subst 6242 6243 6215 6299 6301
intro 6302
gen 6303
mp 6218 6240 6304
gen 6305
mp 60 6213 6306
intro 6307
* 51 184
= 6309 184
imp 53 6310
all 6311
* 51 0
= 6313 0
ind 53
mul0 51
law 6316
mp 6314 6315 6317
* 51 6
= 6319 1
+ 52 51
+ 334 51
= 6322 1
+ 52 0
s 6324
+ 334 0
s 6326
= 6327 1
s 52
= 335 184
refl 6329
law 6331
subst 6330 52 1 963 6332
= 6327 184
add0 52
law 6335
refl 6325
law 6337
subst 6334 6324 52 6336 6338
subst 6328 6329 184 6333 6339
addS 52 0
law 6341
subst 6323 6325 184 6340 6342
mulS 51 1
law 6344
subst 6320 6321 184 6343 6345
intro 6346
gen 6347
mp 6312 6318 6348
mp 54 6308 6349
intro 6350
* 0 184
= 6352 0
imp 49 6353
all 6354
* 0 0
= 6356 0
ind 49
mul0 0
law 6359
mp 6357 6358 6360
* 0 6
= 6362 1
+ 48 0
+ 6178 0
= 6365 1
add0 48
law 6367
subst 6366 48 0 963 6368
mulS 0 1
law 6370
subst 6363 6364 0 6369 6371
intro 6372
gen 6373
mp 6355 6361 6374
mp 50 6351 6375
intro 6376
= 104 25
imp 6378 2557
= 119 8
= 118 5
imp 6380 6381
all 6382
spec 40 17 963
spec 6383 5 6384
spec 6379 1 6385
spec 14 5 3151
subst 764 13 8 6387 963
subst 2918 42 8 6388 5253
mp 36 6386 6389
intro 6390
gen 6391
gen 6392
gen 6393
mp 47 6377 6394
intro 6395
+ 17 184
= 6397 5121
imp 6398 37
imp 38 6399
all 6400
= 872 875
imp 6402 95
ind 38
subst 5991 875 1 3160 963
subst 2105 872 1 6405 5142
intro 6406
mp 6403 6404 6407
= 5206 9
inj 25 8
law 6410
+ 103 6
= 6412 1
subst 6413 5121 9 6157 963
= 1 6412
addS 17 1
law 6416
refl 6397
law 6418
subst 6415 6397 5206 6417 6419
subst 5209 6397 9 6414 6420
mp 6409 6411 6421
mp 36 963 6422
intro 6423
intro 6424
gen 6425
mp 6401 6408 6426
gen 6427
gen 6428
mp 41 6396 6429
intro 6430
+ 103 18
= 6432 1
+ 2904 5
= 6434 1
+ 400 1
+ 17 103
+ 6437 1
+ 17 104
= 6438 6439
spec 5339 17 5340
spec 6440 1 6441
= 6434 13
spec 5221 5 5222
refl 19
law 6445
subst 6443 18 400 6444 6446
subst 6435 6436 31 6442 6447
= 1 6434
+ 2904 1
+ 103 25
= 6450 6451
= 3035 5831
all 6453
spec 23 17 963
spec 6454 5 6455
spec 6452 1 6456
subst 6449 19 20 6457 6446
subst 6433 19 31 6448 6458
gen 6459
gen 6460
gen 6461
mp 35 6431 6462
intro 6463
+ 17 13
+ 126 17
= 1 6466
spec 6454 1 6455
spec 5338 5 6468
refl 26
law 6470
subst 6467 26 6465 6469 6471
= 6432 104
refl 20
law 6474
subst 6473 8 13 5151 6475
subst 6433 6465 26 6472 6476
subst 6435 20 26 6477 6457
gen 6478
gen 6479
gen 6480
mp 30 6464 6481
intro 6482
+ 18 184
+ 17 5121
= 6484 6485
imp 21 6486
all 6487
+ 8 0
+ 5 875
= 6489 6490
ind 21
+ 18 0
= 6493 1
= 1 872
refl 875
law 6496
subst 6495 875 1 3160 6497
refl 8
law 6499
subst 2896 1 875 6498 6500
add0 8
law 6502
subst 6494 8 6490 6501 6503
mp 6491 6492 6504
+ 2904 6
= 6506 1
s 19
s 6434
= 6509 1
s 20
s 6432
= 6512 1
+ 17 9
+ 103 6106
= 6515 104
= 1 5135
subst 6517 5121 9 6157 5182
refl 6514
law 6519
subst 6516 9 5121 6518 6520
= 1 6515
addS 17 8
law 6523
subst 6522 6514 6511 6524 6520
subst 6513 6514 6485 6521 6525
= 6509 184
refl 6508
law 6528
subst 6527 19 20 963 6529
subst 6510 6511 6485 6526 6530
addS 18 1
law 6532
subst 6507 6508 6485 6531 6533
intro 6534
gen 6535
mp 6488 6505 6536
gen 6537
gen 6538
mp 24 6483 6539
intro 6540
+ 184 5
= 5121 6542
imp 14 6543
all 6544
= 875 2
ind 14
+ 0 5
= 1 6548
refl 2
law 6550
subst 6549 2 1 6011 6551
subst 873 1 2 6552 3160
mp 6546 6547 6553
= 6106 1
s 13
+ 6 17
= 1 6557
spec 11 1 963
spec 10 5 6559
refl 6542
law 6561
subst 6558 6542 6556 6560 6562
= 6106 184
refl 9
law 6565
subst 6564 8 13 963 6566
subst 6555 6556 6542 6563 6567
subst 5136 9 6542 6568 6157
intro 6569
gen 6570
mp 6545 6554 6571
gen 6572
mp 16 6541 6573
intro 6574
+ 6 184
s 5121
= 6576 6577
imp 10 6578
all 6579
+ 184 0
= 6581 3157
ind 10
+ 6 0
= 6584 1
subst 5074 1 875 6498 5097
add0 184
law 6587
subst 6585 184 3157 6586 6588
mp 6582 6583 6589
+ 159 6
= 6591 1
s 7
s 5137
= 6594 1
s 9
s 6106
= 6597 184
refl 6596
law 6599
subst 6598 9 5121 6518 6600
= 6594 184
refl 6593
law 6603
subst 6602 7 9 963 6604
subst 6595 6596 6577 6601 6605
addS 6 1
law 6607
subst 6592 6593 6577 6606 6608
intro 6609
gen 6610
mp 6580 6590 6611
gen 6612
mp 12 6575 6613
intro 6614
+ 0 184
= 6616 184
imp 3 6617
all 6618
+ 0 0
= 6620 0
ind 3
add0 0
law 6623
mp 6621 6622 6624
+ 0 6
= 6626 1
s 2
s 6548
= 6629 184
refl 6628
law 6631
subst 6630 2 1 963 6632
addS 0 1
law 6634
subst 6627 6628 184 6633 6635
intro 6636
gen 6637
mp 6619 6625 6638
mp 4 6615 6639"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n2) * n1))) + n11)) → False)) → False) → False)) → False) → (((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)) → False)) → False) → False)) → False) → (((((n6 + 0) = n7) → False) → ((n7 + 0) = n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)) → False)) → False) → False)) → False) → (((((n6 + 0) = n7) → False) → ((n7 + 0) = n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))) → ((n4 = 0) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n2) * n1))) + n11)))) ∧ ((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → (((((n4 = 0) → False) → (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)))) ∧ ((((n6 + 0) = n7) → False) → ((n7 + 0) = n6)))))) → False)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)))) ∧ ((((n6 + 0) = n7) → False) → ((n7 + 0) = n6)))))) → False))) ∧ (n4 = 0))) → False))))))) :=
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
