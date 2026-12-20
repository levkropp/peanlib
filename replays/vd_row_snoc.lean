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
v n4
s 23
+ 24 3
v n5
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
v n6
= 44 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 3
v n3
s 52
* 53 23
s 54
= 51 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 13
= 26 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
v n12
* 27 69
s 70
= 51 71
imp 72 9
all 73
imp 74 9
v n13
* 3 71
+ 77 13
= 76 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 75 83
imp 84 9
v n11
s 86
* 87 69
s 88
= 44 89
imp 90 9
all 91
imp 92 9
* 3 89
+ 94 5
= 76 95
imp 96 9
all 97
imp 98 9
imp 99 9
imp 93 100
imp 101 9
+ 5 13
= 103 3
imp 104 9
+ 3 13
= 106 5
imp 105 107
imp 108 9
imp 102 109
imp 110 9
imp 111 9
imp 85 112
imp 113 9
imp 114 9
all 115
imp 116 9
imp 117 9
all 118
imp 119 9
* 13 5
s 121
+ 122 3
s 53
* 124 23
s 125
= 123 126
imp 127 9
all 128
imp 129 9
* 3 126
+ 131 121
= 26 132
imp 133 9
all 134
imp 135 9
imp 136 9
imp 130 137
imp 138 9
imp 139 9
imp 120 140
imp 141 9
imp 142 9
imp 68 143
imp 144 9
imp 145 9
all 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 49 151
all 152
imp 153 9
imp 42 154
imp 155 9
imp 156 9
imp 22 157
imp 158 9
imp 159 9
all 160
imp 161 9
imp 162 9
all 163
imp 164 9
v n7
* 27 166
s 167
= 51 168
imp 169 9
all 170
imp 171 9
v n8
* 3 168
+ 174 13
= 173 175
imp 176 9
all 177
imp 178 9
imp 179 9
imp 172 180
imp 181 9
s 45
* 183 166
s 184
= 44 185
imp 186 9
all 187
imp 188 9
* 3 185
+ 190 5
= 173 191
imp 192 9
all 193
imp 194 9
imp 195 9
imp 189 196
imp 197 9
imp 198 109
imp 199 9
imp 200 9
imp 182 201
imp 202 9
imp 203 9
all 204
imp 205 9
imp 206 9
all 207
imp 208 9
* 23 52
s 210
+ 211 3
s 27
* 213 5
s 214
= 212 215
imp 216 9
all 217
imp 218 9
* 3 215
+ 220 210
= 13 221
imp 222 9
all 223
imp 224 9
imp 225 9
imp 219 226
imp 227 9
= 44 183
imp 229 9
all 230
imp 231 9
imp 232 151
all 233
imp 234 9
imp 228 235
imp 236 9
imp 237 9
imp 22 238
imp 239 9
imp 240 9
all 241
imp 242 9
imp 243 9
all 244
imp 245 9
imp 209 246
imp 165 247
all 248
all 249
all 250
all 251
all 252
all 253"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
* 563 5
s 734
= 562 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 127
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 7 512
imp 749 89
all 750
imp 751 89
v n12
* 563 753
s 754
= 169 755
imp 756 89
all 757
imp 758 89
v n13
* 1 755
+ 761 17
= 760 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 759 767
imp 768 89
v n11
s 770
* 771 753
s 772
= 7 773
imp 774 89
all 775
imp 776 89
* 1 773
+ 778 5
= 760 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 777 784
imp 785 89
+ 5 17
= 787 1
imp 788 89
= 42 5
imp 789 790
imp 791 89
imp 786 792
imp 793 89
imp 794 89
imp 769 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
+ 407 1
s 283
* 805 127
s 806
= 804 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 69
= 364 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
imp 820 89
imp 803 821
imp 822 89
imp 823 89
imp 469 824
imp 825 89
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 752 832
all 833
imp 834 89
imp 748 835
imp 836 89
imp 837 89
imp 733 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
hyp
* 364 127
s 847
+ 848 1
s 512
s 850
* 851 5
s 852
= 849 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 847
= 17 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
s 519
= 7 867
imp 868 89
all 869
imp 870 89
* 563 760
s 872
= 169 873
imp 874 89
all 875
imp 876 89
v n14
* 1 873
+ 879 17
= 878 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 877 885
imp 886 89
s 753
* 888 760
s 889
= 7 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 5
= 878 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
imp 903 792
imp 904 89
imp 905 89
imp 887 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 821
imp 915 89
imp 916 89
imp 469 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 871 925
all 926
imp 927 89
imp 866 928
imp 929 89
imp 930 89
imp 733 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
* 512 364
s 940
+ 941 1
s 867
* 943 5
s 944
= 942 945
imp 946 89
all 947
imp 948 89
* 1 945
+ 950 940
= 17 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 949 956
imp 957 89
s 690
= 7 959
imp 960 89
all 961
imp 962 89
* 563 878
s 964
= 169 965
imp 966 89
all 967
imp 968 89
v n15
* 1 965
+ 971 17
= 970 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 969 977
imp 978 89
s 760
* 980 878
s 981
= 7 982
imp 983 89
all 984
imp 985 89
* 1 982
+ 987 5
= 970 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 986 993
imp 994 89
imp 995 792
imp 996 89
imp 997 89
imp 979 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 821
imp 1007 89
imp 1008 89
imp 469 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 963 1017
all 1018
imp 1019 89
imp 958 1020
imp 1021 89
imp 1022 89
imp 733 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
v n9
s 1032
= 169 1033
imp 1034 89
all 1035
imp 1036 89
= 7 381
imp 1038 89
all 1039
imp 1040 89
* 1 381
+ 1042 5
= 512 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1041 1048
imp 1049 89
imp 1050 325
imp 1037 1051
all 1052
all 1053
imp 1054 89
imp 958 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
s 959
* 1063 5
s 1064
= 665 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 112
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
v n10
s 1079
= 169 1080
imp 1081 89
all 1082
imp 1083 89
imp 528 325
imp 1084 1085
all 1086
all 1087
imp 1088 89
imp 1078 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
= 1032 692
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 689 1102
imp 1103 89
imp 1104 325
imp 683 1105
all 1106
all 1107
imp 1108 89
imp 679 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
all 1117
all 1118
spec 715 5 846
spec 1119 1 1120
spec 713 561 1121
spec 1097 348 1122
* 519 512
s 1124
+ 1125 1
= 1126 1065
imp 1127 89
all 1128
imp 1129 89
+ 1070 1124
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
= 7 1033
imp 1139 89
all 1140
imp 1141 89
* 563 970
s 1143
= 169 1144
imp 1145 89
all 1146
imp 1147 89
v n16
* 1 1144
+ 1150 17
= 1149 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1148 1156
imp 1157 89
s 878
* 1159 970
s 1160
= 7 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 5
= 1149 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 792
imp 1175 89
imp 1176 89
imp 1158 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 821
imp 1186 89
imp 1187 89
imp 469 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1142 1196
all 1197
imp 1198 89
imp 1138 1199
imp 1200 89
imp 1201 89
imp 733 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
* 690 519
s 1211
+ 1212 1
s 1033
* 1214 5
s 1215
= 1213 1216
imp 1217 89
all 1218
imp 1219 89
* 1 1216
+ 1221 1211
= 17 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1220 1227
imp 1228 89
= 7 1080
imp 1230 89
all 1231
imp 1232 89
* 563 1149
s 1234
= 169 1235
imp 1236 89
all 1237
imp 1238 89
v n17
* 1 1235
+ 1241 17
= 1240 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1239 1247
imp 1248 89
s 970
* 1250 1149
s 1251
= 7 1252
imp 1253 89
all 1254
imp 1255 89
* 1 1252
+ 1257 5
= 1240 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1256 1263
imp 1264 89
imp 1265 792
imp 1266 89
imp 1267 89
imp 1249 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 821
imp 1277 89
imp 1278 89
imp 469 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1233 1287
all 1288
imp 1289 89
imp 1229 1290
imp 1291 89
imp 1292 89
imp 733 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
= 112 726
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 724 1306
imp 1307 89
= 112 1131
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1130 1313
imp 1314 89
= 512 462
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 460 1320
imp 1321 89
= 512 813
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 811 1327
imp 1328 89
imp 1329 89
imp 1185 1330
imp 1331 89
imp 1332 89
imp 1322 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1142 1341
all 1342
imp 1343 89
imp 1315 1344
imp 1345 89
imp 1346 89
imp 1308 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
spec 1299 5 846
spec 1350 1 846
* 51 112
s 1355
= 718 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 51
= 127 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
= 216 867
imp 1370 89
all 1371
imp 1372 89
= 216 959
imp 1374 89
all 1375
imp 1376 89
* 51 127
s 1378
= 7 1379
imp 1380 89
all 1381
imp 1382 89
* 1 1379
+ 1384 5
= 364 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
* 51 17
s 1393
= 7 1394
imp 1395 89
all 1396
imp 1397 89
* 1 1394
+ 1399 5
= 112 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1398 1405
imp 1406 89
imp 1392 1407
imp 1377 1408
spec 1053 0 846
spec 1409 51 1410
spec 220 512 846
mp 1373 1411 1412
mp 1369 1413 846
mp 733 846 1414
mp 958 846 846
= 1 519
imp 1417 89
= 7 690
imp 1419 89
all 1420
imp 1421 89
* 283 512
s 1423
= 169 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 17
= 519 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
* 805 512
s 1438
= 804 1439
imp 1440 89
all 1441
imp 1442 89
* 1 1439
+ 1444 69
= 519 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1443 1450
imp 1451 89
imp 1452 89
imp 1006 1453
imp 1454 89
imp 1455 89
imp 1437 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
= 7 1032
imp 1464 89
all 1465
imp 1466 89
* 283 519
s 1468
= 169 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 17
= 690 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
* 805 519
s 1483
= 804 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 69
= 690 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1185 1498
imp 1499 89
imp 1500 89
imp 1482 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1467 1509
spec 1510 1 846
mp 1422 1511 846
* 561 364
s 1513
= 169 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 17
= 512 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
* 850 970
s 1528
= 169 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 17
= 1149 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
imp 1542 1177
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
s 561
* 1551 364
s 1552
= 804 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 69
= 512 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 89
imp 1550 1567
imp 1568 89
imp 1569 89
imp 1527 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
* 563 512
s 1579
= 169 1580
imp 1581 89
all 1582
imp 1583 89
* 1 1580
+ 1585 17
= 519 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
* 867 1149
s 1594
= 169 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 17
= 1240 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
imp 1608 1268
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
s 563
* 1617 512
s 1618
= 804 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 69
= 519 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
imp 1632 89
imp 1616 1633
imp 1634 89
imp 1635 89
imp 1593 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
= 665 1514
imp 1645 89
all 1646
imp 1647 89
+ 1519 112
= 512 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
s 148
+ 1657 1
= 1658 1553
imp 1659 89
all 1660
imp 1661 89
+ 1558 148
= 512 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 89
imp 1550 1671
imp 1672 89
imp 1673 89
imp 1656 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
spec 1642 5 846
spec 1677 1 846
= 665 1080
imp 1682 89
all 1683
imp 1684 89
= 562 771
imp 1686 89
all 1687
imp 1688 89
* 561 519
s 1690
= 7 1691
imp 1692 89
all 1693
imp 1694 89
* 1 1691
+ 1696 5
= 690 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1695 1702
imp 1703 89
= 7 1514
imp 1705 89
all 1706
imp 1707 89
+ 1519 5
= 512 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1708 1714
imp 1715 89
imp 1704 1716
imp 1689 1717
= 169 888
imp 1719 89
all 1720
imp 1721 89
* 168 690
s 1723
= 7 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 5
= 1032 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 528
imp 1722 1738
all 1739
spec 1740 17 846
spec 1718 5 1741
mp 1685 1742 846
mp 1437 1743 846
mp 469 846 1744
mp 1006 846 846
+ 805 1
= 1747 1080
imp 1748 89
all 1749
imp 1750 89
+ 1551 1
= 1752 771
imp 1753 89
all 1754
imp 1755 89
* 1551 519
s 1757
= 7 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 5
= 690 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
= 7 1553
imp 1772 89
all 1773
imp 1774 89
+ 1558 5
= 512 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
imp 1771 1783
imp 1756 1784
spec 1740 168 846
spec 1785 59 1786
= 665 1079
imp 1788 89
all 1789
imp 1790 89
= 562 5
imp 1792 89
all 1793
imp 1794 89
= 1752 6
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
spec 175 168 846
spec 1800 1032 1801
mp 1791 1802 846
mp 1751 1787 1803
mp 1452 1804 846
mp 820 1746 1805
intro 1806
mp 1008 1745 1807
intro 1808
mp 1011 1681 1809
intro 1810
mp 1679 1680 1811
intro 1812
intro 1813
mp 1452 846 846
intro 1815
intro 1816
mp 1454 846 1817
intro 1818
dne 1819
mp 1452 1814 1820
intro 1821
intro 1746
intro 1823
mp 1454 846 1824
intro 1825
dne 1826
mp 1006 1822 1827
intro 1828
mp 1455 846 846
intro 1830
intro 1831
mp 1457 846 1832
intro 1833
dne 1834
mp 1455 1829 1835
intro 1836
mp 1437 846 846
intro 1838
intro 1839
mp 1457 846 1840
intro 1841
dne 1842
mp 1437 1837 1843
intro 1844
mp 1458 1845 846
mp 1644 846 1846
intro 1847
gen 1848
mp 1460 846 1849
intro 1850
dne 1851
mp 1578 846 1852
intro 1853
gen 1854
mp 1463 1512 1855
intro 1856
dne 1857
intro 1858
= 8 690
imp 1860 89
all 1861
imp 1862 89
spec 210 1 846
spec 209 519 1864
spec 252 1 846
spec 251 519 1866
mp 963 1867 846
mp 1863 1865 1868
mp 1418 1869 846
mp 1422 1859 1870
mp 1017 846 1871
intro 1872
= 169 384
imp 1874 89
all 1875
imp 1876 89
* 1 384
+ 1878 17
= 512 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1877 1884
imp 1885 89
* 805 364
s 1887
= 804 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 69
= 512 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 1901 89
imp 1185 1902
imp 1903 89
imp 1904 89
imp 1886 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
= 1 5
refl 1
law 1915
subst 1914 1 519 846 1916
+ 959 1
* 1033 112
s 1919
= 1918 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 690
= 127 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
* 771 760
s 1934
= 169 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 17
= 878 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
imp 1948 906
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
* 690 5
s 1957
+ 1958 1
* 1214 112
s 1960
= 1959 1961
imp 1962 89
all 1963
imp 1964 89
* 1 1961
+ 1966 1957
= 127 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1965 1972
imp 1973 89
imp 1974 89
imp 1956 1975
imp 1976 89
imp 1977 89
imp 1933 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
* 1080 127
s 1984
= 169 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 17
= 364 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
* 888 878
s 1999
= 169 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 17
= 970 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 2013 998
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
s 1080
* 2022 127
s 2023
= 804 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 69
= 364 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2021 2038
imp 2039 89
imp 2040 89
imp 1998 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
spec 2047 512 846
+ 867 1
* 959 17
s 2050
= 2049 2051
imp 2052 89
all 2053
imp 2054 89
* 1 2051
+ 2056 519
= 112 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2055 2062
imp 2063 89
* 1080 753
s 2065
= 169 2066
imp 2067 89
all 2068
imp 2069 89
* 1 2066
+ 2071 17
= 760 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2070 2077
imp 2078 89
+ 5 519
= 2080 1
imp 2081 89
+ 1 519
= 2083 5
imp 2082 2084
imp 2085 89
imp 786 2086
imp 2087 89
imp 2088 89
imp 2079 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
* 1063 17
s 2098
= 1126 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 1124
= 112 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 89
imp 2097 2113
imp 2114 89
imp 2115 89
imp 2064 2116
imp 2117 89
spec 1981 364 846
* 959 127
s 2120
= 2049 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 519
= 364 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
= 1918 959
imp 2135 89
all 2136
imp 2137 89
+ 1033 1
= 2139 1033
imp 2140 89
all 2141
imp 2142 89
* 1033 364
s 2144
= 7 2145
imp 2146 89
all 2147
imp 2148 89
* 1 2145
+ 2150 5
= 512 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
= 7 1920
imp 2159 89
all 2160
imp 2161 89
+ 1925 5
= 127 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2162 2168
imp 2169 89
imp 2158 2170
imp 2143 2171
= 364 643
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 641 2177
imp 2178 89
imp 528 2179
imp 1084 2180
all 2181
spec 2182 519 846
spec 2172 512 2183
spec 92 867 846
mp 2138 2184 2185
mp 2134 2186 846
mp 2064 846 2187
mp 2097 846 846
mp 2112 2189 846
intro 2190
mp 2115 2188 2191
intro 2192
mp 2118 2119 2193
intro 2194
mp 1983 2048 2195
intro 2196
subst 1913 519 1 1917 2197
mp 1017 846 2198
intro 2199
mp 1418 1873 2200
intro 2201
dne 2202
intro 2203
gen 2204
mp 1019 1416 2205
intro 2206
mp 1022 1415 2207
intro 2208
mp 1025 1354 2209
intro 2210
mp 1352 1353 2211
intro 2212
intro 2213
mp 1054 846 846
intro 2215
intro 2216
mp 1056 846 2217
intro 2218
dne 2219
mp 1054 2214 2220
intro 2221
intro 1416
intro 2223
mp 1056 846 2224
intro 2225
dne 2226
mp 958 2222 2227
intro 2228
mp 1057 2229 846
mp 1301 846 2230
intro 2231
gen 2232
mp 1059 846 2233
intro 2234
dne 2235
mp 1210 846 2236
intro 2237
gen 2238
mp 1062 1123 2239
intro 2240
dne 2241
intro 2242
mp 834 846 846
intro 2244
intro 2245
mp 836 846 2246
intro 2247
dne 2248
mp 834 2243 2249
intro 2250
mp 748 846 846
intro 2252
intro 2253
mp 836 846 2254
intro 2255
dne 2256
mp 748 2251 2257
intro 2258
mp 837 846 846
intro 2260
intro 2261
mp 839 846 2262
intro 2263
dne 2264
mp 837 2259 2265
intro 2266
mp 733 846 846
intro 2268
intro 2269
mp 839 846 2270
intro 2271
dne 2272
mp 733 2267 2273
intro 2274
mp 840 2275 846
mp 1031 846 2276
intro 2277
gen 2278
mp 842 846 2279
intro 2280
dne 2281
mp 939 846 2282
intro 2283
gen 2284
mp 845 846 2285
intro 2286
dne 2287
intro 2288
intro 2289
gen 2290
gen 2291
gen 2292
gen 2293
gen 2294
gen 2295
intro 2296
imp 363 268
imp 229 2298
all 2299
+ 364 17
+ 2301 1
= 2302 5
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2300 2307
imp 2308 89
imp 2309 89
imp 229 2310
imp 2311 89
imp 2312 89
all 2313
+ 512 112
+ 2315 1
= 2316 5
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 271 2321
imp 2322 89
imp 2323 89
imp 229 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
spec 281 113 846
spec 2329 5 2330
= 169 519
imp 2332 89
all 2333
imp 2334 89
imp 1737 325
imp 2335 2336
all 2337
all 2338
imp 2339 89
imp 748 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 699 650
imp 683 2349
all 2350
all 2351
imp 2352 89
all 2353
+ 364 1
= 2355 5
imp 2356 89
all 2357
imp 2358 89
= 8 364
imp 2360 89
all 2361
imp 2362 89
imp 2363 268
imp 229 2364
all 2365
+ 512 1
= 2367 5
imp 2368 89
all 2369
imp 2370 89
imp 1737 650
imp 2335 2372
all 2373
all 2374
imp 2375 89
all 2376
imp 2377 89
imp 2371 2378
imp 2366 2379
imp 229 2380
+ 519 1
= 2382 5
imp 2383 89
all 2384
imp 2385 89
* 168 1032
s 2387
= 7 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 5
= 1079 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 650
imp 511 2402
all 2403
all 2404
imp 2405 89
all 2406
imp 2407 89
imp 2386 2408
imp 271 2409
imp 229 2410
all 2411
+ 690 1
= 2413 5
imp 2414 89
all 2415
imp 2416 89
= 770 521
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 518 2422
imp 2423 89
imp 2424 650
imp 511 2425
all 2426
all 2427
imp 2428 89
all 2429
imp 2430 89
imp 2417 2431
imp 271 2432
imp 229 2433
all 2434
all 2435
spec 663 127 846
spec 2436 112 2437
spec 2412 17 2438
spec 2381 1 2439
mp 229 2440 846
mp 2300 2441 846
= 2355 2301
imp 2443 89
all 2444
imp 2445 89
= 2367 2315
imp 2447 89
all 2448
imp 2449 89
imp 2320 2371
imp 2450 2451
= 2382 17
imp 2453 89
all 2454
imp 2455 89
imp 108 2386
imp 2456 2457
all 2458
+ 127 5
spec 125 127 846
spec 2459 2460 2461
spec 2452 1 2462
= 2460 2460
spec 2444 5 846
refl 2460
law 2466
mp 2464 2465 2467
intro 2468
mp 2446 2463 2469
mp 2306 2470 846
mp 2359 2442 2471
+ 563 1
* 850 5
s 2474
= 2473 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 364
= 17 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 169 690
imp 2489 89
all 2490
imp 2491 89
imp 2401 325
imp 2492 2493
all 2494
all 2495
imp 2496 89
imp 2488 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
* 563 112
s 2506
= 562 2507
imp 2508 89
all 2509
imp 2510 89
* 1 2507
+ 2512 127
= 5 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
= 127 1043
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 1041 2525
imp 2526 89
= 112 1043
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 1041 2532
imp 2533 89
imp 2527 2534
imp 2335 2535
all 2536
all 2537
imp 2538 89
imp 2520 2539
imp 2540 89
imp 2541 89
all 2542
imp 2363 416
imp 229 2544
all 2545
= 8 512
imp 2547 89
all 2548
imp 2549 89
imp 2550 497
imp 229 2551
all 2552
* 850 127
s 2554
= 169 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 17
= 5 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
= 364 521
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 518 2573
imp 2574 89
imp 2575 535
imp 2492 2576
all 2577
all 2578
imp 2579 89
imp 2568 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 264 2585
imp 2553 2586
imp 493 2587
imp 264 368
imp 229 2589
all 2590
= 5 1879
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 1877 2596
imp 2597 89
= 512 692
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 689 2603
imp 2604 89
= 112 692
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 689 2610
imp 2611 89
imp 2605 2612
imp 511 2613
all 2614
all 2615
imp 2616 89
imp 2598 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 363 2622
imp 2591 2623
imp 359 2624
all 2625
spec 551 1 846
spec 550 5 2627
spec 2626 112 2628
spec 2588 17 2629
mp 225 2630 846
mp 2546 2631 846
= 2316 17
imp 2633 89
all 2634
imp 2635 89
= 113 2315
imp 2637 89
all 2638
imp 2639 89
+ 519 127
= 128 2641
imp 2642 89
all 2643
imp 2644 89
+ 2641 1
= 2646 5
imp 2647 89
all 2648
imp 2649 89
imp 2650 635
imp 2645 2651
= 2355 17
imp 2653 89
all 2654
imp 2655 89
imp 108 2359
imp 2656 2657
all 2658
spec 125 17 846
spec 2659 2301 2660
spec 2652 5 2661
+ 17 364
= 2663 2301
spec 2638 364 846
+ 1 112
= 113 2666
spec 15 17 846
spec 2667 364 2668
mp 2664 2665 2669
intro 2670
mp 2640 2662 2671
mp 2636 2672 846
mp 117 2632 2673
+ 850 1
* 867 5
s 2676
= 2675 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 512
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
= 169 1032
imp 2691 89
all 2692
imp 2693 89
* 168 1079
s 2695
= 7 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 5
= 770 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
imp 2709 325
imp 2694 2710
all 2711
all 2712
imp 2713 89
imp 2690 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
spec 2720 1 846
imp 1737 2534
imp 2335 2724
all 2725
all 2726
imp 2727 89
imp 2520 2728
imp 2729 89
spec 2500 17 846
mp 2520 846 846
= 665 690
imp 2733 89
all 2734
imp 2735 89
= 7 1424
imp 2737 89
all 2738
imp 2739 89
+ 1429 5
= 364 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2740 2746
imp 2747 89
= 127 2741
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2740 2753
imp 2754 89
imp 2748 2755
imp 2736 2756
= 364 692
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 689 2762
imp 2763 89
imp 2605 2764
imp 2694 2765
all 2766
spec 2767 5 846
spec 2757 1 2768
mp 2335 2769 846
* 283 1032
s 2771
= 7 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 5
= 1079 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2785 2748
imp 2736 2786
imp 2709 2605
imp 2694 2788
all 2789
spec 2790 5 846
spec 2787 1 2791
mp 2335 2792 846
mp 1737 2793 846
mp 2527 2770 2794
intro 2795
intro 2796
gen 2797
gen 2798
mp 2727 2732 2799
intro 2800
mp 2730 2731 2801
intro 2802
mp 2502 2723 2803
intro 2804
intro 2805
mp 2538 846 846
intro 2807
intro 2808
mp 2540 846 2809
intro 2810
dne 2811
mp 2538 2806 2812
intro 2813
intro 2732
intro 2815
mp 2540 846 2816
intro 2817
dne 2818
mp 2520 2814 2819
intro 2820
mp 2541 2821 846
mp 2722 846 2822
intro 2823
gen 2824
mp 2543 2674 2825
intro 2826
dne 2827
mp 2505 846 2828
intro 2829
gen 2830
mp 2354 2472 2831
intro 2832
dne 2833
intro 2834
mp 2306 846 846
intro 2836
intro 2837
mp 2308 846 2838
intro 2839
dne 2840
mp 2306 2835 2841
intro 2842
mp 2300 846 846
intro 2844
intro 2845
mp 2308 846 2846
intro 2847
dne 2848
mp 2300 2843 2849
intro 2850
mp 2309 846 846
intro 2852
intro 2853
mp 2311 846 2854
intro 2855
dne 2856
mp 2309 2851 2857
intro 2858
mp 229 846 846
intro 2860
intro 2861
mp 2311 846 2862
intro 2863
dne 2864
mp 229 2859 2865
intro 2866
mp 2312 2867 846
mp 2348 846 2868
intro 2869
gen 2870
mp 2314 2331 2871
intro 2872
dne 2873
gen 2874
gen 2875
gen 2876
gen 2877
mp 716 2297 2878
intro 2879
= 169 127
imp 2881 89
all 2882
imp 2883 89
imp 699 2534
imp 2884 2885
all 2886
all 2887
imp 2888 89
all 2889
imp 2890 89
imp 264 2891
all 2892
= 25 17
imp 2894 89
all 2895
imp 2896 89
spec 2892 5 846
spec 92 5 846
mp 2897 2898 2899
intro 2900
= 169 561
imp 2902 89
all 2903
imp 2904 89
imp 2905 2885
all 2906
all 2907
imp 2908 89
all 2909
imp 2910 89
imp 423 2911
imp 2892 2912
all 2913
= 2 17
imp 2915 89
all 2916
imp 2917 89
= 169 0
imp 2919 89
all 2920
imp 2921 89
imp 2922 651
all 2923
all 2924
imp 2925 89
all 2926
imp 2927 89
imp 2918 2928
ind 2892
= 0 318
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 307 2935
imp 2936 89
imp 1050 2937
imp 2922 2938
all 2939
all 2940
spec 2926 0 846
= 169 17
imp 2943 89
all 2944
imp 2945 89
spec 181 5 846
= 665 0
imp 2948 89
all 2949
imp 2950 89
= 665 5
imp 2952 89
all 2953
imp 2954 89
imp 97 2955
imp 2951 2956
= 562 17
imp 2958 89
all 2959
imp 2960 89
imp 108 1795
imp 2961 2962
all 2963
spec 125 6 846
spec 2964 0 2965
spec 2957 5 2966
mp 2922 2967 846
spec 97 5 846
mp 2918 2968 2969
mp 2946 2947 2970
intro 2971
dne 2972
intro 2973
intro 2974
gen 2975
gen 2976
mp 2941 2942 2977
intro 2978
intro 2979
mp 2929 2930 2980
mp 264 846 846
= 169 563
imp 2983 89
all 2984
imp 2985 89
imp 1737 535
imp 2986 2987
all 2988
all 2989
imp 2990 89
all 2991
imp 2992 89
= 519 2741
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2740 2998
imp 2999 89
imp 3000 89
all 3001
imp 699 89
all 3003
imp 3004 89
= 1032 318
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 307 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
all 3015
spec 335 364 846
spec 3016 127 3017
spec 3005 5 3018
= 169 850
imp 3020 89
all 3021
imp 3022 89
imp 2401 2612
imp 3023 3024
all 3025
all 3026
imp 3027 89
all 3028
imp 3029 89
= 5 1520
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 1518 3035
imp 3036 89
imp 2764 2612
imp 683 3038
all 3039
all 3040
imp 3041 89
imp 3037 3042
imp 3043 89
imp 3044 89
all 3045
= 216 364
imp 3047 89
all 3048
imp 3049 89
= 59 512
imp 3051 89
all 3052
imp 3053 89
imp 2363 3054
imp 229 3055
all 3056
= 5 1586
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 1584 3062
imp 3063 89
= 512 1730
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 1728 3069
imp 3070 89
= 112 1730
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 1728 3076
imp 3077 89
imp 3071 3078
imp 2335 3079
all 3080
all 3081
imp 3082 89
imp 3064 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 2363 3088
imp 3057 3089
imp 3050 3090
= 216 512
imp 3092 89
all 3093
imp 3094 89
= 59 519
imp 3096 89
all 3097
imp 3098 89
imp 264 3099
imp 229 3100
all 3101
= 5 1475
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 1473 3107
imp 3108 89
= 519 2394
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 2392 3114
imp 3115 89
= 112 2394
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 2392 3121
imp 3122 89
imp 3116 3123
imp 511 3124
all 3125
all 3126
imp 3127 89
imp 3109 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 2550 3133
imp 3102 3134
imp 3095 3135
all 3136
= 690 521
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 518 3142
imp 3143 89
imp 3144 535
imp 511 3145
all 3146
all 3147
imp 3148 89
imp 507 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 264 3154
imp 500 3155
imp 493 3156
all 3157
all 3158
spec 551 5 846
spec 3159 112 3160
spec 3137 17 3161
spec 3091 1 3162
mp 359 3163 846
= 8 519
imp 3165 89
all 3166
imp 3167 89
imp 3168 3054
imp 229 3169
spec 3170 1 846
mp 229 3171 846
= 128 512
imp 3173 89
all 3174
imp 3175 89
= 25 364
imp 3177 89
all 3178
imp 3179 89
imp 2359 108
imp 3180 3181
spec 125 1 846
spec 124 112 3183
spec 3182 364 3184
mp 363 3185 846
mp 3176 3186 846
mp 2550 3172 3187
intro 3188
intro 3189
gen 3190
mp 371 3164 3191
= 2382 127
imp 3193 89
all 3194
imp 3195 89
= 25 690
imp 3197 89
all 3198
imp 3199 89
imp 2417 108
imp 3200 3201
spec 124 512 3183
spec 3202 112 3203
imp 1704 1863
= 8 1032
imp 3206 89
all 3207
imp 3208 89
imp 1737 3209
all 3210
= 1079 318
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 307 3216
imp 3217 89
= 8 1079
imp 3219 89
all 3220
imp 3221 89
imp 3218 3222
all 3223
all 3224
spec 556 512 846
spec 3225 364 3226
spec 3211 17 3227
spec 3205 1 3228
mp 3000 3229 846
mp 3168 3204 3230
mp 3196 3231 846
mp 363 3192 3232
= 169 867
imp 3234 89
all 3235
imp 3236 89
imp 2709 3078
imp 3237 3238
all 3239
all 3240
imp 3241 89
all 3242
imp 3243 89
spec 3242 1 846
= 5 364
imp 3246 89
= 665 519
imp 3248 89
all 3249
imp 3250 89
* 283 690
s 3252
= 7 3253
imp 3254 89
all 3255
imp 3256 89
* 1 3253
+ 3258 5
= 512 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3257 3264
imp 3265 89
= 127 3259
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3257 3271
imp 3272 89
imp 3266 3273
imp 3251 3274
= 364 2394
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 2392 3280
imp 3281 89
imp 3116 3282
imp 2492 3283
all 3284
spec 3285 5 846
spec 3275 1 3286
mp 683 3287 846
* 283 1079
s 3289
= 7 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 5
= 770 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
imp 3303 3266
imp 3251 3304
* 168 770
s 3306
= 7 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 5
= 753 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 3116
imp 2492 3321
all 3322
spec 3323 5 846
spec 3305 1 3324
mp 683 3325 846
mp 2401 3326 846
mp 2764 3288 3327
intro 3328
= 25 512
imp 3330 89
all 3331
imp 3332 89
= 17 1
imp 3334 89
imp 3335 2955
imp 121 3336
spec 210 5 846
spec 3337 364 3338
= 665 6
imp 3340 89
all 3341
imp 3342 89
imp 3343 121
spec 252 5 846
spec 3344 364 3345
mp 3023 3346 846
mp 3333 3339 3347
mp 3247 3348 846
mp 683 3329 3349
mp 2612 846 3350
intro 3351
* 6 690
s 3353
= 169 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 17
= 127 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
= 1 17
refl 5
law 3369
subst 3368 5 364 846 3370
* 850 1032
s 3372
= 7 3373
imp 3374 89
all 3375
imp 3376 89
* 1 3373
+ 3378 5
= 1079 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3377 3384
imp 3385 89
* 867 690
s 3387
= 7 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 5
= 127 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
= 562 3373
imp 3402 89
all 3403
imp 3404 89
+ 3378 127
= 1079 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
* 867 1079
s 3414
= 2473 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 364
= 770 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
= 7 3415
imp 3429 89
all 3430
imp 3431 89
+ 3420 5
= 770 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3432 3438
imp 3439 89
= 127 1
imp 3440 3441
imp 3428 3442
* 959 770
s 3444
= 169 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 17
= 753 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
= 7 3445
imp 3459 89
all 3460
imp 3461 89
+ 3450 5
= 753 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3462 3468
imp 3469 89
imp 3470 104
imp 3458 3471
all 3472
* 283 753
s 3474
= 169 3475
imp 3476 89
all 3477
imp 3478 89
* 1 3475
+ 3480 17
= 760 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3479 3486
imp 3487 89
= 7 3475
imp 3489 89
all 3490
imp 3491 89
+ 3480 5
= 760 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3492 3498
imp 3499 89
imp 3500 104
imp 3488 3501
all 3502
all 3503
= 878 462
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 460 3509
imp 3510 89
= 878 617
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 616 3516
imp 3517 89
imp 3518 104
imp 3511 3519
all 3520
all 3521
all 3522
spec 630 1032 846
spec 3523 690 3524
spec 3504 364 3525
spec 3473 112 3526
spec 3443 1 3527
mp 3413 3528 846
mp 3386 3529 846
subst 3401 112 1 3530 846
intro 3531
* 6 1079
s 3533
= 169 3534
imp 3535 89
all 3536
imp 3537 89
* 1 3534
+ 3539 17
= 770 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3538 3545
imp 3546 89
= 1 512
refl 364
law 3549
subst 3548 364 5 3371 3550
subst 3547 5 364 3551 846
mp 3386 3532 3552
subst 3367 364 5 3371 3553
mp 2612 846 3554
intro 3555
mp 3247 3352 3556
intro 3557
dne 3558
intro 3559
intro 3560
gen 3561
gen 3562
mp 3027 3245 3563
intro 3564
intro 3565
mp 3041 846 846
intro 3567
intro 3568
mp 3043 846 3569
intro 3570
dne 3571
mp 3041 3566 3572
intro 3573
mp 3037 846 846
intro 3575
intro 3576
mp 3043 846 3577
intro 3578
dne 3579
mp 3037 3574 3580
intro 3581
mp 3044 3582 846
mp 3244 846 3583
intro 3584
gen 3585
mp 3046 3233 3586
intro 3587
dne 3588
mp 3030 846 3589
intro 3590
gen 3591
mp 3002 3019 3592
intro 3593
dne 3594
mp 2993 846 3595
intro 3596
gen 3597
mp 2890 2982 3598
intro 3599
dne 3600
intro 3601
= 25 168
imp 3603 89
all 3604
imp 3605 89
imp 186 108
imp 3606 3607
spec 124 193 3183
spec 3608 17 3609
spec 102 1 846
mp 102 3610 3611
mp 423 3612 846
mp 264 3602 3613
intro 3614
intro 3615
gen 3616
mp 2914 2981 3617
mp 2893 2901 3618
intro 3619
intro 3620
intro 3621
gen 3622
gen 3623
gen 3624
gen 3625
mp 664 2880 3626
intro 3627
+ 470 5
= 3629 364
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 616 3634
imp 3635 89
+ 470 17
= 3637 364
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 460 3642
imp 3643 89
* 1514 1
+ 3645 112
= 3646 512
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 1648 3651
imp 3652 89
+ 3645 5
= 3654 512
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 1708 3659
imp 3660 89
imp 3661 3334
imp 3653 3662
* 1580 1
+ 3664 17
= 3665 519
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 1584 3670
imp 3671 89
= 7 1580
imp 3673 89
all 3674
imp 3675 89
+ 3664 5
= 3677 519
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3676 3682
imp 3683 89
imp 3684 104
imp 3672 3685
all 3686
= 587 690
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 586 3692
imp 3693 89
= 289 690
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 287 3699
imp 3700 89
imp 3701 104
imp 3694 3702
all 3703
all 3704
spec 606 127 846
spec 3705 302 3706
spec 3687 5 3707
spec 3663 1 3708
imp 1716 3661
* 514 1
+ 3711 5
= 3712 519
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 518 3717
imp 3718 89
imp 528 3719
all 3720
= 690 318
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 307 3726
imp 3727 89
= 309 690
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 307 3733
imp 3734 89
imp 3728 3735
all 3736
all 3737
spec 611 127 846
spec 3738 112 3739
spec 3721 17 3740
spec 3710 5 3741
mp 469 3742 846
mp 3644 3709 3743
spec 3710 1 3741
mp 624 3745 846
mp 3636 3744 3746
intro 3747
intro 3748
gen 3749
gen 3750
gen 3751
gen 3752
gen 3753
mp 631 3628 3754
intro 3755
mp 307 846 846
intro 3757
intro 3758
mp 324 846 3759
intro 3760
dne 3761
mp 307 846 3762
mp 322 846 846
intro 3764
intro 3765
mp 324 846 3766
intro 3767
dne 3768
spec 3639 1 846
* 428 5
+ 3771 17
= 3772 1
= 1 364
refl 127
law 3775
subst 3774 127 318 846 3776
= 3772 42
= 470 461
spec 66 303 846
spec 3779 1 3780
refl 309
law 3782
subst 3778 308 317 3781 3783
subst 3773 318 127 3777 3784
mp 310 3770 3785
intro 3786
mp 3641 846 3787
intro 3788
gen 3789
mp 321 3769 3790
intro 3791
dne 3792
mp 313 3763 3793
intro 3794
intro 3795
gen 3796
gen 3797
gen 3798
gen 3799
mp 612 3756 3800
intro 3801
imp 573 89
all 3803
= 112 17
+ 568 17
= 569 3806
+ 1 127
= 3808 2666
= 127 112
imp 3809 3810
+ 1 364
= 3812 13
= 364 5
imp 3813 3814
all 3815
spec 46 112 846
spec 3816 17 3817
spec 3811 568 3818
* 563 17
+ 3820 127
= 3821 1
= 512 1
* 563 1
+ 3824 112
+ 3820 112
= 3825 3826
imp 264 3334
imp 121 3828
spec 214 5 846
spec 3829 1 3830
= 665 563
imp 3832 89
all 3833
imp 3834 89
= 562 850
imp 3836 89
all 3837
imp 3838 89
+ 734 112
= 3840 512
+ 3824 127
= 3842 512
imp 3843 204
imp 3841 3844
imp 3839 3845
= 2473 867
imp 3847 89
all 3848
imp 3849 89
+ 2474 127
= 3851 519
* 850 1
+ 3853 364
= 3854 519
imp 3855 204
imp 3852 3856
imp 3850 3857
all 3858
= 2675 959
imp 3860 89
all 3861
imp 3862 89
+ 2676 364
= 3864 690
* 867 1
+ 3866 17
= 3867 690
imp 3868 204
imp 3865 3869
imp 3863 3870
all 3871
all 3872
= 562 1033
imp 3874 89
all 3875
imp 3876 89
* 959 5
+ 3878 112
= 3879 1032
* 959 1
+ 3881 17
= 3882 1032
imp 3883 204
imp 3880 3884
imp 3877 3885
all 3886
all 3887
all 3888
= 569 1079
= 572 1079
imp 3891 204
imp 3890 3892
imp 567 3893
all 3894
all 3895
all 3896
all 3897
spec 581 364 846
spec 3898 127 3899
spec 3889 17 3900
spec 3873 112 3901
spec 3859 1 3902
spec 3846 5 3903
mp 3835 3904 846
mp 573 3905 846
mp 570 3906 846
mp 108 3831 3907
= 2473 850
imp 3909 89
all 3910
imp 3911 89
= 3821 512
= 3825 512
imp 3914 264
imp 3913 3915
imp 3912 3916
= 2675 867
imp 3918 89
all 3919
imp 3920 89
+ 2474 364
= 3922 519
+ 3853 127
= 3924 519
imp 3925 204
imp 3923 3926
imp 3921 3927
all 3928
= 2049 959
imp 3930 89
all 3931
imp 3932 89
+ 2676 512
= 3934 690
imp 3935 3869
imp 3933 3936
all 3937
all 3938
spec 3889 112 3900
spec 3939 17 3940
spec 3929 5 3941
spec 3917 1 3942
mp 567 3943 846
mp 570 3944 846
mp 573 3945 846
mp 204 3908 3946
subst 3368 5 1 3947 3370
subst 1914 1 5 3948 1916
refl 3806
law 3950
subst 3827 5 1 3949 3951
= 1 3840
refl 572
law 3954
subst 3953 572 364 846 3955
subst 3823 572 3806 3952 3956
subst 3822 364 3806 3957 846
mp 3807 3819 3958
mp 3805 846 3959
intro 3960
gen 3961
mp 3804 846 3962
intro 3963
dne 3964
mp 37 846 3965
intro 3966
gen 3967
mp 590 846 3968
intro 3969
dne 3970
intro 3971
mp 598 846 846
intro 3973
intro 3974
mp 600 846 3975
intro 3976
dne 3977
mp 598 3972 3978
intro 3979
mp 287 846 846
intro 3981
intro 3982
mp 600 846 3983
intro 3984
dne 3985
mp 287 3980 3986
intro 3987
mp 601 3988 846
intro 3989
mp 591 846 846
intro 3991
intro 3992
mp 593 846 3993
intro 3994
dne 3995
mp 591 3990 3996
intro 3997
mp 586 846 846
intro 3999
intro 4000
mp 593 846 4001
intro 4002
dne 4003
mp 586 3998 4004
intro 4005
mp 594 4006 846
intro 4007
intro 4008
gen 4009
gen 4010
gen 4011
gen 4012
mp 607 3802 4013
intro 4014
s 3821
+ 4016 1
= 4017 3821
imp 4018 89
all 4019
imp 4020 89
spec 181 569 846
+ 3840 1
= 4023 3821
imp 4024 89
all 4025
imp 4026 89
= 4017 3840
imp 4028 89
all 4029
imp 4030 89
* 850 112
+ 4032 364
s 4033
+ 4034 1
* 850 17
+ 4036 127
= 4035 4037
imp 4038 89
all 4039
imp 4040 89
+ 4037 1
= 4042 5
imp 4043 89
all 4044
imp 4045 89
= 4035 5
imp 4047 89
all 4048
imp 4049 89
imp 4046 4050
imp 4041 4051
* 867 127
+ 4053 512
s 4054
+ 4055 1
= 4056 17
imp 4057 89
all 4058
imp 4059 89
= 4056 5
imp 4061 89
all 4062
imp 4063 89
imp 108 4064
imp 4060 4065
all 4066
s 569
spec 125 4068 846
spec 4067 572 4069
spec 4052 569 4070
+ 3820 563
+ 4072 1
= 4073 3840
imp 4074 89
all 4075
imp 4076 89
= 4017 4072
imp 4078 89
all 4079
imp 4080 89
+ 4032 850
= 4035 4082
imp 4083 89
all 4084
imp 4085 89
+ 4082 1
= 4087 5
imp 4088 89
all 4089
imp 4090 89
imp 4091 4050
imp 4086 4092
+ 568 561
spec 4067 4094 4069
spec 4093 572 4095
+ 3820 561
+ 4097 1
= 4098 4072
imp 4099 89
all 4100
imp 4101 89
= 4017 4097
imp 4103 89
all 4104
imp 4105 89
+ 4032 563
= 4035 4107
imp 4108 89
all 4109
imp 4110 89
+ 4107 1
= 4112 5
imp 4113 89
all 4114
imp 4115 89
imp 4116 4050
imp 4111 4117
+ 568 283
spec 4067 4119 4069
spec 4118 4094 4120
= 4068 4119
= 4016 1
imp 4123 4050
spec 110 4068 846
spec 4124 4119 4125
= 1 4097
addS 568 112
law 4128
refl 4119
law 4130
subst 4127 4119 4068 4129 4131
mp 4122 4126 4132
mp 4106 4121 4133
+ 3820 1
= 4135 3820
imp 4136 89
all 4137
imp 4138 89
+ 4032 1
= 4140 4032
imp 4141 89
all 4142
imp 4143 89
= 2473 5
imp 4145 89
all 4146
imp 4147 89
+ 4032 5
= 4112 4149
imp 4150 89
all 4151
imp 4152 89
imp 4148 4153
imp 4144 4154
+ 4053 1
= 4156 4053
imp 4157 89
all 4158
imp 4159 89
+ 4053 17
+ 4161 1
+ 4053 5
= 4162 4163
imp 4164 89
all 4165
imp 4166 89
imp 108 4167
imp 4160 4168
all 4169
* 959 364
+ 4171 1
= 4172 112
imp 4173 89
all 4174
imp 4175 89
+ 4171 17
+ 4177 1
= 4178 135
imp 4179 89
all 4180
imp 4181 89
imp 108 4182
imp 4176 4183
all 4184
all 4185
spec 144 568 846
spec 4186 568 4187
spec 4170 283 4188
spec 4155 561 4189
spec 92 568 846
mp 4139 4190 4191
mp 567 4192 846
mp 4102 4134 4193
mp 4081 4096 4194
+ 734 1
= 4196 3840
imp 4197 89
all 4198
imp 4199 89
= 4073 734
imp 4201 89
all 4202
imp 4203 89
= 4087 4036
imp 4205 89
all 4206
imp 4207 89
+ 4036 1
= 4209 5
imp 4210 89
all 4211
imp 4212 89
imp 4213 4091
imp 4208 4214
+ 4053 867
+ 4216 1
= 4217 17
imp 4218 89
all 4219
imp 4220 89
= 4217 5
imp 4222 89
all 4223
imp 4224 89
imp 108 4225
imp 4221 4226
all 4227
spec 125 4094 846
spec 4228 571 4229
spec 4215 572 4230
* 563 168
+ 4232 1
= 4233 734
imp 4234 89
all 4235
imp 4236 89
= 4073 4232
imp 4238 89
all 4239
imp 4240 89
* 850 283
= 4087 4242
imp 4243 89
all 4244
imp 4245 89
+ 4242 1
= 4247 5
imp 4248 89
all 4249
imp 4250 89
imp 4251 4091
imp 4246 4252
* 561 6
spec 4228 4254 4229
spec 4253 571 4255
= 4094 4254
= 4072 1
imp 4258 4091
spec 110 4094 846
spec 4259 4254 4260
= 1 4232
mulS 561 5
law 4263
refl 4254
law 4265
subst 4262 4254 4094 4264 4266
mp 4257 4261 4267
mp 4241 4256 4268
= 2473 563
imp 4270 89
all 4271
imp 4272 89
= 2675 850
imp 4274 89
all 4275
imp 4276 89
= 4247 2474
imp 4278 89
all 4279
imp 4280 89
imp 2955 4281
imp 4277 4282
= 2049 867
imp 4284 89
all 4285
imp 4286 89
* 867 17
+ 4288 1
= 4289 2676
imp 4290 89
all 4291
imp 4292 89
imp 108 4293
imp 4287 4294
all 4295
= 1918 112
imp 4297 89
all 4298
imp 4299 89
+ 2050 1
= 4301 148
imp 4302 89
all 4303
imp 4304 89
imp 108 4305
imp 4300 4306
all 4307
all 4308
spec 157 561 846
spec 4309 561 4310
spec 4296 6 4311
spec 4283 1 4312
spec 92 561 846
mp 4273 4313 4314
mp 186 4315 846
mp 4237 4269 4316
mp 4204 4231 4317
= 572 572
spec 4198 17 846
mp 4319 4320 3955
intro 4321
mp 4200 4318 4322
mp 4077 4195 4323
mp 4031 4071 4324
= 572 569
= 3840 1
imp 4327 4046
spec 110 572 846
spec 4328 569 4329
= 1 3821
refl 569
law 4332
subst 4331 569 364 846 4333
subst 4327 364 569 4334 846
mp 4326 4330 4335
mp 4027 4325 4336
mp 4021 4022 4337
intro 4338
imp 204 89
spec 559 1 846
spec 558 5 4341
mp 4340 4342 846
mp 186 4339 4343
intro 4344
dne 4345
intro 4346
intro 4347
intro 4348
gen 4349
gen 4350
gen 4351
gen 4352
gen 4353
gen 4354
mp 582 4015 4355
intro 4356
imp 1914 89
spec 209 5 1864
imp 272 264
spec 206 5 846
spec 4360 1 4361
mp 200 4362 846
mp 204 4359 4363
imp 3334 121
spec 110 5 846
spec 4365 1 4366
subst 1914 1 5 846 1916
mp 104 4367 4368
mp 108 846 4369
intro 4370
mp 4358 4364 4371
intro 4372
gen 4373
gen 4374
mp 560 4357 4375
intro 4376
+ 5 317
= 4378 127
spec 3178 317 846
* 5 428
+ 17 4381
= 4382 1
= 25 42
spec 15 5 846
spec 4384 317 4385
subst 4383 318 127 3777 4386
mp 4379 4380 4387
intro 4388
mp 3180 846 4389
intro 4390
gen 4391
mp 321 3769 4392
intro 4393
dne 4394
intro 4395
gen 4396
gen 4397
gen 4398
gen 4399
mp 557 4377 4400
intro 4401
= 7 127
imp 4403 89
all 4404
imp 4405 89
* 6 364
s 4407
* 4408 1
* 1514 17
s 4410
= 4409 4411
imp 4412 89
all 4413
imp 4414 89
imp 4406 4415
all 4416
imp 4417 89
all 4418
imp 204 368
imp 229 4420
all 4421
* 6 512
s 4423
* 4424 1
* 1424 17
s 4426
= 4425 4427
imp 4428 89
all 4429
imp 4430 89
imp 423 4431
all 4432
imp 4433 89
all 4434
imp 4435 89
imp 4422 4436
imp 359 4437
spec 442 17 846
spec 4438 5 4439
mp 493 4440 846
mp 500 4441 846
= 5 1649
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 1648 4447
imp 4448 89
imp 699 2612
imp 683 4450
all 4451
all 4452
imp 4453 89
imp 4449 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
s 3771
* 427 364
+ 4461 17
* 4460 4462
+ 364 4463
= 4464 462
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 460 4469
imp 4470 89
* 1580 112
s 4472
* 1579 519
+ 4474 127
* 4473 4475
+ 519 4476
= 4477 521
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 518 4482
imp 4483 89
imp 528 4484
imp 511 4485
all 4486
all 4487
imp 4488 89
imp 4471 4489
imp 4490 89
s 308
* 302 127
+ 4493 5
* 4492 4494
+ 127 4495
spec 4457 4496 846
= 25 427
imp 4498 89
all 4499
imp 4500 89
imp 121 3343
spec 175 5 846
spec 4502 302 4503
= 128 427
imp 4505 89
all 4506
imp 4507 89
= 25 127
imp 4509 89
all 4510
imp 4511 89
= 113 364
imp 4513 89
all 4514
imp 4515 89
imp 2359 121
imp 4516 4517
= 128 17
imp 4519 89
all 4520
imp 4521 89
imp 108 635
imp 4522 4523
all 4524
spec 125 5 846
spec 4525 112 4526
spec 4518 302 4527
mp 4512 4528 846
+ 1378 1
= 4530 427
imp 4531 89
all 4532
imp 4533 89
= 128 1378
imp 4535 89
all 4536
imp 4537 89
* 51 364
= 2355 4539
imp 4540 89
all 4541
imp 4542 89
+ 4539 1
= 4544 5
imp 4545 89
all 4546
imp 4547 89
imp 4548 2359
imp 4543 4549
= 2367 17
imp 4551 89
all 4552
imp 4553 89
imp 108 2371
imp 4554 4555
all 4556
spec 125 112 846
spec 4557 1355 4558
spec 4550 302 4559
= 112 1355
imp 3441 2359
spec 110 112 846
spec 4562 1355 4563
= 1 1378
spec 56 112 846
refl 1355
law 4567
subst 4565 1355 112 4566 4568
mp 4561 4564 4569
mp 4538 4560 4570
= 128 127
imp 4572 89
all 4573
imp 4574 89
= 216 283
imp 4576 89
all 4577
imp 4578 89
= 216 561
imp 4580 89
all 4581
imp 4582 89
= 4544 568
imp 4584 89
all 4585
imp 4586 89
imp 2359 4587
imp 4583 4588
= 216 563
imp 4590 89
all 4591
imp 4592 89
+ 1393 1
= 4594 734
imp 4595 89
all 4596
imp 4597 89
imp 108 4598
imp 4593 4599
all 4600
= 4594 148
imp 4602 89
all 4603
imp 4604 89
imp 108 4605
imp 493 4606
all 4607
all 4608
spec 157 51 846
spec 4609 168 4610
spec 4601 112 4611
spec 4589 112 4612
spec 220 17 846
mp 4579 4613 4614
spec 92 112 846
mp 4575 4615 4616
mp 4534 4571 4617
mp 4508 4529 4618
mp 4501 4504 4619
mp 460 846 4620
* 1 4494
+ 4622 127
* 4623 303
+ 4624 5
= 4496 4625
spec 4466 4623 846
s 470
* 4628 4462
+ 364 4629
* 1 4462
+ 4631 364
* 4632 428
+ 4633 17
= 4630 4634
s 3645
* 1513 512
+ 4637 5
* 4636 4638
+ 512 4639
* 1 4638
+ 4641 512
* 4642 1514
+ 4643 5
= 4640 4644
all 4645
s 3664
* 1579 17
+ 4648 5
* 4647 4649
+ 17 4650
* 1 4649
+ 4652 17
* 4653 1580
+ 4654 5
= 4651 4655
all 4656
all 4657
spec 455 302 846
spec 4658 127 4659
spec 4646 5 4660
spec 4635 1 4661
mp 4626 4627 4662
intro 4663
mp 4468 4621 4664
intro 4665
mp 4471 846 4666
= 3711 4476
imp 4668 89
all 4669
imp 4670 89
* 1469 1
= 4672 5
imp 4673 89
all 4674
imp 4675 89
+ 690 5
= 4677 1475
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 1473 4682
imp 4683 89
imp 4676 4684
imp 1482 4685
+ 4637 112
* 4411 4687
* 561 690
s 4689
= 169 4690
imp 4691 89
all 4692
imp 4693 89
* 1 4690
+ 4695 17
= 1032 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 4694 4701
imp 4702 89
* 4690 1
= 4704 5
imp 4705 89
all 4706
imp 4707 89
+ 1032 5
= 4709 4696
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4694 4714
imp 4715 89
imp 4708 4716
imp 4703 4717
all 4718
= 169 2772
imp 4720 89
all 4721
imp 4722 89
+ 2777 17
= 1079 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
* 2772 1
= 4732 5
imp 4733 89
all 4734
imp 4735 89
+ 1079 5
= 4737 4724
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4723 4742
imp 4743 89
imp 4736 4744
imp 4731 4745
all 4746
all 4747
= 770 462
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 460 4753
imp 4754 89
+ 770 5
= 4756 462
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 460 4761
imp 4762 89
imp 474 4763
imp 4755 4764
all 4765
all 4766
all 4767
spec 488 512 846
spec 4768 364 4769
spec 4748 5 4770
spec 4719 1 4771
spec 4686 4688 4772
mp 528 4773 846
= 3711 4473
imp 4775 89
all 4776
imp 4777 89
* 850 519
s 4779
* 4780 127
s 4781
= 4672 4782
imp 4783 89
all 4784
imp 4785 89
* 4782 5
= 4672 4787
imp 4788 89
all 4789
imp 4790 89
imp 4786 4791
= 4704 17
imp 4793 89
all 4794
imp 4795 89
= 4704 69
imp 4797 89
all 4798
imp 4799 89
imp 4796 4800
all 4801
spec 249 4408 846
spec 4802 4411 4803
spec 4792 4687 4804
* 6 519
s 4806
* 4807 1
= 4808 4782
imp 4809 89
all 4810
imp 4811 89
imp 752 4812
spec 4813 5 846
mp 511 4814 846
mp 4778 4805 4815
mp 4671 4774 4816
intro 4817
intro 4818
gen 4819
gen 4820
mp 4488 4667 4821
intro 4822
mp 4491 4497 4823
intro 4824
mp 4459 846 4825
intro 4826
gen 4827
mp 4419 4442 4828
intro 4829
dne 4830
intro 4831
intro 4832
intro 4833
gen 4834
gen 4835
gen 4836
gen 4837
mp 552 4402 4838
intro 4839
mp 460 846 846
intro 4841
intro 4842
mp 468 846 4843
intro 4844
dne 4845
mp 460 846 4846
mp 466 846 846
intro 4848
intro 4849
mp 468 846 4850
intro 4851
dne 4852
+ 512 17
= 4854 1649
imp 4855 89
all 4856
imp 4857 89
= 3645 17
imp 4859 89
all 4860
+ 519 112
+ 1585 127
= 4862 4863
imp 4864 89
all 4865
imp 4866 89
* 8 1514
+ 4868 112
= 4854 4869
spec 4865 8 846
* 18 1580
+ 4872 127
= 2666 4873
* 5 1514
+ 4875 112
refl 512
law 4877
subst 1417 512 4876 846 4878
* 17 1580
+ 4880 127
+ 4881 1
= 4882 4873
= 1 112
* 1580 5
= 1 4885
refl 3645
law 4887
subst 4886 3645 17 846 4888
refl 17
law 4890
subst 4884 17 3645 4889 4891
+ 4881 4885
= 4893 1
* 127 364
* 1 4895
* 1 364
* 5 4895
* 5 364
+ 4899 112
+ 4898 4900
+ 5 4901
+ 4897 4902
+ 4896 4903
+ 1 4904
= 1 4873
= 4873 1
+ 4898 4899
+ 5 4908
+ 4897 4909
+ 4896 4910
+ 1 4911
+ 4912 112
* 364 512
* 5 4914
* 5 512
* 17 4914
* 17 512
+ 4917 4918
+ 17 4919
+ 4916 4920
+ 4915 4921
+ 5 4922
+ 4923 127
= 4924 1
+ 4911 112
+ 1 4926
+ 4922 127
+ 5 4928
= 4929 8
= 4928 1
+ 4910 112
+ 4896 4932
+ 4921 127
+ 4915 4934
+ 4915 1
= 4935 4936
= 4934 1
+ 4909 112
+ 4897 4939
+ 4920 127
+ 4916 4941
+ 4916 1
= 4942 4943
= 4941 1
+ 4908 112
+ 5 4946
+ 4919 127
+ 17 4948
= 4949 25
+ 4919 1
+ 4918 1
+ 4917 4952
= 4951 4953
* 512 519
* 112 4955
+ 4956 5
+ 4957 1
+ 4956 8
= 4958 4959
all 4960
spec 23 4898 846
spec 4961 4899 4962
spec 4954 112 4963
refl 4947
law 4965
subst 4950 4946 4901 4964 4966
+ 4920 1
+ 17 4951
= 4968 4969
+ 112 8
= 159 4971
all 4972
spec 23 5 846
spec 4973 4908 4974
spec 4970 112 4975
subst 4945 4947 4902 4967 4976
refl 4940
law 4978
subst 4944 4939 4902 4977 4979
+ 4921 1
+ 4916 4968
= 4981 4982
* 17 519
+ 4984 5
+ 4985 1
+ 4984 8
= 4986 4987
all 4988
spec 23 4897 846
spec 4989 4909 4990
spec 4983 112 4991
subst 4938 4940 4903 4980 4992
refl 4933
law 4994
subst 4937 4932 4903 4993 4995
+ 4922 1
+ 4915 4981
= 4997 4998
* 17 4955
+ 5000 5
+ 5001 1
+ 5000 8
= 5002 5003
all 5004
spec 23 4896 846
spec 5005 4910 5006
spec 4999 112 5007
subst 4931 4933 4904 4996 5008
refl 4927
law 5010
subst 4930 4926 4904 5009 5011
+ 4923 1
+ 5 4997
= 5013 5014
spec 23 1 846
spec 22 4911 5016
spec 5015 112 5017
subst 4925 4927 4905 5012 5018
= 4873 3808
= 4872 1
+ 4895 364
+ 51 5022
* 13 5023
+ 4914 512
+ 51 5025
* 787 5026
= 5027 1
+ 4896 4897
+ 1 5029
+ 5030 4909
+ 4915 4916
+ 5 5032
+ 5033 4920
= 5034 1
+ 5029 4909
+ 1 5036
+ 5032 4920
+ 5 5038
= 5039 8
+ 5032 1
+ 4915 4943
= 5041 5042
spec 5005 4897 5006
spec 5043 4909 5044
refl 5037
law 5046
subst 5040 5036 4911 5045 5047
+ 5033 1
+ 5 5041
= 5049 5050
spec 22 5029 5016
spec 5051 4909 5052
subst 5035 5037 4912 5048 5053
* 1 5023
* 5 5023
+ 5055 5056
* 5 5026
* 17 5026
+ 5058 5059
= 5060 1
+ 5030 5056
+ 5033 5059
= 5063 5049
= 5059 1
* 5 51
* 5 5022
+ 5066 5067
* 17 51
* 17 5025
+ 5069 5070
= 5071 1
+ 5 5067
+ 17 5070
= 5074 25
+ 4914 1
* 17 5076
+ 4917 70
= 5077 5078
* 112 8
+ 148 238
= 5080 5081
all 5082
spec 74 5 846
spec 5083 4895 5084
spec 5079 364 5085
refl 5073
law 5087
subst 5075 5067 4908 5086 5088
+ 1 5070
= 5071 5090
spec 53 5 846
refl 5068
law 5093
subst 5091 5066 5 5092 5094
subst 5072 5073 4909 5089 5095
* 17 216
+ 5069 70
= 5097 5098
spec 5083 51 5084
spec 5099 5022 5100
subst 5065 5068 4909 5096 5101
refl 5062
law 5103
subst 5064 5056 4909 5102 5104
+ 1 5059
= 5060 5106
= 5058 1
* 1 5022
+ 52 5109
* 5 5025
+ 5066 5111
= 5112 1
+ 1 5109
+ 5 5111
= 5115 8
* 5 5076
+ 4915 59
= 5117 5118
spec 74 1 846
spec 73 4895 5120
spec 5119 364 5121
refl 5114
law 5123
subst 5116 5109 5029 5122 5124
+ 1 5111
= 5112 5126
spec 53 1 846
refl 5110
law 5129
subst 5127 52 1 5128 5130
subst 5113 5114 5030 5125 5131
* 5 216
+ 5066 59
= 5133 5134
spec 73 51 5120
spec 5135 5022 5136
subst 5108 5110 5030 5132 5137
refl 5057
law 5139
subst 5107 5055 5030 5138 5140
subst 5061 5062 5031 5105 5141
* 787 1
+ 59 70
= 5143 5144
spec 80 1 846
spec 79 5 5146
spec 5145 5023 5147
subst 5028 5057 5031 5142 5148
subst 5028 5031 4912 5054 5149
* 13 1514
* 787 1580
= 5152 5143
= 1580 1
+ 5022 51
+ 5025 51
= 5156 1
+ 51 364
+ 4895 5158
+ 4914 216
+ 51 5076
= 5160 5161
+ 4955 8
+ 4955 1
+ 5 5164
= 5163 5165
all 5166
spec 34 4895 846
spec 5167 51 5168
spec 5162 364 5169
+ 364 51
+ 4895 5171
+ 512 51
+ 4914 5173
= 5174 5076
+ 1 512
= 2367 5176
spec 15 364 846
spec 5177 51 5178
refl 5172
law 5180
subst 5175 5171 5158 5179 5181
+ 5025 1
+ 4914 2367
= 5183 5184
+ 4955 5
+ 5186 1
= 5187 5163
all 5188
spec 23 4895 846
spec 5189 364 5190
spec 5185 51 5191
subst 5157 5172 5159 5182 5192
subst 5157 5159 5023 5170 5193
s 5022
= 1 5156
+ 5022 0
s 5197
+ 5025 0
s 5199
= 5200 193
add0 5022
law 5202
refl 5198
law 5204
subst 5201 5197 5022 5203 5205
addS 5022 0
law 5207
subst 5157 5198 5195 5206 5208
refl 5155
law 5210
subst 5196 5155 5195 5209 5211
= 1580 193
= 1579 1
+ 51 127
* 5215 364
* 5158 512
= 5217 1
+ 364 4895
spec 5177 4895 5178
+ 4539 4895
* 51 512
+ 5222 4914
+ 1 4914
= 5223 5224
spec 56 364 846
refl 5221
law 5227
subst 5225 4539 364 5226 5228
* 5158 1
* 364 1
+ 55 5231
= 5230 5232
+ 51 5
* 5234 1
+ 55 59
= 5235 5236
all 5237
spec 80 51 846
spec 5238 127 5239
spec 5233 364 5240
subst 5218 5221 5219 5229 5241
subst 5218 5219 5022 5220 5242
* 1 512
= 1579 5244
= 563 1
+ 127 51
= 2355 3812
spec 15 127 846
spec 5248 51 5249
= 1 5171
= 5171 1
+ 127 0
s 5253
+ 364 0
s 5255
= 5256 193
add0 127
law 5258
refl 5254
law 5260
subst 5257 5253 127 5259 5261
addS 127 0
law 5263
subst 5252 5254 561 5262 5264
refl 5247
law 5266
subst 5251 5247 561 5265 5267
subst 5246 5247 5215 5250 5268
refl 1513
law 5270
subst 5245 561 5215 5269 5271
subst 5214 5216 5022 5243 5272
refl 1514
law 5274
subst 5213 1513 5022 5273 5275
subst 5154 5195 5155 5212 5276
subst 5154 5155 5023 5194 5277
refl 5151
law 5279
subst 5153 1514 5023 5278 5280
= 4872 1585
spec 4384 1 4385
refl 4868
law 5284
subst 5282 8 13 5283 5285
subst 5021 5151 5024 5281 5286
subst 5021 5024 4912 5150 5287
refl 4869
law 5289
subst 5020 4868 4912 5288 5290
subst 4907 4913 4905 5019 5291
subst 4906 4869 4905 5292 5290
+ 4902 5030
+ 4918 127
+ 4917 5295
+ 17 5296
+ 5297 5033
= 5298 1
+ 4897 4901
+ 4896 5300
+ 1 5301
+ 5 5302
+ 4916 5296
+ 4915 5304
+ 5 5305
+ 17 5306
= 5307 1
+ 5 5301
+ 1 5309
+ 17 5305
+ 5 5311
= 5312 8
= 5311 1
+ 5 5300
+ 4896 5315
+ 17 5304
+ 4915 5317
= 5318 4936
+ 17 4943
+ 4916 25
= 5320 5321
+ 5 113
= 4971 5323
all 5324
spec 34 5 846
spec 5325 4897 5326
spec 5322 4901 5327
refl 5316
law 5329
subst 5319 5315 4903 5328 5330
+ 17 4936
+ 4915 25
= 5332 5333
spec 5325 4896 5326
spec 5334 5300 5335
subst 5314 5316 4904 5331 5336
refl 5310
law 5338
subst 5313 5309 4904 5337 5339
spec 5325 1 5326
spec 32 5301 5341
subst 5308 5310 4905 5340 5342
+ 4901 5030
+ 5 5344
+ 5296 5033
+ 17 5346
= 5347 25
= 5346 1
+ 4897 4900
+ 4896 5350
+ 1 5351
+ 4898 5352
+ 4916 5295
+ 4915 5354
+ 5 5355
+ 4917 5356
= 5357 1
+ 4898 5351
+ 1 5359
+ 4917 5355
+ 5 5361
= 5362 8
= 5361 1
+ 4898 5350
+ 4896 5365
+ 4917 5354
+ 4915 5367
= 5368 4936
+ 4917 4943
+ 4917 1
+ 4916 5371
= 5370 5372
+ 4956 1
+ 5 5374
= 4959 5375
all 5376
spec 34 4898 846
spec 5377 4897 5378
spec 5373 4900 5379
refl 5366
law 5381
subst 5369 5365 5300 5380 5382
+ 4917 4936
+ 4915 5371
= 5384 5385
spec 5377 4896 5378
spec 5386 5350 5387
subst 5364 5366 5301 5383 5388
refl 5360
law 5390
subst 5363 5359 5301 5389 5391
+ 4917 8
+ 5 5371
= 5393 5394
spec 5377 1 5378
spec 5395 5351 5396
subst 5358 5360 5302 5392 5397
+ 4900 5030
+ 4898 5399
+ 5295 5033
+ 4917 5401
= 5402 5371
= 5401 1
+ 4897 112
+ 4896 5405
+ 1 5406
+ 4899 5407
+ 4916 127
+ 4915 5409
+ 5 5410
+ 4918 5411
= 5412 1
+ 4899 5406
+ 1 5414
+ 4918 5410
+ 5 5416
= 5417 8
= 5416 1
+ 4899 5405
+ 4896 5420
+ 4918 5409
+ 4915 5422
= 5423 4936
+ 4918 4943
+ 4916 4952
= 5425 5426
* 112 519
+ 5428 8
+ 5428 1
+ 5 5430
= 5429 5431
all 5432
spec 34 4899 846
spec 5433 4897 5434
spec 5427 112 5435
refl 5421
law 5437
subst 5424 5420 5350 5436 5438
+ 4918 4936
+ 4915 4952
= 5440 5441
spec 5433 4896 5434
spec 5442 5405 5443
subst 5419 5421 5351 5439 5444
refl 5415
law 5446
subst 5418 5414 5351 5445 5447
+ 4918 8
+ 5 4952
= 5449 5450
spec 5433 1 5434
spec 5451 5406 5452
subst 5413 5415 5352 5448 5453
+ 112 5030
+ 4899 5455
+ 127 5033
+ 4918 5457
= 5458 4952
= 5457 1
+ 112 5029
+ 1 5461
+ 127 5032
+ 5 5463
= 5464 8
= 5463 1
+ 112 4897
+ 4896 5467
+ 127 4916
+ 4915 5469
= 5470 4936
= 128 3808
spec 15 112 846
spec 5472 4897 5473
refl 5468
law 5475
subst 5471 5467 5405 5474 5476
+ 127 4936
+ 4915 128
= 5478 5479
+ 364 8
+ 5 2355
= 5481 5482
all 5483
spec 34 112 846
spec 5484 4896 5485
spec 5480 4897 5486
subst 5466 5468 5406 5477 5487
refl 5462
law 5489
subst 5465 5461 5406 5488 5490
+ 127 8
+ 5 128
= 5492 5493
spec 5484 1 5485
spec 5494 5029 5495
subst 5460 5462 5407 5491 5496
refl 5456
law 5498
subst 5459 5455 5407 5497 5499
+ 5295 1
+ 4918 128
= 5501 5502
+ 5428 5
+ 5504 1
= 5505 5429
all 5506
spec 23 4899 846
spec 5507 112 5508
spec 5503 5030 5509
subst 5404 5456 5408 5500 5510
subst 5404 5408 5352 5454 5511
refl 5400
law 5513
subst 5403 5399 5352 5512 5514
+ 5296 1
+ 4917 5501
= 5516 5517
spec 4961 4900 4962
spec 5518 5030 5519
subst 5349 5400 5353 5515 5520
subst 5349 5353 5302 5398 5521
refl 5345
law 5523
subst 5348 5344 5302 5522 5524
+ 5297 1
+ 17 5516
= 5526 5527
spec 4973 4901 4974
spec 5528 5030 5529
subst 5299 5345 5303 5525 5530
subst 5299 5303 4905 5343 5531
+ 4902 3645
+ 5297 4885
= 5534 5526
= 4885 1
* 5023 1
* 5026 5
= 5538 1
* 5022 1
+ 55 5540
* 5025 5
+ 719 5542
= 5543 1
+ 1 5540
+ 5 5542
= 5546 8
= 5542 1
* 4895 1
+ 5549 5231
* 4914 5
* 512 5
+ 5551 5552
= 5553 1
+ 4896 5231
+ 4915 5552
= 5556 4936
* 512 1
= 5558 5244
spec 66 364 846
spec 5559 1 5560
refl 5555
law 5562
subst 5557 5231 4897 5561 5563
+ 1 5552
= 5553 5565
= 5551 1
* 127 4897
* 364 4916
= 5569 1
* 1 127
* 5571 364
* 4899 1
* 5 5231
= 5573 5574
spec 86 1 846
spec 85 127 5576
spec 5575 364 5577
* 127 1
* 5579 364
* 364 5
* 5581 512
= 5582 5244
= 5231 4897
spec 66 127 846
spec 5584 1 5585
refl 5580
law 5587
subst 5583 5579 5571 5586 5588
= 1 5582
* 5581 1
* 364 59
= 5591 5592
* 5552 1
* 512 59
= 5594 5595
all 5596
spec 86 127 846
spec 5597 1 5598
spec 5593 364 5599
subst 5590 5580 5568 5600 5588
subst 5570 5580 5572 5589 5601
subst 5570 5572 4896 5578 5602
* 127 5231
* 364 5552
= 5605 5231
refl 5604
law 5607
subst 5606 5231 4897 5561 5608
* 4914 1
* 364 5558
= 5610 5611
spec 5597 364 5598
spec 5612 1 5613
subst 5567 5604 5568 5609 5614
subst 5567 5568 4896 5603 5615
refl 5550
law 5617
subst 5566 5549 4896 5616 5618
subst 5554 5555 5029 5564 5619
* 5025 1
+ 5610 5558
= 5621 5622
* 5186 1
* 4955 1
+ 5625 59
= 5624 5626
all 5627
spec 80 4895 846
spec 5628 364 5629
spec 5623 1 5630
subst 5548 5550 5029 5620 5631
refl 5545
law 5633
subst 5547 5540 5029 5632 5634
+ 1 5542
= 5543 5636
spec 56 1 846
refl 5541
law 5639
subst 5637 55 1 5638 5640
subst 5544 5545 5030 5635 5641
* 5026 1
+ 55 5621
= 5643 5644
spec 5238 5022 5239
spec 5645 1 5646
subst 5539 5541 5030 5642 5647
= 4885 64
subst 5649 1514 5023 5278 4888
subst 5536 5537 5030 5648 5650
refl 5533
law 5652
subst 5535 3645 5030 5651 5653
+ 1 4885
= 4893 5655
= 4881 1
= 4881 3808
= 4880 1
= 4880 70
refl 4875
law 5661
subst 5660 1514 5023 5278 5662
subst 5659 5056 4909 5102 5663
refl 4876
law 5665
subst 5658 4875 4909 5664 5666
subst 5657 4939 4902 4977 5667
+ 4876 3645
refl 5669
law 5670
subst 5656 4876 4902 5668 5671
subst 4894 5533 5294 5654 5672
subst 4894 5294 4905 5532 5673
subst 4894 4905 4869 5293 5674
subst 4883 3645 17 4892 5675
subst 4874 4876 512 4879 5676
mp 4870 4871 5677
intro 5678
mp 4867 846 5679
intro 5680
gen 5681
mp 4861 846 5682
intro 5683
dne 5684
mp 4858 846 5685
intro 5686
gen 5687
mp 465 4853 5688
intro 5689
dne 5690
mp 479 4847 5691
intro 5692
intro 5693
intro 5694
gen 5695
gen 5696
gen 5697
gen 5698
gen 5699
mp 489 4840 5700
intro 5701
* 127 112
+ 5703 17
* 666 5704
+ 112 5705
= 5706 1
* 5 112
* 1 5708
* 17 112
* 1 5710
* 112 112
* 17 5712
* 1 5713
+ 17 5710
+ 5 5715
+ 5714 5716
+ 5711 5717
+ 5709 5718
+ 64 5719
* 5 5704
+ 5721 112
* 5722 561
+ 5723 17
= 1 5724
= 5724 1
+ 5714 5715
+ 5711 5727
+ 5709 5728
+ 64 5729
+ 5730 5
* 5 17
* 17 127
* 5 5733
* 112 127
* 5 5735
* 127 127
* 112 5737
* 5 5738
+ 112 5735
+ 5739 5740
+ 5736 5741
+ 5734 5742
+ 5732 5743
+ 5744 17
= 5745 1
+ 5729 5
+ 64 5747
+ 5743 17
+ 5732 5749
+ 5732 1
= 5750 5751
= 5749 1
+ 5728 5
+ 5709 5754
+ 5742 17
+ 5734 5756
+ 5734 1
= 5757 5758
= 5756 1
+ 5727 5
+ 5711 5761
+ 5741 17
+ 5736 5763
+ 5736 1
= 5764 5765
= 5763 1
+ 5715 5
+ 5714 5768
+ 5740 17
+ 5739 5770
+ 5739 1
= 5771 5772
= 5770 1
+ 5 5710
+ 17 5775
+ 112 25
+ 17 113
= 5777 5778
all 5494
spec 34 17 846
spec 5780 5 5781
spec 5779 5710 5782
+ 5710 5
+ 17 5784
+ 5735 17
+ 112 5786
= 5787 113
+ 5735 1
+ 1 5735
= 5789 5790
spec 15 5710 846
spec 5791 5 5792
refl 5785
law 5794
subst 5788 5784 5775 5793 5795
+ 5740 1
+ 112 5789
= 5797 5798
+ 2460 1
= 5800 5492
all 5801
spec 23 17 846
spec 5802 5710 5803
spec 5799 5 5804
subst 5774 5785 5776 5796 5805
subst 5774 5776 5716 5783 5806
refl 5769
law 5808
subst 5773 5768 5716 5807 5809
+ 5741 1
+ 5739 5797
= 5811 5812
* 364 364
* 127 5814
* 17 5815
+ 5816 5
+ 5817 1
+ 5816 8
= 5818 5819
all 5820
spec 23 5714 846
spec 5821 5715 5822
spec 5813 5 5823
subst 5767 5769 5717 5810 5824
refl 5762
law 5826
subst 5766 5761 5717 5825 5827
+ 5742 1
+ 5736 5811
= 5829 5830
* 17 4895
+ 5832 5
+ 5833 1
+ 5832 8
= 5834 5835
all 5836
spec 23 5711 846
spec 5837 5727 5838
spec 5831 5 5839
subst 5760 5762 5718 5828 5840
refl 5755
law 5842
subst 5759 5754 5718 5841 5843
+ 5743 1
+ 5734 5829
= 5845 5846
* 112 364
* 17 5848
+ 5849 5
+ 5850 1
+ 5849 8
= 5851 5852
all 5853
spec 23 5709 846
spec 5854 5728 5855
spec 5847 5 5856
subst 5753 5755 5719 5844 5857
refl 5748
law 5859
subst 5752 5747 5719 5858 5860
+ 5744 1
+ 5732 5845
= 5862 5863
+ 5784 1
+ 5710 8
= 5865 5866
all 5867
spec 23 64 846
spec 5868 5729 5869
spec 5864 5 5870
subst 5746 5748 5720 5861 5871
= 5724 42
= 5723 1
+ 5711 17
+ 64 5875
+ 51 112
* 5876 5877
+ 5736 112
+ 5732 5879
* 5880 5215
= 5881 1
+ 64 5709
+ 5883 5728
+ 5732 5734
+ 5885 1
+ 5732 5758
= 5886 5887
spec 5868 5709 5869
spec 5888 5728 5889
* 64 5877
* 5875 5877
+ 5891 5892
* 5732 5215
* 5879 5215
+ 5894 5895
= 5896 1
+ 5883 5892
+ 5885 5895
= 5899 5886
= 5895 1
+ 5711 5714
+ 5902 5715
+ 5736 5739
+ 5904 1
+ 5736 5772
= 5905 5906
spec 5837 5714 5838
spec 5907 5715 5908
* 5711 5877
* 17 5877
+ 5910 5911
* 5736 5215
* 112 5215
+ 5913 5914
= 5915 1
+ 5902 5911
+ 5904 5914
= 5918 5905
= 5914 1
+ 5069 5710
* 112 51
+ 5922 5735
= 5923 5790
spec 53 17 846
refl 5921
law 5926
subst 5924 5069 17 5925 5927
* 112 216
+ 5922 238
= 5929 5930
* 127 8
* 127 5
+ 5933 5579
= 5932 5934
all 5935
spec 74 17 846
spec 5936 51 5937
spec 5931 112 5938
subst 5920 5921 5715 5928 5939
refl 5917
law 5941
subst 5919 5911 5715 5940 5942
+ 1 5914
= 5915 5944
= 5913 1
* 5711 51
* 5711 112
+ 5947 5948
* 5736 51
* 5736 127
+ 5950 5951
= 5952 1
+ 5711 5948
+ 5736 5951
= 5955 5765
= 5951 1
* 5710 112
* 1 5958
* 5735 127
* 5 5960
= 5961 59
* 5735 1
* 112 5579
= 5963 5964
* 5933 1
* 127 59
= 5966 5967
all 5968
spec 86 17 846
spec 5969 112 5970
spec 5965 112 5971
refl 5959
law 5973
subst 5962 5958 5713 5972 5974
* 5736 1
* 5 5963
= 5976 5977
spec 85 5710 5576
spec 5978 112 5979
subst 5957 5959 5714 5975 5980
refl 5954
law 5982
subst 5956 5948 5714 5981 5983
+ 1 5951
= 5952 5985
spec 53 5711 846
refl 5949
law 5988
subst 5986 5947 5711 5987 5989
subst 5953 5954 5902 5984 5990
* 5736 216
+ 5950 5976
= 5992 5993
* 5832 8
* 5832 5
* 5832 1
+ 5996 5997
= 5995 5998
all 5999
spec 74 5711 846
spec 6000 51 6001
spec 5994 112 6002
subst 5946 5949 5902 5991 6003
refl 5912
law 6005
subst 5945 5910 5902 6004 6006
subst 5916 5917 5903 5943 6007
* 5879 1
+ 5976 238
= 6009 6010
* 5833 1
+ 5997 59
= 6012 6013
all 6014
spec 80 5711 846
spec 6015 17 6016
spec 6011 5877 6017
subst 5901 5912 5903 6008 6018
subst 5901 5903 5728 5909 6019
refl 5898
law 6021
subst 5900 5892 5728 6020 6022
+ 1 5895
= 5896 6024
= 5894 1
* 64 51
* 64 112
+ 6027 6028
* 5732 51
* 5732 127
+ 6030 6031
= 6032 1
+ 64 6028
+ 5732 6031
= 6035 5751
* 5732 1
* 5 70
= 6037 6038
spec 85 5 5576
spec 6039 112 6040
refl 6034
law 6042
subst 6036 6028 5709 6041 6043
+ 1 6031
= 6032 6045
spec 53 64 846
refl 6029
law 6048
subst 6046 6027 64 6047 6049
subst 6033 6034 5883 6044 6050
* 5732 216
+ 6030 6037
= 6052 6053
* 5710 8
* 5710 5
* 5710 1
+ 6056 6057
= 6055 6058
all 6059
spec 74 64 846
spec 6060 51 6061
spec 6054 112 6062
subst 6026 6029 5883 6051 6063
refl 5893
law 6065
subst 6025 5891 5883 6064 6066
subst 5897 5898 5884 6023 6067
* 5880 1
+ 6037 6009
= 6069 6070
* 5784 1
+ 6057 59
= 6072 6073
all 6074
spec 80 64 846
spec 6075 5875 6076
spec 6071 5877 6077
subst 5882 5893 5884 6068 6078
subst 5882 5884 5730 5890 6079
* 5876 283
* 5880 561
= 6082 6069
= 561 1
+ 112 51
spec 5472 51 5473
= 1 5247
= 5247 1
+ 112 0
s 6089
= 5254 193
add0 112
law 6092
refl 6090
law 6094
subst 6091 6089 112 6093 6095
addS 112 0
law 6097
subst 6088 6090 283 6096 6098
refl 6085
law 6100
subst 6087 6085 283 6099 6101
subst 6084 6085 5877 6086 6102
refl 6081
law 6104
subst 6083 283 5877 6103 6105
* 1 561
= 5723 6107
= 5722 1
+ 64 5711
+ 6110 17
+ 5732 5736
+ 6112 1
+ 5732 5765
= 6113 6114
spec 5868 5711 5869
spec 6115 17 6116
= 5722 2666
= 5721 1
* 1 5775
* 5 25
+ 5732 59
= 6121 6122
spec 73 5 5120
spec 6123 5710 6124
= 5721 59
= 5704 1
= 5704 42
= 5579 5571
spec 66 112 846
spec 6129 17 6130
refl 445
law 6132
subst 6128 348 5710 6131 6133
subst 6127 5784 5775 5793 6134
refl 448
law 6136
subst 6126 445 5775 6135 6137
subst 6119 6120 6110 6125 6138
refl 449
law 6140
subst 6118 448 6110 6139 6141
subst 6109 6111 5876 6117 6142
refl 450
law 6144
subst 6108 449 5876 6143 6145
subst 5874 6081 5878 6106 6146
subst 5874 5878 5730 6080 6147
refl 451
law 6149
subst 5873 450 5730 6148 6150
subst 5726 5731 5720 5872 6151
subst 5725 451 5720 6152 6150
+ 5714 5775
+ 5711 6154
+ 5709 6155
+ 64 6156
+ 17 6157
+ 17 5735
+ 5739 6159
+ 5736 6160
+ 5734 6161
+ 5732 6162
+ 112 6163
= 6164 1
+ 17 6156
+ 64 6166
+ 112 6162
+ 5732 6168
= 6169 5751
= 6168 1
+ 17 6155
+ 5709 6172
+ 112 6161
+ 5734 6174
= 6175 5758
= 6174 1
+ 17 6154
+ 5711 6178
+ 112 6160
+ 5736 6180
= 6181 5765
= 6180 1
+ 5714 5776
+ 112 6159
+ 5739 6185
= 6186 5772
refl 6184
law 6188
subst 6187 5776 5716 5783 6189
+ 112 5772
+ 5739 113
= 6191 6192
spec 5780 5714 5781
spec 6193 5775 6194
subst 6183 6184 5717 6190 6195
refl 6179
law 6197
subst 6182 6178 5717 6196 6198
+ 112 5765
+ 5736 113
= 6200 6201
spec 5780 5711 5781
spec 6202 6154 6203
subst 6177 6179 5718 6199 6204
refl 6173
law 6206
subst 6176 6172 5718 6205 6207
+ 112 5758
+ 5734 113
= 6209 6210
spec 5780 5709 5781
spec 6211 6155 6212
subst 6171 6173 5719 6208 6213
refl 6167
law 6215
subst 6170 6166 5719 6214 6216
+ 112 5751
+ 5732 113
= 6218 6219
spec 5780 64 5781
spec 6220 6156 6221
subst 6165 6167 5720 6217 6222
= 5706 113
= 5705 1
* 1 112
+ 1 6226
+ 51 6227
* 6228 5775
* 5 127
+ 5 6230
+ 51 6231
* 6232 6159
= 6233 1
+ 5709 5902
+ 64 6235
+ 5775 6236
+ 5734 5904
+ 5732 6238
+ 6159 6239
= 6240 1
+ 5714 5710
+ 5711 6242
+ 5709 6243
+ 64 6244
+ 5 6245
+ 5739 5735
+ 5736 6247
+ 5734 6248
+ 5732 6249
+ 17 6250
= 6251 1
+ 5 6244
+ 64 6253
+ 17 6249
+ 5732 6255
= 6256 5751
= 6255 1
+ 5 6243
+ 5709 6259
+ 17 6248
+ 5734 6261
= 6262 5758
= 6261 1
+ 5 6242
+ 5711 6265
+ 17 6247
+ 5736 6267
= 6268 5765
+ 17 5772
+ 5739 25
= 6270 6271
spec 5325 5714 5326
spec 6272 5710 6273
refl 6266
law 6275
subst 6269 6265 6154 6274 6276
+ 17 5765
+ 5736 25
= 6278 6279
spec 5325 5711 5326
spec 6280 6242 6281
subst 6264 6266 6155 6277 6282
refl 6260
law 6284
subst 6263 6259 6155 6283 6285
+ 17 5758
+ 5734 25
= 6287 6288
spec 5325 5709 5326
spec 6289 6243 6290
subst 6258 6260 6156 6286 6291
refl 6254
law 6293
subst 6257 6253 6156 6292 6294
+ 17 5751
+ 5732 25
= 6296 6297
spec 5325 64 5326
spec 6298 6244 6299
subst 6252 6254 6157 6295 6300
+ 5710 6236
+ 5 6302
+ 5735 6239
+ 17 6304
= 6305 25
= 6304 1
+ 5710 6235
+ 64 6308
+ 5735 6238
+ 5732 6310
= 6311 5751
= 6310 1
+ 5710 5902
+ 5709 6314
+ 5735 5904
+ 5734 6316
= 6317 5758
= 6316 1
+ 5710 5714
+ 5711 6320
+ 5735 5739
+ 5736 6322
= 6323 5765
spec 5791 5714 5792
refl 6321
law 6326
subst 6324 6320 6242 6325 6327
+ 5735 5765
+ 5736 5789
= 6329 6330
+ 4895 8
+ 4895 1
+ 5 6333
= 6332 6334
all 6335
spec 34 5710 846
spec 6336 5711 6337
spec 6331 5714 6338
subst 6319 6321 6243 6328 6339
refl 6315
law 6341
subst 6318 6314 6243 6340 6342
+ 5735 5758
+ 5734 5789
= 6344 6345
spec 6336 5709 6337
spec 6346 5902 6347
subst 6313 6315 6244 6343 6348
refl 6309
law 6350
subst 6312 6308 6244 6349 6351
+ 5735 5751
+ 5732 5789
= 6353 6354
spec 6336 64 6337
spec 6355 6235 6356
subst 6307 6309 6245 6352 6357
refl 6303
law 6359
subst 6306 6302 6245 6358 6360
+ 6159 1
+ 17 5789
= 6362 6363
spec 4973 5710 4974
spec 6364 6236 6365
subst 6241 6303 6246 6361 6366
subst 6241 6246 6157 6301 6367
* 51 5775
* 6227 5775
+ 6369 6370
* 51 6159
* 6231 6159
+ 6372 6373
= 6374 1
+ 5775 6370
+ 6159 6373
= 6377 6362
= 6373 1
+ 5709 5714
+ 6110 6380
+ 5734 5739
+ 6112 6382
= 6383 1
+ 5711 6380
+ 64 6385
+ 5736 6382
+ 5732 6387
= 6388 5751
+ 5736 5758
+ 5734 5765
= 6390 6391
+ 5832 1
+ 5 6393
= 5835 6394
all 6395
spec 34 5711 846
spec 6396 5709 6397
spec 6392 5714 6398
refl 6386
law 6400
subst 6389 6385 6235 6399 6401
spec 6115 6380 6116
subst 6384 6386 6236 6402 6403
* 6226 5775
+ 6120 6405
* 5 6159
* 6230 6159
+ 6407 6408
= 6409 1
+ 6110 6405
+ 6112 6408
= 6412 6113
= 6408 1
* 6226 5
* 6226 5710
+ 6415 6416
* 6230 17
* 6230 5735
+ 6418 6419
= 6420 1
+ 5709 6416
+ 5734 6419
= 6423 5758
= 6419 1
* 112 5710
* 1 6426
* 127 5735
* 5 6428
= 6429 59
= 6428 1
* 348 112
* 5703 127
= 6433 5571
refl 6432
law 6435
subst 6434 348 5710 6131 6436
= 1 6433
* 5703 1
* 127 238
= 6439 6440
all 5593
spec 86 112 846
spec 6442 17 6443
spec 6441 112 6444
subst 6438 6432 6426 6445 6436
subst 6431 6432 5958 6437 6446
subst 6431 5958 5713 5972 6447
refl 6427
law 6449
subst 6430 6426 5713 6448 6450
* 6230 1
* 5 5579
= 6452 6453
spec 85 112 5576
spec 6454 5710 6455
subst 6425 6427 5714 6451 6456
refl 6422
law 6458
subst 6424 6416 5714 6457 6459
+ 1 6419
= 6420 6461
= 6418 1
* 1 148
* 5 146
= 6465 59
spec 6129 5 6130
refl 6464
law 6468
subst 6466 148 5708 6467 6469
spec 6454 5 6455
subst 6463 6464 5709 6470 6471
refl 6417
law 6473
subst 6462 6415 5709 6472 6474
subst 6421 6422 6380 6460 6475
* 6230 25
+ 6418 6452
= 6477 6478
* 17 364
* 6480 8
* 6480 5
* 6480 1
+ 6482 6483
= 6481 6484
all 6485
spec 74 6226 846
spec 6486 5 6487
spec 6479 5710 6488
subst 6414 6417 6380 6476 6489
refl 6411
law 6491
subst 6413 6405 6380 6490 6492
+ 1 6408
= 6409 6494
refl 6406
law 6496
subst 6495 6120 6110 6125 6497
subst 6410 6411 6381 6493 6498
* 6231 1
+ 59 6452
= 6500 6501
spec 79 6226 5146
spec 6502 5775 6503
subst 6379 6406 6381 6499 6504
subst 6379 6381 6236 6404 6505
refl 6376
law 6507
subst 6378 6370 6236 6506 6508
+ 1 6373
= 6374 6510
= 6372 1
* 51 5710
+ 719 6513
* 51 5735
+ 1393 6515
= 6516 1
+ 5 6513
+ 17 6515
= 6519 25
spec 56 5710 846
refl 6518
law 6522
subst 6520 6513 5710 6521 6523
+ 1 6515
= 6516 6525
spec 56 5 846
refl 6514
law 6528
subst 6526 719 5 6527 6529
subst 6517 6518 5775 6524 6530
* 51 25
+ 1393 55
= 6532 6533
* 51 8
+ 719 55
= 6535 6536
all 6537
spec 74 51 846
spec 6538 5 6539
spec 6534 5710 6540
subst 6512 6514 5775 6531 6541
refl 6371
law 6543
subst 6511 6369 5775 6542 6544
subst 6375 6376 6237 6509 6545
* 6232 1
+ 55 6500
= 6547 6548
spec 5238 6227 5239
spec 6549 5775 6550
subst 6234 6371 6237 6546 6551
subst 6234 6237 6157 6368 6552
* 6228 445
* 6232 5704
= 6555 6547
refl 6554
law 6557
subst 6556 445 5775 6135 6558
* 1 5704
= 5705 6560
= 666 1
+ 6227 51
+ 6231 51
= 6564 1
+ 51 6226
+ 1 6566
+ 5 216
+ 51 8
= 6568 6569
spec 34 1 846
spec 33 51 6571
spec 6570 6226 6572
+ 6226 51
+ 1 6574
+ 6230 51
+ 5 6576
= 6577 8
+ 6230 1
+ 1 6230
= 6579 6580
spec 15 6226 846
spec 6581 51 6582
refl 6575
law 6584
subst 6578 6574 6566 6583 6585
+ 6231 1
+ 5 6579
= 6587 6588
spec 22 6226 5016
spec 6589 51 6590
subst 6565 6575 6567 6586 6591
subst 6565 6567 6228 6573 6592
s 6227
= 1 6564
+ 6227 0
s 6596
+ 6231 0
s 6598
= 6599 193
add0 6227
law 6601
refl 6597
law 6603
subst 6600 6596 6227 6602 6604
addS 6227 0
law 6606
subst 6565 6597 6594 6605 6607
refl 6563
law 6609
subst 6595 6563 6594 6608 6610
= 666 193
= 568 1
* 5877 1
* 5215 5
= 6615 1
+ 55 238
+ 719 5933
= 6618 1
+ 1 238
+ 5 5933
= 6621 8
spec 6129 1 6130
refl 6620
law 6624
subst 6622 238 6226 6623 6625
+ 1 5933
= 6618 6627
refl 6617
law 6629
subst 6628 55 1 5638 6630
subst 6619 6620 6227 6626 6631
* 5215 1
+ 55 5579
= 6633 6634
spec 5238 112 5239
spec 6635 1 6636
subst 6616 6617 6227 6632 6637
= 568 64
refl 288
law 6640
subst 6639 283 5877 6103 6641
subst 6613 6614 6227 6638 6642
refl 444
law 6644
subst 6612 288 6227 6643 6645
subst 6562 6594 6563 6611 6646
subst 6562 6563 6228 6593 6647
refl 446
law 6649
subst 6561 444 6228 6648 6650
subst 6225 6554 6229 6559 6651
subst 6225 6229 6157 6553 6652
refl 447
law 6654
subst 6224 446 6157 6653 6655
subst 5707 6158 5720 6223 6656
subst 5707 5720 451 6153 6657
gen 6658
gen 6659
gen 6660
gen 6661
mp 456 5702 6662
intro 6663
imp 423 4415
all 6665
imp 6666 89
all 6667
imp 6668 89
imp 204 6669
all 6670
spec 6670 1 846
spec 92 1 846
mp 92 6672 6673
intro 6674
imp 287 4415
all 6676
imp 6677 89
all 6678
imp 6679 89
imp 379 6680
imp 6670 6681
all 6682
= 7 0
imp 6684 89
all 6685
imp 6686 89
imp 6687 434
all 6688
imp 6689 89
all 6690
imp 6691 89
imp 97 6692
ind 6670
* 6 112
s 6695
* 6696 1
* 303 0
s 6698
= 6697 6699
imp 6700 89
all 6701
imp 6702 89
imp 6687 6703
all 6704
spec 6690 0 846
spec 181 1 846
imp 97 186
imp 2922 6708
= 665 17
imp 6710 89
all 6711
imp 6712 89
imp 108 2955
imp 6713 6714
all 6715
spec 125 193 846
spec 6716 0 6717
spec 6709 1 6718
mp 6687 6719 846
spec 97 1 846
mp 97 6720 6721
mp 180 6707 6722
intro 6723
dne 6724
intro 6725
gen 6726
mp 6705 6706 6727
intro 6728
intro 6729
mp 6693 6694 6730
spec 3608 5 3609
mp 102 6732 3611
mp 379 6733 846
mp 204 846 6734
= 7 561
imp 6736 89
all 6737
imp 6738 89
* 1580 17
s 6740
= 4425 6741
imp 6742 89
all 6743
imp 6744 89
imp 6739 6745
all 6746
imp 6747 89
all 6748
imp 6749 89
* 384 5
= 6751 4636
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
= 169 112
imp 6758 89
all 6759
imp 6760 89
= 113 112
imp 6762 89
all 6763
imp 6764 89
* 514 5
= 6766 4647
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 4406 6773
imp 4575 6774
imp 3057 6775
imp 3050 6776
imp 2550 3099
imp 229 6778
all 6779
* 685 5
s 4672
= 6781 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 379 6789
imp 3180 6790
imp 6780 6791
imp 3095 6792
all 6793
= 216 519
imp 6795 89
all 6796
imp 6797 89
= 59 690
imp 6799 89
all 6800
imp 6801 89
imp 363 6802
imp 229 6803
all 6804
* 1724 5
* 3253 1
s 6807
= 6806 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 379 6815
imp 375 6816
imp 6805 6817
imp 6798 6818
all 6819
all 6820
spec 400 112 846
spec 6821 17 6822
spec 6794 17 6823
spec 6777 5 6824
mp 359 6825 846
mp 371 6826 846
spec 92 17 846
mp 6765 6827 6828
mp 6761 6829 846
= 7 563
imp 6831 89
all 6832
imp 6833 89
* 4780 17
s 6835
= 4808 6836
imp 6837 89
all 6838
imp 6839 89
imp 6834 6840
all 6841
imp 6842 89
all 6843
imp 6844 89
= 7 850
imp 6846 89
all 6847
imp 6848 89
* 3354 1
* 3388 17
s 6851
= 6850 6852
imp 6853 89
all 6854
imp 6855 89
imp 6849 6856
all 6857
imp 6858 89
all 6859
imp 6860 89
* 127 6836
+ 6862 17
* 4780 6863
s 6864
= 4808 6865
imp 6866 89
all 6867
imp 6868 89
imp 6834 6869
all 6870
* 17 4636
+ 6872 1
spec 6859 6873 846
* 1724 1
= 6875 5
imp 6876 89
all 6877
imp 6878 89
s 4885
* 4473 6880
* 112 6880
+ 6882 5
* 1580 6883
s 6884
= 1 6865
* 4780 1
s 6887
* 127 6888
+ 6889 1
* 4780 6890
s 6891
* 4782 6888
= 6892 6893
* 3388 1
s 6895
* 5 6896
+ 6897 1
* 3388 6898
s 6899
* 3388 5
s 6901
* 6902 6896
= 6900 6903
all 6904
spec 411 1580 846
spec 6905 112 6906
spec 6894 5 6907
refl 6885
law 6909
subst 6886 6885 6881 6908 6910
= 1 127
imp 6912 89
* 4782 6836
= 4808 6914
imp 6915 89
all 6916
imp 6917 89
* 3388 364
s 6919
= 6875 6920
imp 6921 89
all 6922
imp 6923 89
* 6920 5
= 6875 6925
imp 6926 89
all 6927
imp 6928 89
imp 6924 6929
= 4732 17
imp 6931 89
all 6932
imp 6933 89
= 4732 69
imp 6935 89
all 6936
imp 6937 89
imp 6934 6938
all 6939
* 193 512
s 6941
spec 249 6942 846
spec 6940 4473 6943
spec 6930 6880 6944
= 7 364
imp 6946 89
all 6947
imp 6948 89
= 6850 6920
imp 6950 89
all 6951
imp 6952 89
imp 752 6953
spec 6954 1 846
spec 209 127 1864
spec 251 127 1866
mp 6834 6957 846
mp 2363 6956 6958
mp 6913 6959 846
mp 6949 6955 6960
mp 4812 6945 6961
mp 6918 846 6962
intro 6963
* 3388 112
s 6965
* 6920 6966
= 6850 6967
imp 6968 89
all 6969
imp 6970 89
subst 1914 1 127 846 1916
* 850 690
s 6973
* 6974 1
= 6975 5
imp 6976 89
all 6977
imp 6978 89
* 6880 4473
= 1 6914
* 4782 1
* 1 4782
= 6982 6983
spec 66 4473 846
spec 6984 6880 6985
refl 6881
law 6987
subst 6981 6881 6980 6986 6988
* 563 519
s 6990
* 6991 1
= 6992 6836
imp 6993 89
all 6994
imp 6995 89
= 6975 6966
imp 6997 89
all 6998
imp 6999 89
* 6966 5
= 6975 7001
imp 7002 89
all 7003
imp 7004 89
imp 7000 7005
* 867 1032
s 7007
* 7008 1
= 7009 17
imp 7010 89
all 7011
imp 7012 89
= 7009 69
imp 7014 89
all 7015
imp 7016 89
imp 7013 7017
all 7018
* 561 512
s 7020
spec 249 7021 846
spec 7019 6880 7022
spec 7006 4473 7023
* 7021 17
= 7025 6880
spec 6994 17 846
mp 7026 7027 846
intro 7028
mp 6996 7024 7029
subst 6979 6980 6881 6989 7030
subst 6971 127 1 6972 7031
mp 6918 846 7032
intro 7033
mp 6913 6964 7034
intro 7035
dne 7036
subst 6879 6881 6885 6911 7037
intro 7038
gen 7039
mp 6871 6874 7040
intro 7041
mp 6861 846 7042
intro 7043
gen 7044
mp 6754 846 7045
intro 7046
dne 7047
mp 6845 846 7048
intro 7049
gen 7050
mp 6757 6830 7051
intro 7052
dne 7053
mp 6750 846 7054
intro 7055
gen 7056
mp 6668 6735 7057
intro 7058
dne 7059
intro 7060
intro 7061
gen 7062
mp 6683 6731 7063
mp 6671 6675 7064
intro 7065
intro 7066
gen 7067
gen 7068
mp 443 6664 7069
intro 7070
* 17 1657
+ 7072 5
* 112 7073
s 7074
= 7075 1
* 17 17
* 5 7077
* 1 7078
* 1 17
+ 7080 5732
+ 7079 7081
+ 51 7082
s 348
* 7084 1657
= 1 7085
= 7085 1
+ 51 5732
+ 51 7080
* 7088 7089
+ 51 5710
+ 51 5708
* 7091 7092
= 7093 1
+ 7079 5732
+ 7089 7095
* 5 5713
+ 7097 5710
+ 7092 7098
= 7099 1
+ 7080 7095
+ 51 7101
+ 5708 7098
+ 51 7103
= 7104 216
+ 7097 1
+ 5708 7106
+ 5708 1
+ 7097 7108
= 7107 7109
+ 5733 8
+ 5733 1
+ 5 7112
= 7111 7113
all 7114
spec 34 7080 846
spec 7115 7079 7116
spec 7110 5732 7117
refl 7102
law 7119
subst 7105 7101 7082 7118 7120
+ 7092 1
+ 51 7108
= 7122 7123
+ 5234 1
= 7125 6569
all 7126
spec 23 51 846
spec 7127 7080 7128
spec 7124 7095 7129
subst 7100 7102 7083 7121 7130
* 51 7089
* 5732 7089
+ 7132 7133
* 51 7092
* 5710 7092
+ 7135 7136
= 7137 1
+ 7089 7133
+ 7092 7136
= 7140 7122
= 7136 1
+ 5732 7079
+ 5710 1
+ 1 5710
= 7144 7145
spec 15 5732 846
spec 7146 7079 7147
* 5732 7080
+ 6030 7149
* 5710 51
* 5710 5708
+ 7151 7152
= 7153 1
+ 5732 7149
+ 5710 7152
= 7156 7144
= 7152 1
* 1 7077
* 5 7159
* 5 5712
* 17 7161
= 7162 1
* 64 7077
spec 6039 7077 6040
* 59 7077
* 69 5712
* 1 5712
= 7167 7168
= 70 7080
spec 66 5 846
spec 7170 1 7171
refl 7166
law 7173
subst 7169 59 64 7172 7174
= 1 7167
* 148 1
* 112 59
= 7177 7178
all 7179
spec 86 5 846
spec 7180 1 7181
spec 84 7077 7182
subst 7176 7166 7160 7183 7174
subst 7163 7166 7164 7175 7184
subst 7163 7164 7079 7165 7185
* 17 7080
* 5 7187
* 112 5708
* 17 7189
= 7190 70
= 7189 1
* 7080 17
* 5708 1
* 5 238
= 7194 7195
spec 85 17 5576
spec 7196 17 7197
* 70 17
* 148 112
= 7200 6226
= 238 6226
spec 66 17 846
spec 7202 1 7203
refl 7199
law 7205
subst 7201 70 7080 7204 7206
= 1 7200
spec 5969 1 5970
spec 7179 17 7209
subst 7208 7199 7187 7210 7206
subst 7192 7199 7193 7207 7211
subst 7192 7193 7159 7198 7212
refl 7188
law 7214
subst 7191 7187 7159 7213 7215
* 17 238
= 6057 7217
spec 7180 17 7181
spec 7218 7080 7219
subst 7158 7188 7160 7216 7220
subst 7158 7160 7079 7186 7221
refl 7155
law 7223
subst 7157 7149 7079 7222 7224
+ 1 7152
= 7153 7226
spec 53 5732 846
refl 7150
law 7229
subst 7227 6030 5732 7228 7230
subst 7154 7155 7143 7225 7231
* 5710 216
+ 7151 6057
= 7233 7234
* 5735 8
* 5735 5
+ 7237 5963
= 7236 7238
all 7239
spec 74 5732 846
spec 7240 51 7241
spec 7235 7080 7242
subst 7142 7150 7143 7232 7243
subst 7142 7143 7095 7148 7244
refl 7139
law 7246
subst 7141 7133 7095 7245 7247
+ 1 7136
= 7137 7249
= 7135 1
* 51 51
* 51 7080
+ 7252 7253
* 51 5708
+ 7252 7255
= 7256 1
+ 51 7253
+ 51 7255
= 7259 216
spec 56 7080 846
refl 7258
law 7262
subst 7260 7253 7080 7261 7263
+ 1 7255
= 7256 7265
spec 56 51 846
refl 7254
law 7268
subst 7266 7252 51 7267 7269
subst 7257 7258 7089 7264 7270
* 51 216
+ 7252 55
= 7272 7273
spec 6538 51 6539
spec 7274 7080 7275
subst 7251 7254 7089 7271 7276
refl 7134
law 7278
subst 7250 7132 7089 7277 7279
subst 7138 7139 7096 7248 7280
* 7091 1
+ 55 6057
= 7282 7283
spec 5238 5732 5239
spec 7284 7089 7285
subst 7094 7134 7096 7281 7286
subst 7094 7096 7083 7131 7287
* 7088 402
* 7091 1657
= 7290 7282
= 1657 1
+ 7080 51
+ 1 5708
= 7108 7294
spec 15 7080 846
spec 7295 51 7296
s 7080
+ 5708 51
= 1 7299
= 7299 1
+ 7080 0
s 7302
+ 5708 0
s 7304
= 7305 193
add0 7080
law 7307
refl 7303
law 7309
subst 7306 7302 7080 7308 7310
addS 7080 0
law 7312
subst 7301 7303 7298 7311 7313
refl 7293
law 7315
subst 7300 7293 7298 7314 7316
= 1657 193
refl 402
law 7319
subst 7318 70 7080 7204 7320
subst 7292 7298 7293 7317 7321
subst 7292 7293 7089 7297 7322
refl 7289
law 7324
subst 7291 402 7089 7323 7325
* 1 1657
= 7085 7327
= 7084 1
+ 5732 51
spec 7146 51 7147
s 5732
+ 5710 51
= 1 7333
= 7333 1
+ 5732 0
s 7336
+ 5710 0
s 7338
= 7339 193
add0 5732
law 7341
refl 7337
law 7343
subst 7340 7336 5732 7342 7344
addS 5732 0
law 7346
subst 7335 7337 7332 7345 7347
refl 7330
law 7349
subst 7334 7330 7332 7348 7350
= 7084 193
spec 7202 5 7203
refl 407
law 7354
subst 7352 69 5732 7353 7355
subst 7329 7332 7330 7351 7356
subst 7329 7330 7088 7331 7357
refl 408
law 7359
subst 7328 407 7088 7358 7360
subst 7087 7289 7090 7326 7361
subst 7087 7090 7083 7288 7362
subst 7086 408 7083 7363 7360
+ 7082 51
+ 5708 5710
+ 7097 7366
+ 7367 51
= 7368 1
+ 51 7081
+ 7079 7370
+ 7097 216
+ 51 7106
= 7372 7373
* 17 5738
+ 7375 8
+ 7375 1
+ 5 7377
= 7376 7378
all 7379
spec 34 7079 846
spec 7380 51 7381
spec 7374 7081 7382
+ 7081 51
+ 7079 7384
+ 7366 51
+ 7097 7386
= 7387 7106
= 7386 1
+ 7080 7088
+ 5708 216
= 7391 7123
spec 7115 51 7116
spec 7392 5732 7393
+ 7080 7330
+ 5708 7333
= 7396 7108
refl 7395
law 7398
subst 7397 7330 7088 7331 7399
+ 7366 1
+ 5708 7144
= 7401 7402
+ 5733 5
+ 7404 1
= 7405 7111
all 7406
spec 23 7080 846
spec 7407 5732 7408
spec 7403 51 7409
subst 7389 7395 7390 7400 7410
subst 7389 7390 7370 7394 7411
refl 7385
law 7413
subst 7388 7384 7370 7412 7414
+ 7367 1
+ 7097 7401
= 7416 7417
+ 7375 5
+ 7419 1
= 7420 7376
all 7421
spec 23 7079 846
spec 7422 7081 7423
spec 7418 51 7424
subst 7369 7385 7371 7415 7425
subst 7369 7371 7083 7383 7426
s 7082
= 1 7368
+ 7082 0
s 7430
+ 7367 0
s 7432
= 7433 193
add0 7082
law 7435
refl 7431
law 7437
subst 7434 7430 7082 7436 7438
addS 7082 0
law 7440
subst 7369 7431 7428 7439 7441
refl 7365
law 7443
subst 7429 7365 7428 7442 7444
= 7075 193
= 7074 1
* 1 5732
+ 7448 5
+ 1 7449
* 17 7450
* 5 5710
+ 7452 17
+ 5 7453
* 112 7454
= 7455 1
* 17 7449
+ 70 7457
* 112 7453
+ 148 7459
= 7460 1
+ 7080 7457
+ 5708 7459
= 7463 7108
= 7459 1
* 17 7448
+ 7466 69
* 112 7452
+ 7468 348
= 7469 1
+ 7079 69
+ 7097 348
= 7472 7106
refl 7471
law 7474
subst 7473 69 5732 7353 7475
+ 1 348
= 7469 7477
= 7468 1
* 17 5732
* 1 7480
* 5 6426
= 7482 59
= 6426 1
* 5732 17
spec 7218 17 7219
* 69 17
= 6432 6226
refl 7487
law 7489
subst 7488 69 5732 7353 7490
= 1 6432
* 348 1
* 112 70
= 7493 7494
spec 5969 5 5970
spec 7495 17 7496
subst 7492 7487 7480 7497 7490
subst 7484 7487 7485 7491 7498
subst 7484 7485 7078 7486 7499
refl 7481
law 7501
subst 7483 7480 7078 7500 7502
* 7080 5732
spec 7196 5732 7197
* 70 5732
* 148 5710
= 7507 5711
refl 7506
law 7509
subst 7508 70 7080 7204 7510
= 1 7507
spec 7179 5732 7209
subst 7512 7506 7466 7513 7510
subst 7479 7506 7504 7511 7514
subst 7479 7504 7481 7505 7515
subst 7479 7481 7079 7503 7516
refl 7467
law 7518
subst 7478 7466 7079 7517 7519
subst 7470 7471 7095 7476 7520
+ 7452 1
* 112 7522
+ 7468 238
= 7523 7524
spec 5936 7448 5937
spec 7525 5 7526
subst 7465 7467 7095 7521 7527
refl 7462
law 7529
subst 7464 7457 7095 7528 7530
+ 1 7459
= 7460 7532
refl 7458
law 7534
subst 7533 70 7080 7204 7535
subst 7461 7462 7101 7531 7536
spec 5936 1 5937
spec 5082 7449 7538
subst 7456 7458 7101 7537 7539
subst 7456 7101 7082 7118 7540
= 7074 238
= 7073 1
+ 7449 1
+ 7453 5
= 7545 1
+ 7448 13
+ 7452 8
+ 5 7522
= 7548 7549
* 17 5735
+ 7551 8
+ 7551 1
+ 5 7553
= 7552 7554
all 7555
spec 34 7448 846
spec 7556 1 7557
spec 7550 5 7558
+ 7448 8
+ 7452 18
= 7561 7522
refl 7560
law 7563
subst 7562 8 13 5283 7564
+ 7453 1
+ 7452 25
= 7566 7567
+ 7551 5
+ 7569 1
= 7570 7552
all 7571
spec 23 7448 846
spec 7572 5 7573
spec 7568 1 7574
subst 7546 7560 7547 7565 7575
subst 7546 7547 7450 7559 7576
= 7073 13
= 7072 1
* 5 7089
* 17 7092
= 7581 1
+ 5 7448
spec 4384 7448 4385
* 5 7080
+ 5066 7585
* 17 5708
+ 5069 7587
= 7588 1
+ 5 7585
+ 17 7587
= 7591 25
= 7587 1
* 64 17
spec 6039 17 6040
* 59 17
* 69 112
= 7597 6226
refl 7596
law 7599
subst 7598 59 64 7172 7600
= 1 7597
spec 84 17 7182
subst 7602 7596 7585 7603 7600
subst 7593 7596 7594 7601 7604
subst 7593 7594 7448 7595 7605
refl 7590
law 7607
subst 7592 7585 7448 7606 7608
+ 1 7587
= 7588 7610
refl 7586
law 7612
subst 7611 5066 5 5092 7613
subst 7589 7590 7583 7609 7614
spec 5099 7080 5100
subst 7582 7586 7583 7615 7616
subst 7582 7583 7449 7584 7617
= 7072 70
refl 403
law 7620
subst 7619 402 7089 7323 7621
subst 7579 7580 7449 7618 7622
refl 404
law 7624
subst 7578 403 7449 7623 7625
subst 7543 7544 7450 7577 7626
refl 405
law 7628
subst 7542 404 7450 7627 7629
subst 7447 7451 7082 7541 7630
refl 406
law 7632
subst 7446 405 7082 7631 7633
subst 7076 7428 7365 7445 7634
subst 7076 7365 7083 7427 7635
subst 7076 7083 408 7364 7636
gen 7637
gen 7638
gen 7639
mp 412 7071 7640
intro 7641
* 1424 5
* 7021 1
s 7644
= 7643 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
= 58 364
imp 7653 89
all 7654
spec 3056 193 846
spec 220 1 846
mp 220 7656 7657
= 113 127
imp 7659 89
all 7660
imp 7661 89
imp 635 186
imp 2884 7663
spec 6716 17 6717
spec 7664 112 7665
+ 193 5
= 7667 17
spec 421 5 846
+ 6 17
= 7670 1
+ 51 13
+ 168 5
= 1 7673
= 7673 1
+ 51 17
+ 7676 5
= 7677 1
+ 51 18
= 7679 216
refl 6569
law 7681
subst 7680 8 13 5283 7682
+ 7676 1
+ 51 25
= 7684 7685
spec 7127 5 7128
spec 7686 1 7687
subst 7678 6569 7672 7683 7688
= 7673 13
= 168 1
+ 5 51
spec 4384 51 4385
+ 17 51
= 1 7694
= 7694 1
+ 5 0
s 7697
+ 17 0
s 7699
= 7700 193
add0 5
law 7702
refl 7698
law 7704
subst 7701 7697 5 7703 7705
addS 5 0
law 7707
subst 7696 7698 6 7706 7708
refl 7692
law 7710
subst 7695 7692 6 7709 7711
subst 7691 7692 5234 7693 7712
refl 7
law 7714
subst 7690 6 5234 7713 7715
subst 7675 7125 7672 7689 7716
subst 7674 7 7672 7717 7715
+ 216 5
spec 7127 1 7128
spec 7126 5 7720
= 7670 42
= 6 1
+ 1 51
spec 15 1 846
spec 14 51 7725
= 1 7692
= 7692 1
+ 1 0
s 7729
= 7698 193
add0 1
law 7732
refl 7730
law 7734
subst 7731 7729 1 7733 7735
addS 1 0
law 7737
subst 7728 7730 193 7736 7738
refl 7724
law 7740
subst 7727 7724 193 7739 7741
subst 7723 7724 216 7726 7742
refl 7667
law 7744
subst 7722 193 216 7743 7745
subst 7671 7719 7672 7721 7746
subst 7671 7672 7 7718 7747
subst 7671 7 17 846 7748
mp 7668 7669 7749
intro 7750
mp 423 7666 7751
mp 7662 7752 846
mp 4406 7658 7753
* 1691 5
s 6992
= 7755 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
* 1424 1
* 1423 1423
* 1423 7765
s 7766
= 7764 7767
imp 7768 89
all 7769
= 216 1423
imp 7771 89
all 7772
imp 7773 89
spec 346 380 846
= 216 568
imp 7776 89
all 7777
imp 7778 89
imp 229 7779
imp 4583 7780
spec 236 168 846
spec 7781 364 7782
mp 4579 7783 4614
mp 3095 7784 846
mp 7774 7775 7785
* 563 690
s 7787
* 7788 5
s 6975
= 7789 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
* 561 17
* 561 1690
* 7798 7799
+ 7800 5
* 1691 7801
= 7802 7756
imp 7803 89
all 7804
imp 7805 89
* 283 5
* 283 1423
* 7807 7808
+ 7809 1
spec 7795 7810 846
* 1424 7810
* 7021 7809
s 7813
= 7812 7814
spec 7804 7809 846
= 7802 1
* 1424 7809
+ 7818 7764
* 1691 7800
+ 7820 7755
= 7821 1
+ 7818 7767
* 1690 1690
* 1690 7824
s 7825
+ 7820 7826
= 7827 1
* 513 7809
s 7829
+ 7818 7830
* 1468 7800
s 7832
+ 7820 7833
= 7834 1
+ 1424 513
* 7836 7809
s 7837
+ 1691 1468
* 7839 7800
s 7840
* 1 7800
s 7842
= 7841 7843
= 1 6991
= 6991 1
+ 283 168
* 7847 512
s 7848
+ 561 283
* 7850 519
s 7851
= 7852 1
+ 1423 513
s 7854
= 1 7839
+ 1691 1
+ 1690 1
s 7858
= 7857 7859
spec 11 1423 846
spec 7860 513 7861
refl 7836
law 7863
subst 7856 7836 7855 7862 7864
= 7852 193
* 7850 1
+ 571 288
= 7867 7868
+ 563 5
* 7870 1
+ 3824 59
= 7871 7872
all 7873
spec 80 283 846
spec 7874 168 7875
spec 7869 512 7876
refl 7849
law 7878
subst 7866 7848 7854 7877 7879
subst 7853 7855 7836 7865 7880
* 1 519
s 7882
= 6991 7883
+ 283 17
s 7885
= 1 7850
addS 283 17
law 7888
refl 7847
law 7890
subst 7887 7847 7886 7889 7891
= 563 193
+ 561 112
= 1 7894
refl 7885
law 7896
subst 7895 7885 127 846 7897
refl 561
law 7899
subst 7893 127 7885 7898 7900
subst 5246 7886 7847 7892 7901
refl 7021
law 7903
subst 7884 561 7847 7902 7904
subst 7846 7849 7836 7881 7905
subst 7845 7021 7836 7906 7904
refl 7838
law 7908
subst 7844 7836 7021 7907 7909
+ 7818 7829
s 7911
+ 7820 7832
s 7913
= 7914 193
= 1 7840
* 7839 1
* 1691 1
* 1468 1
+ 7918 7919
= 7917 7920
+ 7788 5
* 7922 1
* 7788 1
+ 7924 59
= 7923 7925
all 7926
spec 80 1424 846
spec 7927 513 7928
spec 7921 7809 7929
refl 7837
law 7931
subst 7916 7837 7911 7930 7932
refl 7912
law 7934
subst 7915 7911 7837 7933 7935
addS 7818 7829
law 7937
subst 7835 7912 7838 7936 7938
subst 7835 7838 7814 7910 7939
+ 7820 193
= 7827 7941
= 1 7832
= 7832 1
* 168 7807
* 512 7808
* 7945 7946
* 519 7799
* 1 7948
= 7949 7825
* 283 7798
= 1 7951
= 7951 1
* 168 5
* 283 7954
* 283 17
* 561 7956
= 7957 571
refl 7955
law 7959
subst 7958 7954 512 846 7960
+ 7452 5708
+ 5732 7962
+ 5 7963
= 1 7957
= 7957 1
+ 5 5732
* 5877 7967
* 5215 5715
= 7969 1
+ 7967 7962
+ 5715 1
+ 17 7144
= 7972 7973
spec 4973 5732 4974
spec 7974 7962 7975
* 51 7967
* 112 7967
+ 7977 7978
* 51 5715
* 127 5715
+ 7980 7981
= 7982 1
+ 7967 7978
+ 5715 7981
= 7985 7972
= 7981 1
+ 5708 7452
+ 1 5733
= 7112 7989
spec 15 5708 846
spec 7990 7452 7991
* 112 5732
+ 148 7993
* 127 5710
+ 146 7995
= 7996 1
+ 5708 7993
+ 5733 7995
= 7999 7112
= 7995 1
* 5 348
* 17 5703
= 8003 70
refl 8002
law 8005
subst 8004 348 5710 6131 8006
* 5708 17
* 5733 1
* 17 5579
= 8009 8010
spec 7180 112 7181
spec 8011 17 8012
* 148 17
* 146 112
= 8015 6226
refl 8014
law 8017
subst 8016 148 5708 6467 8018
= 1 8015
* 146 1
* 127 70
= 8021 8022
spec 6442 5 6443
spec 8023 17 8024
subst 8020 8014 7993 8025 8018
subst 8001 8014 8008 8019 8026
subst 8001 8008 8002 8013 8027
subst 8001 8002 7452 8007 8028
refl 7998
law 8030
subst 8000 7993 7452 8029 8031
+ 1 7995
= 7996 8033
refl 7994
law 8035
subst 8034 148 5708 6467 8036
subst 7997 7998 7988 8032 8037
* 127 25
+ 146 5579
= 8039 8040
* 364 8
+ 5581 5231
= 8042 8043
all 8044
spec 74 112 846
spec 8045 5 8046
spec 8041 5732 8047
subst 7987 7994 7988 8038 8048
subst 7987 7988 7962 7992 8049
refl 7984
law 8051
subst 7986 7978 7962 8050 8052
+ 1 7981
= 7982 8054
= 7980 1
* 51 5732
+ 719 8057
+ 1393 6513
= 8059 1
+ 5 8057
+ 17 6513
= 8062 25
spec 56 5732 846
refl 8061
law 8065
subst 8063 8057 5732 8064 8066
+ 1 6513
= 8059 8068
refl 8058
law 8070
subst 8069 719 5 6527 8071
subst 8060 8061 7967 8067 8072
spec 6534 5732 6540
subst 8056 8058 7967 8073 8074
refl 7979
law 8076
subst 8055 7977 7967 8075 8077
subst 7983 7984 7971 8053 8078
spec 6635 7967 6636
subst 7970 7979 7971 8079 8080
subst 7970 7971 7964 7976 8081
* 5877 7954
* 5215 7956
= 8084 6633
= 7956 1
* 7676 5
* 5877 17
= 8088 1
+ 719 69
+ 1393 348
= 8091 1
+ 5 69
+ 17 348
= 8094 25
refl 8093
law 8096
subst 8095 69 5732 7353 8097
= 8091 7477
refl 8090
law 8100
subst 8099 719 5 6527 8101
subst 8092 8093 7967 8098 8102
= 6614 6617
spec 5238 17 5239
spec 8104 5 8105
subst 8089 8090 7967 8103 8106
= 7956 7080
= 283 1
spec 2667 51 2668
= 1 6085
= 6085 1
= 6090 193
add0 17
law 8114
refl 7700
law 8116
subst 8113 7699 17 8115 8117
addS 17 0
law 8119
subst 8112 7700 168 8118 8120
refl 7694
law 8122
subst 8111 7694 168 8121 8123
subst 8109 7694 7676 8110 8124
refl 7954
law 8126
subst 8108 168 7676 8125 8127
subst 8086 8087 7967 8107 8128
refl 8083
law 8130
subst 8085 7954 7967 8129 8131
* 1 7956
= 7957 8133
subst 8134 283 5877 6103 7960
subst 7966 8083 7968 8132 8135
subst 7966 7968 7964 8082 8136
subst 7965 7955 7964 8137 7960
+ 5 5708
* 7676 8139
+ 17 5733
* 5877 8141
= 8142 1
+ 5732 7452
+ 8139 8144
+ 5710 7551
+ 8141 8146
= 8147 1
+ 5708 8144
+ 5 8149
+ 5733 8146
+ 17 8151
= 8152 25
= 8151 1
+ 5732 7988
+ 5733 7551
+ 5710 8156
= 8157 7144
refl 8155
law 8159
subst 8158 7988 7962 7992 8160
+ 5733 7144
+ 5710 7112
= 8162 8163
+ 5848 8
+ 5848 1
+ 5 8166
= 8165 8167
all 8168
spec 34 5708 846
spec 8169 5732 8170
spec 8164 7452 8171
subst 8154 8155 7963 8161 8172
refl 8150
law 8174
subst 8153 8149 7963 8173 8175
+ 8141 1
+ 17 7112
= 8177 8178
spec 4973 5708 4974
spec 8179 8144 8180
subst 8148 8150 7964 8176 8181
* 51 8139
* 17 8139
+ 8183 8184
* 51 8141
* 112 8141
+ 8186 8187
= 8188 1
+ 8139 8184
+ 8141 8187
= 8191 8177
= 8187 1
+ 69 7587
* 112 5733
+ 348 8195
= 8196 1
+ 5732 7587
+ 5710 8195
= 8199 7144
= 8195 1
* 5732 112
spec 7218 112 7219
* 348 127
= 8204 5571
refl 7597
law 8206
subst 8205 69 5732 7353 8207
= 1 8204
spec 7495 112 7496
subst 8209 7597 7587 8210 8207
subst 8201 7597 8202 8208 8211
subst 8201 8202 7452 8203 8212
refl 8198
law 8214
subst 8200 7587 7452 8213 8215
+ 1 8195
= 8196 8217
refl 8194
law 8219
subst 8218 69 5732 7353 8220
subst 8197 8198 8144 8216 8221
* 112 25
+ 348 238
= 8223 8224
spec 5936 5 5937
spec 8225 5708 8226
subst 8193 8194 8144 8222 8227
refl 8190
law 8229
subst 8192 8184 8144 8228 8230
+ 1 8187
= 8188 8232
= 8186 1
+ 719 7255
* 51 5733
+ 1393 8236
= 8237 1
+ 5 7255
+ 17 8236
= 8240 25
spec 56 5708 846
refl 8239
law 8243
subst 8241 7255 5708 8242 8244
+ 1 8236
= 8237 8246
refl 8235
law 8248
subst 8247 719 5 6527 8249
subst 8238 8239 8139 8245 8250
spec 6534 5708 6540
subst 8234 8235 8139 8251 8252
refl 8185
law 8254
subst 8233 8183 8139 8253 8255
subst 8189 8190 8145 8231 8256
spec 8104 8139 8105
subst 8143 8185 8145 8257 8258
subst 8143 8145 7964 8182 8259
* 7676 7807
* 5877 7798
= 8262 6614
= 7798 1
* 5877 5
* 5215 17
= 8266 1
+ 719 148
+ 1393 146
= 8269 1
+ 5 148
+ 17 146
= 8272 25
refl 8271
law 8274
subst 8273 148 5708 6467 8275
+ 1 146
= 8269 8277
refl 8268
law 8279
subst 8278 719 5 6527 8280
subst 8270 8271 8139 8276 8281
spec 6635 5 6636
subst 8267 8268 8139 8282 8283
= 7798 7080
refl 7807
law 8286
subst 8285 283 5877 6103 8287
subst 8264 8265 8139 8284 8288
refl 8261
law 8290
subst 8263 7807 8139 8289 8291
* 1 7798
= 7951 8293
refl 7945
law 8295
subst 8294 168 7676 8125 8296
subst 7953 8261 8140 8292 8297
subst 7953 8140 7964 8260 8298
subst 7953 7964 7955 8138 8299
subst 7953 7955 1423 7961 8300
subst 7952 7945 1423 8301 8296
* 1690 1
= 8303 7825
= 1 7948
= 7948 1
* 512 283
* 8307 1423
* 519 561
* 8309 1690
* 1 1690
= 8310 8311
* 519 1
= 8313 7882
spec 66 512 846
spec 8314 283 8315
refl 8308
law 8317
subst 8312 8307 1423 8316 8318
= 1 8310
* 8309 1
* 519 571
= 8321 8322
* 1957 1
* 690 59
= 8324 8325
all 8326
spec 86 512 846
spec 8327 283 8328
spec 8323 1423 8329
subst 8320 8308 7946 8330 8318
subst 8306 8308 7765 8319 8331
refl 7946
law 8333
subst 8305 7946 7765 8332 8334
refl 7766
law 8336
subst 8304 7765 7946 8335 8337
subst 7950 1423 7945 8302 8338
* 7798 1
* 1468 8340
* 7951 8313
= 8341 8342
* 4689 59
* 690 1
* 568 8345
= 8344 8346
all 8347
* 3820 59
* 734 70
= 8349 8350
all 8351
all 8352
spec 354 168 846
spec 8353 512 8354
spec 8348 7807 8355
spec 8343 7808 8356
subst 7944 7947 7766 8339 8357
refl 7829
law 8359
subst 7943 7829 7766 8358 8360
refl 7823
law 8362
subst 7942 7766 7829 8361 8363
subst 7828 7831 7814 7940 8364
+ 7820 1
= 7821 8366
refl 7819
law 8368
subst 8367 7764 7767 846 8369
subst 7822 7823 7814 8365 8370
+ 7800 1
* 1691 8372
+ 7820 7918
= 8373 8374
* 7788 8
+ 7789 7924
= 8376 8377
all 8378
spec 74 1424 846
spec 8379 7809 8380
spec 8375 1 8381
subst 7817 7819 7814 8371 8382
mp 7815 7816 8383
intro 8384
mp 7806 7811 8385
intro 8386
mp 7797 846 8387
intro 8388
gen 8389
mp 7770 7786 8390
intro 8391
dne 8392
mp 7763 846 8393
intro 8394
gen 8395
mp 7655 7754 8396
intro 8397
dne 8398
mp 7652 846 8399
intro 8400
gen 8401
mp 378 846 8402
intro 8403
dne 8404
intro 8405
intro 8406
intro 8407
intro 8408
gen 8409
gen 8410
gen 8411
gen 8412
mp 401 7642 8413
intro 8414
* 5703 69
= 8416 1
* 112 83
* 112 69
* 127 8419
= 8420 1
* 112 6038
* 146 148
= 1 8423
spec 8023 70 8024
refl 350
law 8426
subst 8424 350 8422 8425 8427
= 8420 5579
= 8419 1
* 17 148
= 1 8431
= 8431 1
= 8431 70
refl 6038
law 8435
subst 8434 70 7080 7204 8436
subst 8433 7585 7448 7606 8437
subst 8432 6038 7448 8438 8436
* 17 64
= 7993 1
* 1 69
= 8002 59
refl 8442
law 8444
subst 8443 69 5732 7353 8445
* 7080 5
spec 7196 5 7197
* 70 5
= 8014 7080
refl 8449
law 8451
subst 8450 70 7080 7204 8452
= 1 8014
spec 7179 5 7209
subst 8454 8449 8440 8455 8452
subst 8441 8449 8447 8453 8456
subst 8441 8447 8442 8448 8457
subst 8441 8442 7448 8446 8458
= 8419 238
refl 83
law 8461
subst 8460 59 64 7172 8462
subst 8430 8440 7448 8459 8463
subst 8430 7448 6038 8439 8464
refl 8418
law 8466
subst 8429 83 6038 8465 8467
subst 8421 8422 350 8428 8468
spec 6441 59 6444
subst 8417 8418 350 8469 8470
gen 8471
gen 8472
gen 8473
gen 8474
mp 355 8415 8475
intro 8476
spec 337 1 846
mp 229 8478 846
* 168 1
* 17 7077
s 8481
= 8480 8482
imp 8483 89
all 8484
imp 8485 89
s 59
* 6 8487
= 8488 341
spec 8484 8487 846
s 64
* 193 8491
* 1 1
* 1 8493
s 8494
= 8492 8495
subst 3368 5 193 846 3370
s 6
* 6 5
s 8499
* 8498 8500
= 8501 1
+ 8493 8494
+ 8493 8503
+ 8493 8504
+ 1 8505
+ 1 8506
+ 1 8507
+ 51 8508
+ 51 8509
* 193 193
* 193 8511
s 8512
* 6 6
* 6 8514
s 8515
= 1 8516
= 8516 1
+ 8509 51
+ 339 340
+ 339 8520
+ 339 8521
+ 5 8522
+ 5 8523
+ 5 8524
+ 51 8525
+ 8526 51
= 8527 1
+ 8508 51
+ 51 8529
+ 8525 51
+ 51 8531
= 8532 216
= 8531 1
+ 51 8507
+ 1 8535
spec 6570 8507 6572
+ 8507 51
+ 1 8538
+ 8524 51
+ 5 8540
= 8541 8
= 8540 1
+ 51 8506
+ 1 8544
spec 6570 8506 6572
+ 8506 51
+ 1 8547
+ 8523 51
+ 5 8549
= 8550 8
= 8549 1
+ 51 8505
+ 1 8553
spec 6570 8505 6572
+ 8505 51
+ 1 8556
+ 8522 51
+ 5 8558
= 8559 8
= 8558 1
+ 51 8504
+ 8493 8562
+ 339 216
+ 339 1
+ 51 8565
= 8564 8566
+ 7077 8
+ 7077 1
+ 5 8569
= 8568 8570
all 8571
spec 34 8493 846
spec 8572 51 8573
spec 8567 8504 8574
+ 8504 51
+ 8493 8576
+ 8521 51
+ 339 8578
= 8579 8565
= 8578 1
+ 51 8503
+ 8493 8582
spec 8567 8503 8574
+ 8503 51
+ 8493 8585
+ 8520 51
+ 339 8587
= 8588 8565
= 8587 1
+ 51 8494
+ 8493 8591
spec 8567 8494 8574
+ 8494 51
+ 8493 8594
+ 340 51
+ 339 8596
= 8597 8565
+ 340 1
+ 1 340
= 8599 8600
spec 15 8494 846
spec 8601 51 8602
refl 8595
law 8604
subst 8598 8594 8591 8603 8605
+ 8520 1
+ 339 8599
= 8607 8608
+ 7077 5
+ 8610 1
= 8611 8568
all 8612
spec 23 8493 846
spec 8613 8494 8614
spec 8609 51 8615
subst 8590 8595 8592 8606 8616
subst 8590 8592 8582 8593 8617
refl 8586
law 8619
subst 8589 8585 8582 8618 8620
+ 8521 1
+ 339 8607
= 8622 8623
spec 8613 8503 8614
spec 8624 51 8625
subst 8581 8586 8583 8621 8626
subst 8581 8583 8562 8584 8627
refl 8577
law 8629
subst 8580 8576 8562 8628 8630
+ 8522 1
+ 339 8622
= 8632 8633
spec 8613 8504 8614
spec 8634 51 8635
subst 8561 8577 8563 8631 8636
subst 8561 8563 8553 8575 8637
refl 8557
law 8639
subst 8560 8556 8553 8638 8640
+ 8523 1
+ 5 8632
= 8642 8643
spec 22 8505 5016
spec 8644 51 8645
subst 8552 8557 8554 8641 8646
subst 8552 8554 8544 8555 8647
refl 8548
law 8649
subst 8551 8547 8544 8648 8650
+ 8524 1
+ 5 8642
= 8652 8653
spec 22 8506 5016
spec 8654 51 8655
subst 8543 8548 8545 8651 8656
subst 8543 8545 8535 8546 8657
refl 8539
law 8659
subst 8542 8538 8535 8658 8660
+ 8525 1
+ 5 8652
= 8662 8663
spec 22 8507 5016
spec 8664 51 8665
subst 8534 8539 8536 8661 8666
subst 8534 8536 8509 8537 8667
refl 8530
law 8669
subst 8533 8529 8509 8668 8670
+ 8526 1
+ 51 8662
= 8672 8673
spec 7127 8508 7128
spec 8674 51 8675
subst 8528 8530 8510 8671 8676
s 8509
= 1 8527
+ 8509 0
s 8680
+ 8526 0
s 8682
= 8683 193
add0 8509
law 8685
refl 8681
law 8687
subst 8684 8680 8509 8686 8688
addS 8509 0
law 8690
subst 8528 8681 8678 8689 8691
refl 8519
law 8693
subst 8679 8519 8678 8692 8694
= 8516 193
= 8515 1
+ 1 8493
+ 1 8698
+ 51 8699
* 216 8700
+ 5 339
+ 5 8702
+ 51 8703
* 5234 8704
= 8705 1
+ 1 8504
+ 8700 8707
+ 5 8521
+ 8704 8709
= 8710 1
+ 8699 8707
+ 51 8712
+ 8703 8709
+ 51 8714
= 8715 216
= 8714 1
+ 8698 8707
+ 1 8718
+ 8702 8709
+ 5 8720
= 8721 8
= 8720 1
+ 8493 8707
+ 1 8724
+ 339 8709
+ 5 8726
= 8727 8
+ 339 8
+ 5 8565
= 8729 8730
spec 8572 1 8573
spec 8731 8504 8732
refl 8725
law 8734
subst 8728 8724 8506 8733 8735
+ 8702 1
= 8737 8730
spec 22 8493 5016
spec 8738 8707 8739
subst 8723 8725 8507 8736 8740
refl 8719
law 8742
subst 8722 8718 8507 8741 8743
+ 8703 1
+ 5 8737
= 8745 8746
spec 22 8698 5016
spec 8747 8707 8748
subst 8717 8719 8508 8744 8749
refl 8713
law 8751
subst 8716 8712 8508 8750 8752
+ 8704 1
+ 51 8745
= 8754 8755
spec 7127 8699 7128
spec 8756 8707 8757
subst 8711 8713 8509 8753 8758
* 51 8700
* 1 8700
+ 8760 8761
* 51 8704
* 5 8704
+ 8763 8764
= 8765 1
+ 8700 8761
+ 8704 8764
= 8768 8754
= 8764 1
* 1 8699
+ 52 8771
* 5 8703
+ 5066 8773
= 8774 1
+ 1 8771
+ 5 8773
= 8777 8
= 8773 1
* 1 8698
+ 8493 8780
* 5 8702
+ 339 8782
= 8783 8565
* 5 8
+ 339 59
= 8785 8786
spec 73 1 5120
spec 8787 8493 8788
refl 8781
law 8790
subst 8784 8780 8503 8789 8791
spec 8787 8698 8788
subst 8779 8781 8504 8792 8793
refl 8776
law 8795
subst 8778 8771 8504 8794 8796
+ 1 8773
= 8774 8798
refl 8772
law 8800
subst 8799 52 1 5128 8801
subst 8775 8776 8707 8797 8802
spec 5135 8699 5136
subst 8770 8772 8707 8803 8804
refl 8767
law 8806
subst 8769 8761 8707 8805 8807
+ 1 8764
= 8765 8809
= 8763 1
* 51 8699
+ 7252 8812
* 51 8703
+ 7252 8814
= 8815 1
+ 51 8812
+ 51 8814
= 8818 216
= 8814 1
* 51 8698
+ 55 8821
* 51 8702
+ 719 8823
= 8824 1
+ 1 8821
+ 5 8823
= 8827 8
= 8823 1
* 51 8493
+ 55 8830
* 51 339
+ 719 8832
= 8833 1
+ 1 8830
+ 5 8832
= 8836 8
spec 56 8493 846
refl 8835
law 8839
subst 8837 8830 8493 8838 8840
+ 1 8832
= 8833 8842
refl 8831
law 8844
subst 8843 55 1 5638 8845
subst 8834 8835 8698 8841 8846
spec 6538 1 6539
spec 6537 8493 8848
subst 8829 8831 8698 8847 8849
refl 8826
law 8851
subst 8828 8821 8698 8850 8852
+ 1 8823
= 8824 8854
refl 8822
law 8856
subst 8855 55 1 5638 8857
subst 8825 8826 8699 8853 8858
spec 6537 8698 8848
subst 8820 8822 8699 8859 8860
refl 8817
law 8862
subst 8819 8812 8699 8861 8863
+ 1 8814
= 8815 8865
refl 8813
law 8867
subst 8866 7252 51 7267 8868
subst 8816 8817 8700 8864 8869
spec 7274 8699 7275
subst 8811 8813 8700 8870 8871
refl 8762
law 8873
subst 8810 8760 8700 8872 8874
subst 8766 8767 8708 8808 8875
spec 5238 1 5239
spec 5237 8700 8877
subst 8706 8762 8708 8876 8878
subst 8706 8708 8509 8759 8879
* 216 8511
* 5234 8514
= 8882 5235
= 8514 1
* 216 216
* 5234 5234
= 8886 1
+ 216 8698
spec 7126 8698 7720
* 1 216
+ 7272 8890
* 51 5234
* 5 5234
+ 8892 8893
= 8894 1
+ 216 8890
+ 5234 8893
= 8897 7125
= 8893 1
+ 52 8493
+ 5066 339
+ 1 339
= 8901 8902
refl 8900
law 8904
subst 8903 52 1 5128 8905
spec 5135 1 5136
subst 8899 8900 8698 8906 8907
refl 8896
law 8909
subst 8898 8890 8698 8908 8910
+ 1 8893
= 8894 8912
= 8892 1
+ 7252 719
= 8915 1
+ 51 55
+ 51 719
= 8918 216
refl 8917
law 8920
subst 8919 55 1 5638 8921
+ 1 719
= 8915 8923
refl 7273
law 8925
subst 8924 7252 51 7267 8926
subst 8916 8917 216 8922 8927
spec 7274 1 7275
subst 8914 7273 216 8928 8929
refl 8891
law 8931
subst 8913 7272 216 8930 8932
subst 8895 8896 8888 8911 8933
spec 5237 216 8877
subst 8887 8891 8888 8934 8935
subst 8887 8888 8700 8889 8936
* 216 193
* 5234 6
= 8939 5235
refl 8938
law 8941
subst 8940 193 216 7743 8942
* 1 6
= 8514 8944
refl 8511
law 8946
subst 8945 193 216 7743 8947
subst 8884 8938 8885 8943 8948
subst 8884 8885 8700 8937 8949
refl 8881
law 8951
subst 8883 8511 8700 8950 8952
* 1 8514
= 8515 8954
refl 8512
law 8956
subst 8955 193 216 7743 8957
subst 8697 8881 8701 8953 8958
subst 8697 8701 8509 8880 8959
refl 8513
law 8961
subst 8696 8512 8509 8960 8962
subst 8518 8678 8519 8695 8963
subst 8518 8519 8510 8677 8964
subst 8517 8513 8510 8965 8962
+ 51 216
+ 51 8698
* 8967 8968
+ 51 5234
+ 51 8702
* 8970 8971
= 8972 1
+ 1 8707
+ 51 8974
+ 8968 8975
+ 5 8709
+ 51 8977
+ 8971 8978
= 8979 1
+ 8698 8975
+ 51 8981
+ 8702 8978
+ 51 8983
= 8984 216
= 8983 1
+ 8493 8975
+ 1 8987
+ 339 8978
+ 5 8989
= 8990 8
= 8989 1
+ 8493 8974
+ 51 8993
+ 339 8977
+ 51 8995
= 8996 216
= 8995 1
spec 8731 8707 8732
subst 8998 8725 8507 8736 8999
refl 8994
law 9001
subst 8997 8993 8507 9000 9002
spec 8567 8974 8574
subst 8992 8994 8535 9003 9004
refl 8988
law 9006
subst 8991 8987 8535 9005 9007
spec 8738 8975 8739
subst 8986 8988 8536 9008 9009
subst 8986 8536 8509 8537 9010
refl 8982
law 9012
subst 8985 8981 8509 9011 9013
+ 8971 1
+ 51 8737
= 9015 9016
spec 7127 8698 7128
spec 9017 8975 9018
subst 8980 8982 8510 9014 9019
* 51 8968
* 216 8968
+ 9021 9022
* 51 8971
* 5234 8971
+ 9024 9025
= 9026 1
+ 8968 9022
+ 8971 9025
= 9029 9015
= 9025 1
+ 1 8503
+ 8968 9032
+ 5 8520
+ 8971 9034
= 9035 1
+ 8698 9032
+ 51 9037
+ 8702 9034
+ 51 9039
= 9040 216
= 9039 1
+ 8493 9032
+ 1 9043
+ 339 9034
+ 5 9045
= 9046 8
spec 8731 8503 8732
refl 9044
law 9049
subst 9047 9043 8707 9048 9050
spec 8738 9032 8739
subst 9042 9044 8974 9051 9052
refl 9038
law 9054
subst 9041 9037 8974 9053 9055
spec 9017 9032 9018
subst 9036 9038 8975 9056 9057
* 1 8968
+ 9021 9059
* 5 8971
+ 9024 9061
= 9062 1
+ 8968 9059
+ 8971 9061
= 9065 9015
= 9061 1
+ 52 8780
+ 5066 8782
= 9069 1
+ 1 8780
+ 5 8782
= 9072 8
refl 9071
law 9074
subst 9073 8780 8503 8789 9075
+ 1 8782
= 9069 9077
refl 9068
law 9079
subst 9078 52 1 5128 9080
subst 9070 9071 9032 9076 9081
spec 5135 8698 5136
subst 9067 9068 9032 9082 9083
refl 9064
law 9085
subst 9066 9059 9032 9084 9086
+ 1 9061
= 9062 9088
= 9024 1
+ 7252 8821
+ 7252 8823
= 9092 1
+ 51 8821
+ 51 8823
= 9095 216
refl 9094
law 9097
subst 9096 8821 8698 8850 9098
= 9092 8854
refl 9091
law 9101
subst 9100 7252 51 7267 9102
subst 9093 9094 8968 9099 9103
spec 7274 8698 7275
subst 9090 9091 8968 9104 9105
refl 9060
law 9107
subst 9089 9021 8968 9106 9108
subst 9063 9064 9033 9087 9109
spec 5237 8968 8877
subst 9031 9060 9033 9110 9111
subst 9031 9033 8975 9058 9112
refl 9028
law 9114
subst 9030 9022 8975 9113 9115
+ 1 9025
= 9026 9117
refl 9023
law 9119
subst 9118 9021 8968 9106 9120
subst 9027 9028 8976 9116 9121
* 8970 1
+ 55 5235
= 9123 9124
spec 5238 216 5239
spec 9125 8968 9126
subst 8973 9023 8976 9122 9127
subst 8973 8976 8510 9020 9128
* 193 1
s 9130
* 8967 9131
* 8970 8500
= 9133 9123
= 8500 1
+ 8698 51
+ 8702 51
= 9137 1
+ 51 8493
+ 1 9139
spec 6570 8493 6572
+ 8493 51
+ 1 9142
+ 339 51
+ 5 9144
= 9145 8
= 8565 8902
spec 15 8493 846
spec 9147 51 9148
refl 9143
law 9150
subst 9146 9142 9139 9149 9151
spec 8738 51 8739
subst 9138 9143 9140 9152 9153
subst 9138 9140 8968 9141 9154
s 8698
= 1 9137
+ 8698 0
s 9158
+ 8702 0
s 9160
= 9161 193
add0 8698
law 9163
refl 9159
law 9165
subst 9162 9158 8698 9164 9166
addS 8698 0
law 9168
subst 9138 9159 9156 9167 9169
refl 9136
law 9171
subst 9157 9136 9156 9170 9172
= 8500 193
= 8499 1
* 216 1
* 5234 5
= 9177 1
+ 55 8493
+ 719 339
= 9180 8902
refl 9179
law 9182
subst 9181 55 1 5638 9183
spec 5237 1 8877
subst 9178 9179 8698 9184 9185
= 8499 64
refl 9130
law 9188
subst 9187 193 216 7743 9189
subst 9175 9176 8698 9186 9190
refl 9131
law 9192
subst 9174 9130 8698 9191 9193
subst 9135 9156 9136 9173 9194
subst 9135 9136 8968 9155 9195
refl 9132
law 9197
subst 9134 9131 8968 9196 9198
* 1 8500
= 8501 9200
s 193
= 8498 1
+ 216 51
+ 5234 51
= 9205 1
+ 51 7724
+ 51 7692
= 9208 216
refl 9207
law 9210
subst 9209 7724 216 7726 9211
spec 7126 51 7720
subst 9206 9207 8967 9212 9213
s 216
= 1 9205
+ 216 0
s 9217
+ 5234 0
s 9219
= 9220 193
add0 216
law 9222
refl 9218
law 9224
subst 9221 9217 216 9223 9225
addS 216 0
law 9227
subst 9206 9218 9215 9226 9228
refl 9204
law 9230
subst 9216 9204 9215 9229 9231
= 8498 193
refl 9202
law 9234
subst 9233 193 216 7743 9235
subst 9203 9215 9204 9232 9236
subst 9203 9204 8967 9214 9237
* 9202 9131
refl 9239
law 9240
subst 9201 9202 8967 9238 9241
subst 8502 9132 8969 9199 9242
subst 8502 8969 8510 9129 9243
subst 8502 8510 8513 8966 9244
subst 8496 193 5 8497 9245
mp 8489 8490 9246
intro 9247
mp 8486 846 9248
intro 9249
gen 9250
mp 196 8479 9251
intro 9252
dne 9253
intro 9254
gen 9255
mp 347 8477 9256
intro 9257
spec 198 1 846
= 0 1
imp 9260 89
imp 229 9261
spec 189 0 846
spec 9262 1 9263
mp 229 9264 846
subst 1914 1 0 846 1916
mp 9260 9265 9266
intro 9267
mp 192 9259 9268
intro 9269
gen 9270
mp 338 9258 9271
intro 9272
imp 316 89
all 9274
= 3629 17
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 616 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
* 193 5
spec 300 9286 846
spec 9285 17 9287
imp 624 89
all 9289
imp 9290 89
spec 9289 1 846
imp 3636 624
* 381 1
+ 9294 5
= 9295 512
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 1041 9300
imp 9301 89
imp 9302 1050
all 9303
= 309 519
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 307 9309
imp 9310 89
= 519 318
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 307 9316
imp 9317 89
imp 9311 9318
all 9319
all 9320
spec 329 112 846
spec 9321 17 9322
spec 9304 5 9323
spec 9293 1 9324
mp 316 9325 846
mp 325 9292 9326
intro 9327
mp 9291 846 9328
intro 9329
gen 9330
mp 9275 9288 9331
intro 9332
dne 9333
gen 9334
gen 9335
gen 9336
mp 336 9273 9337
intro 9338
mp 315 846 3759
intro 9340
dne 9341
mp 307 846 9342
mp 313 846 846
intro 9344
intro 9345
mp 315 846 9346
intro 9347
dne 9348
spec 464 1 846
= 364 1
= 1 3772
subst 9352 309 127 846 3783
subst 9351 309 318 3784 9353
mp 319 9350 9354
intro 9355
mp 466 846 9356
intro 9357
gen 9358
mp 312 9349 9359
intro 9360
dne 9361
mp 322 9343 9362
intro 9363
intro 9364
gen 9365
gen 9366
gen 9367
gen 9368
mp 330 9339 9369
intro 9370
= 289 168
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 287 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 299 9381
all 9382
= 7 168
imp 9384 89
all 9385
imp 9386 89
+ 8480 5
= 9388 0
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9387 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
ind 299
+ 58 0
= 9400 0
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 220 9405
imp 9406 89
spec 9396 0 846
mp 220 846 7657
* 193 0
+ 9410 0
= 9411 0
spec 9402 0 846
* 6 0
+ 9414 0
= 9415 1
mul0 193
law 9417
add0 9410
law 9419
subst 9416 9410 0 9418 9420
mp 9412 9413 9421
intro 9422
mp 9404 9409 9423
intro 9424
mp 9407 9408 9425
intro 9426
mp 9398 9399 9427
+ 571 5
= 9429 283
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 6739 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
mp 293 846 846
intro 9440
intro 9441
mp 295 846 9442
intro 9443
dne 9444
+ 3824 5
= 9446 561
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 6834 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
= 6 283
imp 9457 89
s 168
+ 9459 1
= 9460 561
imp 9461 89
all 9462
imp 9463 89
+ 571 168
= 9465 283
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9464 9470
imp 9471 89
spec 9454 6 846
imp 7691 89
= 1747 5
imp 9475 89
all 9476
imp 9477 89
imp 9474 9478
imp 2955 9479
spec 210 6 846
spec 9480 283 9481
mp 2905 9482 846
mp 9458 9483 846
mp 9464 846 9484
+ 288 6
= 9486 168
spec 9467 1 846
+ 568 168
= 9489 1
s 289
s 3806
= 9492 193
refl 9491
law 9494
subst 9493 289 17 846 9495
addS 288 5
law 9497
subst 9490 9491 168 9496 9498
mp 9487 9488 9499
intro 9500
mp 9469 9485 9501
intro 9502
mp 9472 9473 9503
intro 9504
mp 9456 846 9505
intro 9506
+ 571 0
= 9508 283
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 4583 9513
imp 9514 89
spec 9454 0 846
spec 220 112 846
mp 4583 846 9517
* 283 193
+ 9519 0
= 9520 168
spec 9510 193 846
+ 4254 0
= 9523 1
+ 288 283
= 4094 1
+ 64 1
+ 64 168
= 9527 9528
= 1 561
= 1 168
refl 6
law 9532
subst 9531 6 283 846 9533
refl 283
law 9535
subst 9530 283 6 9534 9536
+ 58 6
refl 9538
law 9539
subst 9529 6 283 9537 9540
subst 9526 9486 168 9499 9541
mulS 283 1
law 9543
add0 9519
law 9545
subst 9524 9519 9525 9544 9546
subst 9524 9525 168 9542 9547
mp 9521 9522 9548
intro 9549
mp 9512 9518 9550
intro 9551
mp 9515 9516 9552
intro 9553
mp 9456 846 9554
intro 9555
mp 9458 9507 9556
intro 9557
dne 9558
mp 9456 846 9559
intro 9560
gen 9561
mp 292 9445 9562
intro 9563
dne 9564
intro 9565
mp 295 846 3983
intro 9567
dne 9568
mp 287 9566 9569
mp 9439 846 9570
intro 9571
gen 9572
mp 298 846 9573
intro 9574
dne 9575
intro 9576
gen 9577
mp 9383 9428 9578
gen 9579
mp 301 9371 9580
intro 9581
= 8 283
imp 9583 89
all 9584
imp 9585 89
imp 9586 268
imp 229 9587
all 9588
imp 9589 272
imp 9590 89
imp 9591 89
imp 229 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 280 9597
all 9598
= 8 0
imp 9600 89
all 9601
imp 9602 89
imp 9603 268
imp 229 9604
all 9605
imp 9606 200
imp 9607 89
imp 9608 89
imp 229 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
ind 280
= 59 168
imp 9616 89
all 9617
imp 9618 89
imp 9603 9619
imp 229 9620
all 9621
imp 102 89
imp 9622 9623
imp 9624 89
imp 9625 89
imp 220 9626
imp 9627 89
spec 9612 193 846
= 216 0
imp 9630 89
all 9631
imp 9632 89
spec 181 0 846
imp 108 229
imp 225 9635
all 9636
spec 125 51 846
spec 9637 1 9638
spec 9636 0 9639
mp 229 9640 846
mp 9603 9641 846
mp 9633 9634 9642
intro 9643
dne 9644
intro 9645
intro 9646
gen 9647
mp 9622 846 9648
mp 102 9649 3611
intro 9650
mp 9625 9409 9651
intro 9652
mp 9628 9629 9653
intro 9654
mp 9614 9615 9655
= 8 561
imp 9657 89
all 9658
imp 9659 89
imp 9660 268
imp 229 9661
all 9662
imp 635 89
imp 9663 9664
imp 9665 89
imp 9666 89
imp 229 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
* 5 168
= 216 9673
imp 9674 89
all 9675
imp 9676 89
* 17 283
= 59 9678
imp 9679 89
all 9680
imp 9681 89
imp 9586 9682
imp 229 9683
all 9684
= 113 9673
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9685 9690
imp 9691 89
imp 9692 89
imp 9677 9693
imp 9694 89
spec 9670 8944 846
= 216 168
imp 9697 89
all 9698
imp 9699 89
spec 236 1 846
spec 235 6 9701
mp 229 9702 846
spec 220 5 846
mp 9700 9703 9704
mp 9677 846 9705
imp 9531 89
= 70 112
imp 9708 89
all 9709
imp 9710 89
= 70 148
imp 9712 89
all 9713
imp 9714 89
imp 9711 9715
spec 249 1 846
spec 248 5 9717
spec 9716 168 9718
imp 363 416
imp 229 9720
spec 9721 1 846
mp 229 9722 846
spec 251 17 1866
spec 209 168 1864
mp 9586 9725 846
mp 9707 9726 846
mp 287 9724 9727
mp 264 9723 9728
mp 268 9719 9729
mp 9682 846 9730
intro 9731
= 64 9673
spec 9680 5 846
= 7080 9678
subst 1914 1 168 846 1916
* 1 283
= 288 9737
spec 66 168 846
spec 9738 5 9739
subst 9735 168 1 9736 9740
mp 9733 9734 9741
intro 9742
mp 9682 846 9743
intro 9744
mp 9707 9732 9745
intro 9746
dne 9747
intro 9748
intro 9749
gen 9750
mp 9685 846 9751
= 8 9673
imp 9753 89
all 9754
imp 9755 89
spec 2659 1 2660
spec 4524 8944 9757
mp 121 9758 846
spec 259 1 846
spec 258 6 9760
mp 9700 9761 9704
mp 9756 9759 9762
mp 9689 9752 9763
intro 9764
mp 9692 9706 9765
intro 9766
mp 9695 9696 9767
intro 9768
intro 9769
mp 121 846 846
intro 9771
intro 9772
mp 273 846 9773
intro 9774
dne 9775
mp 121 9770 9776
intro 9777
mp 271 846 846
intro 9779
intro 9780
mp 273 846 9781
intro 9782
dne 9783
mp 271 9778 9784
intro 9785
mp 274 846 846
intro 9787
intro 9788
mp 276 846 9789
intro 9790
dne 9791
mp 274 9786 9792
intro 9793
mp 276 846 2862
intro 9795
dne 9796
mp 229 9794 9797
intro 9798
mp 277 9799 846
mp 9672 846 9800
intro 9801
gen 9802
mp 279 846 9803
intro 9804
dne 9805
intro 9806
gen 9807
mp 9599 9656 9808
gen 9809
mp 282 9582 9810
intro 9811
+ 5069 1
= 9813 69
imp 9814 89
all 9815
imp 9816 89
= 25 5069
imp 9818 89
all 9819
imp 9820 89
= 113 5922
imp 9822 89
all 9823
imp 9824 89
+ 5922 1
= 9826 5
imp 9827 89
all 9828
imp 9829 89
imp 9830 121
imp 9825 9831
spec 4525 5066 4526
spec 9832 59 9833
= 5 5066
spec 4365 5066 4366
= 1 5069
refl 5066
law 9838
subst 9837 5066 5 5092 9839
mp 9835 9836 9840
mp 9821 9834 9841
= 9826 148
imp 9843 89
all 9844
imp 9845 89
imp 229 9846
imp 6765 9847
= 147 5933
imp 9849 89
all 9850
imp 9851 89
imp 108 9852
imp 4575 9853
all 9854
= 2355 112
imp 9856 89
all 9857
imp 9858 89
* 364 17
+ 9860 1
= 9861 148
imp 9862 89
all 9863
imp 9864 89
imp 108 9865
imp 9859 9866
all 9867
all 9868
spec 157 5 846
spec 9869 5 9870
spec 9855 51 9871
spec 9848 1 9872
mp 2897 9873 2899
mp 229 9874 846
mp 9817 9842 9875
intro 9876
gen 9877
gen 9878
mp 260 9812 9879
intro 9880
+ 7694 1
= 9882 7692
imp 9883 89
all 9884
imp 9885 89
= 5800 18
imp 9887 89
all 9888
imp 9889 89
imp 9890 4522
all 9891
spec 166 5 846
spec 9892 1 9893
spec 164 51 9894
= 169 7692
imp 9896 89
all 9897
imp 9898 89
= 9882 168
imp 9900 89
all 9901
imp 9902 89
+ 6085 1
= 9904 283
imp 9905 89
all 9906
imp 9907 89
= 9904 5
imp 9909 89
all 9910
imp 9911 89
imp 2955 9912
imp 9908 9913
+ 5247 1
= 9915 17
imp 9916 89
all 9917
imp 9918 89
= 9915 5
imp 9920 89
all 9921
imp 9922 89
imp 108 9923
imp 9919 9924
all 9925
spec 125 7692 846
spec 9926 6 9927
spec 9914 7724 9928
= 7692 6
imp 7696 9912
spec 110 7692 846
spec 9931 6 9932
subst 9531 6 5234 7713 9533
subst 7696 5234 6 9934 7693
mp 9930 9933 9935
mp 9903 9929 9936
= 7 7692
imp 9938 89
all 9939
imp 9940 89
= 665 168
imp 9942 89
all 9943
imp 9944 89
imp 186 2955
imp 9945 9946
spec 2964 193 2965
spec 9947 7724 9948
mp 173 9949 846
= 193 7724
imp 7723 186
spec 110 193 846
spec 9952 7724 9953
subst 7727 7724 216 7726 7741
subst 7723 216 7724 9955 7743
mp 9951 9954 9956
mp 9941 9950 9957
mp 9899 9937 9958
mp 9886 9895 9959
intro 9960
gen 9961
gen 9962
mp 253 9881 9963
intro 9964
= 5579 348
imp 9966 89
all 9967
imp 9968 89
* 112 64
= 9970 69
spec 9967 64 846
* 127 5732
= 9973 1
* 238 5
* 5933 17
= 9976 7080
refl 9975
law 9978
subst 9977 238 17 846 9979
= 1 9976
spec 6442 1 6443
spec 5968 5 9982
subst 9981 9975 9970 9983 9979
subst 9974 9975 69 9980 9984
mp 9971 9972 9985
intro 9986
mp 9969 846 9987
intro 9988
gen 9989
mp 241 846 9990
intro 9991
dne 9992
intro 9993
gen 9994
gen 9995
gen 9996
mp 250 9965 9997
intro 9998
+ 7252 1
= 10000 69
imp 10001 89
all 10002
imp 10003 89
= 216 7252
imp 10005 89
all 10006
imp 10007 89
= 10000 5
imp 10009 89
all 10010
imp 10011 89
imp 10012 229
imp 10008 10013
spec 9637 7252 9638
spec 10014 59 10015
= 51 7252
= 51 1
imp 10018 229
spec 110 51 846
spec 10019 7252 10020
= 1 7252
refl 7252
law 10023
subst 10022 7252 51 7267 10024
mp 10017 10021 10025
mp 10008 10016 10026
= 10000 148
imp 10028 89
all 10029
imp 10030 89
imp 229 10031
imp 493 10032
= 4594 5933
imp 10034 89
all 10035
imp 10036 89
imp 108 10037
imp 359 10038
all 10039
spec 4609 5 4610
spec 10040 51 10041
spec 10033 1 10042
mp 225 10043 846
mp 229 10044 846
mp 10004 10027 10045
intro 10046
intro 10047
gen 10048
gen 10049
mp 237 9999 10050
intro 10051
imp 97 220
spec 175 0 846
spec 10053 1 10054
mp 97 10055 6721
gen 10056
mp 221 10052 10057
intro 10058
spec 2964 1 2965
spec 6715 5 10060
spec 3337 1 3338
mp 108 10062 846
mp 187 10063 846
mp 186 10061 10064
mp 204 10065 846
mp 2946 2947 10066
intro 10067
dne 10068
intro 10069
intro 10070
gen 10071
gen 10072
mp 215 10059 10073
intro 10074
mp 192 9259 846
= 562 112
imp 10077 89
all 10078
imp 10079 89
spec 10078 1 846
+ 561 5
= 10082 1
= 1 133
refl 135
law 10085
subst 10084 135 17 846 10086
subst 4884 17 135 10087 4891
= 10082 128
+ 51 2666
+ 112 193
+ 127 6
= 1 10092
= 10092 1
+ 112 216
+ 127 5234
= 10096 1
+ 51 113
+ 51 2460
= 10099 216
spec 5472 1 5473
refl 10098
law 10102
subst 10100 113 2666 10101 10103
+ 127 216
+ 51 128
= 10105 10106
spec 5484 51 5485
spec 10107 1 10108
subst 10097 10098 10090 10104 10109
= 10092 128
refl 10091
law 10112
subst 10111 193 216 7743 10113
subst 10094 10095 10090 10110 10114
subst 10093 10091 10090 10115 10113
+ 5877 1
+ 5215 5
= 10118 1
+ 5215 1
= 10120 10106
spec 7127 112 7128
spec 10121 1 10122
subst 10119 10098 10090 10104 10123
= 10082 13
refl 665
law 10126
subst 10125 283 5877 6103 10127
subst 10083 10117 10090 10124 10128
subst 10083 10090 10091 10116 10129
subst 10089 193 5 8497 10130
subst 10083 135 17 10088 10131
mp 6710 10081 10132
intro 10133
mp 10080 846 10134
intro 10135
gen 10136
mp 196 10076 10137
intro 10138
dne 10139
mp 6713 846 10140
intro 10141
= 112 1
= 112 113
= 1 6089
refl 7699
law 10146
subst 10145 7699 17 8115 10147
subst 10144 0 1 9266 10148
subst 10143 25 5 846 10149
mp 37 846 10150
intro 10151
dne 10152
mp 6713 846 10153
intro 10154
mp 192 10142 10155
intro 10156
dne 10157
mp 6713 846 10158
intro 10159
gen 10160
mp 107 846 10161
intro 10162
dne 10163
intro 10164
intro 10165
gen 10166
gen 10167
mp 211 10075 10168
intro 10169
imp 186 89
= 8 168
imp 10172 89
all 10173
imp 10174 89
imp 10171 10175
all 10176
imp 206 10177
all 10178
imp 97 89
imp 10180 9603
all 10181
ind 206
mp 97 846 6721
intro 10184
dne 10185
intro 10186
gen 10187
mp 10182 10183 10188
= 25 283
imp 10190 89
all 10191
imp 10192 89
spec 175 1 846
spec 174 17 10194
imp 9664 363
spec 10196 1 846
= 562 6
imp 10198 89
all 10199
imp 10200 89
imp 635 10201
spec 175 17 846
spec 10202 1 10203
mp 121 10204 846
subst 1795 193 5 8497 10205
mp 6713 846 10206
intro 10207
mp 272 10197 10208
mp 264 10195 10209
subst 9660 193 5 8497 10210
mp 10193 846 10211
intro 10212
gen 10213
mp 196 10076 10214
intro 10215
dne 10216
mp 10175 846 10217
intro 10218
spec 97 6 846
subst 9586 0 1 9266 10220
mp 10175 846 10221
intro 10222
mp 192 10219 10223
intro 10224
dne 10225
intro 10226
gen 10227
intro 10228
gen 10229
mp 10179 10189 10230
mp 207 10170 10231
intro 10232
= 193 0
imp 10234 89
= 6 193
imp 10236 89
all 10237
imp 10238 89
imp 10235 10239
imp 198 10240
all 10241
= 0 0
imp 10243 89
= 0 193
imp 10245 89
all 10246
imp 10247 89
imp 10244 10248
ind 198
refl 0
law 10251
mp 10243 846 10252
intro 10253
dne 10254
intro 10255
mp 10249 10250 10256
= 193 193
spec 10237 1 846
refl 193
law 10260
mp 10258 10259 10261
intro 10262
intro 10263
intro 10264
gen 10265
mp 10242 10257 10266
mp 199 10233 10267
intro 10268
mp 186 10061 846
spec 110 1 846
spec 109 5 10271
subst 3368 5 1 846 3370
mp 1914 10272 10273
mp 204 10270 10274
mp 2946 2947 10275
intro 10276
intro 10277
gen 10278
gen 10279
mp 190 10269 10280
intro 10281
nz 1
law 10283
+ 5 193
= 10285 7697
+ 1 6
= 10287 7729
= 6 0
imp 10288 10289
+ 1 168
= 10291 13
= 168 5
imp 10292 10293
all 10294
spec 46 193 846
spec 10295 0 10296
spec 10290 5 10297
+ 17 6
= 10299 1
= 1 7699
refl 7697
law 10302
subst 10301 7697 5 7703 10303
subst 7675 5 7697 10304 846
+ 17 5234
= 10306 1
+ 17 216
= 10308 7685
spec 5325 51 5326
spec 10309 1 10310
subst 10307 6569 7672 7683 10311
= 10299 25
refl 10285
law 10314
subst 10313 193 216 7743 10315
subst 10300 6568 7672 10312 10316
subst 10300 7672 7 7718 10317
subst 10300 7 7697 10305 10318
mp 10286 10298 10319
mp 10234 10284 10320
mp 89 846 10321
intro 10322
gen 10323
mp 179 846 10324
intro 10325
dne 10326
intro 10327
gen 10328
mp 182 10282 10329
intro 10330
spec 9943 1 846
+ 283 5
= 10333 193
= 1 135
refl 25
law 10336
subst 10335 25 5 846 10337
subst 3368 5 25 10338 3370
= 10333 1
+ 51 42
s 25
s 135
= 1 10343
= 10343 1
+ 42 51
+ 5 112
+ 10347 51
= 10348 1
+ 1 7676
spec 6570 17 6572
+ 1 7694
+ 5 6085
= 10353 8
refl 10352
law 10355
subst 10354 7694 7676 8110 10356
+ 10347 1
= 10358 5323
spec 22 17 5016
spec 10359 51 10360
subst 10349 10352 10350 10357 10361
subst 10349 10350 10341 10351 10362
s 42
= 1 10348
+ 42 0
s 10366
+ 10347 0
s 10368
= 10369 193
add0 42
law 10371
refl 10367
law 10373
subst 10370 10366 42 10372 10374
addS 42 0
law 10376
subst 10349 10367 10364 10375 10377
refl 10346
law 10379
subst 10365 10346 10364 10378 10380
= 10343 193
spec 2667 1 2668
refl 10342
law 10384
subst 10382 25 42 10383 10385
subst 10345 10364 10346 10381 10386
subst 10345 10346 10341 10363 10387
subst 10344 10342 10341 10388 10385
+ 5877 5
= 10390 1
+ 51 135
= 10392 216
refl 7685
law 10394
subst 10393 25 42 10383 10395
= 10117 10098
spec 7127 17 7128
spec 10397 1 10398
subst 10391 7685 10341 10396 10399
= 10333 13
refl 169
law 10402
subst 10401 168 7676 8125 10403
subst 10340 7684 10341 10400 10404
subst 10340 10341 10342 10389 10405
subst 10334 25 5 10339 10406
mp 170 10332 10407
intro 10408
mp 9945 846 10409
intro 10410
gen 10411
mp 107 846 10412
intro 10413
dne 10414
intro 10415
gen 10416
gen 10417
mp 176 10331 10418
intro 10419
spec 130 1 846
+ 113 5
= 10422 18
= 5800 113
= 2460 112
imp 10424 10425
= 2302 8
= 2301 5
imp 10427 10428
all 10429
spec 40 113 846
spec 10430 17 10431
spec 10426 5 10432
+ 2460 17
= 10434 1
+ 1 10347
+ 133 5
= 1 10437
= 10437 1
+ 17 127
+ 10440 5
= 10441 1
+ 5 2666
spec 32 112 5341
+ 17 2460
= 10445 25
refl 5323
law 10447
subst 10446 113 2666 10101 10448
+ 10440 1
+ 17 128
= 10450 10451
spec 4973 112 4974
spec 10452 1 10453
subst 10442 5323 10443 10449 10454
subst 10442 10443 10436 10444 10455
= 10437 13
spec 5472 5 5473
refl 159
law 10459
subst 10457 135 10347 10458 10460
subst 10439 10358 10436 10456 10461
subst 10438 159 10436 10462 10460
+ 2666 5
+ 5 127
+ 10465 17
= 10466 1
+ 1 135
+ 5 133
= 10469 8
refl 10468
law 10471
subst 10470 135 10347 10458 10472
+ 10465 1
= 10474 5493
spec 22 112 5016
spec 10475 5 10476
subst 10467 10468 10436 10473 10477
= 10434 42
refl 10422
law 10480
subst 10479 113 2666 10101 10481
subst 10435 10464 10436 10478 10482
subst 10435 10436 159 10463 10483
subst 10435 159 18 846 10484
mp 10423 10433 10485
mp 114 10421 10486
intro 10487
mp 132 846 10488
intro 10489
gen 10490
mp 162 846 10491
intro 10492
dne 10493
intro 10494
gen 10495
gen 10496
gen 10497
mp 167 10420 10498
intro 10499
* 364 112
+ 10501 1
= 10502 146
imp 10503 89
all 10504
imp 10505 89
* 512 127
+ 10507 1
= 10508 10501
imp 10509 89
all 10510
imp 10511 89
+ 5708 5579
+ 10501 10513
= 10514 146
spec 10510 10513 846
+ 5733 64
+ 10507 10517
= 10518 6226
= 1 4854
refl 475
law 10521
subst 10520 475 127 846 10522
subst 3774 127 475 10523 3776
* 4854 5
+ 5733 10525
+ 10507 10526
* 4854 1
= 10527 10528
= 1 2460
refl 113
law 10531
subst 10530 113 17 846 10532
subst 4884 17 113 10533 4891
= 10527 1
+ 5708 5848
+ 4897 10536
+ 64 10537
* 475 113
* 4854 2460
= 1 10540
= 10540 1
+ 5 364
* 10543 2666
+ 17 512
* 10545 10465
= 10546 1
+ 64 5708
+ 4897 5848
+ 10548 10549
+ 5732 5733
* 127 512
+ 4916 10552
+ 10551 10553
= 10554 1
+ 5708 10549
+ 64 10556
+ 5733 10553
+ 5732 10558
= 10559 5751
+ 5733 4943
+ 4916 7112
= 10561 10562
spec 8169 4897 8170
spec 10563 5848 10564
refl 10557
law 10566
subst 10560 10556 10537 10565 10567
+ 10551 1
+ 5732 7112
= 10569 10570
spec 5868 5708 5869
spec 10571 10549 10572
subst 10555 10557 10538 10568 10573
* 5 2666
* 364 2666
+ 10575 10576
* 17 10465
* 512 10465
+ 10578 10579
= 10580 1
+ 10548 10576
+ 10551 10579
= 10583 10569
= 10579 1
+ 5231 10501
+ 5552 10507
= 10587 1
+ 4897 10501
+ 4916 10507
= 10590 4943
spec 5559 112 5560
refl 10589
law 10593
subst 10591 10501 5848 10592 10594
+ 1 10507
= 10587 10596
refl 10586
law 10598
subst 10597 5231 4897 5561 10599
subst 10588 10589 10549 10595 10600
* 512 8
+ 5552 5558
= 10602 10603
* 519 8
* 519 5
+ 10606 8313
= 10605 10607
all 10608
spec 74 364 846
spec 10609 1 10610
spec 10604 112 10611
subst 10585 10586 10549 10601 10612
refl 10582
law 10614
subst 10584 10576 10549 10613 10615
+ 1 10579
= 10580 10617
= 10578 1
+ 59 5708
+ 69 5733
= 10621 7989
refl 10620
law 10623
subst 10622 59 64 7172 10624
spec 5083 1 5084
spec 72 112 10626
subst 10619 10620 10548 10625 10627
refl 10577
law 10629
subst 10618 10575 10548 10628 10630
subst 10581 10582 10550 10616 10631
* 10545 1
+ 70 5558
= 10633 10634
* 135 1
+ 238 59
= 10636 10637
all 10638
spec 80 5 846
spec 10639 364 10640
spec 10635 2666 10641
subst 10547 10577 10550 10632 10642
subst 10547 10550 10538 10574 10643
* 10543 113
* 10545 2460
= 10646 10633
refl 10645
law 10648
subst 10647 113 2666 10101 10649
* 1 2460
= 10540 10651
spec 5177 5 5178
refl 10539
law 10654
subst 10652 475 10543 10653 10655
subst 10542 10645 10544 10650 10656
subst 10542 10544 10538 10644 10657
subst 10541 10539 10538 10658 10655
+ 4897 5708
+ 64 10660
+ 5848 10661
+ 4916 5733
+ 5732 10663
+ 10552 10664
= 10665 1
+ 5848 10660
+ 64 10667
+ 10552 10663
+ 5732 10669
= 10670 5751
= 10669 1
+ 5848 5708
+ 4897 10673
+ 10552 5733
+ 4916 10675
= 10676 4943
+ 10552 1
+ 1 10552
= 10678 10679
spec 15 5848 846
spec 10680 5708 10681
refl 10674
law 10683
subst 10677 10673 10536 10682 10684
+ 10552 4943
+ 4916 10678
= 10686 10687
* 364 519
+ 10689 8
+ 10689 1
+ 5 10691
= 10690 10692
all 10693
spec 34 5848 846
spec 10694 4897 10695
spec 10688 5708 10696
subst 10672 10674 10537 10685 10697
refl 10668
law 10699
subst 10671 10667 10537 10698 10700
+ 10552 5751
+ 5732 10678
= 10702 10703
spec 10694 64 10695
spec 10704 10660 10705
subst 10666 10668 10538 10701 10706
* 475 1
+ 5708 10708
+ 5848 10709
+ 10552 10526
= 10711 10678
= 10526 1
+ 64 4897
+ 5708 10714
+ 5732 4916
+ 5733 10716
= 10717 1
+ 5708 4897
+ 64 10719
+ 5733 4916
+ 5732 10721
= 10722 5751
spec 7990 4897 7991
refl 10720
law 10725
subst 10723 10719 10660 10724 10726
+ 5733 5751
= 10728 10570
spec 8169 64 8170
spec 10729 4897 10730
subst 10718 10720 10661 10727 10731
= 10526 7112
= 10525 1
* 10543 1
* 10545 5
= 10736 1
+ 59 5231
+ 69 5552
= 10739 1
+ 64 5231
+ 5732 5552
= 10742 5751
refl 10741
law 10744
subst 10743 5231 4897 5561 10745
= 10739 5565
refl 10738
law 10748
subst 10747 59 64 7172 10749
subst 10740 10741 10714 10746 10750
spec 10635 1 10641
subst 10737 10738 10714 10751 10752
= 10525 64
refl 10708
law 10755
subst 10754 475 10543 10653 10756
subst 10734 10735 10714 10753 10757
refl 10709
law 10759
subst 10733 10708 10714 10758 10760
subst 10713 10715 10661 10732 10761
refl 10710
law 10763
subst 10712 10709 10661 10762 10764
+ 1 10526
= 10527 10766
+ 10501 10709
refl 10768
law 10769
subst 10767 10501 5848 10592 10770
subst 10535 10710 10662 10765 10771
subst 10535 10662 10538 10707 10772
subst 10535 10538 10539 10659 10773
subst 10529 113 17 10534 10774
subst 10519 475 127 10524 10775
mp 10515 10516 10776
intro 10777
mp 10512 846 10778
intro 10779
gen 10780
mp 116 846 10781
intro 10782
dne 10783
mp 10506 846 10784
intro 10785
gen 10786
mp 131 846 10787
intro 10788
dne 10789
intro 10790
intro 10791
gen 10792
gen 10793
gen 10794
gen 10795
mp 158 10500 10796
intro 10797
+ 364 112
+ 10799 1
= 10800 133
imp 10801 89
all 10802
imp 10803 89
+ 512 127
+ 10805 1
= 10806 10799
imp 10807 89
all 10808
imp 10809 89
+ 10799 8
= 10811 133
spec 10808 8 846
+ 10805 18
= 10814 2666
+ 4854 1
= 10814 10816
= 10814 1
+ 112 364
+ 5 10819
+ 1 10820
+ 475 113
+ 4854 2460
= 1 10823
= 10823 1
+ 10543 2666
+ 10545 10465
= 10827 1
+ 1 10819
+ 5 10829
spec 32 10819 5341
+ 364 2666
+ 5 10832
+ 512 10465
+ 17 10834
= 10835 25
= 10834 1
+ 1 10799
+ 5 10805
= 10839 8
spec 5177 112 5178
refl 10838
law 10842
subst 10840 10799 10819 10841 10843
+ 512 8
+ 5 2367
= 10845 10846
+ 519 8
+ 5 2382
= 10848 10849
all 10850
spec 34 364 846
spec 10851 1 10852
spec 10847 112 10853
subst 10837 10838 10829 10844 10854
refl 10833
law 10856
subst 10836 10832 10829 10855 10857
+ 10545 1
+ 17 2367
= 10859 10860
spec 4973 364 4974
spec 10861 2666 10862
subst 10828 10833 10830 10858 10863
subst 10828 10830 10821 10831 10864
+ 10543 113
+ 10545 2460
= 10867 10859
refl 10866
law 10869
subst 10868 113 2666 10101 10870
+ 1 2460
= 10823 10872
refl 10822
law 10874
subst 10873 475 10543 10653 10875
subst 10825 10866 10826 10871 10876
subst 10825 10826 10821 10865 10877
subst 10824 10822 10821 10878 10875
+ 10819 13
+ 127 512
+ 10881 787
= 10882 1
+ 1 10543
+ 112 10884
+ 5 10545
+ 127 10886
= 10887 1
+ 112 10543
+ 1 10889
+ 127 10545
+ 5 10891
= 10892 8
+ 127 25
= 10894 10451
spec 5484 5 5485
spec 10895 364 10896
refl 10890
law 10898
subst 10893 10889 10820 10897 10899
spec 5494 10543 5495
subst 10888 10890 10821 10900 10901
+ 364 13
+ 112 10903
+ 512 787
+ 127 10905
= 10906 128
= 10905 1
+ 1 475
+ 5 4854
= 10910 8
refl 10909
law 10912
subst 10911 475 10543 10653 10913
spec 10847 5 10853
subst 10908 10909 10884 10914 10915
refl 10904
law 10917
subst 10907 10903 10884 10916 10918
+ 10881 1
+ 127 2367
= 10920 10921
+ 475 1
= 10923 5481
all 10924
spec 23 112 846
spec 10925 364 10926
spec 10922 13 10927
subst 10883 10904 10885 10919 10928
subst 10883 10885 10821 10902 10929
+ 10819 8
+ 10881 18
= 10932 10920
refl 10931
law 10934
subst 10933 8 13 5283 10935
+ 1 18
= 10814 10937
refl 10811
law 10939
subst 10938 10799 10819 10841 10940
subst 10818 10931 10880 10936 10941
subst 10818 10880 10821 10930 10942
subst 10818 10821 10822 10879 10943
subst 10817 113 17 10534 10944
subst 10815 475 127 10524 10945
mp 10812 10813 10946
intro 10947
mp 10810 846 10948
intro 10949
gen 10950
mp 116 846 10951
intro 10952
dne 10953
mp 10804 846 10954
intro 10955
gen 10956
mp 131 846 10957
intro 10958
dne 10959
intro 10960
intro 10961
gen 10962
gen 10963
gen 10964
gen 10965
mp 145 10798 10966
intro 10967
= 5492 17
spec 9857 8 846
+ 364 18
= 10971 1
= 10971 13
= 1 2301
subst 10974 2460 112 846 2467
refl 112
law 10976
subst 6912 112 2460 10975 10977
+ 1 10465
+ 2301 5
= 1 10980
= 10980 1
+ 2663 5
= 10983 1
+ 5 3808
spec 32 127 5341
+ 17 475
= 10987 25
spec 5248 1 5249
refl 5493
law 10990
subst 10988 128 3808 10989 10991
+ 2663 1
+ 17 2355
= 10993 10994
spec 4973 127 4974
spec 10995 1 10996
subst 10984 5493 10985 10992 10997
subst 10984 10985 10979 10986 10998
= 10980 13
spec 5248 5 5249
refl 5800
law 11002
subst 11000 2460 10465 11001 11003
subst 10982 10474 10979 10999 11004
subst 10981 5800 10979 11005 11003
+ 127 13
+ 364 787
= 11008 1
+ 5 2301
= 11010 8
refl 10872
law 11012
subst 11011 2460 10465 11001 11013
all 10847
spec 34 127 846
spec 11015 1 11016
spec 5483 5 11017
subst 11009 10872 10979 11014 11018
= 10971 2355
refl 5492
law 11021
subst 11020 8 13 5283 11022
subst 10972 11007 10979 11019 11023
subst 10972 10979 5800 11006 11024
subst 10973 2460 112 10978 11025
subst 10972 113 17 10534 11026
mp 10969 10970 11027
intro 11028
mp 9859 846 11029
intro 11030
gen 11031
mp 116 846 11032
intro 11033
dne 11034
mp 4522 846 11035
intro 11036
gen 11037
mp 116 846 11038
intro 11039
dne 11040
intro 11041
intro 11042
gen 11043
gen 11044
gen 11045
mp 126 10968 11046
intro 11047
= 7697 1
spec 106 0 846
= 7699 1
subst 11051 5 1 846 7703
mp 11049 11050 11052
intro 11053
intro 11054
gen 11055
gen 11056
mp 111 11048 11057
intro 11058
= 7724 193
spec 100 51 846
= 1 6
subst 11062 193 216 7743 10261
subst 7728 216 193 11063 7726
mp 11060 11061 11064
intro 11065
gen 11066
mp 103 11059 11067
intro 11068
spec 95 1 846
spec 3 1 846
mp 3 11070 11071
intro 11072
gen 11073
mp 98 11069 11074
intro 11075
= 7729 1
spec 90 0 846
mp 11077 11078 7733
intro 11079
gen 11080
mp 93 11076 11081
intro 11082
* 69 193
* 5 193
* 17 11085
= 11084 11086
imp 84 11087
all 11088
* 59 0
* 1 0
* 5 11091
= 11090 11092
ind 84
* 69 0
= 11095 1
* 5 0
* 17 0
= 11098 70
= 1 11097
mul0 1
law 11101
refl 11091
law 11103
subst 11100 11091 0 11102 11104
refl 11097
law 11106
subst 11099 0 11091 11105 11107
= 1 11098
mul0 5
law 11110
subst 11109 11097 0 11111 11107
subst 9260 11097 11092 11108 11112
mul0 59
law 11114
subst 11096 0 11092 11113 11115
mp 11093 11094 11116
* 348 6
= 11118 1
+ 82 69
* 348 5
+ 11121 348
= 11122 1
+ 83 69
+ 8419 348
= 11125 1
+ 59 5
* 17 11127
+ 69 17
* 112 11129
= 11130 238
* 17 6
= 1 11132
mulS 5 1
law 11134
refl 11085
law 11136
subst 11133 11085 11127 11135 11137
refl 11128
law 11139
subst 11131 11127 11085 11138 11140
= 1 11130
+ 69 1
* 112 11143
+ 8419 238
= 11144 11145
spec 5936 59 5937
spec 11146 5 11147
subst 11142 11128 11124 11148 11140
subst 11126 11128 11086 11141 11149
= 11122 7477
refl 11120
law 11152
subst 11151 82 83 846 11153
subst 11123 11124 11086 11150 11154
mulS 69 1
law 11156
subst 11119 11120 11086 11155 11157
intro 11158
gen 11159
mp 11089 11117 11160
gen 11161
gen 11162
mp 87 11083 11163
intro 11164
+ 112 17
* 11166 5
= 11167 1
* 1 18
* 5 11166
= 11170 1
+ 7080 64
+ 5708 5732
= 11173 1
+ 70 64
+ 148 5732
+ 148 1
= 11176 11177
spec 66 1 846
spec 65 5 11179
refl 11175
law 11181
subst 11178 64 59 11180 11182
+ 1 5732
= 11173 11184
spec 65 17 11179
refl 11172
law 11187
subst 11185 7080 70 11186 11188
subst 11174 11175 77 11183 11189
* 5 113
+ 5708 59
= 11191 11192
spec 73 17 5120
spec 11193 5 11194
subst 11171 11172 77 11190 11195
* 11166 1
* 1 11166
= 11197 11198
spec 66 18 846
spec 11199 1 11200
subst 11168 11169 77 11196 11201
gen 11202
gen 11203
gen 11204
mp 81 11165 11205
intro 11206
* 17 10285
* 17 193
+ 69 11209
= 11208 11210
imp 72 11211
all 11212
* 5 7729
+ 59 11097
= 11214 11215
ind 72
* 17 7697
= 11218 1
= 69 1
+ 59 0
+ 69 0
= 11222 11143
refl 11221
law 11224
subst 11223 0 11097 11112 11225
= 1 11222
add0 59
law 11228
subst 11227 11221 59 11229 11225
subst 11220 11221 11215 11226 11230
= 11218 70
refl 11214
law 11233
subst 11232 7729 1 7733 11234
subst 11219 59 11215 11231 11235
mp 11216 11217 11236
* 112 10299
= 11238 1
* 17 9
s 18
* 112 11241
= 11242 1
+ 68 17
* 112 18
+ 11245 112
= 11246 1
+ 71 17
+ 348 148
+ 11249 112
= 11250 1
+ 70 17
+ 69 11252
+ 148 112
+ 348 11254
+ 348 1
= 11255 11256
* 112 6
= 1 11258
mulS 17 1
law 11260
refl 11209
law 11262
subst 11259 11209 11252 11261 11263
refl 11253
law 11265
subst 11257 11252 11209 11264 11266
+ 11249 1
+ 348 11177
= 11268 11269
+ 5703 5
+ 11271 1
+ 5703 8
= 11272 11273
all 11274
spec 23 69 846
spec 11275 70 11276
spec 11270 17 11277
subst 11251 11253 11210 11267 11278
= 11246 2666
refl 11244
law 11281
subst 11280 68 71 846 11282
subst 11247 11248 11210 11279 11283
mulS 17 8
law 11285
subst 11243 11244 11210 11284 11286
= 11238 238
addS 5 1
law 11289
refl 11208
law 11291
subst 11288 10285 9 11290 11292
subst 11239 11240 11210 11287 11293
intro 11294
gen 11295
mp 11213 11237 11296
gen 11297
gen 11298
mp 75 11207 11299
intro 11300
= 11085 9286
imp 65 11302
all 11303
= 11091 48
ind 65
= 11097 1
* 0 5
= 1 11308
spec 49 1 846
refl 48
law 11311
subst 11309 48 0 11310 11312
subst 11307 0 48 11313 11102
mp 11305 11306 11314
= 11132 1
= 11129 1
+ 64 5
* 6 17
= 1 11319
spec 62 1 846
spec 61 5 11321
refl 9286
law 11323
subst 11320 9286 11318 11322 11324
= 11129 42
refl 11127
law 11327
subst 11326 59 64 846 11328
subst 11317 11318 9286 11325 11329
subst 11316 11127 9286 11330 11135
intro 11331
gen 11332
mp 11304 11315 11333
gen 11334
mp 67 11301 11335
intro 11336
* 6 193
+ 11085 193
= 11338 11339
imp 61 11340
all 11341
+ 11091 0
= 9410 11343
ind 61
= 9414 1
+ 11097 0
= 1 11347
add0 11091
law 11349
refl 11343
law 11351
subst 11348 11343 11091 11350 11352
subst 9260 11091 11343 11353 11105
subst 11346 0 11343 11354 9418
mp 11344 11345 11355
* 168 6
= 11357 1
+ 7954 168
= 11359 1
+ 60 6
+ 69 5
+ 11362 168
= 11363 1
+ 60 5
s 11365
+ 11362 17
s 11367
= 11368 1
+ 11127 1
s 11370
+ 11129 5
s 11372
= 11373 1
+ 11127 193
+ 11129 6
= 11376 10287
refl 11375
law 11378
subst 11377 11127 11085 11138 11379
= 1 11376
addS 11127 1
law 11382
subst 11381 11375 11371 11383 11379
subst 11374 11375 11339 11380 11384
= 11368 193
+ 11362 1
+ 11143 5
= 11387 11388
+ 445 1
+ 11256 5
= 11390 11391
all 11392
spec 29 59 846
spec 11393 1 11394
spec 11389 5 11395
refl 11366
law 11397
subst 11386 11365 11370 11396 11398
subst 11369 11371 11339 11385 11399
addS 60 5
law 11401
subst 11364 11366 11339 11400 11402
= 11359 10291
subst 11404 58 60 846 9540
subst 11360 11361 11339 11403 11405
mulS 6 1
law 11407
subst 11358 9538 11339 11406 11408
intro 11409
gen 11410
mp 11342 11356 11411
gen 11412
mp 63 11337 11413
intro 11414
* 51 193
= 11416 193
imp 56 11417
all 11418
* 51 0
= 11420 0
ind 56
mul0 51
law 11423
mp 11421 11422 11424
* 51 6
= 11426 1
+ 55 51
+ 719 51
= 11429 1
+ 55 0
s 11431
+ 719 0
s 11433
= 11434 1
s 55
= 720 193
refl 11436
law 11438
subst 11437 55 1 846 11439
= 11434 193
add0 55
law 11442
refl 11432
law 11444
subst 11441 11431 55 11443 11445
subst 11435 11436 193 11440 11446
addS 55 0
law 11448
subst 11430 11432 193 11447 11449
mulS 51 1
law 11451
subst 11427 11428 193 11450 11452
intro 11453
gen 11454
mp 11419 11425 11455
mp 57 11415 11456
intro 11457
= 5066 1
+ 11091 1
+ 11097 5
= 11461 1
= 11461 13
refl 11460
law 11464
subst 11463 11091 0 11102 11465
subst 11462 2 1 11071 11466
mulS 1 0
law 11468
subst 11459 11460 1 11467 11469
gen 11470
mp 54 11458 11471
intro 11472
* 0 193
= 11474 0
imp 49 11475
all 11476
* 0 0
= 11478 0
ind 49
mul0 0
law 11481
mp 11479 11480 11482
* 0 6
= 11484 1
+ 48 0
+ 11308 0
= 11487 1
add0 48
law 11489
subst 11488 48 0 846 11490
mulS 0 1
law 11492
subst 11485 11486 0 11491 11493
intro 11494
gen 11495
mp 11477 11483 11496
mp 50 11473 11497
intro 11498
= 113 25
imp 11500 3805
= 128 8
= 127 5
imp 11502 11503
all 11504
spec 40 17 846
spec 11505 5 11506
spec 11501 1 11507
= 135 1
= 10347 1
spec 14 5 7725
subst 11510 13 8 11511 846
subst 11509 42 8 11512 10383
mp 36 11508 11513
intro 11514
gen 11515
gen 11516
gen 11517
mp 47 11499 11518
intro 11519
+ 17 193
= 11521 10285
imp 11522 37
imp 38 11523
all 11524
= 7697 7729
imp 11526 104
ind 38
subst 11051 7729 1 7733 846
subst 3334 7697 1 11529 10304
intro 11530
mp 11527 11528 11531
= 10342 9
inj 25 8
law 11534
+ 112 6
= 11536 1
subst 11537 10285 9 11290 846
= 1 11536
addS 17 1
law 11540
refl 11521
law 11542
subst 11539 11521 10342 11541 11543
subst 10345 11521 9 11538 11544
mp 11533 11535 11545
mp 36 846 11546
intro 11547
intro 11548
gen 11549
mp 11525 11532 11550
gen 11551
gen 11552
mp 41 11520 11553
intro 11554
+ 112 18
= 11556 1
+ 11166 5
= 11558 1
+ 787 1
+ 17 112
+ 11561 1
= 11562 5778
spec 4973 17 4974
spec 11563 1 11564
= 11558 13
spec 2667 5 2668
refl 19
law 11568
subst 11566 18 787 11567 11569
subst 11559 11560 31 11565 11570
= 1 11558
+ 11166 1
= 11573 5777
spec 5802 5 5803
spec 11574 1 11575
subst 11572 19 20 11576 11569
subst 11557 19 31 11571 11577
gen 11578
gen 11579
gen 11580
mp 35 11555 11581
intro 11582
+ 17 13
+ 135 17
= 1 11585
spec 5802 1 5803
spec 4972 5 11587
refl 26
law 11589
subst 11586 26 11584 11588 11590
= 11556 113
refl 20
law 11593
subst 11592 8 13 5283 11594
subst 11557 11584 26 11591 11595
subst 11559 20 26 11596 11576
gen 11597
gen 11598
gen 11599
mp 30 11583 11600
intro 11601
+ 18 193
+ 17 10285
= 11603 11604
imp 21 11605
all 11606
+ 8 0
+ 5 7729
= 11608 11609
ind 21
+ 18 0
= 11612 1
= 18 25
= 1 7697
refl 7729
law 11616
subst 11615 7729 1 7733 11617
refl 8
law 11619
subst 11614 1 7729 11618 11620
add0 8
law 11622
subst 11613 8 11609 11621 11623
mp 11610 11611 11624
+ 11166 6
= 11626 1
s 19
s 11558
= 11629 1
s 20
s 11556
= 11632 1
+ 17 9
+ 112 11241
= 11635 113
= 1 10299
subst 11637 10285 9 11290 10315
refl 11634
law 11639
subst 11636 9 10285 11638 11640
= 1 11635
addS 17 8
law 11643
subst 11642 11634 11631 11644 11640
subst 11633 11634 11604 11641 11645
= 11629 193
refl 11628
law 11648
subst 11647 19 20 846 11649
subst 11630 11631 11604 11646 11650
addS 18 1
law 11652
subst 11627 11628 11604 11651 11653
intro 11654
gen 11655
mp 11607 11625 11656
gen 11657
gen 11658
mp 24 11602 11659
intro 11660
= 10285 7667
imp 14 11662
all 11663
= 7729 2
ind 14
+ 0 5
= 1 11667
refl 2
law 11669
subst 11668 2 1 11071 11670
subst 11049 1 2 11671 7733
mp 11665 11666 11672
= 11241 1
s 13
= 1 7670
spec 11 1 846
spec 10 5 11677
subst 11676 7667 11675 11678 7745
= 11241 193
refl 9
law 11681
subst 11680 8 13 846 11682
subst 11674 11675 7667 11679 11683
subst 10300 9 7667 11684 11290
intro 11685
gen 11686
mp 11664 11673 11687
gen 11688
mp 16 11661 11689
intro 11690
+ 6 193
s 10285
= 11692 11693
imp 10 11694
all 11695
+ 193 0
= 11697 7730
ind 10
+ 6 0
= 11700 1
subst 10236 1 7729 11618 10261
add0 193
law 11703
subst 11701 193 7730 11702 11704
mp 11698 11699 11705
+ 168 6
= 11707 1
s 7
s 7673
= 11710 1
s 9
s 11241
= 11713 193
refl 11712
law 11715
subst 11714 9 10285 11638 11716
= 11710 193
refl 11709
law 11719
subst 11718 7 9 846 11720
subst 11711 11712 11693 11717 11721
addS 6 1
law 11723
subst 11708 11709 11693 11722 11724
intro 11725
gen 11726
mp 11696 11706 11727
gen 11728
mp 12 11691 11729
intro 11730
+ 0 193
= 11732 193
imp 3 11733
all 11734
+ 0 0
= 11736 0
ind 3
add0 0
law 11739
mp 11737 11738 11740
+ 0 6
= 11742 1
s 2
s 11667
= 11745 193
refl 11744
law 11747
subst 11746 2 1 846 11748
addS 0 1
law 11750
subst 11743 11744 193 11749 11751
intro 11752
gen 11753
mp 11735 11741 11754
mp 4 11731 11755"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)) → False)) → False) → False)) → False) → (((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)) → False)) → False) → False)) → False) → (((((n6 + n5) = n7) → False) → ((n7 + n5) = n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (n4 * n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + (n4 * n5))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n3)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)) → False)) → False) → False)) → False) → (((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)))) ∧ ((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)))) ∧ ((((n6 + n5) = n7) → False) → ((n7 + n5) = n6)))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ (n4 * n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + (n4 * n5))))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n3))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)))) ∧ ((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))))))))))) :=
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
