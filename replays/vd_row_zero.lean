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
= 25 7
imp 26 9
all 27
imp 28 9
+ 14 23
= 13 30
imp 31 9
all 32
imp 33 9
imp 34 9
imp 29 35
imp 36 9
s 5
+ 38 3
= 39 0
imp 40 9
all 41
imp 42 9
s 13
+ 44 3
v n4
* 24 46
s 47
= 45 48
imp 49 9
all 50
imp 51 9
v n5
* 3 48
+ 54 13
= 53 55
imp 56 9
all 57
imp 58 9
imp 59 9
imp 52 60
imp 61 9
s 53
v n10
* 63 64
s 65
= 45 66
imp 67 9
all 68
imp 69 9
v n11
* 3 66
+ 72 13
= 71 73
imp 74 9
all 75
imp 76 9
imp 77 9
imp 70 78
imp 79 9
v n9
s 81
* 82 64
s 83
= 39 84
imp 85 9
all 86
imp 87 9
* 3 84
+ 89 5
= 71 90
imp 91 9
all 92
imp 93 9
imp 94 9
imp 88 95
imp 96 9
+ 5 13
= 98 3
imp 99 9
+ 3 13
= 101 5
imp 100 102
imp 103 9
imp 97 104
imp 105 9
imp 106 9
imp 80 107
imp 108 9
imp 109 9
all 110
imp 111 9
imp 112 9
all 113
imp 114 9
* 13 5
s 116
+ 117 3
s 24
* 119 46
s 120
= 118 121
imp 122 9
all 123
imp 124 9
* 3 121
+ 126 116
= 53 127
imp 128 9
all 129
imp 130 9
imp 131 9
imp 125 132
imp 133 9
imp 134 9
imp 115 135
imp 136 9
imp 137 9
imp 62 138
imp 139 9
imp 140 9
all 141
imp 142 9
imp 143 9
all 144
imp 145 9
imp 43 146
all 147
imp 148 9
imp 37 149
imp 150 9
imp 151 9
imp 22 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
= 3 1
imp 160 161
all 162
all 163
all 164
all 165"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
s 51
+ 324 1
* 51 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 51
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
+ 229 1
= 341 327
imp 342 89
all 343
imp 344 89
+ 332 107
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
= 7 0
imp 354 89
all 355
imp 356 89
v n10
* 209 358
s 359
= 155 360
imp 361 89
all 362
imp 363 89
v n11
* 1 360
+ 366 17
= 365 367
imp 368 89
all 369
imp 370 89
imp 371 89
imp 364 372
imp 373 89
v n9
s 375
* 376 358
s 377
= 7 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 5
= 365 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
+ 5 17
= 392 1
imp 393 89
= 42 5
imp 394 395
imp 396 89
imp 391 397
imp 398 89
imp 399 89
imp 374 400
imp 401 89
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
s 69
+ 409 1
s 229
* 411 122
s 412
= 410 413
imp 414 89
all 415
imp 416 89
* 1 413
+ 418 69
= 208 419
imp 420 89
all 421
imp 422 89
imp 423 89
imp 417 424
imp 425 89
imp 426 89
imp 408 427
imp 428 89
imp 429 89
imp 304 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 357 438
all 439
imp 440 89
imp 353 441
imp 442 89
imp 443 89
imp 340 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
hyp
= 5 51
= 17 51
* 51 17
s 455
= 207 456
imp 457 89
all 458
imp 459 89
* 1 456
+ 461 122
= 107 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
= 7 456
imp 470 89
all 471
imp 472 89
+ 461 5
= 107 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 473 479
imp 480 89
= 107 1
imp 481 482
imp 469 483
* 51 107
s 485
= 155 486
imp 487 89
all 488
imp 489 89
* 1 486
+ 491 17
= 122 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
= 7 486
imp 500 89
all 501
imp 502 89
+ 491 5
= 122 504
imp 505 89
all 506
imp 507 89
imp 508 89
imp 503 509
imp 510 89
imp 511 99
imp 499 512
all 513
v n6
= 515 297
imp 516 89
all 517
imp 518 89
imp 519 89
imp 295 520
imp 521 89
= 515 309
imp 523 89
all 524
imp 525 89
imp 526 89
imp 308 527
imp 528 89
imp 529 99
imp 522 530
all 531
all 532
all 533
spec 322 5 452
spec 534 1 535
spec 320 0 536
spec 514 17 537
spec 484 51 538
mp 353 539 452
mp 340 540 452
intro 541
mp 440 452 452
intro 543
intro 544
mp 442 452 545
intro 546
dne 547
mp 440 542 548
intro 549
mp 353 452 452
intro 551
intro 552
mp 442 452 553
intro 554
dne 555
mp 353 550 556
intro 557
mp 443 452 452
intro 559
intro 560
mp 445 452 561
intro 562
dne 563
mp 443 558 564
intro 565
mp 340 452 452
intro 567
intro 568
mp 445 452 569
intro 570
dne 571
mp 340 566 572
intro 573
mp 446 574 452
mp 454 452 575
intro 576
gen 577
mp 448 452 578
intro 579
dne 580
mp 453 452 581
intro 582
gen 583
mp 451 452 584
intro 585
dne 586
intro 587
gen 588
gen 589
gen 590
gen 591
intro 592
* 291 1
+ 594 5
= 595 208
imp 596 89
all 597
imp 598 89
imp 599 89
imp 308 600
imp 601 89
+ 594 17
= 603 208
imp 604 89
all 605
imp 606 89
imp 607 89
imp 295 608
imp 609 89
* 206 208
s 611
= 341 612
imp 613 89
all 614
imp 615 89
* 612 1
+ 617 107
= 618 515
imp 619 89
all 620
imp 621 89
imp 622 89
imp 616 623
imp 624 89
= 7 612
imp 626 89
all 627
imp 628 89
+ 617 5
= 630 515
imp 631 89
all 632
imp 633 89
imp 634 89
imp 629 635
imp 636 89
= 17 1
imp 637 638
imp 625 639
* 209 515
s 641
= 155 642
imp 643 89
all 644
imp 645 89
* 642 1
+ 647 17
v n7
= 648 649
imp 650 89
all 651
imp 652 89
imp 653 89
imp 646 654
imp 655 89
= 7 642
imp 657 89
all 658
imp 659 89
+ 647 5
= 661 649
imp 662 89
all 663
imp 664 89
imp 665 89
imp 660 666
imp 667 89
imp 668 99
imp 656 669
all 670
v n8
= 235 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 233 677
imp 678 89
= 247 672
imp 680 89
all 681
imp 682 89
imp 683 89
imp 246 684
imp 685 89
imp 686 99
imp 679 687
all 688
all 689
spec 259 122 452
spec 690 261 691
spec 671 5 692
spec 640 1 693
* 1 612
+ 695 5
= 515 696
imp 697 89
all 698
imp 699 89
imp 700 89
imp 629 701
imp 702 89
imp 703 637
* 154 515
s 705
= 7 706
imp 707 89
all 708
imp 709 89
* 1 706
+ 711 5
= 649 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 710 717
imp 718 89
* 706 1
+ 720 5
= 721 649
imp 722 89
all 723
imp 724 89
imp 725 89
imp 710 726
imp 727 89
imp 719 728
all 729
= 672 268
imp 731 89
all 732
imp 733 89
imp 734 89
imp 266 735
imp 736 89
= 277 672
imp 738 89
all 739
imp 740 89
imp 741 89
imp 266 742
imp 743 89
imp 737 744
all 745
all 746
spec 288 122 452
spec 747 107 748
spec 730 17 749
spec 704 5 750
mp 304 751 452
mp 610 694 752
spec 704 1 750
mp 316 754 452
mp 602 753 755
intro 756
intro 757
gen 758
gen 759
gen 760
gen 761
gen 762
mp 323 593 763
intro 764
mp 266 452 452
intro 766
intro 767
mp 274 452 768
intro 769
dne 770
mp 266 452 771
mp 272 452 452
intro 773
intro 774
mp 274 452 775
intro 776
dne 777
spec 605 1 452
* 291 5
+ 780 17
= 781 1
= 1 208
refl 122
law 784
subst 783 122 268 452 785
= 781 42
= 594 296
spec 66 262 452
spec 788 1 789
refl 277
law 791
subst 787 276 267 790 792
subst 782 268 122 786 793
mp 278 779 794
intro 795
mp 607 452 796
intro 797
gen 798
mp 271 778 799
intro 800
dne 801
mp 281 772 802
intro 803
intro 804
gen 805
gen 806
gen 807
gen 808
mp 289 765 809
intro 810
imp 219 89
all 812
= 107 17
+ 214 17
= 215 815
+ 1 122
+ 1 107
= 817 818
= 122 107
imp 819 820
+ 1 208
= 822 13
= 208 5
imp 823 824
all 825
spec 46 107 452
spec 826 17 827
spec 821 214 828
* 209 17
+ 830 122
= 831 1
= 515 1
* 209 1
+ 834 107
+ 830 107
= 835 836
= 1 5
= 1 17
= 8 107
imp 840 89
all 841
imp 842 89
imp 843 638
imp 116 844
spec 197 5 452
spec 845 1 846
= 341 209
imp 848 89
all 849
imp 850 89
s 515
= 207 852
imp 853 89
all 854
imp 855 89
* 209 5
+ 857 107
= 858 515
+ 834 122
= 860 515
imp 861 182
imp 859 862
imp 856 863
+ 209 1
s 649
= 865 866
imp 867 89
all 868
imp 869 89
* 852 5
+ 871 122
= 872 649
* 852 1
+ 874 208
= 875 649
imp 876 182
imp 873 877
imp 870 878
all 879
+ 852 1
s 672
= 881 882
imp 883 89
all 884
imp 885 89
* 866 5
+ 887 208
= 888 672
* 866 1
+ 890 17
= 891 672
imp 892 182
imp 889 893
imp 886 894
all 895
all 896
= 207 376
imp 898 89
all 899
imp 900 89
* 882 5
+ 902 107
= 903 375
* 882 1
+ 905 17
= 906 375
imp 907 182
imp 904 908
imp 901 909
all 910
all 911
all 912
= 215 358
= 218 358
imp 915 182
imp 914 916
imp 213 917
all 918
all 919
all 920
all 921
spec 227 208 452
spec 922 122 923
spec 913 17 924
spec 897 107 925
spec 880 1 926
spec 864 5 927
mp 851 928 452
mp 219 929 452
mp 216 930 452
mp 103 847 931
= 865 852
imp 933 89
all 934
imp 935 89
= 831 515
= 835 515
imp 938 843
imp 937 939
imp 936 940
= 881 866
imp 942 89
all 943
imp 944 89
+ 871 208
= 946 649
+ 874 122
= 948 649
imp 949 182
imp 947 950
imp 945 951
all 952
+ 866 1
= 954 882
imp 955 89
all 956
imp 957 89
+ 887 515
= 959 672
imp 960 893
imp 958 961
all 962
all 963
spec 913 107 924
spec 964 17 965
spec 953 5 966
spec 941 1 967
mp 213 968 452
mp 216 969 452
mp 219 970 452
mp 182 932 971
refl 5
law 973
subst 839 5 1 972 974
refl 1
law 976
subst 838 1 5 975 977
refl 815
law 979
subst 837 5 1 978 980
= 1 858
refl 218
law 983
subst 982 218 208 452 984
subst 833 218 815 981 985
subst 832 208 815 986 452
mp 816 829 987
mp 814 452 988
intro 989
gen 990
mp 813 452 991
intro 992
dne 993
mp 37 452 994
intro 995
gen 996
mp 238 452 997
intro 998
dne 999
intro 1000
mp 251 452 452
intro 1002
intro 1003
mp 253 452 1004
intro 1005
dne 1006
mp 251 1001 1007
intro 1008
mp 246 452 452
intro 1010
intro 1011
mp 253 452 1012
intro 1013
dne 1014
mp 246 1009 1015
intro 1016
mp 254 1017 452
intro 1018
mp 239 452 452
intro 1020
intro 1021
mp 241 452 1022
intro 1023
dne 1024
mp 239 1019 1025
intro 1026
mp 233 452 452
intro 1028
intro 1029
mp 241 452 1030
intro 1031
dne 1032
mp 233 1027 1033
intro 1034
mp 242 1035 452
intro 1036
intro 1037
gen 1038
gen 1039
gen 1040
gen 1041
mp 260 811 1042
intro 1043
s 831
+ 1045 1
= 1046 831
imp 1047 89
all 1048
imp 1049 89
spec 167 215 452
+ 858 1
= 1052 831
imp 1053 89
all 1054
imp 1055 89
= 1046 858
imp 1057 89
all 1058
imp 1059 89
* 852 107
+ 1061 208
s 1062
+ 1063 1
* 852 17
+ 1065 122
= 1064 1066
imp 1067 89
all 1068
imp 1069 89
+ 1066 1
= 1071 5
imp 1072 89
all 1073
imp 1074 89
= 1064 5
imp 1076 89
all 1077
imp 1078 89
imp 1075 1079
imp 1070 1080
* 866 122
+ 1082 515
s 1083
+ 1084 1
= 1085 17
imp 1086 89
all 1087
imp 1088 89
= 1085 5
imp 1090 89
all 1091
imp 1092 89
imp 103 1093
imp 1089 1094
all 1095
s 215
spec 120 1097 452
spec 1096 218 1098
spec 1081 215 1099
+ 830 209
+ 1101 1
= 1102 858
imp 1103 89
all 1104
imp 1105 89
= 1046 1101
imp 1107 89
all 1108
imp 1109 89
+ 1061 852
= 1064 1111
imp 1112 89
all 1113
imp 1114 89
+ 1111 1
= 1116 5
imp 1117 89
all 1118
imp 1119 89
imp 1120 1079
imp 1115 1121
+ 214 206
spec 1096 1123 1098
spec 1122 218 1124
+ 830 206
+ 1126 1
= 1127 1101
imp 1128 89
all 1129
imp 1130 89
= 1046 1126
imp 1132 89
all 1133
imp 1134 89
+ 1061 209
= 1064 1136
imp 1137 89
all 1138
imp 1139 89
+ 1136 1
= 1141 5
imp 1142 89
all 1143
imp 1144 89
imp 1145 1079
imp 1140 1146
+ 214 229
spec 1096 1148 1098
spec 1147 1123 1149
= 1097 1148
= 1045 1
imp 1152 1079
spec 105 1097 452
spec 1153 1148 1154
= 1 1126
addS 214 107
law 1157
refl 1148
law 1159
subst 1156 1148 1097 1158 1160
mp 1151 1155 1161
mp 1135 1150 1162
+ 830 1
= 1164 830
imp 1165 89
all 1166
imp 1167 89
+ 1061 1
= 1169 1061
imp 1170 89
all 1171
imp 1172 89
= 865 5
imp 1174 89
all 1175
imp 1176 89
+ 1061 5
= 1141 1178
imp 1179 89
all 1180
imp 1181 89
imp 1177 1182
imp 1173 1183
+ 1082 1
= 1185 1082
imp 1186 89
all 1187
imp 1188 89
+ 1082 17
+ 1190 1
+ 1082 5
= 1191 1192
imp 1193 89
all 1194
imp 1195 89
imp 103 1196
imp 1189 1197
all 1198
* 882 208
+ 1200 1
= 1201 107
imp 1202 89
all 1203
imp 1204 89
+ 1200 17
+ 1206 1
= 1207 130
imp 1208 89
all 1209
imp 1210 89
imp 103 1211
imp 1205 1212
all 1213
all 1214
spec 139 214 452
spec 1215 214 1216
spec 1199 229 1217
spec 1184 206 1218
spec 92 214 452
mp 1168 1219 1220
mp 213 1221 452
mp 1131 1163 1222
mp 1110 1125 1223
+ 857 1
= 1225 858
imp 1226 89
all 1227
imp 1228 89
= 1102 857
imp 1230 89
all 1231
imp 1232 89
= 1116 1065
imp 1234 89
all 1235
imp 1236 89
+ 1065 1
= 1238 5
imp 1239 89
all 1240
imp 1241 89
imp 1242 1120
imp 1237 1243
+ 1082 866
+ 1245 1
= 1246 17
imp 1247 89
all 1248
imp 1249 89
= 1246 5
imp 1251 89
all 1252
imp 1253 89
imp 103 1254
imp 1250 1255
all 1256
spec 120 1123 452
spec 1257 217 1258
spec 1244 218 1259
* 209 154
+ 1261 1
= 1262 857
imp 1263 89
all 1264
imp 1265 89
= 1102 1261
imp 1267 89
all 1268
imp 1269 89
* 852 229
= 1116 1271
imp 1272 89
all 1273
imp 1274 89
+ 1271 1
= 1276 5
imp 1277 89
all 1278
imp 1279 89
imp 1280 1120
imp 1275 1281
* 206 6
spec 1257 1283 1258
spec 1282 217 1284
= 1123 1283
= 1101 1
imp 1287 1120
spec 105 1123 452
spec 1288 1283 1289
= 1 1261
mulS 206 5
law 1292
refl 1283
law 1294
subst 1291 1283 1123 1293 1295
mp 1286 1290 1296
mp 1270 1285 1297
= 865 209
imp 1299 89
all 1300
imp 1301 89
= 881 852
imp 1303 89
all 1304
imp 1305 89
= 341 5
imp 1307 89
all 1308
imp 1309 89
= 1276 871
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1306 1315
= 954 866
imp 1317 89
all 1318
imp 1319 89
* 866 17
+ 1321 1
= 1322 887
imp 1323 89
all 1324
imp 1325 89
imp 103 1326
imp 1320 1327
all 1328
+ 882 1
= 1330 107
imp 1331 89
all 1332
imp 1333 89
* 882 17
+ 1335 1
= 1336 143
imp 1337 89
all 1338
imp 1339 89
imp 103 1340
imp 1334 1341
all 1342
all 1343
spec 152 206 452
spec 1344 206 1345
spec 1329 6 1346
spec 1316 1 1347
spec 92 206 452
mp 1302 1348 1349
mp 190 1350 452
mp 1266 1298 1351
mp 1233 1260 1352
= 218 218
spec 1227 17 452
mp 1354 1355 984
intro 1356
mp 1229 1353 1357
mp 1106 1224 1358
mp 1060 1100 1359
= 218 215
= 858 1
imp 1362 1075
spec 105 218 452
spec 1363 215 1364
= 1 831
refl 215
law 1367
subst 1366 215 208 452 1368
subst 1362 208 215 1369 452
mp 1361 1365 1370
mp 1056 1360 1371
mp 1050 1051 1372
intro 1373
imp 182 89
spec 204 1 452
spec 203 5 1376
mp 1375 1377 452
mp 190 1374 1378
intro 1379
dne 1380
intro 1381
intro 1382
intro 1383
gen 1384
gen 1385
gen 1386
gen 1387
gen 1388
gen 1389
mp 228 1044 1390
intro 1391
imp 838 89
spec 193 1 452
spec 192 5 1394
imp 116 89
imp 1396 843
spec 184 5 452
spec 1397 1 1398
mp 178 1399 452
mp 182 1395 1400
imp 638 116
spec 105 5 452
spec 1402 1 1403
subst 838 1 5 452 977
mp 99 1404 1405
mp 103 452 1406
intro 1407
mp 1393 1401 1408
intro 1409
gen 1410
gen 1411
mp 205 1392 1412
intro 1413
= 155 17
imp 1415 89
all 1416
imp 1417 89
spec 167 5 452
= 341 17
imp 1420 89
all 1421
imp 1422 89
imp 103 1310
imp 1423 1424
= 207 17
imp 1426 89
all 1427
imp 1428 89
= 207 5
imp 1430 89
all 1431
imp 1432 89
imp 103 1433
imp 1429 1434
all 1435
spec 120 6 452
spec 1436 1 1437
spec 1425 5 1438
imp 638 89
imp 1440 1310
imp 116 1441
spec 193 5 452
spec 1442 1 1443
mp 103 1444 452
mp 186 1445 452
mp 190 1439 1446
mp 182 1447 452
mp 1418 1419 1448
intro 1449
dne 1450
intro 1451
intro 1452
gen 1453
gen 1454
mp 198 1414 1455
intro 1456
spec 176 1 452
mp 170 1458 452
= 207 107
imp 1460 89
all 1461
imp 1462 89
spec 1461 1 452
+ 206 5
= 1465 1
= 1 107
= 1 128
refl 130
law 1469
subst 1468 130 17 452 1470
refl 17
law 1472
subst 1467 17 130 1471 1473
= 1465 123
subst 839 5 171 452 974
+ 51 818
+ 107 171
+ 122 6
= 1 1479
= 1479 1
+ 51 1
+ 107 1482
+ 51 5
+ 122 1484
= 1485 1
+ 51 108
+ 122 5
+ 51 1488
= 1489 1482
= 123 817
spec 15 107 452
spec 1491 1 1492
refl 1487
law 1494
subst 1490 108 818 1493 1495
+ 122 1482
+ 51 123
= 1497 1498
+ 208 8
+ 208 1
+ 5 1501
= 1500 1502
all 1503
spec 34 107 452
spec 1504 51 1505
spec 1499 1 1506
subst 1486 1487 1477 1496 1507
= 1479 123
= 6 1
+ 1 51
spec 15 1 452
spec 14 51 1512
+ 5 51
= 1 1514
= 1514 1
+ 1 0
s 1517
+ 5 0
s 1519
= 1520 171
add0 1
law 1522
refl 1518
law 1524
subst 1521 1517 1 1523 1525
addS 1 0
law 1527
subst 1516 1518 171 1526 1528
refl 1511
law 1530
subst 1515 1511 171 1529 1531
subst 1510 1511 1482 1513 1532
refl 1478
law 1534
subst 1509 171 1482 1533 1535
subst 1481 1483 1477 1508 1536
subst 1480 1478 1477 1537 1535
+ 51 107
+ 1539 1
+ 51 122
+ 1541 5
= 1542 1
+ 1541 1
= 1544 1498
+ 1484 1
+ 51 8
= 1546 1547
all 1548
spec 23 51 452
spec 1549 107 1550
spec 1545 1 1551
subst 1543 1487 1477 1496 1552
= 1465 13
= 206 1
+ 107 51
spec 1491 51 1492
+ 122 51
= 1 1558
= 1558 1
+ 107 0
s 1561
+ 122 0
s 1563
= 1564 171
add0 107
law 1566
refl 1562
law 1568
subst 1565 1561 107 1567 1569
addS 107 0
law 1571
subst 1560 1562 229 1570 1572
refl 1556
law 1574
subst 1559 1556 229 1573 1575
subst 1555 1556 1539 1557 1576
refl 341
law 1578
subst 1554 229 1539 1577 1579
subst 1466 1540 1477 1553 1580
subst 1466 1477 1478 1538 1581
subst 1475 171 5 1476 1582
subst 1466 130 17 1474 1583
mp 1420 1464 1584
intro 1585
mp 1463 452 1586
intro 1587
gen 1588
mp 174 1459 1589
intro 1590
dne 1591
mp 1423 452 1592
intro 1593
= 107 108
subst 838 1 0 452 977
= 1 1561
+ 17 0
add0 17
law 1599
refl 1598
law 1601
subst 1597 1598 17 1600 1602
subst 1595 0 1 1596 1603
subst 482 25 5 452 1604
mp 37 452 1605
intro 1606
dne 1607
mp 1423 452 1608
intro 1609
mp 170 1594 1610
intro 1611
dne 1612
mp 1423 452 1613
intro 1614
gen 1615
mp 102 452 1616
intro 1617
dne 1618
intro 1619
intro 1620
gen 1621
gen 1622
mp 194 1457 1623
intro 1624
imp 190 89
= 8 154
imp 1627 89
all 1628
imp 1629 89
imp 1626 1630
all 1631
imp 184 1632
all 1633
imp 97 89
= 8 0
imp 1636 89
all 1637
imp 1638 89
imp 1635 1639
all 1640
ind 184
spec 97 1 452
mp 97 452 1643
intro 1644
dne 1645
intro 1646
gen 1647
mp 1641 1642 1648
= 25 229
imp 1650 89
all 1651
imp 1652 89
= 8 206
imp 1654 89
all 1655
imp 1656 89
spec 161 1 452
spec 160 17 1658
= 123 5
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
= 8 122
imp 1665 89
all 1666
imp 1667 89
imp 1664 1668
spec 1669 1 452
= 207 6
imp 1671 89
all 1672
imp 1673 89
imp 1663 1674
spec 161 17 452
spec 1675 1 1676
mp 116 1677 452
subst 1433 171 5 1476 1678
mp 1423 452 1679
intro 1680
mp 1396 1670 1681
mp 843 1659 1682
subst 1657 171 5 1476 1683
mp 1653 452 1684
intro 1685
gen 1686
mp 174 1459 1687
intro 1688
dne 1689
mp 1630 452 1690
intro 1691
= 8 229
imp 1693 89
all 1694
imp 1695 89
spec 97 6 452
subst 1696 0 1 1596 1697
mp 1630 452 1698
intro 1699
mp 170 1692 1700
intro 1701
dne 1702
intro 1703
gen 1704
intro 1705
gen 1706
mp 1634 1649 1707
mp 185 1625 1708
intro 1709
= 171 0
imp 1711 89
= 6 171
imp 1713 89
all 1714
imp 1715 89
imp 1712 1716
imp 176 1717
all 1718
= 0 0
imp 1720 89
= 0 171
imp 1722 89
all 1723
imp 1724 89
imp 1721 1725
ind 176
refl 0
law 1728
mp 1720 452 1729
intro 1730
dne 1731
intro 1732
mp 1726 1727 1733
= 171 171
spec 1714 1 452
refl 171
law 1737
mp 1735 1736 1738
intro 1739
intro 1740
intro 1741
gen 1742
mp 1719 1734 1743
mp 177 1710 1744
intro 1745
nz 1
law 1747
+ 5 171
= 1749 1519
+ 1 6
= 1751 1517
= 6 0
imp 1752 1753
+ 1 154
= 1755 13
= 154 5
imp 1756 1757
all 1758
spec 46 171 452
spec 1759 0 1760
spec 1754 5 1761
+ 17 6
= 1763 1
+ 154 5
= 1765 1
= 1 1598
add0 5
law 1768
refl 1519
law 1770
subst 1767 1519 5 1769 1771
subst 1766 5 1519 1772 452
+ 51 13
= 1 1765
+ 51 17
+ 1776 5
= 1777 1
+ 51 18
= 1779 1482
= 25 42
spec 15 5 452
spec 1781 1 1782
refl 1547
law 1784
subst 1780 8 13 1783 1785
+ 1776 1
+ 51 25
= 1787 1788
spec 1549 5 1550
spec 1789 1 1790
subst 1778 1547 1774 1786 1791
= 1765 13
= 154 1
spec 1781 51 1782
+ 17 51
= 1 1796
= 1796 1
s 1598
= 1799 171
refl 1520
law 1801
subst 1800 1519 5 1769 1802
addS 5 0
law 1804
subst 1798 1520 6 1803 1805
refl 1514
law 1807
subst 1797 1514 6 1806 1808
subst 1794 1514 1484 1795 1809
refl 7
law 1811
subst 1793 6 1484 1810 1812
subst 1766 1546 1774 1792 1813
subst 1775 7 1774 1814 1812
+ 5 1482
+ 17 1484
= 1817 1
+ 17 1482
= 1819 1788
+ 107 8
+ 5 108
= 1821 1822
all 1823
spec 34 5 452
spec 1824 51 1825
spec 1820 1 1826
subst 1818 1547 1774 1786 1827
= 1763 25
refl 1749
law 1830
subst 1829 171 1482 1533 1831
subst 1764 1816 1774 1828 1832
subst 1764 1774 7 1815 1833
subst 1764 7 1519 1773 1834
mp 1750 1762 1835
mp 1711 1748 1836
mp 89 452 1837
intro 1838
gen 1839
mp 165 452 1840
intro 1841
dne 1842
intro 1843
gen 1844
mp 168 1746 1845
intro 1846
= 341 154
imp 1848 89
all 1849
imp 1850 89
spec 1849 1 452
+ 229 5
= 1853 171
= 1 130
refl 25
law 1856
subst 1855 25 5 452 1857
subst 839 5 25 1858 974
= 1853 1
+ 51 42
s 25
s 130
= 1 1863
= 1863 1
+ 42 51
+ 5 107
+ 1867 51
= 1868 1
+ 1 1776
= 1816 1547
spec 34 1 452
spec 33 51 1872
spec 1871 17 1873
+ 1 1796
+ 5 1556
= 1876 8
= 108 818
spec 15 17 452
spec 1878 51 1879
refl 1875
law 1881
subst 1877 1796 1776 1880 1882
+ 1867 1
= 1884 1822
spec 23 1 452
spec 22 17 1886
spec 1885 51 1887
subst 1869 1875 1870 1883 1888
subst 1869 1870 1861 1874 1889
s 42
= 1 1868
+ 42 0
s 1893
+ 1867 0
s 1895
= 1896 171
add0 42
law 1898
refl 1894
law 1900
subst 1897 1893 42 1899 1901
addS 42 0
law 1903
subst 1869 1894 1891 1902 1904
refl 1866
law 1906
subst 1892 1866 1891 1905 1907
= 1863 171
spec 1878 1 1879
refl 1862
law 1911
subst 1909 25 42 1910 1912
subst 1865 1891 1866 1908 1913
subst 1865 1866 1861 1890 1914
subst 1864 1862 1861 1915 1912
+ 1539 5
= 1917 1
+ 51 130
= 1919 1482
refl 1788
law 1921
subst 1920 25 42 1910 1922
= 1540 1487
spec 1549 17 1550
spec 1924 1 1925
subst 1918 1788 1861 1923 1926
= 1853 13
= 229 1
= 1 1556
= 1556 1
= 1562 171
refl 1799
law 1933
subst 1932 1598 17 1600 1934
addS 17 0
law 1936
subst 1931 1799 154 1935 1937
refl 1796
law 1939
subst 1930 1796 154 1938 1940
subst 1929 1796 1776 1880 1941
refl 155
law 1943
subst 1928 154 1776 1942 1944
subst 1860 1787 1861 1927 1945
subst 1860 1861 1862 1916 1946
subst 1854 25 5 1859 1947
mp 156 1852 1948
intro 1949
mp 1851 452 1950
intro 1951
gen 1952
mp 102 452 1953
intro 1954
dne 1955
intro 1956
gen 1957
gen 1958
mp 162 1847 1959
intro 1960
* 208 107
+ 1962 1
= 1963 141
imp 1964 89
all 1965
imp 1966 89
* 515 122
+ 1968 1
= 1969 1962
imp 1970 89
all 1971
imp 1972 89
* 5 107
* 122 1
+ 1974 1975
+ 1962 1976
= 1977 141
spec 1971 1976 452
* 17 122
+ 1980 64
+ 1968 1981
* 1 107
= 1982 1983
+ 208 5
+ 515 17
= 1 1986
refl 1985
law 1988
subst 1987 1985 122 452 1989
subst 783 122 1985 1990 785
* 1986 5
+ 1980 1992
+ 1968 1993
* 1986 1
= 1994 1995
= 1 1488
refl 108
law 1998
subst 1997 108 17 452 1999
subst 1467 17 108 2000 1473
= 1994 1
* 1 208
* 107 208
+ 1974 2004
+ 2003 2005
+ 64 2006
* 1985 108
* 1986 1488
= 1 2009
= 2009 1
+ 5 208
* 2012 818
+ 17 515
+ 5 122
* 2014 2015
= 2016 1
+ 64 1974
+ 2003 2004
+ 2018 2019
* 5 17
+ 2021 1980
* 5 515
* 122 515
+ 2023 2024
+ 2022 2025
= 2026 1
+ 1974 2019
+ 64 2028
+ 1980 2025
+ 2021 2030
+ 2021 1
= 2031 2032
+ 2023 1
+ 1980 2034
+ 1980 1
+ 2023 2036
= 2035 2037
+ 2004 8
+ 2004 1
+ 5 2040
= 2039 2041
all 2042
spec 34 1974 452
spec 2043 2003 2044
spec 2038 2004 2045
refl 2029
law 2047
subst 2033 2028 2006 2046 2048
+ 2022 1
+ 2021 2036
= 2050 2051
* 17 107
+ 2053 5
+ 2054 1
+ 2053 8
= 2055 2056
all 2057
spec 23 64 452
spec 2058 1974 2059
spec 2052 2019 2060
subst 2027 2029 2007 2049 2061
* 5 818
* 208 818
+ 2063 2064
* 17 2015
* 515 2015
+ 2066 2067
= 2068 1
+ 2018 2064
+ 2022 2067
= 2071 2050
= 2067 1
* 208 1
+ 2074 1962
* 515 5
+ 2076 1968
= 2077 1
+ 2003 1962
+ 2023 1968
= 2080 2034
* 515 1
* 1 515
= 2082 2083
spec 66 208 452
spec 2084 107 2085
refl 2079
law 2087
subst 2081 1962 2004 2086 2088
+ 1 1968
= 2077 2090
spec 2084 1 2085
refl 2075
law 2093
subst 2091 2074 2003 2092 2094
subst 2078 2079 2019 2089 2095
* 515 8
+ 2076 2082
= 2097 2098
* 649 8
* 649 5
* 649 1
+ 2101 2102
= 2100 2103
all 2104
spec 74 208 452
spec 2105 1 2106
spec 2099 107 2107
subst 2073 2075 2019 2096 2108
refl 2070
law 2110
subst 2072 2064 2019 2109 2111
+ 1 2067
= 2068 2113
= 2066 1
+ 59 1974
+ 69 1980
+ 1 1980
= 2117 2118
* 1 17
= 70 2120
spec 66 5 452
spec 2121 1 2122
refl 2116
law 2124
subst 2119 59 64 2123 2125
* 107 8
* 107 1
+ 143 2128
= 2127 2129
all 2130
spec 74 5 452
spec 2131 1 2132
spec 72 107 2133
subst 2115 2116 2018 2126 2134
refl 2065
law 2136
subst 2114 2063 2018 2135 2137
subst 2069 2070 2020 2112 2138
* 2014 1
+ 70 2082
= 2140 2141
* 130 1
+ 2128 59
= 2143 2144
all 2145
spec 80 5 452
spec 2146 208 2147
spec 2142 818 2148
subst 2017 2065 2020 2139 2149
subst 2017 2020 2007 2062 2150
* 2012 108
* 2014 1488
= 2153 2140
refl 2152
law 2155
subst 2154 108 818 1493 2156
* 1 1488
= 2009 2158
+ 515 1
+ 1 515
= 2160 2161
spec 15 208 452
spec 2162 5 2163
refl 2008
law 2165
subst 2159 1985 2012 2164 2166
subst 2011 2152 2013 2157 2167
subst 2011 2013 2007 2151 2168
subst 2010 2008 2007 2169 2166
+ 2003 1974
+ 64 2171
+ 2004 2172
+ 2023 1980
+ 2021 2174
+ 2024 2175
= 2176 1
+ 2004 2171
+ 64 2178
+ 2024 2174
+ 2021 2180
= 2181 2032
= 2180 1
+ 2004 1974
+ 2003 2184
+ 2024 1980
+ 2023 2186
= 2187 2034
+ 2024 1
+ 1 2024
= 2189 2190
spec 15 2004 452
spec 2191 1974 2192
refl 2185
law 2194
subst 2188 2184 2005 2193 2195
+ 2024 2034
+ 2023 2189
= 2197 2198
* 208 649
+ 2200 8
+ 2200 1
+ 5 2202
= 2201 2203
all 2204
spec 34 2004 452
spec 2205 2003 2206
spec 2199 1974 2207
subst 2183 2185 2006 2196 2208
refl 2179
law 2210
subst 2182 2178 2006 2209 2211
+ 2024 2032
+ 2021 2189
= 2213 2214
spec 2205 64 2206
spec 2215 2171 2216
subst 2177 2179 2007 2212 2217
* 1985 1
+ 1974 2219
+ 2004 2220
+ 2024 1993
= 2222 2189
= 1993 1
+ 64 2003
+ 1974 2225
+ 2021 2023
+ 1980 2227
= 2228 1
+ 1974 2003
+ 64 2230
+ 1980 2023
+ 2021 2232
= 2233 2032
= 2036 2118
spec 15 1974 452
spec 2235 2003 2236
refl 2231
law 2238
subst 2234 2230 2171 2237 2239
+ 1980 2032
= 2241 2051
spec 2043 64 2044
spec 2242 2003 2243
subst 2229 2231 2172 2240 2244
= 1993 2036
= 1992 1
* 2012 1
* 2014 5
= 2249 1
+ 59 2074
+ 69 2076
= 2252 1
+ 64 2074
+ 2021 2076
= 2255 2032
refl 2254
law 2257
subst 2256 2074 2003 2092 2258
+ 1 2076
= 2252 2260
refl 2251
law 2262
subst 2261 59 64 2123 2263
subst 2253 2254 2225 2259 2264
spec 2142 1 2148
subst 2250 2251 2225 2265 2266
= 1992 64
refl 2219
law 2269
subst 2268 1985 2012 2164 2270
subst 2247 2248 2225 2267 2271
refl 2220
law 2273
subst 2246 2219 2225 2272 2274
subst 2224 2226 2172 2245 2275
refl 2221
law 2277
subst 2223 2220 2172 2276 2278
+ 1 1993
= 1994 2280
+ 1962 2220
refl 2282
law 2283
subst 2281 1962 2004 2086 2284
subst 2002 2221 2173 2279 2285
subst 2002 2173 2007 2218 2286
subst 2002 2007 2008 2170 2287
subst 1996 108 17 2001 2288
subst 1984 1985 122 1991 2289
mp 1978 1979 2290
intro 2291
mp 1973 452 2292
intro 2293
gen 2294
mp 111 452 2295
intro 2296
dne 2297
mp 1967 452 2298
intro 2299
gen 2300
mp 126 452 2301
intro 2302
dne 2303
intro 2304
intro 2305
gen 2306
gen 2307
gen 2308
gen 2309
mp 153 1961 2310
intro 2311
+ 208 107
+ 2313 1
= 2314 128
imp 2315 89
all 2316
imp 2317 89
+ 515 122
+ 2319 1
= 2320 2313
imp 2321 89
all 2322
imp 2323 89
+ 2313 8
= 2325 128
spec 2322 8 452
+ 2319 18
= 2328 818
+ 1986 1
= 2328 2330
= 2328 1
+ 107 208
+ 5 2333
+ 1 2334
+ 1985 108
+ 1986 1488
= 1 2337
= 2337 1
+ 2012 818
+ 2014 2015
= 2341 1
+ 1 2333
+ 5 2343
spec 1824 1 1825
spec 32 2333 2345
+ 208 818
+ 5 2347
+ 515 2015
+ 17 2349
= 2350 25
= 2349 1
+ 1 2313
+ 5 2319
= 2354 8
spec 2162 107 2163
refl 2353
law 2357
subst 2355 2313 2333 2356 2358
+ 515 8
+ 5 2160
= 2360 2361
+ 649 8
+ 649 1
+ 5 2364
= 2363 2365
all 2366
spec 34 208 452
spec 2367 1 2368
spec 2362 107 2369
subst 2352 2353 2343 2359 2370
refl 2348
law 2372
subst 2351 2347 2343 2371 2373
+ 2014 1
+ 17 2160
= 2375 2376
+ 130 1
= 2378 1821
all 2379
spec 23 5 452
spec 2380 208 2381
spec 2377 818 2382
subst 2342 2348 2344 2374 2383
subst 2342 2344 2335 2346 2384
+ 2012 108
+ 2014 1488
= 2387 2375
refl 2386
law 2389
subst 2388 108 818 1493 2390
+ 1 1488
= 2337 2392
refl 2336
law 2394
subst 2393 1985 2012 2164 2395
subst 2339 2386 2340 2391 2396
subst 2339 2340 2335 2385 2397
subst 2338 2336 2335 2398 2395
+ 2333 13
+ 122 515
+ 2401 392
= 2402 1
+ 1 2012
+ 107 2404
+ 5 2014
+ 122 2406
= 2407 1
+ 107 2012
+ 1 2409
+ 122 2014
+ 5 2411
= 2412 8
+ 122 25
+ 17 123
= 2414 2415
spec 1504 5 1505
spec 2416 208 2417
refl 2410
law 2419
subst 2413 2409 2334 2418 2420
+ 122 8
+ 5 123
= 2422 2423
spec 1504 1 1505
spec 2424 2012 2425
subst 2408 2410 2335 2421 2426
+ 208 13
+ 107 2428
+ 515 392
+ 122 2430
= 2431 123
= 2430 1
+ 1 1985
+ 5 1986
= 2435 8
refl 2434
law 2437
subst 2436 1985 2012 2164 2438
spec 2362 5 2369
subst 2433 2434 2404 2439 2440
refl 2429
law 2442
subst 2432 2428 2404 2441 2443
+ 2401 1
+ 122 2160
= 2445 2446
+ 1985 1
= 2448 1500
all 2449
spec 23 107 452
spec 2450 208 2451
spec 2447 13 2452
subst 2403 2429 2405 2444 2453
subst 2403 2405 2335 2427 2454
+ 2333 8
+ 2401 18
= 2457 2445
refl 2456
law 2459
subst 2458 8 13 1783 2460
+ 1 18
= 2328 2462
refl 2325
law 2464
subst 2463 2313 2333 2356 2465
subst 2332 2456 2400 2461 2466
subst 2332 2400 2335 2455 2467
subst 2332 2335 2336 2399 2468
subst 2331 108 17 2001 2469
subst 2329 1985 122 1991 2470
mp 2326 2327 2471
intro 2472
mp 2324 452 2473
intro 2474
gen 2475
mp 111 452 2476
intro 2477
dne 2478
mp 2318 452 2479
intro 2480
gen 2481
mp 126 452 2482
intro 2483
dne 2484
intro 2485
intro 2486
gen 2487
gen 2488
gen 2489
gen 2490
mp 140 2312 2491
intro 2492
= 123 17
imp 2494 89
all 2495
imp 2496 89
= 1501 107
imp 2498 89
all 2499
imp 2500 89
= 2422 17
spec 2499 8 452
+ 208 18
= 2504 1
= 2504 13
= 1 122
+ 208 17
= 1 2508
refl 1488
law 2510
subst 2509 1488 107 452 2511
refl 107
law 2513
subst 2507 107 1488 2512 2514
+ 1 2015
+ 1488 1
+ 2508 5
= 1 2518
= 2518 1
+ 2015 1
+ 17 208
+ 2522 5
= 2523 1
+ 5 817
spec 32 122 2345
+ 17 1985
= 2527 25
= 1501 822
spec 15 122 452
spec 2529 1 2530
refl 2423
law 2532
subst 2528 123 817 2531 2533
+ 2522 1
+ 17 1501
= 2535 2536
spec 2380 122 2381
spec 2537 1 2538
subst 2524 2423 2525 2534 2539
subst 2524 2525 2516 2526 2540
= 2518 13
spec 2529 5 2530
refl 2517
law 2544
subst 2542 1488 2015 2543 2545
subst 2520 2521 2516 2541 2546
subst 2519 2517 2516 2547 2545
+ 122 13
+ 208 392
= 2550 1
+ 5 2508
= 2552 8
refl 2392
law 2554
subst 2553 1488 2015 2543 2555
all 2362
spec 34 122 452
spec 2557 1 2558
spec 1503 5 2559
subst 2551 2392 2516 2556 2560
= 2504 1501
refl 2422
law 2563
subst 2562 8 13 1783 2564
subst 2505 2549 2516 2561 2565
subst 2505 2516 2517 2548 2566
subst 2506 1488 107 2515 2567
subst 2505 108 17 2001 2568
mp 2502 2503 2569
intro 2570
mp 2501 452 2571
intro 2572
gen 2573
mp 111 452 2574
intro 2575
dne 2576
mp 2497 452 2577
intro 2578
gen 2579
mp 111 452 2580
intro 2581
dne 2582
intro 2583
intro 2584
gen 2585
gen 2586
gen 2587
mp 121 2493 2588
intro 2589
= 1519 1
spec 101 0 452
= 1598 1
subst 2593 5 1 452 1769
mp 2591 2592 2594
intro 2595
intro 2596
gen 2597
gen 2598
mp 106 2590 2599
intro 2600
spec 95 1 452
spec 3 1 452
mp 3 2602 2603
intro 2604
gen 2605
mp 98 2601 2606
intro 2607
= 1517 1
spec 90 0 452
mp 2609 2610 1523
intro 2611
gen 2612
mp 93 2608 2613
intro 2614
* 69 171
* 5 171
* 17 2617
= 2616 2618
imp 84 2619
all 2620
* 59 0
* 1 0
* 5 2623
= 2622 2624
ind 84
* 69 0
= 2627 1
= 0 1
* 5 0
* 17 0
= 2631 70
= 1 2630
mul0 1
law 2634
refl 2623
law 2636
subst 2633 2623 0 2635 2637
refl 2630
law 2639
subst 2632 0 2623 2638 2640
= 1 2631
mul0 5
law 2643
subst 2642 2630 0 2644 2640
subst 2629 2630 2624 2641 2645
mul0 59
law 2647
subst 2628 0 2624 2646 2648
mp 2625 2626 2649
* 107 17
* 2651 6
= 2652 1
+ 82 69
* 2651 5
+ 2655 2651
= 2656 1
+ 83 69
* 107 69
+ 2659 2651
= 2660 1
+ 59 5
* 17 2662
+ 69 17
* 107 2664
= 2665 2128
* 17 6
= 1 2667
mulS 5 1
law 2669
refl 2617
law 2671
subst 2668 2617 2662 2670 2672
refl 2663
law 2674
subst 2666 2662 2617 2673 2675
= 1 2665
+ 69 1
* 107 2678
+ 2659 2128
= 2679 2680
* 122 8
* 122 5
+ 2683 1975
= 2682 2684
all 2685
spec 74 17 452
spec 2686 59 2687
spec 2681 5 2688
subst 2677 2663 2658 2689 2675
subst 2661 2663 2618 2676 2690
+ 1 2651
= 2656 2692
refl 2654
law 2694
subst 2693 82 83 452 2695
subst 2657 2658 2618 2691 2696
mulS 69 1
law 2698
subst 2653 2654 2618 2697 2699
intro 2700
gen 2701
mp 2621 2650 2702
gen 2703
gen 2704
mp 87 2615 2705
intro 2706
+ 107 17
* 2708 5
= 2709 1
* 1 18
* 5 2708
= 2712 1
+ 2120 64
+ 1974 2021
= 2715 1
+ 70 64
+ 143 2021
+ 143 1
= 2718 2719
spec 66 1 452
spec 65 5 2721
refl 2717
law 2723
subst 2720 64 59 2722 2724
+ 1 2021
= 2715 2726
spec 65 17 2721
refl 2714
law 2729
subst 2727 2120 70 2728 2730
subst 2716 2717 77 2725 2731
* 5 108
+ 1974 59
= 2733 2734
spec 74 1 452
spec 73 17 2736
spec 2735 5 2737
subst 2713 2714 77 2732 2738
* 2708 1
* 1 2708
= 2740 2741
spec 66 18 452
spec 2742 1 2743
subst 2710 2711 77 2739 2744
gen 2745
gen 2746
gen 2747
mp 81 2707 2748
intro 2749
* 17 1749
* 17 171
+ 69 2752
= 2751 2753
imp 72 2754
all 2755
* 5 1517
+ 59 2630
= 2757 2758
ind 72
* 17 1519
= 2761 1
= 69 1
+ 59 0
+ 69 0
= 2765 2678
refl 2764
law 2767
subst 2766 0 2630 2645 2768
= 1 2765
add0 59
law 2771
subst 2770 2764 59 2772 2768
subst 2763 2764 2758 2769 2773
= 2761 70
refl 2757
law 2776
subst 2775 1517 1 1523 2777
subst 2762 59 2758 2774 2778
mp 2759 2760 2779
* 107 1763
= 2781 1
* 17 9
s 18
* 107 2784
= 2785 1
+ 68 17
* 107 18
+ 2788 107
= 2789 1
+ 71 17
+ 2651 143
+ 2792 107
= 2793 1
+ 70 17
+ 69 2795
+ 143 107
+ 2651 2797
+ 2651 1
= 2798 2799
* 107 6
= 1 2801
mulS 17 1
law 2803
refl 2752
law 2805
subst 2802 2752 2795 2804 2806
refl 2796
law 2808
subst 2800 2795 2752 2807 2809
+ 2792 1
+ 2651 2719
= 2811 2812
* 122 107
+ 2814 5
+ 2815 1
+ 2814 8
= 2816 2817
all 2818
spec 23 69 452
spec 2819 70 2820
spec 2813 17 2821
subst 2794 2796 2753 2810 2822
= 2789 818
refl 2787
law 2825
subst 2824 68 71 452 2826
subst 2790 2791 2753 2823 2827
mulS 17 8
law 2829
subst 2786 2787 2753 2828 2830
= 2781 2128
addS 5 1
law 2833
refl 2751
law 2835
subst 2832 1749 9 2834 2836
subst 2782 2783 2753 2831 2837
intro 2838
gen 2839
mp 2756 2780 2840
gen 2841
gen 2842
mp 75 2750 2843
intro 2844
* 171 5
= 2617 2846
imp 65 2847
all 2848
= 2623 48
ind 65
= 2630 1
* 0 5
= 1 2853
spec 49 1 452
refl 48
law 2856
subst 2854 48 0 2855 2857
subst 2852 0 48 2858 2635
mp 2850 2851 2859
= 2667 1
= 2664 1
+ 64 5
* 6 17
= 1 2864
spec 62 1 452
spec 61 5 2866
refl 2846
law 2868
subst 2865 2846 2863 2867 2869
= 2664 42
refl 2662
law 2872
subst 2871 59 64 452 2873
subst 2862 2863 2846 2870 2874
subst 2861 2662 2846 2875 2670
intro 2876
gen 2877
mp 2849 2860 2878
gen 2879
mp 67 2845 2880
intro 2881
* 6 171
+ 2617 171
= 2883 2884
imp 61 2885
all 2886
* 171 0
+ 2623 0
= 2888 2889
ind 61
* 6 0
= 2892 1
+ 2630 0
= 1 2894
add0 2623
law 2896
refl 2889
law 2898
subst 2895 2889 2623 2897 2899
subst 2629 2623 2889 2900 2638
mul0 171
law 2902
subst 2893 0 2889 2901 2903
mp 2890 2891 2904
* 154 6
= 2906 1
+ 58 6
* 154 5
+ 2909 154
= 2910 1
+ 60 6
+ 69 5
+ 2913 154
= 2914 1
+ 60 5
s 2916
+ 2913 17
s 2918
= 2919 1
+ 2662 1
s 2921
+ 2664 5
s 2923
= 2924 1
+ 2662 171
+ 2664 6
= 2927 1751
refl 2926
law 2929
subst 2928 2662 2617 2673 2930
= 1 2927
addS 2662 1
law 2933
subst 2932 2926 2922 2934 2930
subst 2925 2926 2884 2931 2935
= 2919 171
+ 2913 1
+ 2678 5
= 2938 2939
+ 2651 5
+ 2941 1
+ 2799 5
= 2942 2943
all 2944
spec 29 59 452
spec 2945 1 2946
spec 2940 5 2947
refl 2917
law 2949
subst 2937 2916 2921 2948 2950
subst 2920 2922 2884 2936 2951
addS 60 5
law 2953
subst 2915 2917 2884 2952 2954
= 2910 1755
refl 2908
law 2957
subst 2956 58 60 452 2958
subst 2911 2912 2884 2955 2959
mulS 6 1
law 2961
subst 2907 2908 2884 2960 2962
intro 2963
gen 2964
mp 2887 2905 2965
gen 2966
mp 63 2882 2967
intro 2968
* 51 171
= 2970 171
imp 56 2971
all 2972
* 51 0
= 2974 0
ind 56
mul0 51
law 2977
mp 2975 2976 2978
* 51 6
= 2980 1
+ 55 51
+ 326 51
= 2983 1
+ 55 0
s 2985
+ 326 0
s 2987
= 2988 1
s 55
= 327 171
refl 2990
law 2992
subst 2991 55 1 452 2993
= 2988 171
add0 55
law 2996
refl 2986
law 2998
subst 2995 2985 55 2997 2999
subst 2989 2990 171 2994 3000
addS 55 0
law 3002
subst 2984 2986 171 3001 3003
mulS 51 1
law 3005
subst 2981 2982 171 3004 3006
intro 3007
gen 3008
mp 2973 2979 3009
mp 57 2969 3010
intro 3011
* 5 51
= 3013 1
+ 2623 1
+ 2630 5
= 3016 1
= 3016 13
refl 3015
law 3019
subst 3018 2623 0 2635 3020
subst 3017 2 1 2603 3021
mulS 1 0
law 3023
subst 3014 3015 1 3022 3024
gen 3025
mp 54 3012 3026
intro 3027
* 0 171
= 3029 0
imp 49 3030
all 3031
* 0 0
= 3033 0
ind 49
mul0 0
law 3036
mp 3034 3035 3037
* 0 6
= 3039 1
+ 48 0
+ 2853 0
= 3042 1
add0 48
law 3044
subst 3043 48 0 452 3045
mulS 0 1
law 3047
subst 3040 3041 0 3046 3048
intro 3049
gen 3050
mp 3032 3038 3051
mp 50 3028 3052
intro 3053
= 108 25
imp 3055 814
= 123 8
= 122 5
imp 3057 3058
all 3059
spec 40 17 452
spec 3060 5 3061
spec 3056 1 3062
= 130 1
= 1867 1
spec 14 5 1512
subst 3065 13 8 3066 452
subst 3064 42 8 3067 1910
mp 36 3063 3068
intro 3069
gen 3070
gen 3071
gen 3072
mp 47 3054 3073
intro 3074
+ 17 171
= 3076 1749
imp 3077 37
imp 38 3078
all 3079
= 1519 1517
imp 3081 99
ind 38
subst 2593 1517 1 1523 452
subst 638 1519 1 3084 1772
intro 3085
mp 3082 3083 3086
= 1862 9
inj 25 8
law 3089
+ 107 6
= 3091 1
subst 3092 1749 9 2834 452
= 1 3091
addS 17 1
law 3095
refl 3076
law 3097
subst 3094 3076 1862 3096 3098
subst 1865 3076 9 3093 3099
mp 3088 3090 3100
mp 36 452 3101
intro 3102
intro 3103
gen 3104
mp 3080 3087 3105
gen 3106
gen 3107
mp 41 3075 3108
intro 3109
+ 107 18
= 3111 1
+ 2708 5
= 3113 1
+ 392 1
+ 17 107
+ 3116 1
+ 17 108
= 3117 3118
spec 2380 17 2381
spec 3119 1 3120
= 3113 13
spec 1878 5 1879
refl 19
law 3124
subst 3122 18 392 3123 3125
subst 3114 3115 31 3121 3126
= 1 3113
+ 2708 1
+ 107 25
= 3129 3130
= 2517 2422
all 3132
spec 23 17 452
spec 3133 5 3134
spec 3131 1 3135
subst 3128 19 20 3136 3125
subst 3112 19 31 3127 3137
gen 3138
gen 3139
gen 3140
mp 35 3110 3141
intro 3142
+ 17 13
+ 130 17
= 1 3145
spec 3133 1 3134
spec 2379 5 3147
refl 26
law 3149
subst 3146 26 3144 3148 3150
= 3111 108
refl 20
law 3153
subst 3152 8 13 1783 3154
subst 3112 3144 26 3151 3155
subst 3114 20 26 3156 3136
gen 3157
gen 3158
gen 3159
mp 30 3143 3160
intro 3161
+ 18 171
+ 17 1749
= 3163 3164
imp 21 3165
all 3166
+ 8 0
+ 5 1517
= 3168 3169
ind 21
+ 18 0
= 3172 1
= 18 25
= 1 1519
refl 1517
law 3176
subst 3175 1517 1 1523 3177
refl 8
law 3179
subst 3174 1 1517 3178 3180
add0 8
law 3182
subst 3173 8 3169 3181 3183
mp 3170 3171 3184
+ 2708 6
= 3186 1
s 19
s 3113
= 3189 1
s 20
s 3111
= 3192 1
+ 17 9
+ 107 2784
= 3195 108
= 1 1763
subst 3197 1749 9 2834 1831
refl 3194
law 3199
subst 3196 9 1749 3198 3200
= 1 3195
addS 17 8
law 3203
subst 3202 3194 3191 3204 3200
subst 3193 3194 3164 3201 3205
= 3189 171
refl 3188
law 3208
subst 3207 19 20 452 3209
subst 3190 3191 3164 3206 3210
addS 18 1
law 3212
subst 3187 3188 3164 3211 3213
intro 3214
gen 3215
mp 3167 3185 3216
gen 3217
gen 3218
mp 24 3162 3219
intro 3220
+ 171 5
= 1749 3222
imp 14 3223
all 3224
= 1517 2
ind 14
+ 0 5
= 1 3228
refl 2
law 3230
subst 3229 2 1 2603 3231
subst 2591 1 2 3232 1523
mp 3226 3227 3233
= 2784 1
s 13
+ 6 17
= 1 3237
spec 11 1 452
spec 10 5 3239
refl 3222
law 3241
subst 3238 3222 3236 3240 3242
= 2784 171
refl 9
law 3245
subst 3244 8 13 452 3246
subst 3235 3236 3222 3243 3247
subst 1764 9 3222 3248 2834
intro 3249
gen 3250
mp 3225 3234 3251
gen 3252
mp 16 3221 3253
intro 3254
+ 6 171
s 1749
= 3256 3257
imp 10 3258
all 3259
+ 171 0
= 3261 1518
ind 10
+ 6 0
= 3264 1
subst 1713 1 1517 3178 1738
add0 171
law 3267
subst 3265 171 1518 3266 3268
mp 3262 3263 3269
+ 154 6
= 3271 1
s 7
s 1765
= 3274 1
s 9
s 2784
= 3277 171
refl 3276
law 3279
subst 3278 9 1749 3198 3280
= 3274 171
refl 3273
law 3283
subst 3282 7 9 452 3284
subst 3275 3276 3257 3281 3285
addS 6 1
law 3287
subst 3272 3273 3257 3286 3288
intro 3289
gen 3290
mp 3260 3270 3291
gen 3292
mp 12 3255 3293
intro 3294
+ 0 171
= 3296 171
imp 3 3297
all 3298
+ 0 0
= 3300 0
ind 3
add0 0
law 3303
mp 3301 3302 3304
+ 0 6
= 3306 1
s 2
s 3228
= 3309 171
refl 3308
law 3311
subst 3310 2 1 452 3312
addS 0 1
law 3314
subst 3307 3308 171 3313 3315
intro 3316
gen 3317
mp 3299 3305 3318
mp 4 3295 3319"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = 0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n2) * n1))) + n10)) → False)) → False) → False)) → False) → (((((n9 + n8) = n10) → False) → ((n10 + n8) = n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (Nat.succ 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = 0)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n2) * n1))) + n10)))) ∧ ((((n9 + n8) = n10) → False) → ((n10 + n8) = n9)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))) → (n3 = (Nat.succ 0))))))) :=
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
