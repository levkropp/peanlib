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
z
= 0 1
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
* 0 3
= 34 4
imp 35 10
all 36
imp 37 10
= 34 22
imp 39 10
all 40
imp 41 10
= 3 7
imp 42 43
imp 38 44
all 45
imp 33 46
all 47
imp 38 43
imp 42 49
all 50
imp 48 51
imp 51 48
imp 53 10
imp 52 54
imp 55 10
all 56
all 57"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 52 0
bot
imp 81 82
all 83
imp 84 82
all 85
= 8 5
imp 87 82
all 88
imp 89 82
all 90
= 2 5
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
+ 120 17
+ 126 1
+ 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
* 120 17
+ 139 1
* 105 5
= 140 141
imp 142 82
all 143
imp 144 82
imp 101 145
imp 125 146
all 147
all 148
all 149
all 150
+ 128 1
= 152 18
imp 153 82
all 154
imp 155 82
imp 156 110
all 157
all 158
all 159
s 17
+ 161 1
= 162 6
imp 163 82
all 164
imp 165 82
imp 101 166
all 167
all 168
= 7 5
imp 170 82
all 171
imp 172 82
imp 173 82
all 174
= 162 5
imp 176 82
all 177
imp 178 82
imp 97 82
imp 179 180
all 181
all 182
= 1 0
imp 184 82
s 1
= 5 186
imp 187 82
all 188
imp 189 82
imp 185 190
all 191
imp 101 82
= 8 17
imp 194 82
all 195
imp 196 82
imp 193 197
all 198
all 199
imp 180 179
imp 101 201
all 202
all 203
imp 197 97
imp 101 205
all 206
all 207
s 0
+ 209 1
= 210 5
imp 211 82
all 212
imp 213 82
imp 214 190
all 215
= 210 6
imp 217 82
all 218
imp 219 82
all 220
s 105
= 7 222
imp 223 82
all 224
imp 225 82
* 222 1
+ 227 5
= 228 17
imp 229 82
all 230
imp 231 82
imp 232 82
imp 226 233
imp 234 82
imp 235 82
all 236
imp 237 82
all 238
all 239
= 7 105
imp 241 82
all 242
imp 243 82
+ 62 1
= 245 105
imp 246 82
imp 244 247
imp 248 82
imp 249 82
all 250
imp 251 82
imp 252 82
all 253
imp 254 82
imp 214 255
all 256
all 257
= 17 0
= 1 105
imp 259 260
= 210 105
imp 262 82
all 263
imp 264 82
* 105 1
+ 266 5
= 267 120
imp 268 82
all 269
imp 270 82
imp 271 82
imp 244 272
imp 273 82
imp 265 274
imp 275 82
imp 261 276
imp 277 82
imp 249 278
all 279
all 280
all 281
all 282
= 5 0
= 1 17
imp 284 285
= 210 17
imp 287 82
all 288
imp 289 82
= 7 17
imp 291 82
all 292
imp 293 82
+ 63 5
= 295 105
imp 296 82
all 297
imp 298 82
imp 299 82
imp 294 300
imp 301 82
imp 290 302
imp 303 82
imp 286 304
imp 305 82
imp 306 82
all 307
imp 308 82
all 309
all 310
= 8 0
imp 312 82
all 313
imp 314 82
imp 315 184
all 316
= 266 17
imp 318 82
all 319
imp 320 82
= 266 18
imp 322 82
all 323
imp 324 82
= 266 5
imp 326 82
all 327
imp 328 82
imp 325 329
imp 321 330
all 331
all 332
all 333
imp 325 321
imp 329 335
all 336
all 337
all 338
+ 17 141
+ 0 266
= 340 341
imp 342 82
all 343
imp 344 82
imp 345 82
all 346
imp 347 82
= 63 5
imp 349 82
all 350
imp 351 82
imp 348 352
all 353
all 354
v n5
* 356 5
+ 120 357
* 356 1
+ 105 359
= 358 360
imp 361 82
all 362
imp 363 82
imp 364 82
all 365
imp 366 82
+ 105 357
+ 17 359
= 368 369
imp 370 82
all 371
imp 372 82
imp 373 82
all 374
imp 375 82
= 358 369
imp 377 82
all 378
imp 379 82
imp 380 82
all 381
imp 382 82
imp 376 383
imp 367 384
all 385
all 386
all 387
all 388
* 120 5
+ 105 390
* 120 1
+ 17 392
= 391 393
imp 394 82
all 395
imp 396 82
imp 397 82
all 398
imp 399 82
+ 17 390
+ 105 392
= 401 402
imp 403 82
all 404
imp 405 82
imp 406 82
all 407
imp 408 82
imp 400 409
all 410
all 411
all 412
= 392 105
imp 414 82
all 415
imp 416 82
imp 400 376
imp 417 418
all 419
all 420
all 421
all 422
imp 352 348
all 424
all 425
= 52 105
imp 427 82
all 428
imp 429 82
= 52 120
imp 431 82
all 432
imp 433 82
= 1 209
imp 434 435
imp 430 436
all 437
= 52 17
imp 439 82
all 440
imp 441 82
imp 442 436
all 443
imp 438 444
imp 400 445
all 446
all 447
all 448
imp 259 284
= 7 120
imp 451 82
all 452
imp 453 82
* 105 17
+ 455 1
= 456 120
imp 457 82
imp 454 458
imp 459 82
imp 460 82
all 461
imp 462 82
imp 265 463
imp 464 82
imp 450 465
imp 466 82
imp 249 467
all 468
all 469
all 470
all 471
imp 284 184
imp 290 252
imp 474 82
imp 473 475
imp 476 82
imp 477 82
all 478
imp 479 82
all 480
all 481
imp 193 294
all 483
all 484
s 120
+ 486 1
s 356
= 487 488
imp 489 82
all 490
imp 491 82
* 486 5
+ 493 105
= 494 356
* 486 1
+ 496 17
= 497 356
imp 498 197
imp 495 499
imp 492 500
all 501
all 502
all 503
all 504
all 505
all 506
+ 222 1
= 508 356
imp 509 82
all 510
imp 511 82
* 120 105
+ 513 17
= 514 356
imp 515 82
imp 512 516
imp 517 82
= 7 356
imp 519 82
all 520
imp 521 82
+ 390 1
= 523 356
imp 524 82
imp 522 525
imp 526 82
= 105 5
= 17 1
imp 529 82
imp 528 530
imp 531 82
imp 527 532
imp 518 533
all 534
all 535
all 536
all 537
all 538
all 539
imp 278 249
imp 467 541
imp 265 542
all 543
all 544
all 545
all 546
imp 278 246
imp 467 548
all 549
all 550
all 551
all 552
+ 120 266
= 340 554
imp 555 82
all 556
imp 557 82
imp 558 82
all 559
imp 560 82
imp 306 561
all 562
all 563
all 564
imp 442 435
imp 430 566
all 567
imp 430 435
imp 442 569
all 570
imp 306 571
all 572
imp 568 573
imp 573 568
hyp
imp 284 260
= 295 120
imp 578 82
all 579
imp 580 82
imp 581 82
imp 294 582
imp 583 82
imp 290 584
imp 585 82
imp 577 586
imp 587 82
imp 588 82
all 589
imp 590 82
spec 310 5 576
spec 591 1 592
imp 434 569
all 594
= 52 356
imp 596 82
all 597
imp 598 82
imp 599 435
imp 430 600
all 601
imp 442 600
all 603
imp 602 604
imp 376 605
all 606
spec 448 5 576
spec 607 1 608
spec 446 17 609
+ 356 392
= 401 611
imp 612 82
all 613
imp 614 82
imp 615 82
all 616
imp 617 82
imp 278 618
= 1 120
imp 284 620
= 295 356
imp 622 82
all 623
imp 624 82
imp 625 82
imp 294 626
imp 627 82
imp 290 628
imp 629 82
imp 621 630
imp 631 82
v n6
+ 633 266
= 340 634
imp 635 82
all 636
imp 637 82
imp 638 82
all 639
imp 640 82
imp 632 641
all 642
spec 564 17 576
spec 643 5 644
spec 619 1 645
mp 306 646 576
mp 561 610 647
imp 278 444
spec 649 1 576
mp 306 650 576
mp 571 648 651
mp 595 576 652
intro 653
gen 654
mp 308 593 655
intro 656
dne 657
intro 658
mp 575 576 659
+ 120 141
+ 17 266
= 661 662
imp 663 82
all 664
imp 665 82
imp 666 82
all 667
imp 668 82
+ 356 390
= 670 393
imp 671 82
all 672
imp 673 82
imp 674 82
all 675
imp 676 82
imp 599 436
all 678
imp 679 444
imp 677 680
spec 607 17 608
spec 681 1 682
+ 17 357
= 684 360
imp 685 82
all 686
imp 687 82
imp 688 82
all 689
imp 690 82
imp 376 691
all 692
spec 412 5 576
spec 693 1 694
spec 410 17 695
mp 561 696 647
mp 669 683 697
mp 595 698 576
intro 699
gen 700
intro 701
mp 574 660 702
intro 703
gen 704
gen 705
intro 706
imp 259 184
+ 141 1
= 709 120
imp 710 82
imp 454 711
imp 712 82
imp 713 82
all 714
imp 715 82
imp 265 716
imp 717 82
imp 708 718
imp 719 82
imp 720 82
all 721
= 245 356
imp 723 82
imp 244 724
imp 725 82
imp 726 82
all 727
imp 728 82
imp 290 729
imp 730 82
imp 473 731
imp 732 82
imp 733 82
all 734
imp 735 82
spec 481 17 576
spec 736 5 737
= 391 611
imp 739 82
all 740
imp 741 82
imp 742 82
all 743
imp 744 82
spec 743 1 576
+ 5 63
* 17 0
+ 105 748
= 747 749
spec 556 0 576
= 340 1
+ 141 17
= 753 1
* 105 0
+ 120 755
= 1 756
= 756 1
+ 105 0
add0 105
law 760
= 756 121
mul0 17
law 763
refl 749
law 765
subst 762 748 0 764 766
subst 758 759 105 761 767
subst 757 749 105 768 766
= 5 105
imp 259 770
= 162 105
imp 772 82
all 773
imp 774 82
+ 266 17
= 776 120
imp 777 82
all 778
imp 779 82
imp 780 82
imp 775 781
imp 782 82
imp 265 783
imp 784 82
imp 771 785
imp 786 82
= 105 0
imp 788 284
= 210 120
imp 790 82
all 791
imp 792 82
= 140 356
imp 794 82
imp 522 795
imp 796 82
imp 797 82
all 798
imp 799 82
imp 793 800
imp 801 82
imp 789 802
imp 803 82
imp 788 620
+ 392 5
= 806 356
imp 807 82
all 808
imp 809 82
imp 810 82
imp 454 811
imp 812 82
imp 793 813
imp 814 82
imp 805 815
imp 816 82
imp 817 710
imp 804 818
= 120 0
imp 820 284
= 210 356
imp 822 82
all 823
imp 824 82
= 7 633
imp 826 82
all 827
imp 828 82
* 356 17
+ 830 1
= 831 633
imp 832 82
imp 829 833
imp 834 82
imp 835 82
all 836
imp 837 82
imp 825 838
imp 839 82
imp 821 840
imp 841 82
= 1 356
imp 820 843
+ 359 5
= 845 633
imp 846 82
all 847
imp 848 82
imp 849 82
imp 522 850
imp 851 82
imp 825 852
imp 853 82
imp 844 854
imp 855 82
imp 856 524
imp 842 857
all 858
v n7
= 456 860
imp 861 82
imp 454 862
imp 863 82
imp 864 82
all 865
imp 866 82
imp 265 867
imp 868 82
imp 450 869
imp 870 82
= 1 633
imp 259 872
= 267 860
imp 874 82
all 875
imp 876 82
imp 877 82
imp 244 878
imp 879 82
imp 265 880
imp 881 82
imp 873 882
imp 883 82
= 245 633
imp 884 885
imp 871 886
all 887
all 888
spec 552 105 576
spec 889 17 890
spec 859 1 891
spec 819 5 892
mp 720 893 576
mp 787 894 576
subst 754 105 749 769 895
* 1 17
+ 897 5
= 1 753
= 753 42
* 1 105
= 266 901
spec 59 17 576
spec 902 1 903
refl 295
law 905
subst 900 63 897 904 906
subst 899 295 898 907 906
+ 5 897
= 25 42
spec 15 5 576
spec 910 897 911
= 340 25
refl 747
law 914
subst 913 63 897 904 915
subst 752 909 898 912 916
subst 752 898 295 908 917
subst 752 295 749 896 918
mp 750 751 919
intro 920
mp 558 746 921
intro 922
mp 745 576 923
intro 924
gen 925
mp 722 738 926
intro 927
dne 928
intro 929
gen 930
gen 931
gen 932
mp 565 707 933
intro 934
imp 259 82
imp 788 259
+ 513 1
= 938 356
imp 939 82
imp 522 940
imp 941 82
imp 942 82
all 943
imp 944 82
imp 793 945
imp 946 82
imp 937 947
imp 948 82
imp 817 460
imp 949 950
imp 793 951
imp 856 527
imp 842 953
imp 825 954
all 955
imp 885 82
imp 244 957
imp 958 82
imp 884 959
imp 871 960
imp 265 961
all 962
all 963
spec 546 105 576
spec 964 17 965
spec 956 5 966
spec 952 1 967
= 0 17
imp 969 82
= 2 105
imp 971 82
all 972
imp 973 82
= 0 1
imp 975 82
imp 976 214
imp 95 977
spec 203 0 576
spec 978 17 979
spec 95 17 576
mp 974 980 981
refl 0
law 983
subst 184 0 17 576 984
mp 259 576 985
intro 986
mp 970 982 987
mp 265 968 988
mp 467 989 576
mp 278 990 576
mp 246 576 576
intro 992
intro 993
mp 248 991 994
intro 995
dne 996
mp 246 576 997
intro 998
+ 455 5
= 1000 1
mp 261 576 576
intro 1002
intro 1003
mp 277 576 1004
intro 1005
dne 1006
mp 259 1007 576
spec 3 1 576
= 1000 13
= 455 1
* 0 5
spec 49 5 576
= 455 897
refl 62
law 1015
subst 1014 17 0 576 1016
subst 1011 1012 0 1013 1017
refl 245
law 1019
subst 1010 62 0 1018 1020
subst 1001 2 1 1009 1021
subst 1001 1 105 1008 1022
mp 246 576 1023
intro 1024
mp 936 999 1025
intro 1026
dne 1027
intro 1028
intro 1029
gen 1030
gen 1031
gen 1032
gen 1033
mp 553 935 1034
intro 1035
mp 464 576 576
intro 1037
intro 1038
mp 466 576 1039
intro 1040
dne 1041
mp 265 1042 576
= 162 120
imp 1044 82
all 1045
imp 1046 82
= 1000 120
imp 1048 82
imp 1047 1049
imp 1050 82
+ 392 17
= 1052 356
imp 1053 82
all 1054
imp 1055 82
imp 1056 82
imp 1047 1057
imp 1058 82
imp 512 1054
imp 1060 82
* 356 120
+ 1062 1
= 1063 633
imp 1064 82
imp 829 1065
imp 1066 82
= 105 1
= 5 17
imp 1069 82
imp 1068 1070
= 162 356
imp 1072 82
all 1073
imp 1074 82
+ 513 5
= 1076 356
imp 1077 82
imp 1075 1078
imp 1079 82
= 508 633
imp 1081 82
all 1082
imp 1083 82
+ 1062 17
= 1085 633
imp 1086 82
imp 1084 1087
imp 1088 82
+ 357 1
= 1090 633
imp 1091 82
imp 829 1092
imp 1093 82
= 120 5
imp 1095 530
imp 1096 82
imp 1094 1097
imp 1089 1098
= 487 860
imp 1100 82
all 1101
imp 1102 82
* 633 356
+ 1104 105
= 1105 860
imp 1106 82
imp 1103 1107
imp 1108 82
= 7 860
imp 1110 82
all 1111
imp 1112 82
* 633 5
+ 1114 1
= 1115 860
imp 1116 82
imp 1113 1117
imp 1118 82
= 356 5
imp 1068 82
imp 1120 1121
imp 1122 82
imp 1119 1123
imp 1109 1124
all 1125
v n8
= 508 1127
imp 1128 82
all 1129
imp 1130 82
* 860 633
+ 1132 17
= 1133 1127
imp 1134 82
imp 1131 1135
imp 1136 82
= 7 1127
imp 1138 82
all 1139
imp 1140 82
* 860 5
+ 1142 1
= 1143 1127
imp 1144 82
imp 1141 1145
imp 1146 82
= 633 5
imp 1148 530
imp 1149 82
imp 1147 1150
imp 1137 1151
all 1152
all 1153
v n9
= 508 1155
imp 1156 82
all 1157
imp 1158 82
* 1127 105
+ 1160 17
= 1161 1155
imp 1162 82
imp 1159 1163
imp 1164 82
= 7 1155
imp 1166 82
all 1167
imp 1168 82
* 1127 5
+ 1170 1
= 1171 1155
imp 1172 82
imp 1169 1173
imp 1174 82
imp 1175 532
imp 1165 1176
all 1177
all 1178
all 1179
v n10
= 514 1181
imp 1182 82
imp 512 1183
imp 1184 82
= 523 1181
imp 1186 82
imp 522 1187
imp 1188 82
imp 1189 532
imp 1185 1190
all 1191
all 1192
all 1193
all 1194
spec 539 356 576
spec 1195 120 1196
spec 1180 105 1197
spec 1154 5 1198
spec 1126 1 1199
spec 1099 17 1200
mp 1080 1201 576
mp 1061 1202 576
mp 1069 576 576
intro 1204
intro 1205
mp 1071 1203 1206
intro 1207
dne 1208
subst 1067 5 17 1209 576
intro 1210
mp 512 576 576
mp 1053 1212 576
intro 1213
mp 1061 1211 1214
mp 518 576 1215
intro 1216
gen 1217
mp 1055 576 1218
intro 1219
dne 1220
intro 1221
mp 1056 576 576
intro 1223
intro 1224
mp 1058 576 1225
intro 1226
dne 1227
mp 1056 1222 1228
intro 1229
mp 1047 576 576
intro 1231
intro 1232
mp 1058 576 1233
intro 1234
dne 1235
mp 1047 1230 1236
intro 1237
= 5 120
imp 788 1239
imp 793 1059
imp 1241 82
imp 1240 1242
mp 1241 576 576
intro 1244
intro 1245
mp 1243 576 1246
intro 1247
dne 1248
mp 793 1249 576
mp 1059 1238 1250
intro 1251
mp 457 576 576
intro 1253
intro 1254
mp 459 576 1255
intro 1256
dne 1257
mp 457 1252 1258
intro 1259
mp 454 576 576
intro 1261
intro 1262
mp 459 576 1263
intro 1264
dne 1265
mp 454 1260 1266
intro 1267
mp 460 1268 576
mp 1051 576 1269
intro 1270
gen 1271
mp 462 1043 1272
intro 1273
dne 1274
intro 1275
intro 1276
intro 1277
gen 1278
gen 1279
gen 1280
gen 1281
mp 547 1036 1282
intro 1283
= 356 186
imp 1285 82
all 1286
spec 215 120 576
= 210 222
imp 1289 82
all 1290
imp 1291 82
= 210 486
imp 1293 82
all 1294
imp 1295 82
= 487 5
imp 1297 82
all 1298
imp 1299 82
imp 1300 214
imp 1296 1301
imp 101 214
imp 290 1303
all 1304
spec 118 209 576
spec 1305 161 1306
spec 1302 120 1307
imp 95 220
spec 168 0 576
spec 1309 17 1310
mp 974 1311 981
mp 1292 1308 1312
intro 1212
intro 1314
mp 517 576 1315
intro 1316
dne 1317
mp 512 1313 1318
mp 825 1288 1319
= 120 17
imp 528 82
imp 1321 1322
imp 1323 82
= 487 6
imp 1325 82
all 1326
imp 1327 82
* 186 120
+ 1329 105
= 1330 633
imp 1331 82
imp 1328 1332
imp 1333 82
* 186 17
+ 1335 5
= 1336 633
imp 1337 82
imp 166 1338
imp 1339 82
= 106 356
imp 1341 82
all 1342
imp 1343 82
+ 356 1
= 1345 105
imp 1346 82
all 1347
imp 1348 82
+ 633 1
= 1350 5
imp 1351 82
all 1352
imp 1353 82
= 8 633
imp 1355 82
all 1356
imp 1357 82
= 356 1
imp 1358 1359
imp 1354 1360
spec 207 120 576
spec 1361 17 1362
= 508 161
imp 1364 82
all 1365
imp 1366 82
* 6 105
+ 1368 17
= 1369 860
+ 51 120
= 1371 860
= 8 120
imp 1373 82
all 1374
imp 1375 82
imp 1372 1376
imp 1370 1377
imp 1367 1378
= 487 222
imp 1380 82
all 1381
imp 1382 82
* 161 5
+ 1384 105
= 1385 1127
* 161 1
+ 1387 356
= 1388 1127
imp 1389 197
imp 1386 1390
imp 1383 1391
all 1392
+ 488 1
= 1394 486
imp 1395 82
all 1396
imp 1397 82
* 222 5
+ 1399 120
= 1400 1155
+ 227 17
= 1402 1155
imp 1403 197
imp 1401 1404
imp 1398 1405
all 1406
all 1407
= 494 1181
= 497 1181
imp 1410 197
imp 1409 1411
imp 492 1412
all 1413
all 1414
all 1415
v n11
= 494 1417
= 497 1417
imp 1419 197
imp 1418 1420
imp 492 1421
all 1422
all 1423
all 1424
all 1425
spec 506 633 576
spec 1426 1 1427
spec 1416 5 1428
spec 1408 105 1429
spec 1393 17 1430
spec 1379 120 1431
mp 166 1432 576
mp 1337 1433 576
mp 1331 1434 576
mp 1349 1363 1435
= 1394 161
imp 1437 82
all 1438
imp 1439 82
* 6 356
+ 1441 120
= 1442 860
+ 51 17
= 1444 860
imp 1445 1358
imp 1443 1446
imp 1440 1447
s 633
+ 1449 1
= 1450 222
imp 1451 82
all 1452
imp 1453 82
+ 1384 356
= 1455 1127
+ 1387 105
= 1457 1127
imp 1458 197
imp 1456 1459
imp 1454 1460
all 1461
s 860
+ 1463 1
= 1464 486
imp 1465 82
all 1466
imp 1467 82
+ 1399 633
= 1469 1155
imp 1470 1404
imp 1468 1471
all 1472
all 1473
spec 1416 105 1428
spec 1474 5 1475
spec 1462 120 1476
spec 1448 17 1477
mp 1328 1478 576
mp 1331 1479 576
mp 1337 1480 576
mp 1344 1436 1481
mp 1321 576 1482
+ 1329 5
= 1330 1484
+ 1 120
= 1486 42
imp 1487 1321
+ 1 356
= 1489 13
imp 1490 1120
all 1491
spec 46 105 576
spec 1492 5 1493
spec 1488 1329 1494
= 1442 1
= 860 1
= 1369 1444
refl 120
law 1499
subst 843 120 17 1482 1500
refl 1336
law 1502
subst 1498 17 120 1501 1503
= 1 1369
subst 1505 1336 633 576 1503
subst 1497 1336 1484 1504 1506
subst 1496 633 1484 1507 576
mp 1485 1495 1508
mp 528 1483 1509
intro 1510
intro 1511
mp 1337 576 576
intro 1513
intro 1514
mp 1339 576 1515
intro 1516
dne 1517
mp 1337 1512 1518
intro 1519
mp 166 576 576
intro 1521
intro 1522
mp 1339 576 1523
intro 1524
dne 1525
mp 166 1520 1526
intro 1527
= 508 5
imp 1529 82
all 1530
imp 1531 82
+ 901 17
= 1533 860
imp 1534 82
imp 1532 1535
imp 1536 82
subst 1537 356 186 576 576
mp 1340 1528 1538
intro 1539
mp 1331 576 576
intro 1541
intro 1542
mp 1333 576 1543
intro 1544
dne 1545
mp 1331 1540 1546
intro 1547
mp 1328 576 576
intro 1549
intro 1550
mp 1333 576 1551
intro 1552
dne 1553
mp 1328 1548 1554
intro 1555
= 1394 5
imp 1557 82
all 1558
imp 1559 82
* 1 356
+ 1561 120
= 1562 860
imp 1563 82
imp 1560 1564
imp 1565 82
subst 1566 356 186 576 576
mp 1334 1556 1567
mp 1324 576 1568
intro 1569
gen 1570
mp 1287 1320 1571
intro 1572
dne 1573
intro 1574
intro 1575
gen 1576
gen 1577
gen 1578
gen 1579
gen 1580
gen 1581
mp 540 1284 1582
intro 1583
* 488 17
+ 1585 120
s 1586
+ 1587 1
= 1588 1586
imp 1589 82
all 1590
imp 1591 82
spec 174 494 576
* 488 5
+ 1594 105
+ 1595 1
= 1596 1586
imp 1597 82
all 1598
imp 1599 82
= 1588 1595
imp 1601 82
all 1602
imp 1603 82
* 1449 105
+ 1605 356
s 1606
+ 1607 1
* 1449 17
+ 1609 120
= 1608 1610
imp 1611 82
all 1612
imp 1613 82
+ 1610 1
= 1615 5
imp 1616 82
all 1617
imp 1618 82
= 1608 5
imp 1620 82
all 1621
imp 1622 82
imp 1619 1623
imp 1614 1624
* 1463 120
+ 1626 633
s 1627
+ 1628 1
= 1629 17
imp 1630 82
all 1631
imp 1632 82
= 1629 5
imp 1634 82
all 1635
imp 1636 82
imp 101 1637
imp 1633 1638
all 1639
s 494
spec 118 1641 576
spec 1640 497 1642
spec 1625 494 1643
+ 1585 488
+ 1645 1
= 1646 1595
imp 1647 82
all 1648
imp 1649 82
= 1588 1645
imp 1651 82
all 1652
imp 1653 82
+ 1605 1449
= 1608 1655
imp 1656 82
all 1657
imp 1658 82
+ 1655 1
= 1660 5
imp 1661 82
all 1662
imp 1663 82
imp 1664 1623
imp 1659 1665
+ 493 486
spec 1640 1667 1642
spec 1666 497 1668
+ 1585 486
+ 1670 1
= 1671 1645
imp 1672 82
all 1673
imp 1674 82
= 1588 1670
imp 1676 82
all 1677
imp 1678 82
+ 1605 488
= 1608 1680
imp 1681 82
all 1682
imp 1683 82
+ 1680 1
= 1685 5
imp 1686 82
all 1687
imp 1688 82
imp 1689 1623
imp 1684 1690
+ 493 222
spec 1640 1692 1642
spec 1691 1667 1693
= 1641 1692
= 1587 1
imp 1696 1623
spec 103 1641 576
spec 1697 1692 1698
= 1 1670
addS 493 105
law 1701
refl 1692
law 1703
subst 1700 1692 1641 1702 1704
mp 1695 1699 1705
mp 1679 1694 1706
+ 1585 1
= 1708 1585
imp 1709 82
all 1710
imp 1711 82
+ 1605 1
= 1713 1605
imp 1714 82
all 1715
imp 1716 82
+ 1605 5
= 1685 1718
imp 1719 82
all 1720
imp 1721 82
imp 1560 1722
imp 1717 1723
+ 1626 1
= 1725 1626
imp 1726 82
all 1727
imp 1728 82
+ 1626 17
+ 1730 1
+ 1626 5
= 1731 1732
imp 1733 82
all 1734
imp 1735 82
imp 101 1736
imp 1729 1737
all 1738
s 1127
* 1740 356
+ 1741 1
= 1742 105
imp 1743 82
all 1744
imp 1745 82
+ 1741 17
+ 1747 1
= 1748 128
imp 1749 82
all 1750
imp 1751 82
imp 101 1752
imp 1746 1753
all 1754
all 1755
spec 137 493 576
spec 1756 493 1757
spec 1739 222 1758
spec 1724 486 1759
spec 90 493 576
mp 1712 1760 1761
mp 492 1762 576
mp 1675 1707 1763
mp 1654 1669 1764
+ 1594 1
= 1766 1595
imp 1767 82
all 1768
imp 1769 82
= 1646 1594
imp 1771 82
all 1772
imp 1773 82
= 1660 1609
imp 1775 82
all 1776
imp 1777 82
+ 1609 1
= 1779 5
imp 1780 82
all 1781
imp 1782 82
imp 1783 1664
imp 1778 1784
+ 1626 1463
+ 1786 1
= 1787 17
imp 1788 82
all 1789
imp 1790 82
= 1787 5
imp 1792 82
all 1793
imp 1794 82
imp 101 1795
imp 1791 1796
all 1797
spec 118 1667 576
spec 1798 496 1799
spec 1785 497 1800
* 488 161
+ 1802 1
= 1803 1594
imp 1804 82
all 1805
imp 1806 82
= 1646 1802
imp 1808 82
all 1809
imp 1810 82
* 1449 222
= 1660 1812
imp 1813 82
all 1814
imp 1815 82
+ 1812 1
= 1817 5
imp 1818 82
all 1819
imp 1820 82
imp 1821 1664
imp 1816 1822
* 486 6
spec 1798 1824 1799
spec 1823 496 1825
= 1667 1824
= 1645 1
imp 1828 1664
spec 103 1667 576
spec 1829 1824 1830
= 1 1802
mulS 486 5
law 1833
refl 1824
law 1835
subst 1832 1824 1667 1834 1836
mp 1827 1831 1837
mp 1811 1826 1838
= 1394 488
imp 1840 82
all 1841
imp 1842 82
= 1450 1449
imp 1844 82
all 1845
imp 1846 82
* 1449 5
= 1817 1848
imp 1849 82
all 1850
imp 1851 82
imp 1532 1852
imp 1847 1853
= 1464 1463
imp 1855 82
all 1856
imp 1857 82
* 1463 17
+ 1859 1
* 1463 5
= 1860 1861
imp 1862 82
all 1863
imp 1864 82
imp 101 1865
imp 1858 1866
all 1867
+ 1740 1
= 1869 105
imp 1870 82
all 1871
imp 1872 82
* 1740 17
+ 1874 1
= 1875 141
imp 1876 82
all 1877
imp 1878 82
imp 101 1879
imp 1873 1880
all 1881
all 1882
spec 150 486 576
spec 1883 486 1884
spec 1868 6 1885
spec 1854 1 1886
spec 90 486 576
mp 1843 1887 1888
mp 179 1889 576
mp 1807 1839 1890
mp 1774 1801 1891
= 497 497
spec 1768 17 576
refl 497
law 1895
mp 1893 1894 1896
intro 1897
mp 1770 1892 1898
mp 1650 1765 1899
mp 1604 1644 1900
= 497 494
= 1595 1
imp 1903 1619
spec 103 497 576
spec 1904 494 1905
= 1 1586
refl 494
law 1908
subst 1907 494 356 576 1909
subst 1903 356 494 1910 576
mp 1902 1906 1911
mp 1600 1901 1912
mp 1592 1593 1913
intro 1914
imp 197 82
spec 484 1 576
spec 483 5 1917
mp 1916 1918 576
mp 179 1915 1919
intro 1920
dne 1921
intro 1922
intro 1923
intro 1924
gen 1925
gen 1926
gen 1927
gen 1928
gen 1929
gen 1930
mp 507 1584 1931
intro 1932
= 1 5
imp 1934 82
spec 203 1 576
spec 202 5 1936
imp 114 82
= 8 105
imp 1939 82
all 1940
imp 1941 82
imp 1938 1942
spec 199 5 576
spec 1943 1 1944
mp 193 1945 576
mp 197 1937 1946
imp 529 114
spec 103 5 576
spec 1948 1 1949
refl 1
law 1951
subst 1934 1 5 576 1952
mp 97 1950 1953
mp 101 576 1954
intro 1955
mp 1935 1947 1956
intro 1957
gen 1958
gen 1959
mp 485 1933 1960
intro 1961
= 245 120
imp 1963 82
imp 244 1964
imp 1965 82
imp 1966 82
all 1967
imp 1968 82
imp 1969 82
all 1970
imp 1971 82
imp 214 1972
spec 257 5 576
spec 1973 1 1974
spec 978 1 979
spec 95 1 576
mp 95 1976 1977
subst 184 0 1 576 984
mp 184 576 1979
intro 1980
mp 976 1978 1981
mp 214 1975 1982
imp 722 82
imp 788 184
imp 527 82
all 1986
imp 1987 82
imp 793 1988
imp 1989 82
imp 1985 1990
imp 1991 82
imp 1992 82
all 1993
imp 1994 82
spec 1993 5 576
imp 460 949
imp 527 842
all 1998
imp 959 871
all 2000
all 2001
spec 471 105 576
spec 2002 17 2003
spec 1999 5 2004
spec 1997 1 2005
mp 249 2006 576
mp 467 1996 2007
intro 2008
mp 1995 576 2009
intro 2010
gen 2011
mp 251 576 2012
intro 2013
dne 2014
mp 1984 576 2015
intro 2016
gen 2017
mp 254 1983 2018
intro 2019
dne 2020
mp 480 576 2021
intro 2022
= 0 0
imp 184 2024
* 5 0
+ 2026 1
= 2027 17
imp 2028 82
imp 294 2029
imp 2030 82
imp 2031 82
all 2032
imp 2033 82
imp 214 2034
imp 2035 82
imp 2025 2036
imp 2037 82
spec 478 0 576
intro 984
mp 2025 576 2040
imp 214 976
spec 182 0 576
spec 2042 1 2043
mp 214 2044 576
subst 1934 1 0 576 1952
mp 975 2045 2046
intro 2047
dne 2048
intro 2049
mp 2035 2041 2050
intro 2051
mp 2038 2039 2052
intro 2053
mp 480 576 2054
intro 2055
mp 185 2023 2056
intro 2057
dne 2058
gen 2059
gen 2060
mp 482 1962 2061
intro 2062
spec 2042 17 2043
= 210 161
imp 2065 82
all 2066
imp 2067 82
imp 179 214
imp 2068 2069
spec 1305 186 1306
spec 2070 17 2071
spec 1309 1 1310
mp 95 2073 1977
mp 220 2072 2074
mp 244 576 576
intro 2076
intro 2077
mp 248 576 2078
intro 2079
dne 2080
mp 244 2075 2081
mp 265 2064 2082
refl 17
law 2084
subst 260 17 0 576 2085
mp 969 2083 2086
intro 2087
dne 2088
intro 2089
mp 450 576 2090
spec 461 1 576
mp 249 2092 576
intro 2093
intro 2094
mp 464 2091 2095
intro 2096
intro 2097
gen 2098
gen 2099
gen 2100
gen 2101
mp 472 2063 2102
intro 2103
imp 434 600
spec 2105 1 576
+ 120 62
+ 0 63
= 2107 2108
imp 2109 82
all 2110
imp 2111 82
imp 2112 82
all 2113
imp 2114 82
spec 354 1 576
spec 353 17 2116
+ 105 62
= 2118 2108
imp 2119 82
all 2120
imp 2121 82
imp 2122 82
all 2123
imp 2124 82
+ 105 63
= 2107 2126
imp 2127 82
all 2128
imp 2129 82
imp 2130 82
all 2131
imp 2132 82
+ 356 141
= 2134 554
imp 2135 82
all 2136
imp 2137 82
imp 2138 82
all 2139
imp 2140 82
= 2134 662
imp 2142 82
all 2143
imp 2144 82
imp 2145 82
all 2146
imp 2147 82
imp 669 2148
imp 2141 2149
+ 633 390
= 2151 402
imp 2152 82
all 2153
imp 2154 82
imp 2155 82
all 2156
imp 2157 82
= 2151 393
imp 2159 82
all 2160
imp 2161 82
imp 2162 82
all 2163
imp 2164 82
imp 400 2165
imp 2158 2166
all 2167
spec 388 1 576
spec 387 17 2169
spec 2168 5 2170
spec 2150 0 2171
+ 120 63
= 2118 2173
imp 2174 82
all 2175
imp 2176 82
imp 2177 82
all 2178
imp 2179 82
imp 669 561
spec 412 1 576
spec 411 5 2182
spec 2181 17 2183
+ 120 359
= 368 2185
imp 2186 82
all 2187
imp 2188 82
imp 2189 82
all 2190
imp 2191 82
= 63 356
imp 2193 82
all 2194
imp 2195 82
+ 120 1114
* 633 1
+ 17 2198
= 2197 2199
imp 2200 82
all 2201
imp 2202 82
imp 2203 82
all 2204
imp 2205 82
imp 2206 669
imp 2196 2207
= 266 633
imp 2209 82
all 2210
imp 2211 82
+ 105 1142
* 860 1
+ 17 2214
= 2213 2215
imp 2216 82
all 2217
imp 2218 82
imp 2219 82
all 2220
imp 2221 82
imp 2222 400
imp 2212 2223
all 2224
spec 422 1 576
spec 421 105 2226
spec 2225 5 2227
spec 2208 17 2228
mp 434 2229 576
+ 356 1114
= 2231 2199
imp 2232 82
all 2233
imp 2234 82
imp 2235 82
all 2236
imp 2237 82
+ 17 1114
+ 356 2198
= 2239 2240
imp 2241 82
all 2242
imp 2243 82
imp 2244 82
all 2245
imp 2246 82
imp 2238 2247
+ 17 1142
+ 105 2214
= 2249 2250
imp 2251 82
all 2252
imp 2253 82
imp 2254 82
all 2255
imp 2256 82
imp 2222 2257
all 2258
spec 412 105 576
spec 2259 17 2260
spec 2248 5 2261
mp 367 2262 576
mp 2192 2230 2263
mp 2180 2184 2264
mp 2133 2172 2265
spec 425 1 576
spec 424 5 2267
mp 442 2268 576
mp 2125 2266 2269
mp 2115 2117 2270
mp 430 2106 2271
mp 434 2272 576
intro 2273
intro 2274
gen 2275
intro 2276
intro 2277
gen 2278
gen 2279
gen 2280
mp 449 2104 2281
intro 2282
+ 0 392
= 391 2284
imp 2285 82
all 2286
imp 2287 82
imp 2288 82
all 2289
imp 2290 82
+ 17 755
= 2292 341
imp 2293 82
all 2294
imp 2295 82
spec 2289 0 576
+ 5 748
= 2298 2108
spec 2294 1 576
= 2292 1
= 141 1
+ 0 141
= 1 2303
= 2303 1
+ 0 897
spec 3 897 576
= 2303 2
refl 2108
law 2309
subst 2308 63 897 904 2310
subst 2305 2306 897 2307 2311
subst 2304 2108 897 2312 2310
subst 2302 897 2108 2313 904
= 1 141
refl 63
law 2316
subst 2315 63 5 576 2317
subst 529 63 2108 2314 2318
+ 5 0
add0 5
law 2321
= 2292 25
refl 2298
law 2324
subst 2323 748 0 764 2325
subst 2301 2320 5 2322 2326
subst 2301 5 2108 2319 2327
mp 2299 2300 2328
intro 2329
mp 2296 2297 2330
intro 2331
mp 2291 576 2332
intro 2333
gen 2334
mp 351 576 2335
intro 2336
dne 2337
intro 2338
gen 2339
gen 2340
mp 426 2283 2341
intro 2342
+ 105 2198
= 2197 2344
imp 2345 82
all 2346
imp 2347 82
imp 2348 82
all 2349
imp 2350 82
+ 356 1142
+ 120 2214
= 2352 2353
imp 2354 82
all 2355
imp 2356 82
imp 2357 82
all 2358
imp 2359 82
+ 633 1170
* 1127 1
+ 356 2362
= 2361 2363
imp 2364 82
all 2365
imp 2366 82
imp 2367 82
all 2368
imp 2369 82
* 860 455
+ 356 2371
= 2372 2353
imp 2373 82
all 2374
imp 2375 82
spec 2368 62 576
* 633 62
+ 120 2378
* 633 63
+ 105 2380
= 2379 2381
spec 2374 63 576
= 2372 1
* 633 17
* 2385 5
+ 120 2386
* 860 105
* 2388 17
+ 356 2389
= 2390 1
+ 356 2385
= 2392 1
= 2197 1
* 2385 1
+ 105 2395
* 2388 5
+ 120 2397
= 2398 1
* 17 633
* 1 2400
+ 2401 105
* 860 141
+ 120 2403
= 1 2404
= 2404 1
+ 105 2401
= 121 1486
spec 15 105 576
spec 2408 2401 2409
= 2404 121
= 2403 1
* 633 897
* 5 105
* 860 2414
= 2415 1
* 1 2385
* 5 2388
= 2418 52
* 1 860
= 2214 2420
spec 59 633 576
spec 2421 17 2422
refl 2417
law 2424
subst 2419 2385 2400 2423 2425
* 1 633
* 2427 17
* 5 860
* 2429 1
* 5 2214
= 2430 2431
spec 79 1 576
spec 78 633 2433
spec 2432 17 2434
* 2198 17
* 1142 105
= 2437 901
spec 2421 1 2422
refl 2436
law 2440
subst 2438 2198 2427 2439 2441
= 1 2437
* 1142 1
* 860 52
= 2444 2445
* 1170 1
* 1127 52
= 2447 2448
all 2449
spec 79 633 576
spec 2450 1 2451
spec 2446 17 2452
subst 2443 2436 2413 2453 2441
subst 2416 2436 2428 2442 2454
subst 2416 2428 2417 2435 2455
subst 2416 2417 2401 2426 2456
= 2403 2214
refl 2380
law 2459
subst 2458 63 897 904 2460
subst 2412 2413 2401 2457 2461
refl 2381
law 2463
subst 2411 2380 2401 2462 2464
subst 2406 2407 2402 2410 2465
subst 2405 2381 2402 2466 2464
= 2398 121
= 2397 1
* 2400 1
* 105 860
* 2471 5
= 2472 1
* 17 2427
* 105 2429
= 2475 1
* 897 633
* 2414 1
* 5 266
= 2478 2479
spec 78 17 2433
spec 2480 633 2481
* 63 633
* 141 860
= 2484 2420
refl 2483
law 2486
subst 2485 63 897 904 2487
= 1 2484
* 141 1
* 105 52
= 2490 2491
* 390 1
* 120 52
= 2493 2494
all 2495
spec 79 17 576
spec 2496 1 2497
spec 2492 633 2498
subst 2489 2483 2474 2499 2487
subst 2476 2483 2477 2488 2500
subst 2476 2477 2401 2482 2501
* 17 2198
* 105 1142
= 2504 266
refl 2503
law 2506
subst 2505 2198 2427 2439 2507
* 2471 1
* 105 2214
= 2509 2510
spec 2496 633 2497
spec 2511 1 2512
subst 2473 2503 2474 2508 2513
subst 2473 2474 2401 2502 2514
= 2397 57
refl 2395
law 2517
subst 2516 2385 2400 2423 2518
subst 2469 2470 2401 2515 2519
refl 2396
law 2521
subst 2468 2395 2401 2520 2522
subst 2399 2407 2402 2410 2523
subst 2399 2402 2381 2467 2524
+ 120 57
= 2197 2526
= 1 2388
refl 2385
law 2529
subst 2528 2385 356 576 2530
refl 360
law 2532
subst 2527 356 2385 2531 2533
subst 2394 2396 2381 2525 2534
subst 2393 360 2381 2535 576
+ 356 897
= 2390 2537
refl 2387
law 2539
subst 2538 2385 356 576 2540
subst 2391 358 2381 2536 2541
* 5 2400
+ 2543 120
= 1 2390
+ 120 2543
= 1345 1489
spec 15 120 576
spec 2547 2543 2548
= 2390 1345
= 2389 1
* 2400 5
* 2471 17
= 2553 1
* 5 633
* 17 2555
* 17 860
* 105 2557
= 2558 1
* 5 17
* 2560 633
* 17 105
* 2562 1
* 17 266
= 2563 2564
all 2492
spec 79 5 576
spec 2566 17 2567
spec 2565 633 2568
* 62 633
* 455 860
= 2571 2420
spec 902 5 903
refl 2570
law 2574
subst 2572 62 2560 2573 2575
= 1 2571
* 455 1
* 105 63
= 2578 2579
spec 2496 5 2497
spec 2580 633 2581
subst 2577 2570 2556 2582 2575
subst 2559 2570 2561 2576 2583
subst 2559 2561 2543 2569 2584
* 17 1114
* 860 17
* 105 2587
= 2588 266
spec 2421 5 2422
refl 2586
law 2591
subst 2589 1114 2555 2590 2592
spec 2511 5 2512
subst 2554 2586 2556 2593 2594
subst 2554 2556 2543 2585 2595
= 2389 897
refl 2386
law 2598
subst 2597 2385 2400 2423 2599
subst 2551 2552 2543 2596 2600
subst 2550 2386 2543 2601 2540
subst 2391 2546 2544 2549 2602
subst 2545 2387 2544 2603 2540
= 2372 1345
= 2371 1
* 633 2560
* 860 2562
= 2608 1
* 5 2385
* 17 2388
= 2611 63
refl 2610
law 2613
subst 2612 2385 2400 2423 2614
* 2555 17
* 2557 1
* 17 2214
= 2617 2618
spec 2566 633 2567
spec 2619 17 2620
* 1114 17
* 2587 105
= 2623 901
refl 2622
law 2625
subst 2624 1114 2555 2590 2626
= 1 2623
* 2587 1
* 860 63
= 2629 2630
spec 2450 5 2451
spec 2631 17 2632
subst 2628 2622 2607 2633 2626
subst 2609 2622 2616 2627 2634
subst 2609 2616 2610 2621 2635
subst 2609 2610 2543 2615 2636
= 2371 2214
refl 2378
law 2639
subst 2638 62 2560 2573 2640
subst 2606 2607 2543 2637 2641
refl 2379
law 2643
subst 2605 2378 2543 2642 2644
subst 2384 2546 2544 2549 2645
subst 2384 2544 2387 2604 2646
subst 2384 2387 2381 2542 2647
mp 2382 2383 2648
intro 2649
mp 2376 2377 2650
intro 2651
mp 2370 576 2652
intro 2653
gen 2654
mp 363 576 2655
intro 2656
dne 2657
mp 2360 576 2658
intro 2659
gen 2660
mp 366 576 2661
intro 2662
dne 2663
mp 2351 576 2664
intro 2665
gen 2666
mp 416 576 2667
intro 2668
dne 2669
intro 2670
intro 2671
gen 2672
gen 2673
gen 2674
gen 2675
mp 423 2343 2676
intro 2677
= 2197 2240
imp 2679 82
all 2680
imp 2681 82
imp 2682 82
all 2683
imp 2684 82
spec 2683 1 576
= 393 391
spec 2187 5 576
+ 120 830
= 1 2689
refl 391
law 2691
subst 2690 391 393 576 2692
mp 2687 2688 2693
intro 2694
mp 2189 2686 2695
intro 2696
mp 2685 576 2697
intro 2698
gen 2699
mp 396 576 2700
intro 2701
dne 2702
mp 2192 576 2703
intro 2704
gen 2705
mp 399 576 2706
intro 2707
dne 2708
intro 2709
gen 2710
gen 2711
gen 2712
mp 413 2678 2713
intro 2714
= 2231 2344
imp 2716 82
all 2717
imp 2718 82
imp 2719 82
all 2720
imp 2721 82
+ 633 1142
= 2723 2353
imp 2724 82
all 2725
imp 2726 82
imp 2727 82
all 2728
imp 2729 82
+ 860 1170
= 2731 2363
imp 2732 82
all 2733
imp 2734 82
imp 2735 82
all 2736
imp 2737 82
* 1155 5
+ 1127 2739
* 1155 1
+ 633 2741
= 2740 2742
imp 2743 82
all 2744
imp 2745 82
imp 2746 82
all 2747
imp 2748 82
* 1127 126
+ 860 2750
= 2751 2363
imp 2752 82
all 2753
imp 2754 82
spec 2747 128 576
* 860 128
+ 633 2757
* 860 25
+ 120 2759
= 2758 2760
spec 2753 25 576
= 2751 1
+ 633 2388
+ 2764 1142
* 1127 120
+ 860 2766
* 1127 17
+ 2767 2768
= 2769 1
+ 356 2587
+ 2771 1142
+ 633 1160
+ 2773 2768
= 2774 1
+ 2352 2587
+ 633 2768
+ 2777 1160
= 2778 1
+ 2353 2587
+ 356 1170
+ 2781 1160
= 2782 1
+ 2557 120
+ 2420 2784
* 1127 128
+ 356 2786
= 1 2787
= 2787 1
+ 2420 2557
+ 120 2790
* 5 1127
* 105 1127
+ 2792 2793
+ 356 2794
= 2795 1
+ 120 2557
+ 2420 2797
+ 356 2793
+ 2792 2799
+ 2792 1
= 2800 2801
spec 2547 2557 2548
refl 2798
law 2804
subst 2802 2797 2784 2803 2805
+ 356 2801
+ 2792 1345
= 2807 2808
+ 633 8
+ 5 1350
= 2810 2811
all 2812
spec 34 120 576
spec 2813 2420 2814
spec 2809 2557 2815
subst 2796 2798 2785 2806 2816
= 2787 1345
= 2786 1
* 860 42
+ 5 105
* 1127 2821
= 2822 1
+ 2214 2587
+ 1170 1160
= 2825 1
+ 2420 2587
+ 2792 1160
= 2828 2801
* 1 1127
= 2362 2830
spec 59 860 576
spec 2831 17 2832
refl 2827
law 2834
subst 2829 2587 2557 2833 2835
+ 1 1160
= 2825 2837
spec 2831 1 2832
refl 2824
law 2840
subst 2838 2214 2420 2839 2841
subst 2826 2827 2790 2836 2842
* 1127 8
+ 1170 2362
= 2844 2845
* 1155 8
+ 2739 2741
= 2847 2848
all 2849
spec 67 860 576
spec 2850 1 2851
spec 2846 17 2852
subst 2823 2824 2790 2843 2853
= 2786 2362
+ 1 105
= 106 2856
spec 15 17 576
spec 2857 1 2858
refl 2759
law 2860
subst 2855 25 42 2859 2861
subst 2819 2820 2790 2854 2862
refl 2760
law 2864
subst 2818 2759 2790 2863 2865
subst 2789 2791 2785 2817 2866
subst 2788 2760 2785 2867 2865
+ 2420 120
+ 2869 2557
+ 2792 356
+ 2871 2793
= 2872 1
+ 2871 1
= 2874 2808
* 17 1155
+ 2876 5
+ 2877 1
+ 2876 8
= 2878 2879
all 2880
spec 23 2420 576
spec 2881 120 2882
spec 2875 2557 2883
subst 2873 2798 2785 2806 2884
+ 2869 2587
+ 2871 1160
= 2887 2874
refl 2886
law 2889
subst 2888 2587 2557 2833 2890
= 2782 2837
= 2781 1
+ 120 2420
spec 2547 2420 2548
= 2781 1345
refl 2353
law 2897
subst 2896 2214 2420 2839 2898
subst 2893 2894 2869 2895 2899
refl 2780
law 2901
subst 2892 2353 2869 2900 2902
subst 2783 2886 2870 2891 2903
subst 2783 2870 2785 2885 2904
subst 2783 2785 2760 2868 2905
= 2778 2837
refl 2776
law 2908
subst 2907 2352 2353 576 2909
subst 2779 2780 2760 2906 2910
+ 2557 356
+ 2429 2912
= 1 2778
+ 2429 356
+ 2915 2557
* 17 1127
+ 2917 633
+ 2918 2793
= 2919 1
+ 356 2557
+ 2429 2921
+ 633 2793
+ 2917 2923
+ 2917 1
= 2924 2925
+ 1 633
= 1350 2927
spec 15 356 576
spec 2928 2557 2929
refl 2922
law 2931
subst 2926 2921 2912 2930 2932
+ 2918 1
+ 2917 1350
= 2934 2935
* 105 1155
+ 2937 5
+ 2938 1
+ 2937 8
= 2939 2940
all 2941
spec 23 2429 576
spec 2942 356 2943
spec 2936 2557 2944
subst 2920 2922 2913 2933 2945
+ 2915 2587
+ 2918 1160
= 2948 2934
refl 2947
law 2950
subst 2949 2587 2557 2833 2951
= 2777 1
+ 356 2429
spec 2928 2429 2929
= 2777 1350
spec 2831 5 2832
refl 2352
law 2958
subst 2956 1142 2429 2957 2959
subst 2953 2954 2915 2955 2960
subst 2907 2352 2915 2961 2909
subst 2779 2947 2916 2952 2962
subst 2779 2916 2913 2946 2963
subst 2914 2776 2913 2964 2909
+ 2912 2429
+ 2793 633
+ 2967 2917
= 2968 1
+ 2557 2915
+ 2793 2925
+ 2793 1
+ 2917 2972
= 2971 2973
* 120 1155
+ 2975 8
+ 2975 1
+ 5 2977
= 2976 2978
all 2979
spec 34 2557 576
spec 2980 2429 2981
spec 2974 356 2982
+ 2557 2954
+ 633 2917
+ 2793 2985
= 2986 2972
refl 2984
law 2988
subst 2987 2954 2915 2955 2989
+ 2967 1
+ 2793 1350
= 2991 2992
+ 2975 5
+ 2994 1
= 2995 2976
all 2996
spec 23 2557 576
spec 2997 356 2998
spec 2993 2429 2999
subst 2969 2984 2970 2990 3000
subst 2969 2970 2913 2983 3001
+ 2912 1142
+ 2967 2768
= 3004 2991
refl 3003
law 3006
subst 3005 1142 2429 2957 3007
+ 1 2768
= 2774 3009
= 2773 1
= 2773 1350
refl 2771
law 3013
subst 3012 2587 2557 2833 3014
subst 3011 2921 2912 2930 3015
refl 2772
law 3017
subst 3010 2771 2912 3016 3018
subst 2775 3003 2966 3008 3019
subst 2775 2966 2913 3002 3020
subst 2775 2913 2776 2965 3021
subst 2775 2776 2760 2911 3022
= 2769 3009
refl 2765
law 3025
subst 3024 2764 2771 576 3026
subst 2770 2772 2760 3023 3027
+ 2471 633
+ 2429 3029
= 1 2769
+ 3029 2429
* 120 1127
+ 3033 860
+ 3034 2917
= 3035 1
+ 2429 633
+ 2471 3037
+ 3033 2925
+ 3033 1
+ 2917 3040
= 3039 3041
* 356 1155
+ 3043 8
+ 3043 1
+ 5 3045
= 3044 3046
all 3047
spec 34 2471 576
spec 3048 2429 3049
spec 3042 633 3050
+ 633 2429
+ 2471 3052
+ 860 2917
+ 3033 3054
= 3055 3040
+ 860 1
+ 1 860
= 3057 3058
spec 15 633 576
spec 3059 2429 3060
refl 3053
law 3062
subst 3056 3052 3037 3061 3063
+ 3034 1
+ 3033 3057
= 3065 3066
+ 3043 5
+ 3068 1
= 3069 3044
all 3070
spec 23 2471 576
spec 3071 633 3072
spec 3067 2429 3073
subst 3036 3053 3038 3064 3074
subst 3036 3038 3030 3051 3075
+ 3029 1142
+ 3034 2768
= 3078 3065
refl 3077
law 3080
subst 3079 1142 2429 2957 3081
= 2767 1
+ 633 2471
spec 3059 2471 3060
= 2767 3057
spec 2831 105 2832
refl 2764
law 3088
subst 3086 2388 2471 3087 3089
subst 3083 3084 3029 3085 3090
subst 3024 2764 3029 3091 3026
subst 2770 3077 3032 3082 3092
subst 2770 3032 3030 3076 3093
subst 3031 2765 3030 3094 3026
+ 2429 2471
+ 633 3096
+ 2917 3033
+ 860 3098
= 3099 1
+ 2429 3084
+ 860 3033
+ 2917 3102
= 3103 2925
refl 3101
law 3105
subst 3104 3084 3029 3085 3106
+ 860 2925
+ 2917 3057
= 3108 3109
+ 1127 8
+ 1127 1
+ 5 3112
= 3111 3113
all 3114
spec 34 633 576
spec 3115 2429 3116
spec 3110 2471 3117
subst 3100 3101 3030 3107 3118
= 2751 3057
= 2750 1
* 860 2821
+ 17 120
* 1127 3123
= 3124 1
+ 1142 2388
+ 2768 2766
= 3127 1
+ 2429 2388
+ 2917 2766
= 3130 2925
refl 3129
law 3132
subst 3131 2388 2471 3087 3133
+ 1 2766
= 3127 3135
refl 3126
law 3137
subst 3136 1142 2429 2957 3138
subst 3128 3129 3096 3134 3139
* 1127 25
+ 2768 2362
= 3141 3142
spec 2850 5 2851
spec 3143 105 3144
subst 3125 3126 3096 3140 3145
= 2750 2362
spec 2408 5 2409
refl 2757
law 3149
subst 3147 128 2821 3148 3150
subst 3121 3122 3096 3146 3151
refl 2758
law 3153
subst 3120 2757 3096 3152 3154
subst 2763 3097 3030 3119 3155
subst 2763 3030 2765 3095 3156
subst 2763 2765 2760 3028 3157
mp 2761 2762 3158
intro 3159
mp 2755 2756 3160
intro 3161
mp 2749 576 3162
intro 3163
gen 3164
mp 2356 576 3165
intro 3166
dne 3167
mp 2738 576 3168
intro 3169
gen 3170
mp 2359 576 3171
intro 3172
dne 3173
mp 2730 576 3174
intro 3175
gen 3176
mp 363 576 3177
intro 3178
dne 3179
mp 2722 576 3180
intro 3181
gen 3182
mp 366 576 3183
intro 3184
dne 3185
intro 3186
intro 3187
gen 3188
gen 3189
gen 3190
gen 3191
mp 389 2715 3192
intro 3193
+ 105 139
= 392 3195
imp 3196 82
all 3197
imp 3198 82
= 392 139
imp 3200 82
all 3201
imp 3202 82
= 359 5
imp 3204 82
all 3205
imp 3206 82
+ 120 5
= 359 3208
imp 3209 82
all 3210
imp 3211 82
= 359 120
imp 3213 82
all 3214
imp 3215 82
imp 3212 3216
imp 3207 3217
= 2198 5
imp 3219 82
all 3220
imp 3221 82
= 2198 18
imp 3223 82
all 3224
imp 3225 82
= 2198 17
imp 3227 82
all 3228
imp 3229 82
imp 3226 3230
imp 3222 3231
all 3232
spec 338 105 576
spec 3233 17 3234
spec 3218 141 3235
= 141 141
spec 3201 5 576
refl 141
law 3239
mp 3237 3238 3240
intro 3241
mp 3203 3236 3242
= 266 340
spec 3197 1 576
= 390 1
= 1 3195
refl 340
law 3248
subst 3247 340 341 576 3249
+ 0 390
= 1 3251
= 3251 1
+ 0 901
spec 3 901 576
= 3251 2
* 1 120
= 392 3257
spec 59 105 576
spec 3258 1 3259
refl 341
law 3261
subst 3256 266 901 3260 3262
subst 3253 3254 901 3255 3263
subst 3252 341 901 3264 3262
subst 3246 901 341 3265 3260
subst 3246 341 340 3250 3266
mp 3244 3245 3267
intro 3268
mp 3199 3243 3269
mp 417 576 3270
intro 3271
gen 3272
mp 344 576 3273
intro 3274
dne 3275
mp 321 576 3276
intro 3277
gen 3278
mp 347 576 3279
intro 3280
dne 3281
intro 3282
gen 3283
gen 3284
mp 355 3194 3285
intro 3286
+ 5 17
= 266 3288
imp 3289 82
all 3290
imp 3291 82
= 392 17
imp 3293 82
all 3294
imp 3295 82
= 392 18
imp 3297 82
all 3298
imp 3299 82
= 392 5
imp 3301 82
all 3302
imp 3303 82
imp 3300 3304
imp 3296 3305
= 359 17
imp 3307 82
all 3308
imp 3309 82
= 359 18
imp 3311 82
all 3312
imp 3313 82
imp 3314 3207
imp 3310 3315
all 3316
spec 333 17 576
spec 3317 1 3318
spec 3306 5 3319
mp 329 3320 576
spec 910 1 911
subst 3304 8 13 3322 576
mp 3292 3321 3323
intro 3324
intro 3325
gen 3326
gen 3327
gen 3328
mp 339 3287 3329
intro 3330
+ 105 17
= 392 3332
imp 3333 82
all 3334
= 359 105
imp 3336 82
all 3337
imp 3338 82
+ 120 105
+ 3340 1
= 3341 120
imp 3342 82
all 3343
imp 3344 82
spec 85 120 576
subst 3222 0 17 2086 3346
intro 3347
= 106 0
imp 3349 82
all 3350
imp 3351 82
spec 316 17 576
+ 105 120
+ 3354 1
+ 0 120
= 3355 3356
imp 3357 82
all 3358
imp 3359 82
+ 3208 1
+ 0 5
= 3361 3362
imp 3363 82
all 3364
imp 3365 82
= 121 0
imp 3367 82
all 3368
imp 3369 82
imp 3366 3370
+ 356 5
+ 3372 1
= 3373 18
imp 3374 82
all 3375
imp 3376 82
= 1345 17
imp 3378 82
all 3379
imp 3380 82
imp 3377 3381
all 3382
spec 159 17 576
spec 3383 0 3384
spec 3371 105 3385
= 3341 3356
imp 3387 82
all 3388
imp 3389 82
= 3355 3340
imp 3391 82
all 3392
imp 3393 82
+ 120 356
+ 3395 1
+ 356 120
= 3396 3397
imp 3398 82
all 3399
imp 3400 82
+ 3397 1
= 3402 5
imp 3403 82
all 3404
imp 3405 82
= 3396 5
imp 3407 82
all 3408
imp 3409 82
imp 3406 3410
imp 3401 3411
+ 0 105
+ 356 633
+ 3414 1
= 3415 17
imp 3416 82
all 3417
imp 3418 82
= 3415 5
imp 3420 82
all 3421
imp 3422 82
imp 101 3423
imp 3419 3424
all 3425
+ 17 105
spec 118 3427 576
spec 3426 3332 3428
spec 3412 3413 3429
= 3427 3332
= 3354 1
imp 3432 3410
spec 103 3427 576
spec 3433 3332 3434
= 1 3340
spec 2408 17 2409
refl 3332
law 3438
subst 3436 3332 3427 3437 3439
mp 3431 3435 3440
mp 3394 3430 3441
= 121 3356
imp 3443 82
all 3444
imp 3445 82
= 3402 356
imp 3447 82
all 3448
imp 3449 82
= 1345 5
imp 3451 82
all 3452
imp 3453 82
imp 3454 3406
imp 3450 3455
+ 633 356
+ 3457 1
= 3458 17
imp 3459 82
all 3460
imp 3461 82
= 3458 5
imp 3463 82
all 3464
imp 3465 82
imp 101 3466
imp 3462 3467
all 3468
spec 118 3332 576
spec 3469 105 3470
spec 3456 3413 3471
mp 3345 3472 576
= 105 3413
= 120 1
imp 3475 3454
spec 103 105 576
spec 3476 3413 3477
= 1 3356
spec 3 105 576
refl 3413
law 3481
subst 3479 3413 105 3480 3482
mp 3474 3478 3483
mp 3446 3473 3484
mp 3390 3442 3485
mp 3360 3386 3486
mp 3352 3353 3487
mp 259 3348 3488
intro 3489
= 1090 120
imp 3491 82
all 3492
imp 3493 82
= 3341 357
imp 3495 82
all 3496
imp 3497 82
= 3402 2385
imp 3499 82
all 3500
imp 3501 82
+ 2385 1
= 3503 5
imp 3504 82
all 3505
imp 3506 82
imp 3507 3406
imp 3502 3508
spec 3469 392 3470
spec 3509 105 3510
= 3332 392
= 3340 1
imp 3513 3406
spec 103 3332 576
spec 3514 392 3515
= 1 357
refl 392
law 3518
subst 3517 392 3332 576 3519
mp 3512 3516 3520
mp 3498 3511 3521
= 831 120
imp 3523 82
all 3524
imp 3525 82
= 1090 830
imp 3527 82
all 3528
imp 3529 82
* 633 105
= 3503 3531
imp 3532 82
all 3533
imp 3534 82
+ 3531 1
= 3536 5
imp 3537 82
all 3538
imp 3539 82
imp 3540 3507
imp 3535 3541
+ 2388 1
= 3543 17
imp 3544 82
all 3545
imp 3546 82
= 3543 5
imp 3548 82
all 3549
imp 3550 82
imp 101 3551
imp 3547 3552
all 3553
spec 118 392 576
spec 3554 390 3555
spec 3542 105 3556
= 1345 356
imp 3558 82
all 3559
imp 3560 82
= 1350 633
imp 3562 82
all 3563
imp 3564 82
= 3503 1114
imp 3566 82
all 3567
imp 3568 82
imp 101 3569
imp 3565 3570
= 3057 860
imp 3572 82
all 3573
imp 3574 82
+ 2587 1
= 3576 1142
imp 3577 82
all 3578
imp 3579 82
imp 101 3580
imp 3575 3581
all 3582
= 3112 105
imp 3584 82
all 3585
imp 3586 82
+ 2768 1
= 3588 141
imp 3589 82
all 3590
imp 3591 82
imp 101 3592
imp 3587 3593
all 3594
all 3595
spec 150 120 576
spec 3596 120 3597
spec 3583 1 3598
spec 3571 5 3599
spec 90 120 576
mp 3561 3600 3601
mp 197 3602 1946
mp 3530 3557 3603
= 390 105
= 830 1
imp 3606 3540
spec 103 390 576
spec 3607 105 3608
mp 3605 3609 576
mp 3526 3604 3610
mp 3494 3522 3611
mp 3345 3490 3612
mp 3339 576 3613
intro 3614
= 2198 120
imp 3616 82
all 3617
imp 3618 82
spec 3617 1 576
= 2185 3340
+ 1 1114
= 3622 1486
= 1114 120
imp 3623 3624
+ 1 2587
= 3626 13
= 2587 5
imp 3627 3628
all 3629
spec 46 359 576
spec 3630 105 3631
spec 3625 120 3632
= 2231 1
+ 830 359
+ 3531 1114
= 3636 1
* 356 25
* 633 128
= 3639 1
= 3639 2198
refl 3638
law 3642
subst 3641 25 5 576 3643
subst 3640 357 3340 576 3644
= 1 3639
* 633 106
+ 3531 2198
= 3647 3648
* 860 8
+ 1142 2214
= 3650 3651
all 3652
spec 67 356 576
spec 3653 17 3654
spec 3649 1 3655
subst 3646 3638 3635 3656 3643
subst 3637 3638 3340 3645 3657
= 2231 3622
= 1 3531
refl 830
law 3661
subst 3660 830 120 576 3662
refl 2185
law 3664
subst 3659 120 830 3663 3665
subst 3634 3635 3340 3658 3666
mp 3621 3633 3667
mp 3336 3620 3668
intro 3669
mp 3619 576 3670
intro 3671
gen 3672
mp 100 576 3673
intro 3674
dne 3675
mp 3339 576 3676
intro 3677
mp 193 3615 3678
intro 3679
dne 3680
mp 3339 576 3681
intro 3682
gen 3683
mp 3335 576 3684
intro 3685
dne 3686
mp 3296 576 3687
intro 3688
gen 3689
mp 320 576 3690
intro 3691
dne 3692
intro 3693
intro 3694
gen 3695
gen 3696
gen 3697
mp 334 3331 3698
intro 3699
spec 207 1 576
spec 206 0 3701
mp 315 3702 576
mp 95 3703 1977
intro 3704
gen 3705
mp 317 3700 3706
intro 3707
imp 278 82
all 3709
imp 3710 82
imp 817 82
all 3712
imp 3713 82
spec 3712 1 576
imp 460 817
imp 527 856
all 3717
imp 959 884
all 3719
all 3720
spec 282 105 576
spec 3721 17 3722
spec 3718 5 3723
spec 3716 1 3724
mp 249 3725 576
mp 278 3715 3726
intro 3727
mp 3714 576 3728
intro 3729
gen 3730
mp 251 576 3731
intro 3732
dne 3733
mp 3711 576 3734
intro 3735
gen 3736
mp 254 1983 3737
intro 3738
dne 3739
mp 309 576 3740
intro 3741
= 5 5
imp 184 3743
+ 52 17
= 3745 17
imp 3746 82
all 3747
imp 3748 82
imp 3749 82
imp 179 3750
imp 3751 82
imp 214 3752
imp 3753 82
imp 3744 3754
imp 3755 82
spec 307 5 576
refl 5
law 3758
intro 3759
mp 3744 576 3760
mp 3753 3761 2050
intro 3762
mp 3756 3757 3763
intro 3764
mp 309 576 3765
intro 3766
mp 185 3742 3767
intro 3768
dne 3769
gen 3770
gen 3771
mp 311 3708 3772
intro 3773
mp 261 576 2090
mp 244 576 2081
spec 269 5 576
mp 248 576 994
intro 3778
dne 3779
mp 246 3777 3780
intro 3781
mp 271 3776 3782
intro 3783
intro 3784
mp 275 3775 3785
intro 3786
intro 3787
gen 3788
gen 3789
gen 3790
gen 3791
mp 283 3774 3792
intro 3793
spec 215 1 576
mp 214 3795 576
imp 716 82
all 3797
imp 3798 82
imp 729 82
all 3800
imp 3801 82
subst 285 5 186 576 3759
= 7 161
imp 3804 82
all 3805
imp 3806 82
+ 1387 5
= 3808 120
imp 3809 82
all 3810
imp 3811 82
imp 3812 82
imp 3807 3813
imp 3814 82
imp 3815 82
all 3816
spec 239 1 576
spec 238 17 3818
= 7 486
imp 3820 82
all 3821
imp 3822 82
+ 1399 1
= 3824 356
imp 3825 82
imp 3823 3826
imp 3827 82
imp 3828 82
all 3829
imp 3830 82
imp 3831 82
all 3832
imp 3833 82
= 7 488
imp 3835 82
all 3836
imp 3837 82
+ 493 1
= 3839 633
imp 3840 82
imp 3838 3841
imp 3842 82
imp 3843 82
all 3844
imp 3845 82
imp 3846 82
all 3847
imp 3848 82
spec 3847 1 576
= 162 222
imp 3851 82
all 3852
imp 3853 82
imp 3854 3810
imp 3855 82
spec 3829 5 576
mp 3854 576 576
mp 3809 3858 576
intro 3859
mp 3856 3857 3860
intro 3861
mp 3831 3850 3862
intro 3863
mp 3849 576 3864
intro 3865
gen 3866
mp 3811 576 3867
intro 3868
dne 3869
intro 3870
mp 3812 576 576
intro 3872
intro 3873
mp 3814 576 3874
intro 3875
dne 3876
mp 3812 3871 3877
intro 3878
mp 3807 576 576
intro 3880
intro 3881
mp 3814 576 3882
intro 3883
dne 3884
mp 3807 3879 3885
intro 3886
mp 3815 3887 576
mp 3834 576 3888
intro 3889
gen 3890
mp 3817 3819 3891
intro 3892
dne 3893
subst 3802 186 5 3803 3894
mp 3799 576 3895
intro 3896
gen 3897
mp 189 3796 3898
intro 3899
dne 3900
intro 3901
gen 3902
gen 3903
mp 258 3794 3904
intro 3905
= 228 161
imp 3907 82
all 3908
imp 3909 82
imp 3910 82
imp 226 3911
imp 3912 82
imp 3913 82
all 3914
imp 3915 82
imp 238 3916
all 3917
= 3808 0
imp 3919 82
all 3920
imp 3921 82
imp 3922 82
imp 3807 3923
imp 3924 82
imp 3925 82
all 3926
imp 3927 82
ind 238
+ 51 0
= 3930 0
imp 3931 82
all 3932
imp 3933 82
imp 3934 82
imp 220 3935
imp 3936 82
spec 3926 0 576
spec 220 1 576
mp 220 576 3939
* 186 0
+ 3941 0
= 3942 0
spec 3932 0 576
* 6 0
+ 3945 0
= 3946 1
mul0 186
law 3948
add0 3941
law 3950
subst 3947 3941 0 3949 3951
mp 3943 3944 3952
intro 3953
mp 3934 3940 3954
intro 3955
mp 3937 3938 3956
intro 3957
mp 3928 3929 3958
+ 496 5
= 3960 222
imp 3961 82
all 3962
imp 3963 82
imp 3964 82
imp 3823 3965
imp 3966 82
imp 3967 82
all 3968
imp 3969 82
mp 232 576 576
intro 3971
intro 3972
mp 234 576 3973
intro 3974
dne 3975
* 488 1
+ 3977 5
= 3978 486
imp 3979 82
all 3980
imp 3981 82
imp 3982 82
imp 3838 3983
imp 3984 82
imp 3985 82
all 3986
imp 3987 82
= 6 222
imp 3989 82
s 161
+ 3991 1
= 3992 486
imp 3993 82
all 3994
imp 3995 82
+ 496 161
= 3997 222
imp 3998 82
all 3999
imp 4000 82
imp 4001 82
imp 3996 4002
imp 4003 82
spec 3986 6 576
= 162 486
imp 4006 82
all 4007
imp 4008 82
= 161 1
imp 4010 82
s 222
+ 4012 1
= 4013 5
imp 4014 82
all 4015
imp 4016 82
imp 4011 4017
imp 1532 4018
spec 203 6 576
spec 4019 222 4020
mp 4009 4021 576
mp 3990 4022 576
mp 3996 576 4023
+ 227 6
= 4025 161
spec 3999 1 576
+ 493 161
= 4028 1
s 228
+ 493 17
s 4031
= 4032 186
refl 4030
law 4034
subst 4033 228 17 576 4035
addS 227 5
law 4037
subst 4029 4030 161 4036 4038
mp 4026 4027 4039
intro 4040
mp 4001 4024 4041
intro 4042
mp 4004 4005 4043
intro 4044
mp 3988 576 4045
intro 4046
+ 496 0
= 4048 222
imp 4049 82
all 4050
imp 4051 82
imp 4052 82
imp 1296 4053
imp 4054 82
spec 3986 0 576
spec 220 105 576
mp 1296 576 4057
* 222 186
+ 4059 0
= 4060 161
spec 4050 186 576
+ 1824 0
= 4063 1
+ 227 222
= 1667 1
+ 57 1
+ 57 161
= 4067 4068
= 1 486
= 1 161
refl 6
law 4072
subst 4071 6 222 576 4073
refl 222
law 4075
subst 4070 222 6 4074 4076
+ 51 6
refl 4078
law 4079
subst 4069 6 222 4077 4080
subst 4066 4025 161 4039 4081
mulS 222 1
law 4083
add0 4059
law 4085
subst 4064 4059 4065 4084 4086
subst 4064 4065 161 4082 4087
mp 4061 4062 4088
intro 4089
mp 4052 4058 4090
intro 4091
mp 4055 4056 4092
intro 4093
mp 3988 576 4094
intro 4095
mp 3990 4047 4096
intro 4097
dne 4098
mp 3988 576 4099
intro 4100
gen 4101
mp 231 3976 4102
intro 4103
dne 4104
intro 4105
mp 226 576 576
intro 4107
intro 4108
mp 234 576 4109
intro 4110
dne 4111
mp 226 4106 4112
mp 3970 576 4113
intro 4114
gen 4115
mp 237 576 4116
intro 4117
dne 4118
intro 4119
gen 4120
mp 3918 3959 4121
gen 4122
mp 240 3906 4123
intro 4124
gen 2074
mp 221 4125 4126
intro 4127
spec 191 1 576
mp 185 4129 2048
intro 4130
gen 4131
mp 216 4128 4132
intro 4133
= 162 17
imp 4135 82
all 4136
imp 4137 82
spec 174 5 576
= 508 17
imp 4140 82
all 4141
imp 4142 82
imp 101 1532
imp 4143 4144
= 487 17
imp 4146 82
all 4147
imp 4148 82
imp 101 1300
imp 4149 4150
all 4151
spec 118 6 576
spec 4152 1 4153
spec 4145 5 4154
imp 530 1532
imp 114 4156
spec 203 5 576
spec 4157 1 4158
mp 101 4159 576
mp 180 4160 576
mp 179 4155 4161
mp 197 4162 576
mp 4138 4139 4163
intro 4164
dne 4165
intro 4166
intro 4167
gen 4168
gen 4169
mp 208 4134 4170
intro 4171
mp 185 4129 576
= 487 105
imp 4174 82
all 4175
imp 4176 82
spec 4175 1 576
+ 486 5
= 4179 1
= 1 126
refl 128
law 4182
subst 4181 128 17 576 4183
subst 260 17 128 4184 2085
= 4179 121
+ 209 2856
+ 105 186
+ 120 6
= 1 4189
= 4189 1
+ 105 210
+ 209 5
+ 120 4193
= 4194 1
+ 209 106
+ 209 3208
= 4197 210
spec 2408 1 2409
refl 4196
law 4200
subst 4198 106 2856 4199 4201
+ 120 210
+ 209 121
= 4203 4204
+ 356 8
+ 5 1345
= 4206 4207
all 4208
spec 34 105 576
spec 4209 209 4210
spec 4205 1 4211
subst 4195 4196 4187 4202 4212
= 4189 121
= 6 1
+ 1 209
spec 15 1 576
spec 14 209 4217
+ 5 209
= 1 4219
= 4219 1
+ 1 0
s 4222
s 2320
= 4224 186
add0 1
law 4226
refl 4223
law 4228
subst 4225 4222 1 4227 4229
addS 1 0
law 4231
subst 4221 4223 186 4230 4232
refl 4216
law 4234
subst 4220 4216 186 4233 4235
subst 4215 4216 210 4218 4236
refl 4188
law 4238
subst 4214 186 210 4237 4239
subst 4191 4192 4187 4213 4240
subst 4190 4188 4187 4241 4239
+ 209 105
+ 4243 1
+ 209 120
+ 4245 5
= 4246 1
+ 4245 1
= 4248 4204
+ 4193 1
+ 209 8
= 4250 4251
all 4252
spec 23 209 576
spec 4253 105 4254
spec 4249 1 4255
subst 4247 4196 4187 4202 4256
= 4179 13
= 486 1
+ 105 209
spec 2408 209 2409
+ 120 209
= 1 4262
= 4262 1
s 759
+ 120 0
s 4266
= 4267 186
refl 4265
law 4269
subst 4268 759 105 761 4270
addS 105 0
law 4272
subst 4264 4265 222 4271 4273
refl 4260
law 4275
subst 4263 4260 222 4274 4276
subst 4259 4260 4243 4261 4277
refl 508
law 4279
subst 4258 222 4243 4278 4280
subst 4180 4244 4187 4257 4281
subst 4180 4187 4188 4242 4282
subst 4186 186 5 3803 4283
subst 4180 128 17 4185 4284
mp 4140 4178 4285
intro 4286
mp 4177 576 4287
intro 4288
gen 4289
mp 189 4173 4290
intro 4291
dne 4292
mp 4143 576 4293
intro 4294
= 105 106
= 1 759
+ 17 0
add0 17
law 4299
refl 4298
law 4301
subst 4297 4298 17 4300 4302
subst 4296 0 1 2046 4303
subst 1068 25 5 576 4304
mp 37 576 4305
intro 4306
dne 4307
mp 4143 576 4308
intro 4309
mp 185 4295 4310
intro 4311
dne 4312
mp 4143 576 4313
intro 4314
gen 4315
mp 100 576 4316
intro 4317
dne 4318
intro 4319
intro 4320
gen 4321
gen 4322
mp 204 4172 4323
intro 4324
imp 179 82
= 8 161
imp 4327 82
all 4328
imp 4329 82
imp 4326 4330
all 4331
imp 199 4332
all 4333
imp 95 82
imp 4335 315
all 4336
ind 199
mp 95 576 1977
intro 4339
dne 4340
intro 4341
gen 4342
mp 4337 4338 4343
= 25 222
imp 4345 82
all 4346
imp 4347 82
= 8 486
imp 4349 82
all 4350
imp 4351 82
spec 168 1 576
spec 167 17 4353
= 121 5
imp 4355 82
all 4356
imp 4357 82
imp 4358 82
imp 4359 1376
spec 4360 1 576
imp 4358 1328
spec 168 17 576
spec 4362 1 4363
mp 114 4364 576
subst 1300 186 5 3803 4365
mp 4143 576 4366
intro 4367
mp 1938 4361 4368
mp 1942 4354 4369
subst 4352 186 5 3803 4370
mp 4348 576 4371
intro 4372
gen 4373
mp 189 4173 4374
intro 4375
dne 4376
mp 4330 576 4377
intro 4378
= 8 222
imp 4380 82
all 4381
imp 4382 82
spec 95 6 576
subst 4383 0 1 2046 4384
mp 4330 576 4385
intro 4386
mp 185 4379 4387
intro 4388
dne 4389
intro 4390
gen 4391
intro 4392
gen 4393
mp 4334 4344 4394
mp 200 4325 4395
intro 4396
= 186 0
imp 4398 82
= 6 186
imp 4400 82
all 4401
imp 4402 82
imp 4399 4403
imp 191 4404
all 4405
imp 2024 82
= 0 186
imp 4408 82
all 4409
imp 4410 82
imp 4407 4411
ind 191
mp 2024 576 984
intro 4414
dne 4415
intro 4416
mp 4412 4413 4417
= 186 186
spec 4401 1 576
refl 186
law 4421
mp 4419 4420 4422
intro 4423
intro 4424
intro 4425
gen 4426
mp 4406 4418 4427
mp 192 4397 4428
intro 4429
mp 179 4155 576
spec 103 1 576
spec 102 5 4432
subst 285 5 1 576 3759
mp 1934 4433 4434
mp 197 4431 4435
mp 4138 4139 4436
intro 4437
intro 4438
gen 4439
gen 4440
mp 183 4430 4441
intro 4442
nz 1
law 4444
+ 5 186
= 4446 2320
+ 1 6
= 4448 4222
= 6 0
imp 4449 4450
+ 1 161
= 4452 13
= 161 5
imp 4453 4454
all 4455
spec 46 186 576
spec 4456 0 4457
spec 4451 5 4458
+ 17 6
= 4460 1
+ 161 5
= 4462 1
= 1 4298
refl 2320
law 4465
subst 4464 2320 5 2322 4466
subst 4463 5 2320 4467 576
+ 209 13
= 1 4462
+ 209 17
+ 4471 5
= 4472 1
+ 209 18
= 4474 210
refl 4251
law 4476
subst 4475 8 13 3322 4477
+ 4471 1
+ 209 25
= 4479 4480
spec 4253 5 4254
spec 4481 1 4482
subst 4473 4251 4469 4478 4483
= 4462 13
spec 910 209 911
+ 17 209
= 1 4487
= 4487 1
s 4298
= 4490 186
refl 4224
law 4492
subst 4491 2320 5 2322 4493
addS 5 0
law 4495
subst 4489 4224 6 4494 4496
refl 4219
law 4498
subst 4488 4219 6 4497 4499
subst 4010 4219 4193 4486 4500
refl 7
law 4502
subst 4485 6 4193 4501 4503
subst 4463 4250 4469 4484 4504
subst 4470 7 4469 4505 4503
+ 5 210
+ 17 4193
= 4508 1
+ 17 210
= 4510 4480
+ 105 8
+ 5 106
= 4512 4513
all 4514
spec 34 5 576
spec 4515 209 4516
spec 4511 1 4517
subst 4509 4251 4469 4478 4518
= 4460 25
refl 4446
law 4521
subst 4520 186 210 4237 4522
subst 4461 4507 4469 4519 4523
subst 4461 4469 7 4506 4524
subst 4461 7 2320 4468 4525
mp 4447 4459 4526
mp 4398 4445 4527
mp 82 576 4528
intro 4529
gen 4530
mp 172 576 4531
intro 4532
dne 4533
intro 4534
gen 4535
mp 175 4443 4536
intro 4537
spec 1365 1 576
+ 222 5
= 4540 186
= 1 128
refl 25
law 4543
subst 4542 25 5 576 4544
subst 285 5 25 4545 3759
= 4540 1
+ 209 42
s 25
s 128
= 1 4550
= 4550 1
+ 42 209
+ 2821 209
= 4554 1
+ 1 4471
= 4507 4251
spec 34 1 576
spec 33 209 4558
spec 4557 17 4559
+ 1 4487
+ 5 4260
= 4562 8
spec 2857 209 2858
refl 4561
law 4565
subst 4563 4487 4471 4564 4566
+ 2821 1
= 4568 4513
spec 23 1 576
spec 22 17 4570
spec 4569 209 4571
subst 4555 4561 4556 4567 4572
subst 4555 4556 4548 4560 4573
s 42
= 1 4554
+ 42 0
s 4577
+ 2821 0
s 4579
= 4580 186
add0 42
law 4582
refl 4578
law 4584
subst 4581 4577 42 4583 4585
addS 42 0
law 4587
subst 4555 4578 4575 4586 4588
refl 4553
law 4590
subst 4576 4553 4575 4589 4591
= 4550 186
refl 4549
law 4594
subst 4593 25 42 2859 4595
subst 4552 4575 4553 4592 4596
subst 4552 4553 4548 4574 4597
subst 4551 4549 4548 4598 4595
+ 4243 5
= 4600 1
+ 209 128
= 4602 210
refl 4480
law 4604
subst 4603 25 42 2859 4605
= 4244 4196
spec 4253 17 4254
spec 4607 1 4608
subst 4601 4480 4548 4606 4609
= 4540 13
= 222 1
= 1 4260
= 4260 1
= 4265 186
refl 4490
law 4616
subst 4615 4298 17 4300 4617
addS 17 0
law 4619
subst 4614 4490 161 4618 4620
refl 4487
law 4622
subst 4613 4487 161 4621 4623
subst 4612 4487 4471 4564 4624
refl 162
law 4626
subst 4611 161 4471 4625 4627
subst 4547 4479 4548 4610 4628
subst 4547 4548 4549 4599 4629
subst 4541 25 5 4546 4630
mp 163 4539 4631
intro 4632
mp 1367 576 4633
intro 4634
gen 4635
mp 100 576 4636
intro 4637
dne 4638
intro 4639
gen 4640
gen 4641
mp 169 4538 4642
intro 4643
spec 123 1 576
+ 106 5
= 4646 18
= 3361 106
= 3208 105
imp 4648 4649
+ 356 17
+ 4651 1
= 4652 8
= 4651 5
imp 4653 4654
all 4655
spec 40 106 576
spec 4656 17 4657
spec 4650 5 4658
+ 3208 17
= 4660 1
+ 1 2821
+ 126 5
= 1 4663
= 4663 1
+ 3123 5
= 4666 1
+ 5 2856
spec 4515 1 4516
spec 32 105 4669
+ 17 3208
= 4671 25
refl 4513
law 4673
subst 4672 106 2856 4199 4674
+ 3123 1
+ 17 121
= 4676 4677
= 152 4512
all 4679
spec 23 5 576
spec 4680 105 4681
spec 4678 1 4682
subst 4667 4513 4668 4675 4683
subst 4667 4668 4662 4670 4684
= 4663 13
refl 152
law 4687
subst 4686 128 2821 3148 4688
subst 4665 4568 4662 4685 4689
subst 4664 152 4662 4690 4688
+ 2856 5
+ 5 120
+ 4693 17
= 4694 1
+ 1 128
+ 5 126
= 4697 8
refl 4696
law 4699
subst 4698 128 2821 3148 4700
+ 4693 1
+ 5 121
= 4702 4703
spec 22 105 4570
spec 4704 5 4705
subst 4695 4696 4662 4701 4706
= 4660 42
refl 4646
law 4709
subst 4708 106 2856 4199 4710
subst 4661 4692 4662 4707 4711
subst 4661 4662 152 4691 4712
subst 4661 152 18 576 4713
mp 4647 4659 4714
mp 107 4645 4715
intro 4716
mp 125 576 4717
intro 4718
gen 4719
mp 155 576 4720
intro 4721
dne 4722
intro 4723
gen 4724
gen 4725
gen 4726
mp 160 4644 4727
intro 4728
* 356 105
+ 4730 1
= 4731 139
imp 4732 82
all 4733
imp 4734 82
* 633 120
+ 4736 1
= 4737 4730
imp 4738 82
all 4739
imp 4740 82
+ 2414 392
+ 4730 4742
= 4743 139
spec 4739 4742 576
* 17 120
+ 4746 57
+ 4736 4747
= 4748 901
+ 633 17
= 1 4750
refl 3372
law 4752
subst 4751 3372 120 576 4753
subst 843 120 3372 4754 1500
* 4750 5
+ 4746 4756
+ 4736 4757
* 4750 1
= 4758 4759
= 1 3208
refl 106
law 4762
subst 4761 106 17 576 4763
subst 260 17 106 4764 2085
= 4758 1
* 105 356
+ 2414 4767
+ 1561 4768
+ 57 4769
* 3372 106
* 4750 3208
= 1 4772
= 4772 1
+ 5 356
* 4775 2856
+ 17 633
* 4777 4693
= 4778 1
+ 57 2414
+ 1561 4767
+ 4780 4781
+ 2560 4746
* 120 633
+ 2555 4784
+ 4783 4785
= 4786 1
+ 2414 4781
+ 57 4788
+ 4746 4785
+ 2560 4790
+ 2560 1
= 4791 4792
+ 2555 1
+ 4746 4794
+ 4746 1
+ 2555 4796
= 4795 4797
+ 4767 8
+ 4767 1
+ 5 4800
= 4799 4801
all 4802
spec 34 2414 576
spec 4803 1561 4804
spec 4798 4767 4805
refl 4789
law 4807
subst 4793 4788 4769 4806 4808
+ 4783 1
+ 2560 4796
= 4810 4811
+ 2562 5
+ 4813 1
+ 2562 8
= 4814 4815
all 4816
spec 23 57 576
spec 4817 2414 4818
spec 4812 4781 4819
subst 4787 4789 4770 4809 4820
* 5 2856
* 356 2856
+ 4822 4823
* 17 4693
* 633 4693
+ 4825 4826
= 4827 1
+ 4780 4823
+ 4783 4826
= 4830 4810
= 4826 1
+ 359 4730
+ 1114 4736
= 4834 1
+ 1561 4730
+ 2555 4736
= 4837 4794
= 2198 2427
spec 59 356 576
spec 4839 105 4840
refl 4836
law 4842
subst 4838 4730 4767 4841 4843
+ 1 4736
= 4834 4845
spec 4839 1 4840
refl 4833
law 4848
subst 4846 359 1561 4847 4849
subst 4835 4836 4781 4844 4850
* 633 8
+ 1114 2198
= 4852 4853
spec 3653 1 3654
spec 4854 105 4855
subst 4832 4833 4781 4851 4856
refl 4829
law 4858
subst 4831 4823 4781 4857 4859
+ 1 4826
= 4827 4861
= 4825 1
+ 52 2414
+ 62 4746
+ 1 4746
= 4865 4866
= 63 897
spec 59 5 576
spec 4868 1 4869
refl 4864
law 4871
subst 4867 52 57 4870 4872
* 105 8
+ 141 266
= 4874 4875
all 4876
spec 67 5 576
spec 4877 1 4878
spec 65 105 4879
subst 4863 4864 4780 4873 4880
refl 4824
law 4882
subst 4862 4822 4780 4881 4883
subst 4828 4829 4782 4860 4884
* 4777 1
+ 63 2198
= 4886 4887
* 128 1
+ 266 52
= 4889 4890
all 4891
spec 73 5 576
spec 4892 356 4893
spec 4888 2856 4894
subst 4779 4824 4782 4885 4895
subst 4779 4782 4770 4821 4896
* 4775 106
* 4777 3208
= 4899 4886
refl 4898
law 4901
subst 4900 106 2856 4199 4902
* 1 3208
= 4772 4904
spec 2928 5 2929
refl 4771
law 4907
subst 4905 3372 4775 4906 4908
subst 4774 4898 4776 4903 4909
subst 4774 4776 4770 4897 4910
subst 4773 4771 4770 4911 4908
+ 1561 2414
+ 57 4913
+ 4767 4914
+ 2555 4746
+ 2560 4916
+ 4784 4917
= 4918 1
+ 4767 4913
+ 57 4920
+ 4784 4916
+ 2560 4922
= 4923 4792
= 4922 1
+ 4767 2414
+ 1561 4926
+ 4784 4746
+ 2555 4928
= 4929 4794
+ 4784 1
+ 1 4784
= 4931 4932
spec 15 4767 576
spec 4933 2414 4934
refl 4927
law 4936
subst 4930 4926 4768 4935 4937
+ 4784 4794
+ 2555 4931
= 4939 4940
* 356 860
+ 4942 8
+ 4942 1
+ 5 4944
= 4943 4945
all 4946
spec 34 4767 576
spec 4947 1561 4948
spec 4941 2414 4949
subst 4925 4927 4769 4938 4950
refl 4921
law 4952
subst 4924 4920 4769 4951 4953
+ 4784 4792
+ 2560 4931
= 4955 4956
spec 4947 57 4948
spec 4957 4913 4958
subst 4919 4921 4770 4954 4959
* 3372 1
+ 2414 4961
+ 4767 4962
+ 4784 4757
= 4964 4931
= 4757 1
+ 57 1561
+ 2414 4967
+ 2560 2555
+ 4746 4969
= 4970 1
+ 2414 1561
+ 57 4972
+ 4746 2555
+ 2560 4974
= 4975 4792
= 4796 4866
spec 15 2414 576
spec 4977 1561 4978
refl 4973
law 4980
subst 4976 4972 4913 4979 4981
+ 4746 4792
= 4983 4811
spec 4803 57 4804
spec 4984 1561 4985
subst 4971 4973 4914 4982 4986
= 4757 4796
= 4756 1
* 4775 1
* 4777 5
= 4991 1
+ 52 359
+ 62 1114
= 4994 1
+ 57 359
+ 2560 1114
= 4997 4792
refl 4996
law 4999
subst 4998 359 1561 4847 5000
= 4994 3622
refl 4993
law 5003
subst 5002 52 57 4870 5004
subst 4995 4996 4967 5001 5005
spec 4888 1 4894
subst 4992 4993 4967 5006 5007
= 4756 57
refl 4961
law 5010
subst 5009 3372 4775 4906 5011
subst 4989 4990 4967 5008 5012
refl 4962
law 5014
subst 4988 4961 4967 5013 5015
subst 4966 4968 4914 4987 5016
refl 4963
law 5018
subst 4965 4962 4914 5017 5019
+ 1 4757
= 4758 5021
+ 4730 4962
refl 5023
law 5024
subst 5022 4730 4767 4841 5025
subst 4766 4963 4915 5020 5026
subst 4766 4915 4770 4960 5027
subst 4766 4770 4771 4912 5028
subst 4760 106 17 4765 5029
subst 4749 3372 120 4755 5030
mp 4744 4745 5031
intro 5032
mp 4741 576 5033
intro 5034
gen 5035
mp 109 576 5036
intro 5037
dne 5038
mp 4735 576 5039
intro 5040
gen 5041
mp 124 576 5042
intro 5043
dne 5044
intro 5045
intro 5046
gen 5047
gen 5048
gen 5049
gen 5050
mp 151 4729 5051
intro 5052
+ 356 105
+ 5054 1
= 5055 126
imp 5056 82
all 5057
imp 5058 82
+ 633 120
+ 5060 1
= 5061 5054
imp 5062 82
all 5063
imp 5064 82
+ 5054 8
= 5066 126
spec 5063 8 576
+ 5060 18
= 5069 2856
+ 4750 1
= 5069 5071
= 5069 1
+ 105 356
+ 5 5074
+ 1 5075
+ 3372 106
+ 4750 3208
= 1 5078
= 5078 1
+ 4775 2856
+ 4777 4693
= 5082 1
+ 1 5074
+ 5 5084
spec 32 5074 4669
+ 356 2856
+ 5 5087
+ 633 4693
+ 17 5089
= 5090 25
= 5089 1
+ 1 5054
+ 5 5060
= 5094 8
spec 2928 105 2929
refl 5093
law 5097
subst 5095 5054 5074 5096 5098
+ 860 8
+ 5 3057
= 5100 5101
all 5102
spec 34 356 576
spec 5103 1 5104
spec 2812 105 5105
subst 5092 5093 5084 5099 5106
refl 5088
law 5108
subst 5091 5087 5084 5107 5109
+ 4777 1
+ 17 1350
= 5111 5112
spec 4680 356 4681
spec 5113 2856 5114
subst 5083 5088 5085 5110 5115
subst 5083 5085 5076 5086 5116
+ 4775 106
+ 4777 3208
= 5119 5111
refl 5118
law 5121
subst 5120 106 2856 4199 5122
+ 1 3208
= 5078 5124
refl 5077
law 5126
subst 5125 3372 4775 4906 5127
subst 5080 5118 5081 5123 5128
subst 5080 5081 5076 5117 5129
subst 5079 5077 5076 5130 5127
+ 5074 13
+ 120 633
+ 5133 3288
= 5134 1
+ 1 4775
+ 105 5136
+ 5 4777
+ 120 5138
= 5139 1
+ 105 4775
+ 1 5141
+ 120 4777
+ 5 5143
= 5144 8
+ 120 25
= 5146 4677
spec 4209 5 4210
spec 5147 356 5148
refl 5142
law 5150
subst 5145 5141 5075 5149 5151
+ 120 8
= 5153 4703
spec 4209 1 4210
spec 5154 4775 5155
subst 5140 5142 5076 5152 5156
+ 356 13
+ 105 5158
+ 633 3288
+ 120 5160
= 5161 121
= 5160 1
+ 1 3372
+ 5 4750
= 5165 8
refl 5164
law 5167
subst 5166 3372 4775 4906 5168
spec 2812 5 5105
subst 5163 5164 5136 5169 5170
refl 5159
law 5172
subst 5162 5158 5136 5171 5173
+ 5133 1
+ 120 1350
= 5175 5176
= 3373 4206
all 5178
spec 23 105 576
spec 5179 356 5180
spec 5177 13 5181
subst 5135 5159 5137 5174 5182
subst 5135 5137 5076 5157 5183
+ 5074 8
+ 5133 18
= 5186 5175
refl 5185
law 5188
subst 5187 8 13 3322 5189
+ 1 18
= 5069 5191
refl 5066
law 5193
subst 5192 5054 5074 5096 5194
subst 5073 5185 5132 5190 5195
subst 5073 5132 5076 5184 5196
subst 5073 5076 5077 5131 5197
subst 5072 106 17 4765 5198
subst 5070 3372 120 4755 5199
mp 5067 5068 5200
intro 5201
mp 5065 576 5202
intro 5203
gen 5204
mp 109 576 5205
intro 5206
dne 5207
mp 5059 576 5208
intro 5209
gen 5210
mp 124 576 5211
intro 5212
dne 5213
intro 5214
intro 5215
gen 5216
gen 5217
gen 5218
gen 5219
mp 138 5053 5220
intro 5221
= 121 17
imp 5223 82
all 5224
imp 5225 82
= 5153 17
spec 1347 8 576
+ 356 18
= 5229 1
= 5229 13
= 1 4651
refl 3208
law 5233
subst 5232 3208 105 576 5234
refl 105
law 5236
subst 620 105 3208 5235 5237
+ 1 4693
+ 4651 5
= 1 5240
= 5240 1
+ 17 356
+ 5243 5
= 5244 1
+ 5 1486
spec 32 120 4669
+ 17 3372
= 5248 25
spec 2547 1 2548
refl 4703
law 5251
subst 5249 121 1486 5250 5252
+ 5243 1
+ 17 1345
= 5254 5255
spec 4680 120 4681
spec 5256 1 5257
subst 5245 4703 5246 5253 5258
subst 5245 5246 5239 5247 5259
= 5240 13
spec 2547 5 2548
refl 3361
law 5263
subst 5261 3208 4693 5262 5264
subst 5242 4702 5239 5260 5265
subst 5241 3361 5239 5266 5264
+ 120 13
+ 356 3288
= 5269 1
+ 5 4651
= 5271 8
refl 5124
law 5273
subst 5272 3208 4693 5262 5274
spec 2813 1 2814
spec 4208 5 5276
subst 5270 5124 5239 5275 5277
= 5229 1345
refl 5153
law 5280
subst 5279 8 13 3322 5281
subst 5230 5268 5239 5278 5282
subst 5230 5239 3361 5267 5283
subst 5231 3208 105 5238 5284
subst 5230 106 17 4765 5285
mp 5227 5228 5286
intro 5287
mp 1349 576 5288
intro 5289
gen 5290
mp 109 576 5291
intro 5292
dne 5293
mp 5226 576 5294
intro 5295
gen 5296
mp 109 576 5297
intro 5298
dne 5299
intro 5300
intro 5301
gen 5302
gen 5303
gen 5304
mp 119 5222 5305
intro 5306
= 2320 1
spec 99 0 576
= 4298 1
subst 5310 5 1 576 2322
mp 5308 5309 5311
intro 5312
intro 5313
gen 5314
gen 5315
mp 104 5307 5316
intro 5317
spec 93 1 576
mp 3 5319 1009
intro 5320
gen 5321
mp 96 5318 5322
intro 5323
= 4222 1
spec 88 0 576
mp 5325 5326 4227
intro 5327
gen 5328
mp 91 5324 5329
intro 5330
* 1 0
= 5332 0
spec 83 0 576
mul0 1
law 5335
mp 5333 5334 5336
intro 5337
gen 5338
mp 86 5331 5339
intro 5340
* 62 186
* 5 186
* 17 5343
= 5342 5344
imp 77 5345
all 5346
* 52 0
* 5 5332
= 5348 5349
ind 77
* 62 0
= 5352 1
= 748 63
= 1 2026
refl 5332
law 5356
subst 5355 5332 0 5336 5357
refl 2026
law 5359
subst 5354 0 5332 5358 5360
= 1 748
mul0 5
law 5363
subst 5362 2026 0 5364 5360
subst 975 2026 5349 5361 5365
mul0 52
law 5367
subst 5353 0 5349 5366 5368
mp 5350 5351 5369
* 455 6
= 5371 1
+ 75 62
* 455 5
+ 5374 455
= 5375 1
+ 76 62
* 105 62
+ 5378 455
= 5379 1
+ 52 5
* 17 5381
+ 62 17
* 105 5383
= 5384 266
* 17 6
= 1 5386
mulS 5 1
law 5388
refl 5343
law 5390
subst 5387 5343 5381 5389 5391
refl 5382
law 5393
subst 5385 5381 5343 5392 5394
= 1 5384
* 105 245
+ 5378 266
= 5397 5398
* 120 8
+ 390 392
= 5400 5401
all 5402
spec 67 17 576
spec 5403 52 5404
spec 5399 5 5405
subst 5396 5382 5377 5406 5394
subst 5380 5382 5344 5395 5407
+ 1 455
= 5375 5409
refl 5373
law 5411
subst 5410 75 76 576 5412
subst 5376 5377 5344 5408 5413
mulS 62 1
law 5415
subst 5372 5373 5344 5414 5416
intro 5417
gen 5418
mp 5347 5370 5419
gen 5420
gen 5421
mp 80 5341 5422
intro 5423
* 3332 5
= 5425 1
* 1 18
* 5 3332
= 5428 1
+ 897 57
+ 2414 2560
= 5431 1
+ 63 57
+ 141 2560
= 5434 709
spec 59 1 576
spec 58 5 5436
refl 5433
law 5438
subst 5435 57 52 5437 5439
+ 1 2560
= 5431 5441
spec 58 17 5436
refl 5430
law 5444
subst 5442 897 63 5443 5445
subst 5432 5433 70 5440 5446
* 5 106
+ 2414 52
= 5448 5449
spec 67 1 576
spec 66 17 5451
spec 5450 5 5452
subst 5429 5430 70 5447 5453
* 3332 1
* 1 3332
= 5455 5456
spec 59 18 576
spec 5457 1 5458
subst 5426 5427 70 5454 5459
gen 5460
gen 5461
gen 5462
mp 74 5424 5463
intro 5464
* 17 4446
* 17 186
+ 62 5467
= 5466 5468
imp 65 5469
all 5470
* 5 4222
+ 52 2026
= 5472 5473
ind 65
* 17 2320
= 5476 1
= 62 1
+ 52 0
+ 62 0
= 5480 245
refl 5479
law 5482
subst 5481 0 2026 5365 5483
= 1 5480
add0 52
law 5486
subst 5485 5479 52 5487 5483
subst 5478 5479 5473 5484 5488
= 5476 63
refl 5472
law 5491
subst 5490 4222 1 4227 5492
subst 5477 52 5473 5489 5493
mp 5474 5475 5494
* 105 4460
= 5496 1
* 17 9
s 18
* 105 5499
= 5500 1
+ 61 17
* 105 18
+ 5503 105
= 5504 1
+ 64 17
+ 455 141
+ 5507 105
= 5508 1
+ 63 17
+ 62 5510
+ 141 105
+ 455 5512
= 5513 456
* 105 6
= 1 5515
mulS 17 1
law 5517
refl 5467
law 5519
subst 5516 5467 5510 5518 5520
refl 5511
law 5522
subst 5514 5510 5467 5521 5523
+ 5507 1
+ 455 709
= 5525 5526
+ 1076 1
+ 513 8
= 5528 5529
all 5530
spec 23 62 576
spec 5531 63 5532
spec 5527 17 5533
subst 5509 5511 5468 5524 5534
= 5504 2856
refl 5502
law 5537
subst 5536 61 64 576 5538
subst 5505 5506 5468 5535 5539
mulS 17 8
law 5541
subst 5501 5502 5468 5540 5542
= 5496 266
addS 5 1
law 5545
refl 5466
law 5547
subst 5544 4446 9 5546 5548
subst 5497 5498 5468 5543 5549
intro 5550
gen 5551
mp 5471 5495 5552
gen 5553
gen 5554
mp 68 5465 5555
intro 5556
* 186 5
= 5343 5558
imp 58 5559
all 5560
= 5332 48
ind 58
= 2026 1
= 1 1012
spec 49 1 576
refl 48
law 5567
subst 5565 48 0 5566 5568
subst 5564 0 48 5569 5336
mp 5562 5563 5570
= 5386 1
= 5383 1
+ 57 5
* 6 17
= 1 5575
spec 55 1 576
spec 54 5 5577
refl 5558
law 5579
subst 5576 5558 5574 5578 5580
= 5383 42
refl 5381
law 5583
subst 5582 52 57 576 5584
subst 5573 5574 5558 5581 5585
subst 5572 5381 5558 5586 5389
intro 5587
gen 5588
mp 5561 5571 5589
gen 5590
mp 60 5557 5591
intro 5592
* 6 186
+ 5343 186
= 5594 5595
imp 54 5596
all 5597
+ 5332 0
= 3941 5599
ind 54
= 3945 1
+ 2026 0
= 1 5603
add0 5332
law 5605
refl 5599
law 5607
subst 5604 5599 5332 5606 5608
subst 975 5332 5599 5609 5358
subst 5602 0 5599 5610 3949
mp 5600 5601 5611
* 161 6
= 5613 1
+ 1384 161
= 5615 1
+ 53 6
+ 62 5
+ 5618 161
= 5619 1
+ 53 5
s 5621
+ 5618 17
s 5623
= 5624 1
+ 5381 1
s 5626
+ 5383 5
s 5628
= 5629 1
+ 5381 186
+ 5383 6
= 5632 4448
refl 5631
law 5634
subst 5633 5381 5343 5392 5635
= 1 5632
addS 5381 1
law 5638
subst 5637 5631 5627 5639 5635
subst 5630 5631 5595 5636 5640
= 5624 186
+ 5618 1
+ 245 5
= 5643 5644
+ 1000 1
+ 456 5
= 5646 5647
all 5648
spec 29 52 576
spec 5649 1 5650
spec 5645 5 5651
refl 5622
law 5653
subst 5642 5621 5626 5652 5654
subst 5625 5627 5595 5641 5655
addS 53 5
law 5657
subst 5620 5622 5595 5656 5658
= 5615 4452
subst 5660 51 53 576 4080
subst 5616 5617 5595 5659 5661
mulS 6 1
law 5663
subst 5614 4078 5595 5662 5664
intro 5665
gen 5666
mp 5598 5612 5667
gen 5668
mp 56 5593 5669
intro 5670
* 0 186
= 5672 0
imp 49 5673
all 5674
* 0 0
= 5676 0
ind 49
mul0 0
law 5679
mp 5677 5678 5680
* 0 6
= 5682 1
+ 48 0
+ 1012 0
= 5685 1
add0 48
law 5687
subst 5686 48 0 576 5688
mulS 0 1
law 5690
subst 5683 5684 0 5689 5691
intro 5692
gen 5693
mp 5675 5681 5694
mp 50 5671 5695
intro 5696
= 106 25
= 105 17
imp 5698 5699
= 121 8
imp 5701 1095
all 5702
spec 40 17 576
spec 5703 5 5704
spec 5700 1 5705
= 128 1
= 2821 1
spec 14 5 4217
subst 5708 13 8 5709 576
subst 5707 42 8 5710 2859
mp 36 5706 5711
intro 5712
gen 5713
gen 5714
gen 5715
mp 47 5697 5716
intro 5717
+ 17 186
= 5719 4446
imp 5720 37
imp 38 5721
all 5722
= 2320 4222
imp 5724 97
ind 38
subst 5310 4222 1 4227 576
subst 529 2320 1 5727 4467
intro 5728
mp 5725 5726 5729
= 4549 9
inj 25 8
law 5732
+ 105 6
= 5734 1
subst 5735 4446 9 5546 576
= 1 5734
addS 17 1
law 5738
refl 5719
law 5740
subst 5737 5719 4549 5739 5741
subst 4552 5719 9 5736 5742
mp 5731 5733 5743
mp 36 576 5744
intro 5745
intro 5746
gen 5747
mp 5723 5730 5748
gen 5749
gen 5750
mp 41 5718 5751
intro 5752
+ 105 18
= 5754 1
+ 3332 5
= 5756 1
+ 3288 1
+ 3427 1
+ 17 106
= 5759 5760
spec 4680 17 4681
spec 5761 1 5762
= 5756 13
spec 2857 5 2858
refl 19
law 5766
subst 5764 18 3288 5765 5767
subst 5757 5758 31 5763 5768
= 1 5756
+ 3332 1
+ 105 25
= 5771 5772
= 3361 5153
all 5774
spec 23 17 576
spec 5775 5 5776
spec 5773 1 5777
subst 5770 19 20 5778 5767
subst 5755 19 31 5769 5779
gen 5780
gen 5781
gen 5782
mp 35 5753 5783
intro 5784
+ 17 13
+ 128 17
= 1 5787
spec 5775 1 5776
spec 4679 5 5789
refl 26
law 5791
subst 5788 26 5786 5790 5792
= 5754 106
refl 20
law 5795
subst 5794 8 13 3322 5796
subst 5755 5786 26 5793 5797
subst 5757 20 26 5798 5778
gen 5799
gen 5800
gen 5801
mp 30 5785 5802
intro 5803
+ 18 186
+ 17 4446
= 5805 5806
imp 21 5807
all 5808
+ 8 0
+ 5 4222
= 5810 5811
ind 21
+ 18 0
= 5814 1
= 18 25
= 1 2320
refl 4222
law 5818
subst 5817 4222 1 4227 5819
refl 8
law 5821
subst 5816 1 4222 5820 5822
add0 8
law 5824
subst 5815 8 5811 5823 5825
mp 5812 5813 5826
+ 3332 6
= 5828 1
s 19
s 5756
= 5831 1
s 20
s 5754
= 5834 1
+ 17 9
+ 105 5499
= 5837 106
= 1 4460
subst 5839 4446 9 5546 4522
refl 5836
law 5841
subst 5838 9 4446 5840 5842
= 1 5837
addS 17 8
law 5845
subst 5844 5836 5833 5846 5842
subst 5835 5836 5806 5843 5847
= 5831 186
refl 5830
law 5850
subst 5849 19 20 576 5851
subst 5832 5833 5806 5848 5852
addS 18 1
law 5854
subst 5829 5830 5806 5853 5855
intro 5856
gen 5857
mp 5809 5827 5858
gen 5859
gen 5860
mp 24 5804 5861
intro 5862
+ 186 5
= 4446 5864
imp 14 5865
all 5866
= 4222 2
ind 14
= 1 3362
refl 2
law 5871
subst 5870 2 1 1009 5872
subst 5308 1 2 5873 4227
mp 5868 5869 5874
= 5499 1
s 13
+ 6 17
= 1 5878
spec 11 1 576
spec 10 5 5880
refl 5864
law 5882
subst 5879 5864 5877 5881 5883
= 5499 186
refl 9
law 5886
subst 5885 8 13 576 5887
subst 5876 5877 5864 5884 5888
subst 4461 9 5864 5889 5546
intro 5890
gen 5891
mp 5867 5875 5892
gen 5893
mp 16 5863 5894
intro 5895
+ 6 186
s 4446
= 5897 5898
imp 10 5899
all 5900
+ 186 0
= 5902 4223
ind 10
+ 6 0
= 5905 1
subst 4400 1 4222 5820 4422
add0 186
law 5908
subst 5906 186 4223 5907 5909
mp 5903 5904 5910
+ 161 6
= 5912 1
s 7
s 4462
= 5915 1
s 9
s 5499
= 5918 186
refl 5917
law 5920
subst 5919 9 4446 5840 5921
= 5915 186
refl 5914
law 5924
subst 5923 7 9 576 5925
subst 5916 5917 5898 5922 5926
addS 6 1
law 5928
subst 5913 5914 5898 5927 5929
intro 5930
gen 5931
mp 5901 5911 5932
gen 5933
mp 12 5896 5934
intro 5935
+ 0 186
= 5937 186
imp 3 5938
all 5939
+ 0 0
= 5941 0
ind 3
add0 0
law 5944
mp 5942 5943 5945
+ 0 6
= 5947 1
s 2
s 3362
= 5950 186
refl 5949
law 5952
subst 5951 2 1 576 5953
addS 0 1
law 5955
subst 5948 5949 186 5954 5956
intro 5957
gen 5958
mp 5940 5946 5959
mp 4 5936 5960"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 9 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))))))))) :=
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
